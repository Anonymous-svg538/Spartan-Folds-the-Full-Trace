//! The K-step folding chain and the verifier's native replay of it.
//!
//! Step i folds a fresh per-step instance u_i -- claiming the i-th execution step of a
//! deterministic trace F -- into the running instance U_i; the IO hash chain is the native
//! version of hash(vk, i, z₀, zᵢ, Uᵢ, rᵢ), with each step's hash chaining the previous
//! one so the final h_K binds the whole chain in order. There is no augmented circuit
//! (divergence 1), so folding honesty is guaranteed by the verifier natively replaying
//! the K fold verifications before running the decider once.
//!
//! The transcript label system (open question #1, now fixed): one transcript per chain,
//! domain `fold-spartan/chain/v1`. At the start it absorbs the structure digest (`vk`)
//! and the initial state z₀, each once; then, per step, the step index, the running
//! instance, the fresh instance's io and witness commitment, and the cross-term
//! commitment T̄, in that order, before the challenge r is drawn -- the absorption order
//! is `nifs::fold_challenge`'s, with the chain context prepended. A step's r therefore
//! commits to everything seen in steps 1..i, which is what binds step order.
//!
//! What a step puts on the wire: the fresh instance's io (num_io field elements), its
//! witness commitment W̄ᵢ (one group element) and the cross-term commitment T̄ᵢ (one
//! group element) -- (num_io + 2)·32 B per step. The challenge rᵢ, the running
//! instance and the IO hashes are derived, never transmitted.
//!
//! The chain starts from the trivial instance U₀ = (Ē = Com(0), u = 0, W̄ = Com(0),
//! x = 0); the first fold then carries U₁ = r₁·u₁, exactly Nova's recursion shape.
//!
//! Paper: Nova (ePrint 2021/370), §5.1, Construction 3's P/V (printed pp. 17-19) -- without
//! F′, divergence 1 in docs/divergences.md.

pub const PAPER_REF: &str =
    "Nova (ePrint 2021/370), §5.1, Construction 3's P/V (printed pp. 17-19)";

use sha3::{Digest, Sha3_256};
use spartan_v1::field::{F, ONE, ZERO};
use spartan_v1::r1cs::{Instance, Shape};
use spartan_v1::transcript::Transcript;

use crate::errors::FoldError;
use crate::nifs::{self, fold_challenge, fold_instance, fold_witness, Structure};
use crate::pcs::Commitment;
use crate::relaxed::{commit_padded, RelaxedInstance, RelaxedWitness};

/// The labels of the chain part of the transcript. The per-step instance absorption and
/// the challenge reuse `nifs::labels`.
pub mod labels {
    /// The structure digest, absorbed once: it names the circuit (vk).
    pub const VK: &str = "chain/vk";
    /// The initial state z₀, absorbed once before any step.
    pub const Z0: &str = "chain/z0";
    /// The step index i, absorbed before each step's fold.
    pub const STEP: &str = "chain/step";
}

/// The wire length of one step record, from the shape alone: the io entries plus two
/// single-element commitments.
fn step_len(shape: &Shape) -> usize {
    (shape.num_io + 2) * 32
}

fn field_at(bytes: &[u8], at: usize) -> Option<F> {
    let mut buf = [0u8; 32];
    buf.copy_from_slice(&bytes[at..at + 32]);
    F::from_bytes(buf)
}

fn fields_bytes(values: &[F]) -> Vec<u8> {
    let mut out = Vec::with_capacity(values.len() * 32);
    for v in values {
        out.extend(v.to_bytes());
    }
    out
}

/// One step of chain data as it crosses the wire: the fresh instance's public io, its
/// witness commitment W̄ᵢ, and the cross-term commitment T̄ᵢ. The challenge rᵢ and the
/// running instance are not transmitted -- both sides derive them from the transcript.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StepRecord {
    /// The fresh instance's public io, `num_io` entries.
    pub io: Vec<F>,
    /// W̄ᵢ: the fresh witness commitment.
    pub w_commit: Commitment,
    /// T̄ᵢ: the cross-term commitment, absorbed before rᵢ is drawn.
    pub t_commit: Commitment,
}

impl StepRecord {
    /// The wire form: io entries, then W̄ᵢ, then T̄ᵢ, back to back.
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(self.byte_len());
        out.extend(fields_bytes(&self.io));
        out.extend(self.w_commit.to_bytes());
        out.extend(self.t_commit.to_bytes());
        out
    }

    /// `to_bytes`'s exact length, predictable from the shape before serializing.
    pub fn byte_len(&self) -> usize {
        (self.io.len() + 2) * 32
    }

    /// The inverse of [`to_bytes`](Self::to_bytes), for a record of this shape. `None` on
    /// a wrong length or a non-canonical chunk.
    pub fn from_bytes(bytes: &[u8], shape: &Shape) -> Option<StepRecord> {
        if bytes.len() != step_len(shape) {
            return None;
        }
        let io = (0..shape.num_io)
            .map(|k| field_at(bytes, k * 32))
            .collect::<Option<Vec<F>>>()?;
        let w_commit = Commitment::from_bytes(
            bytes[shape.num_io * 32..shape.num_io * 32 + 32]
                .try_into()
                .expect("32 bytes"),
        )?;
        let t_commit = Commitment::from_bytes(
            bytes[shape.num_io * 32 + 32..shape.num_io * 32 + 64]
                .try_into()
                .expect("32 bytes"),
        )?;
        Some(StepRecord {
            io,
            w_commit,
            t_commit,
        })
    }
}

/// The whole chain's wire data: the step records back to back, preceded by the count.
#[derive(Clone, Debug, PartialEq, Eq, Default)]
pub struct ChainData {
    /// One record per step, in step order.
    pub steps: Vec<StepRecord>,
}

impl ChainData {
    /// The wire form: the step count as `u64` little-endian, then each record.
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(self.byte_len());
        out.extend((self.steps.len() as u64).to_le_bytes());
        for record in &self.steps {
            out.extend(record.to_bytes());
        }
        out
    }

    /// `to_bytes`'s exact length.
    pub fn byte_len(&self) -> usize {
        8 + self.steps.iter().map(StepRecord::byte_len).sum::<usize>()
    }

    /// The length of a chain wire form with the given step count, read from a prefix:
    /// the outer proof needs to know where the chain part ends before parsing the rest.
    /// The count is untrusted, so a prefix that would overflow returns `None`.
    pub fn byte_len_from_prefix(bytes: &[u8], shape: &Shape) -> Option<usize> {
        if bytes.len() < 8 {
            return None;
        }
        let count = u64::from_le_bytes(bytes[..8].try_into().expect("eight bytes")) as usize;
        8usize.checked_add(count.checked_mul(step_len(shape))?)
    }

    /// The inverse of [`to_bytes`](Self::to_bytes). `None` when the count does not
    /// divide the buffer exactly or a record is malformed.
    pub fn from_bytes(bytes: &[u8], shape: &Shape) -> Option<ChainData> {
        if bytes.len() < 8 {
            return None;
        }
        let count = u64::from_le_bytes(bytes[..8].try_into().expect("eight bytes")) as usize;
        let rest = &bytes[8..];
        // The count is untrusted: a corrupted count must yield None, never a
        // multiplication overflow or an out-of-range slice.
        let expected = count.checked_mul(step_len(shape))?;
        if rest.len() != expected {
            return None;
        }
        let steps = (0..count)
            .map(|k| {
                StepRecord::from_bytes(&rest[k * step_len(shape)..(k + 1) * step_len(shape)], shape)
            })
            .collect::<Option<Vec<StepRecord>>>()?;
        Some(ChainData { steps })
    }
}

/// The trivial running instance every chain starts from: Ē = Com(0), u = 0, W̄ = Com(0),
/// x = 0 -- Nova's U₀. The first fold then carries U₁ = r₁·u₁. Under zero blinding both
/// commitments are exactly the identity point.
fn trivial_instance(structure: &Structure) -> RelaxedInstance {
    let shape = structure.shape();
    RelaxedInstance {
        e_commit: Commitment::identity(),
        u: ZERO,
        w_commit: Commitment::identity(),
        io: vec![ZERO; shape.num_io],
    }
}

fn trivial_witness(structure: &Structure) -> RelaxedWitness {
    let shape = structure.shape();
    RelaxedWitness {
        e: vec![ZERO; shape.num_vars],
        r_e: ZERO,
        w: vec![ZERO; shape.num_vars - shape.num_io - 1],
        r_w: ZERO,
    }
}

/// h₀ = sha3(vk ∥ z₀): the seed of the IO hash chain.
fn io_hash_0(structure: &Structure, z0: &[F]) -> [u8; 32] {
    let mut h = Sha3_256::new();
    h.update(structure.digest());
    h.update(fields_bytes(z0));
    h.finalize().into()
}

/// hᵢ = sha3(vk ∥ i ∥ z₀ ∥ zᵢ ∥ Uᵢ ∥ rᵢ ∥ hᵢ₋₁), where Uᵢ is the running instance
/// *before* the step's fold and zᵢ the fresh instance's io. Every part is fixed-length
/// for the given structure, so the concatenation is unambiguous. Chaining hᵢ₋₁ is what
/// makes the final h_K bind the whole chain in order -- two steps with identical data
/// still hash differently by position.
fn io_hash(
    structure: &Structure,
    i: usize,
    z0: &[F],
    zi: &[F],
    running: &RelaxedInstance,
    r: F,
    prev: [u8; 32],
) -> [u8; 32] {
    let mut h = Sha3_256::new();
    h.update(structure.digest());
    h.update((i as u64).to_le_bytes());
    h.update(fields_bytes(z0));
    h.update(fields_bytes(zi));
    h.update(running.e_commit.to_bytes());
    h.update(running.u.to_bytes());
    h.update(running.w_commit.to_bytes());
    h.update(fields_bytes(&running.io));
    h.update(r.to_bytes());
    h.update(prev);
    h.finalize().into()
}

/// The prover side of the chain: folds K fresh step instances, one per call of `step_fn`,
/// into a running instance, and returns the wire data, the final running pair and the IO
/// hash h_K. `step_fn(i, z_prev)` produces the i-th step's strict instance and witness;
/// returning `None` ends the chain. The step's io is `(z_prev ∥ z_next ∥ padding)`: the
/// chain checks the first `state_len` entries equal `z_prev` and feeds the next
/// `state_len` as `z_prev` of the following call.
///
/// The chain refuses (rather than proves about) a fresh step that does not hold on its
/// rows: the check is exact and costs one row pass, and a false step would only surface
/// later as a decider rejection.
pub fn fold_chain(
    structure: &Structure,
    z0: &[F],
    state_len: usize,
    mut step_fn: impl FnMut(usize, &[F]) -> Option<(Instance, Vec<F>)>,
) -> Result<(ChainData, RelaxedInstance, RelaxedWitness, [u8; 32]), FoldError> {
    let shape = structure.shape();
    let pp = structure.pp();
    assert_eq!(
        z0.len(),
        state_len,
        "z0 must hold exactly the state: {state_len} entries"
    );
    assert!(
        2 * state_len <= shape.num_io,
        "the state pair ({state_len} + {state_len}) does not fit the {0} public entries",
        shape.num_io
    );

    let mut running_i = trivial_instance(structure);
    let mut running_w = trivial_witness(structure);

    let mut t = Transcript::new(b"fold-spartan/chain/v1");
    t.absorb(labels::VK, structure.digest());
    t.absorb(labels::Z0, &fields_bytes(z0));

    let mut h = io_hash_0(structure, z0);
    let mut steps = Vec::new();
    let mut z_prev = z0.to_vec();
    let mut i = 1usize;
    while let Some((fresh, w)) = step_fn(i, &z_prev) {
        assert_eq!(
            fresh.shape, *shape,
            "the step function produced an instance of a different shape at step {i}"
        );
        if fresh.io[..state_len] != z_prev[..] {
            return Err(FoldError::ChainIoLinkage { step: i });
        }
        let z = fresh.z(&w);
        let (az, bz, cz) = fresh.mac_vecs(&z);
        if !fresh.rows_hold(&az, &bz, &cz) {
            return Err(FoldError::Unsatisfied);
        }

        let (fresh_i, fresh_w) = RelaxedInstance::from_strict(pp, &fresh, &w);
        let cross = nifs::cross_term(
            shape,
            structure.a(),
            structure.b(),
            structure.c(),
            (&running_i, &running_w),
            (&fresh_i, &fresh_w),
        );
        let t_commit = commit_padded(pp, &cross);
        t.absorb_field(labels::STEP, F::from_u64(i as u64));
        let r = fold_challenge(&mut t, &running_i, &fresh_i, &t_commit);
        let next_i = fold_instance(&running_i, &fresh_i, &t_commit, r);
        let next_w = fold_witness(&running_w, &fresh_w, &cross, r);

        h = io_hash(structure, i, z0, &fresh.io, &running_i, r, h);
        steps.push(StepRecord {
            io: fresh.io.clone(),
            w_commit: fresh_i.w_commit,
            t_commit,
        });
        running_i = next_i;
        running_w = next_w;
        z_prev = fresh.io[state_len..2 * state_len].to_vec();
        i += 1;
    }
    assert!(!steps.is_empty(), "the chain needs at least one step");
    Ok((ChainData { steps }, running_i, running_w, h))
}

/// The verifier's native replay: walks the wire records, rebuilds each fresh strict
/// instance (Ēᵢ = Com(0), uᵢ = 1, W̄ᵢ and ioᵢ from the record), checks the IO linkage,
/// derives each rᵢ from the transcript and re-folds -- the K fold verifications the
/// augmented circuit would have done, at a handful of point operations each step.
/// Returns the final running instance and h_K; a broken linkage is
/// [`FoldError::ChainIoLinkage`](crate::errors::FoldError::ChainIoLinkage).
pub fn replay(
    structure: &Structure,
    z0: &[F],
    state_len: usize,
    data: &ChainData,
) -> Result<(RelaxedInstance, [u8; 32]), FoldError> {
    let shape = structure.shape();
    assert_eq!(
        z0.len(),
        state_len,
        "z0 must hold exactly the state: {state_len} entries"
    );
    assert!(
        2 * state_len <= shape.num_io,
        "the state pair ({state_len} + {state_len}) does not fit the {0} public entries",
        shape.num_io
    );

    let mut running = trivial_instance(structure);
    let zero_e = running.e_commit;

    let mut t = Transcript::new(b"fold-spartan/chain/v1");
    t.absorb(labels::VK, structure.digest());
    t.absorb(labels::Z0, &fields_bytes(z0));

    let mut h = io_hash_0(structure, z0);
    let mut z_prev = z0.to_vec();
    for (idx, record) in data.steps.iter().enumerate() {
        let i = idx + 1;
        if record.io[..state_len] != z_prev[..] {
            return Err(FoldError::ChainIoLinkage { step: i });
        }
        // The fresh side of the fold, rebuilt from the wire: strict corner, so
        // Ēᵢ = Com(0) and uᵢ = 1 need no transmission.
        let fresh_i = RelaxedInstance {
            e_commit: zero_e,
            u: ONE,
            w_commit: record.w_commit,
            io: record.io.clone(),
        };
        t.absorb_field(labels::STEP, F::from_u64(i as u64));
        let r = fold_challenge(&mut t, &running, &fresh_i, &record.t_commit);
        h = io_hash(structure, i, z0, &record.io, &running, r, h);
        running = fold_instance(&running, &fresh_i, &record.t_commit, r);
        z_prev = record.io[state_len..2 * state_len].to_vec();
    }
    Ok((running, h))
}
