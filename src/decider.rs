//! The decider: Nova §6's protocol for committed relaxed R1CS, written over spartan_v1's
//! public primitives.
//!
//! One sum-check runs the relaxed identity -- §6.2 Equation (2): Spartan's R1CS identity
//! with the u·C̃(x,y)·Z̃(y) + Ẽ(x) term added, "a verbatim adaptation" of Spartan's
//! polynomial IOP in the paper's own words. Written on the cube tables, the summand is
//!
//! ```text
//! G(x) = eq̃(τ, x) · ((Az)~(x) · (Bz)~(x) − (u·Cz + E)~(x))
//! ```
//!
//! where Z = (x, u, w) (divergence 7): the minus side is one table, u·Cz + E, built
//! before the sum-check runs. The claim is that G sums to zero -- true exactly when the
//! relaxed equation holds on every row -- and the sum-check leaves
//! `(v_A·v_B − u·v_C − v_E)·eq̃(τ, r_x)` to compare. The three parallel matrix claims are
//! then merged into one second sum-check over the same r_y, exactly as in Spartan's
//! steps 6-11, and two Hyrax evaluation proofs settle v_Z against W̄ and v_E against Ē;
//! commitment consistency stays native group equations, never circuit constraints.
//!
//! The earlier "expand and reduce" route is void: expansion drops the commitment binding
//! (W=0, E=−u·CZ trivially satisfies anything), divergence 2 in docs/divergences.md.
//!
//! Two departures from spartan_v1's own protocol, both forced by the relaxed statement:
//! (1) nothing is committed *during* the protocol -- Ē and W̄ are part of the statement
//! and are absorbed first, so τ follows the statement directly with no fresh commitment;
//! (2) Z is not committed whole. W̄ commits (0^p, w), p = num_io + 1 the power-of-two
//! public block, so the witness sits at exactly the indices it occupies in
//! Z = (x, u, w): one Pedersen evaluation proof (the Bulletproofs-style inner-product
//! argument of `pcs`) on W̄ at r_y settles the witness part of Z̃(r_y) directly, and the
//! public part is a sum the verifier computes itself from the statement's (x, u) --
//! O(p·log m). The v_Z decomposition check plays the role of spartan_v1's public-block
//! check (its step 15).
//!
//! Paper: Nova (ePrint 2021/370); Construction 5 (printed pp. 23-25); §6.3 (printed
//! pp. 26-27); Theorem 6 (printed p. 27).

pub const PAPER_REF: &str = "Nova (ePrint 2021/370); Construction 5 (printed pp. 23-25); \
     §6.3 (printed pp. 26-27); Theorem 6 (printed p. 27)";

use spartan_v1::errors::SpartanError;
use spartan_v1::field::{F, ONE, ZERO};
use spartan_v1::mle;
use spartan_v1::protocol::{merged_claim, G_DEGREE, M_DEGREE};
use spartan_v1::sumcheck::{self, ProductSum, RoundPoly};
use spartan_v1::transcript::Transcript;

use crate::errors::FoldError;
use crate::nifs::Structure;
use crate::pcs::{self, IpaProof};
use crate::relaxed::{RelaxedInstance, RelaxedWitness};

/// One label per absorbed role of the decider transcript. The two sum-check labels
/// serve their round messages and their challenges, as in spartan_v1.
pub mod labels {
    /// The chain context the proof is made under: the IO hash h_K and z₀, so the decider
    /// proof binds the chain it decides for.
    pub const CONTEXT: &str = "decider/context";
    /// The shape, absorbed as three u64.
    pub const SHAPE: &str = "decider/shape";
    /// The structure digest, naming the matrices.
    pub const MATRICES: &str = "decider/matrices";
    /// Ē, the error commitment.
    pub const E: &str = "decider/E";
    /// u, the relaxation factor.
    pub const U: &str = "decider/u";
    /// W̄, the witness commitment.
    pub const W: &str = "decider/W";
    /// x, the public IO.
    pub const X: &str = "decider/x";
    /// τ, one coordinate per draw.
    pub const TAU: &str = "decider/tau";
    /// Sum-check #1: the relaxed identity, claim 0.
    pub const SC1: &str = "decider/sc1";
    /// The three claimed matrix-vector evaluations at r_x.
    pub const V_ABC: &str = "decider/v_abc";
    /// The claimed error evaluation Ẽ(r_x).
    pub const V_E: &str = "decider/v_e";
    /// The three merge weights.
    pub const R_A: &str = "decider/r_A";
    /// The three merge weights.
    pub const R_B: &str = "decider/r_B";
    /// The three merge weights.
    pub const R_C: &str = "decider/r_C";
    /// Sum-check #2: the merged matrix claims against Z.
    pub const SC2: &str = "decider/sc2";
    /// The claimed Z̃(r_y).
    pub const V_Z: &str = "decider/v_z";
    /// The inner-product argument on W̄ at r_y.
    pub const IPA_W: &str = "decider/ipa_w";
    /// The inner-product argument on Ē at r_x.
    pub const IPA_E: &str = "decider/ipa_e";
}

/// The decider's statement, written as the paper writes Construction 5's input: the
/// committed relaxed R1CS instance. The structure and the chain context travel as
/// separate arguments, so a proof binds all three.
fn start_transcript(structure: &Structure, inst: &RelaxedInstance, context: &[u8]) -> Transcript {
    let mut t = Transcript::new(b"fold-spartan/decider/v1");
    t.absorb(labels::CONTEXT, context);
    let shape = structure.shape();
    let mut shape_bytes = Vec::with_capacity(24);
    for n in [shape.num_vars, shape.num_io, shape.num_nonzeros] {
        shape_bytes.extend((n as u64).to_le_bytes());
    }
    t.absorb(labels::SHAPE, &shape_bytes);
    t.absorb(labels::MATRICES, structure.digest());
    t.absorb(labels::E, &inst.e_commit.to_bytes());
    t.absorb_field(labels::U, inst.u);
    t.absorb(labels::W, &inst.w_commit.to_bytes());
    t.absorb(labels::X, &fields_bytes(&inst.io));
    t
}

fn fields_bytes(values: &[F]) -> Vec<u8> {
    let mut out = Vec::with_capacity(values.len() * 32);
    for v in values {
        out.extend(v.to_bytes());
    }
    out
}

fn draw(t: &mut Transcript, label: &str, count: usize) -> Vec<F> {
    (0..count).map(|_| t.challenge(label)).collect()
}

fn absorb_round(t: &mut Transcript, label: &str, round: &RoundPoly) {
    t.absorb(label, &fields_bytes(round.samples()));
}

/// The prover side of one sum-check in Fiat-Shamir form: message `i` is absorbed before
/// challenge `i` is drawn, the mirror of spartan_v1's private `run_prover`.
fn run_prover(
    sum: &mut ProductSum,
    ell: usize,
    t: &mut Transcript,
    label: &str,
) -> (Vec<RoundPoly>, Vec<F>) {
    sumcheck::prove_with(sum, ell, |msg| {
        absorb_round(t, label, msg);
        t.challenge(label)
    })
}

/// The verifier side: absorbs each message, derives the challenge that follows it, and
/// hands the walk to `sumcheck::verify`. Errors are mapped into this crate's taxonomy.
fn run_verifier(
    claim: F,
    ell: usize,
    rounds: &[RoundPoly],
    t: &mut Transcript,
    label: &str,
) -> Result<(F, Vec<F>), FoldError> {
    let mut coins = Vec::with_capacity(rounds.len());
    for msg in rounds {
        absorb_round(t, label, msg);
        coins.push(t.challenge(label));
    }
    match sumcheck::verify(claim, ell, &coins, rounds) {
        Ok(final_claim) => Ok((final_claim, coins)),
        Err(SpartanError::RoundCountMismatch { rounds, challenges }) => {
            Err(FoldError::DeciderRounds { rounds, challenges })
        }
        Err(_) => Err(FoldError::DeciderMalformed {
            reason: "a sum-check round message is malformed or above its degree bound",
        }),
    }
}

/// `eq̃(r, e_index)`: the weight `r` gives the cube vertex whose index is `index`, with
/// coordinate 0 the most significant bit -- the order `mle::eq_evals` builds.
fn eq_at_index(r: &[F], index: usize) -> F {
    let s = r.len();
    let mut acc = ONE;
    for (j, &rj) in r.iter().enumerate() {
        let bit = (index >> (s - 1 - j)) & 1;
        acc *= if bit == 1 { rj } else { ONE - rj };
    }
    acc
}

/// The public part of `Z̃(r)`: `sum_{i < p} (x, u)_i · eq̃(r, e_i)`, p = num_io + 1 the
/// power-of-two public block. O(p·log m), computed by the verifier from the statement
/// alone -- the role spartan_v1's step 15 plays there.
fn public_part(inst: &RelaxedInstance, r: &[F]) -> F {
    let mut acc = ZERO;
    for (i, v) in inst.io.iter().chain(std::iter::once(&inst.u)).enumerate() {
        acc += *v * eq_at_index(r, i);
    }
    acc
}

/// The witness part of `Z̃(r_y)`, recovered from the witness commitment directly: W̄
/// commits (0^p, w), so at r_y itself it evaluates to `Σ_j w_j · eq̃_{p+j}(r_y)` -- the
/// witness part of Z̃(r_y). The public part is `public_part`; the two add up to v_Z.
fn padded_witness(w: &[F], m: usize) -> Vec<F> {
    let mut v = vec![ZERO; m];
    v[m - w.len()..].copy_from_slice(w);
    v
}

/// One decider proof: the two sum-checks, the claims they reduce to, and the two
/// Pedersen evaluation proofs (Bulletproofs-style inner-product arguments) that settle
/// v_Z (against W̄, at r_y) and v_E (against Ē, at r_x).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DeciderProof {
    /// Sum-check #1's messages: the relaxed identity, claim 0, degree 3.
    pub rounds_g: Vec<RoundPoly>,
    /// The three matrix-vector evaluations at r_x: v_A, v_B, v_C.
    pub v_abc: [F; 3],
    /// The error evaluation at r_x: v_E.
    pub v_e: F,
    /// Sum-check #2's messages: the merged matrix claim against Z, degree 2.
    pub rounds_m: Vec<RoundPoly>,
    /// The Z evaluation at r_y: v_Z.
    pub v_z: F,
    /// The padded witness vector's evaluation at the shifted point, v_W.
    pub v_w: F,
    /// The evaluation proof for v_W against W̄.
    pub eval_w: IpaProof,
    /// The evaluation proof for v_E against Ē.
    pub eval_e: IpaProof,
}

impl DeciderProof {
    /// The wire form: rounds_g, v_abc, v_e, rounds_m, v_z, v_w, eval_w, eval_e, in that
    /// order. Every part's length follows from the shape, so nothing is length-prefixed.
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(self.byte_len());
        for round in &self.rounds_g {
            out.extend(fields_bytes(round.samples()));
        }
        out.extend(fields_bytes(&self.v_abc));
        out.extend(self.v_e.to_bytes());
        for round in &self.rounds_m {
            out.extend(fields_bytes(round.samples()));
        }
        out.extend(self.v_z.to_bytes());
        out.extend(self.v_w.to_bytes());
        out.extend(self.eval_w.to_bytes());
        out.extend(self.eval_e.to_bytes());
        out
    }

    /// `to_bytes`'s exact length, from the shape alone.
    pub fn byte_len(&self) -> usize {
        let s = self.rounds_g.len();
        (s * G_DEGREE + 3 + 1 + s * M_DEGREE + 1 + 1) * 32
            + self.eval_w.byte_len()
            + self.eval_e.byte_len()
    }

    /// The inverse of [`to_bytes`](Self::to_bytes), for a proof over `num_vars`. `None`
    /// on a wrong length or a non-canonical chunk.
    pub fn from_bytes(bytes: &[u8], num_vars: usize) -> Option<DeciderProof> {
        let s = num_vars.trailing_zeros() as usize;
        let ipa_len = (2 * s + 1) * 32;
        let len = (s * G_DEGREE + 4 + s * M_DEGREE + 2) * 32 + 2 * ipa_len;
        if bytes.len() != len {
            return None;
        }
        let mut at = 0usize;
        let take_fields = |count: usize, at: &mut usize| -> Option<Vec<F>> {
            let fields = (0..count)
                .map(|k| field_at(bytes, *at + k * 32))
                .collect::<Option<Vec<F>>>()?;
            *at += count * 32;
            Some(fields)
        };
        let mut rounds_g = Vec::with_capacity(s);
        for _ in 0..s {
            let samples = take_fields(G_DEGREE, &mut at)?;
            rounds_g.push(RoundPoly::new(samples));
        }
        let v_abc = take_fields(3, &mut at)?;
        let v_e = take_fields(1, &mut at)?[0];
        let mut rounds_m = Vec::with_capacity(s);
        for _ in 0..s {
            let samples = take_fields(M_DEGREE, &mut at)?;
            rounds_m.push(RoundPoly::new(samples));
        }
        let v_z = take_fields(1, &mut at)?[0];
        let v_w = take_fields(1, &mut at)?[0];
        let eval_w = IpaProof::from_bytes(&bytes[at..at + ipa_len], s)?;
        at += ipa_len;
        let eval_e = IpaProof::from_bytes(&bytes[at..], s)?;
        Some(DeciderProof {
            rounds_g,
            v_abc: [v_abc[0], v_abc[1], v_abc[2]],
            v_e,
            rounds_m,
            v_z,
            v_w,
            eval_w,
            eval_e,
        })
    }
}

fn field_at(bytes: &[u8], at: usize) -> Option<F> {
    let mut buf = [0u8; 32];
    buf.copy_from_slice(&bytes[at..at + 32]);
    F::from_bytes(buf)
}

/// The decider prover: produces a proof that the committed relaxed instance is
/// satisfied by the given witness, under the chain context. The refusal is the exact
/// row check -- the relaxed equation on every row -- before any sum-check message
/// exists, exactly as spartan_v1 refuses on the strict rows.
pub fn prove(
    structure: &Structure,
    inst: &RelaxedInstance,
    witness: &RelaxedWitness,
    context: &[u8],
) -> Result<DeciderProof, FoldError> {
    let shape = structure.shape();
    let m = shape.num_vars;
    let s = shape.s();
    let pp = structure.pp();

    let z = inst.z(witness, m);
    let az = structure.a().mac_vec(&z, m);
    let bz = structure.b().mac_vec(&z, m);
    let cz = structure.c().mac_vec(&z, m);
    let residual: Vec<F> = (0..m).map(|i| inst.u * cz[i] + witness.e[i]).collect();
    if !(0..m).all(|i| az[i] * bz[i] == residual[i]) {
        return Err(FoldError::Unsatisfied);
    }

    let mut t = start_transcript(structure, inst, context);

    // τ, after the statement: Ē and W̄ were committed before the protocol began, so no
    // fresh commitment separates the statement from the first challenge.
    let tau = draw(&mut t, labels::TAU, s);

    // Sum-check #1: G sums to zero -- the relaxed identity.
    let mut sum = ProductSum::with_common(
        vec![mle::eq_evals(&tau)],
        vec![az.clone(), bz.clone()],
        vec![residual],
    );
    let (rounds_g, rx) = run_prover(&mut sum, G_DEGREE, &mut t, labels::SC1);
    let g_at_rx = sum.value();

    // The three matrix-vector evaluations at r_x, and the error evaluation.
    let eq_x = mle::eq_evals(&rx);
    let v_abc = [
        mle::eval_tables(&az, &eq_x),
        mle::eval_tables(&bz, &eq_x),
        mle::eval_tables(&cz, &eq_x),
    ];
    let v_e = mle::eval_tables(&witness.e, &eq_x);
    debug_assert_eq!(
        g_at_rx,
        (v_abc[0] * v_abc[1] - inst.u * v_abc[2] - v_e) * mle::eq_at(&tau, &rx),
        "the sum-check's final claim must equal (v_A v_B - u v_C - v_E) eq~(tau, r_x)"
    );
    t.absorb(labels::V_ABC, &fields_bytes(&v_abc));
    t.absorb_field(labels::V_E, v_e);

    // The merge weights and sum-check #2, as in Spartan steps 8-11.
    let r_abc = [
        t.challenge(labels::R_A),
        t.challenge(labels::R_B),
        t.challenge(labels::R_C),
    ];
    let merged = merged_claim(r_abc, v_abc);
    let mut weights = vec![ZERO; m];
    for (mat, r) in [
        (structure.a(), r_abc[0]),
        (structure.b(), r_abc[1]),
        (structure.c(), r_abc[2]),
    ] {
        let cols = mat.col_weights(&eq_x, m);
        for (slot, v) in weights.iter_mut().zip(cols) {
            *slot += r * v;
        }
    }
    let mut sum2 = ProductSum::new(vec![weights, z.clone()], vec![]);
    debug_assert_eq!(
        sum2.round_sum(ZERO) + sum2.round_sum(ONE),
        merged,
        "M sums to the merged claim, which is Lemma 5.1"
    );
    let (rounds_m, ry) = run_prover(&mut sum2, M_DEGREE, &mut t, labels::SC2);

    // v_Z, then the two evaluation proofs: W̄ at r_y (the witness part of Z̃(r_y)) and Ē
    // at r_x.
    let v_z = mle::eval(&z, &ry);
    t.absorb_field(labels::V_Z, v_z);

    let padded_w = padded_witness(&witness.w, m);
    let (v_w, eval_w) = pcs::eval_prove(pp, &padded_w, &ry, labels::IPA_W, &mut t);
    debug_assert_eq!(
        v_w,
        mle::eval(&padded_w, &ry),
        "the evaluation proof must claim the padded vector's value"
    );
    let (claimed_e, eval_e) = pcs::eval_prove(pp, &witness.e, &rx, labels::IPA_E, &mut t);
    debug_assert_eq!(claimed_e, v_e, "the two error claims must agree");

    Ok(DeciderProof {
        rounds_g,
        v_abc,
        v_e,
        rounds_m,
        v_z,
        v_w,
        eval_w,
        eval_e,
    })
}

/// The decider verifier: rebuilds every challenge, checks the two sum-checks, the v_Z
/// decomposition against the statement's public block, and the two evaluation proofs,
/// then closes with the merged matrix identity.
pub fn verify(
    structure: &Structure,
    inst: &RelaxedInstance,
    context: &[u8],
    proof: &DeciderProof,
) -> Result<(), FoldError> {
    let shape = structure.shape();
    let s = shape.s();
    let pp = structure.pp();

    if proof.rounds_g.len() != s || proof.rounds_m.len() != s {
        return Err(FoldError::DeciderRounds {
            rounds: proof.rounds_g.len(),
            challenges: s,
        });
    }
    if proof.eval_w.rounds.len() != s || proof.eval_e.rounds.len() != s {
        return Err(FoldError::DeciderMalformed {
            reason: "an evaluation proof's round count disagrees with the cube size",
        });
    }

    let mut t = start_transcript(structure, inst, context);
    let tau = draw(&mut t, labels::TAU, s);

    // Sum-check #1 and the relaxed claim it leaves.
    let (g_at_rx, rx) = run_verifier(ZERO, G_DEGREE, &proof.rounds_g, &mut t, labels::SC1)?;
    let [v_a, v_b, v_c] = proof.v_abc;
    if g_at_rx != (v_a * v_b - inst.u * v_c - proof.v_e) * mle::eq_at(&tau, &rx) {
        return Err(FoldError::DeciderClaim);
    }
    t.absorb(labels::V_ABC, &fields_bytes(&proof.v_abc));
    t.absorb_field(labels::V_E, proof.v_e);

    let r_abc = [
        t.challenge(labels::R_A),
        t.challenge(labels::R_B),
        t.challenge(labels::R_C),
    ];
    let merged = merged_claim(r_abc, proof.v_abc);

    // Sum-check #2.
    let (m_at_ry, ry) = run_verifier(merged, M_DEGREE, &proof.rounds_m, &mut t, labels::SC2)?;
    t.absorb_field(labels::V_Z, proof.v_z);

    // v_Z decomposes into the verifier's own public part plus the witness part the
    // commitment opens to at r_y.
    if proof.v_z != public_part(inst, &ry) + proof.v_w {
        return Err(FoldError::DeciderClaim);
    }
    if !pcs::eval_verify(
        pp,
        &inst.w_commit,
        &ry,
        proof.v_w,
        &proof.eval_w,
        labels::IPA_W,
        &mut t,
    ) {
        return Err(FoldError::DeciderCommitment);
    }
    if !pcs::eval_verify(
        pp,
        &inst.e_commit,
        &rx,
        proof.v_e,
        &proof.eval_e,
        labels::IPA_E,
        &mut t,
    ) {
        return Err(FoldError::DeciderCommitment);
    }

    // The matrix side is public: the merged identity, computed by the verifier alone.
    let ex = mle::eq_evals(&rx);
    let ey = mle::eq_evals(&ry);
    let a = structure.a().eval_tables(&ex, &ey);
    let b = structure.b().eval_tables(&ex, &ey);
    let c = structure.c().eval_tables(&ex, &ey);
    let expected = (r_abc[0] * a + r_abc[1] * b + r_abc[2] * c) * proof.v_z;
    if m_at_ry != expected {
        return Err(FoldError::DeciderClaim);
    }

    Ok(())
}
