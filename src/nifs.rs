//! One folding step: the non-interactive folding scheme (NIFS) over committed relaxed R1CS.
//!
//! The cross term T = A·Z₁∘B·Z₂ + A·Z₂∘B·Z₁ − u₁·C·Z₂ − u₂·C·Z₁, committed as T̄ = Com(T).
//! The challenge r = RO(two instances, T̄) is derived only after committing -- commit-then-
//! challenge; drawing r before T̄ exists is the Frozen-Heart-style attack listed in
//! FOLD_PLAN.md §6. The fold is then
//!
//! ```text
//! W' = W₁ + r·W₂,  E' = E₁ + r·T + r²·E₂,  u' = u₁ + r·u₂,  x' = x₁ + r·x₂
//! ```
//!
//! with the commitment equation Ē' = Ē₁ + r·T̄ + r²·Ē₂.
//!
//! This module carries the pure fold algebra: the cross term, the witness-side and
//! instance-side folds, and the challenge derivation. The K-step loop that drives them,
//! its per-step transcript (which absorbs more than a bare two-instance fold -- the chain
//! context vk, i, z₀) and the IO hash chain live in `chain`.
//!
//! Paper: Nova (ePrint 2021/370); Construction 1 (printed p. 15); Construction 2 (printed
//! p. 16); Theorem 3 (printed p. 15).

pub const PAPER_REF: &str = "Nova (ePrint 2021/370); Construction 1 (printed p. 15); \
     Construction 2 (printed p. 16); Theorem 3 (printed p. 15)";

use spartan_v1::field::{F, ONE};
use spartan_v1::r1cs::{Shape, TripletMat};
use spartan_v1::transcript::Transcript;

use crate::pcs::{self, Commitment, Params};
use crate::relaxed::{RelaxedInstance, RelaxedWitness};

/// One label per absorbed role of a fold. The challenge label carries the role of the
/// challenge itself: `fold_challenge` absorbs the two instances and T̄ and only then draws.
pub mod labels {
    /// The first instance's error commitment Ē₁.
    pub const E1: &str = "nifs/E1";
    /// The first instance's relaxation factor u₁.
    pub const U1: &str = "nifs/u1";
    /// The first instance's witness commitment W̄₁.
    pub const W1: &str = "nifs/W1";
    /// The first instance's public IO x₁.
    pub const X1: &str = "nifs/x1";
    /// The second instance's error commitment Ē₂.
    pub const E2: &str = "nifs/E2";
    /// The second instance's relaxation factor u₂.
    pub const U2: &str = "nifs/u2";
    /// The second instance's witness commitment W̄₂.
    pub const W2: &str = "nifs/W2";
    /// The second instance's public IO x₂.
    pub const X2: &str = "nifs/x2";
    /// The cross-term commitment T̄, absorbed before the challenge.
    pub const T_COMMIT: &str = "nifs/T";
    /// The folding challenge r.
    pub const R: &str = "nifs/r";
}

/// An instance-witness pair, the unit every fold operates on. Both sides of a fold are
/// pairs; the chain keeps its running state as a pair and its per-step fresh data as a
/// pair, so the type alias keeps signatures at the pair level instead of doubling them.
pub type Pair<'a> = (&'a RelaxedInstance, &'a RelaxedWitness);

/// The cross term of Construction 1's step 1:
/// `T = A·Z₁∘B·Z₂ + A·Z₂∘B·Z₁ − u₁·C·Z₂ − u₂·C·Z₁`, one entry per row.
///
/// Both pairs must sit on the same structure: the shape and matrices are passed once,
/// and the two io lengths must agree. The cost is six matrix-vector products -- A·Z₁,
/// B·Z₁, C·Z₁, A·Z₂, B·Z₂, C·Z₂, none reusable across the four addends -- O(n + m)
/// overall (each product is O(n) over the nonzeros, the term combination O(m)).
pub fn cross_term(
    shape: &Shape,
    a: &TripletMat,
    b: &TripletMat,
    c: &TripletMat,
    p1: Pair,
    p2: Pair,
) -> Vec<F> {
    let (i1, w1) = p1;
    let (i2, w2) = p2;
    let m = shape.num_vars;
    assert_eq!(
        i1.io.len(),
        i2.io.len(),
        "the two instances must share the public length: {} vs {}",
        i1.io.len(),
        i2.io.len()
    );
    let z1 = i1.z(w1, m);
    let z2 = i2.z(w2, m);
    let az1 = a.mac_vec(&z1, m);
    let bz1 = b.mac_vec(&z1, m);
    let cz1 = c.mac_vec(&z1, m);
    let az2 = a.mac_vec(&z2, m);
    let bz2 = b.mac_vec(&z2, m);
    let cz2 = c.mac_vec(&z2, m);
    (0..m)
        .map(|k| az1[k] * bz2[k] + az2[k] * bz1[k] - i1.u * cz2[k] - i2.u * cz1[k])
        .collect()
}

/// The witness side of the fold: `W' = W₁ + r·W₂`, `E' = E₁ + r·T + r²·E₂`, with the
/// (reserved, always zero) blinding slots folded the same way a zk build would fold them.
pub fn fold_witness(w1: &RelaxedWitness, w2: &RelaxedWitness, t: &[F], r: F) -> RelaxedWitness {
    assert_eq!(w1.w.len(), w2.w.len(), "witness length mismatch");
    assert_eq!(w1.e.len(), w2.e.len(), "error vector length mismatch");
    assert_eq!(w1.e.len(), t.len(), "cross term length mismatch");
    let r2 = r * r;
    RelaxedWitness {
        e: (0..t.len())
            .map(|k| w1.e[k] + r * t[k] + r2 * w2.e[k])
            .collect(),
        r_e: w1.r_e + r * w2.r_e,
        w: w1.w.iter().zip(&w2.w).map(|(x, y)| *x + r * *y).collect(),
        r_w: w1.r_w + r * w2.r_w,
    }
}

/// The instance side of the fold: `Ē' = Ē₁ + r·T̄ + r²·Ē₂`, `W̄' = W̄₁ + r·W̄₂`,
/// `u' = u₁ + r·u₂`, `x' = x₁ + r·x₂`.
///
/// This is the verifier's computation: it receives T̄ and r and rebuilds the folded
/// instance from the two it already holds, in point arithmetic only -- no parameters and
/// no witness. With single-element commitments each equation is a handful of point ops.
pub fn fold_instance(
    i1: &RelaxedInstance,
    i2: &RelaxedInstance,
    t_commit: &Commitment,
    r: F,
) -> RelaxedInstance {
    assert_eq!(
        i1.io.len(),
        i2.io.len(),
        "the two instances must share the public length: {} vs {}",
        i1.io.len(),
        i2.io.len()
    );
    RelaxedInstance {
        e_commit: pcs::lin_comb(&[(ONE, &i1.e_commit), (r, t_commit), (r * r, &i2.e_commit)]),
        u: i1.u + r * i2.u,
        w_commit: pcs::lin_comb(&[(ONE, &i1.w_commit), (r, &i2.w_commit)]),
        io: i1.io.iter().zip(&i2.io).map(|(x, y)| *x + r * *y).collect(),
    }
}

/// Derives the folding challenge from a transcript holding the two instances and T̄ --
/// commit-then-challenge. The caller owns the transcript, so the chain can prepend its
/// context (vk, step index, z₀) and run many steps on one transcript.
///
/// The absorption order is fixed: instance 1 (Ē₁, u₁, W̄₁, x₁), instance 2
/// (Ē₂, u₂, W̄₂, x₂), then T̄, then the draw.
pub fn fold_challenge(
    t: &mut Transcript,
    i1: &RelaxedInstance,
    i2: &RelaxedInstance,
    t_commit: &Commitment,
) -> F {
    absorb_instance(t, labels::E1, labels::U1, labels::W1, labels::X1, i1);
    absorb_instance(t, labels::E2, labels::U2, labels::W2, labels::X2, i2);
    t.absorb(labels::T_COMMIT, &t_commit.to_bytes());
    t.challenge(labels::R)
}

fn absorb_instance(
    t: &mut Transcript,
    e_label: &str,
    u_label: &str,
    w_label: &str,
    x_label: &str,
    inst: &RelaxedInstance,
) {
    t.absorb(e_label, &inst.e_commit.to_bytes());
    t.absorb_field(u_label, inst.u);
    t.absorb(w_label, &inst.w_commit.to_bytes());
    let mut x = Vec::with_capacity(inst.io.len() * 32);
    for v in &inst.io {
        x.extend(v.to_bytes());
    }
    t.absorb(x_label, &x);
}

/// The fixed public part every fold and every decider run shares: the circuit's shape,
/// its three matrices, a digest that names them, and the commitment parameters the shape
/// implies.
///
/// The digest is this crate's own encoding -- sha3-256 over the shape and the matrices'
/// triplets in (row, col) order -- mirroring what spartan_v1 hashes into its statement
/// transcript (finding F7 there: shape and io alone do not name a circuit). The
/// parameters are a pure function of `num_vars` (m generators plus the argument's U),
/// derived once here and passed down, so the chain and the decider pay `setup(m)`
/// exactly once each side.
pub struct Structure {
    shape: Shape,
    a: TripletMat,
    b: TripletMat,
    c: TripletMat,
    digest: [u8; 32],
    pp: Params,
}

impl Structure {
    /// Builds the structure, validating what `Instance::new` would validate about the
    /// shape and the matrices (the public-block alignment, the matrix dimensions and the
    /// non-zero bound). A caller with a malformed circuit fails here, before any fold.
    pub fn new(shape: Shape, a: TripletMat, b: TripletMat, c: TripletMat) -> Structure {
        assert!(shape.is_consistent(), "inconsistent shape: {shape:?}");
        shape.public_block_bits();
        for (name, mt) in [("A", &a), ("B", &b), ("C", &c)] {
            assert_eq!(
                mt.m(),
                shape.num_vars,
                "matrix {name} is {} x {}, but the shape declares {} variables",
                mt.m(),
                mt.m(),
                shape.num_vars
            );
            assert!(
                mt.len() <= shape.num_nonzeros,
                "matrix {name} has {} non-zeros, above the bound {}",
                mt.len(),
                shape.num_nonzeros
            );
        }
        let digest = structure_digest(&shape, &a, &b, &c);
        let pp = pcs::setup(shape.num_vars);
        Structure {
            shape,
            a,
            b,
            c,
            digest,
            pp,
        }
    }

    /// The shape of the circuit.
    pub fn shape(&self) -> &Shape {
        &self.shape
    }

    /// Matrix A, in row-major sparse triplets.
    pub fn a(&self) -> &TripletMat {
        &self.a
    }

    /// Matrix B.
    pub fn b(&self) -> &TripletMat {
        &self.b
    }

    /// Matrix C.
    pub fn c(&self) -> &TripletMat {
        &self.c
    }

    /// The digest naming the circuit: sha3-256 over the shape and the sorted triplets.
    pub fn digest(&self) -> &[u8; 32] {
        &self.digest
    }

    /// The commitment parameters for vectors of length `num_vars`, derived once here.
    pub fn pp(&self) -> &Params {
        &self.pp
    }
}

fn structure_digest(shape: &Shape, a: &TripletMat, b: &TripletMat, c: &TripletMat) -> [u8; 32] {
    use sha3::{Digest, Sha3_256};
    let mut h = Sha3_256::new();
    for n in [shape.num_vars, shape.num_io, shape.num_nonzeros] {
        h.update((n as u64).to_le_bytes());
    }
    for mt in [a, b, c] {
        let mut v: Vec<(usize, usize, F)> = mt.entries().collect();
        if !v.windows(2).all(|w| (w[0].0, w[0].1) <= (w[1].0, w[1].1)) {
            v.sort_unstable_by_key(|&(row, col, _)| (row, col));
        }
        h.update((v.len() as u64).to_le_bytes());
        for (row, col, val) in v {
            h.update((row as u64).to_le_bytes());
            h.update((col as u64).to_le_bytes());
            h.update(val.to_bytes());
        }
    }
    h.finalize().into()
}
