//! Committed relaxed R1CS: the instance/witness pair the folding scheme runs on.
//!
//! A committed relaxed R1CS instance is (Ē, u, W̄, x): single-element commitments to the
//! error vector E and the witness W (Construction 6, unblinded), the relaxation factor
//! u, and the public IO x. A witness is (E, r_E, W, r_W): the vectors plus their
//! commitment randomness. The r_E / r_W slots are reserved and set to zero here --
//! unblinded, not zero-knowledge, divergence 4 in docs/divergences.md. The equation,
//! for Z = (io, u, w):
//!
//! ```text
//! (A·Z) ∘ (B·Z) = u·(C·Z) + E
//! ```
//!
//! The layout (io, u, w) puts the public block first (divergence 7), and u occupies the
//! slot where a strict R1CS carries the constant 1 -- so the strict corner of this
//! layout coincides with spartan_v1's `z = (io, 1, w)`, which is what lets
//! tests/parity.rs diff the two accept sets on strict instances.
//!
//! A strict R1CS instance is the corner u = 1, E = 0; folding needs the relaxed form
//! because the cross terms a fold produces are absorbed into E. `from_strict` and
//! `to_strict` move between the two directions; `to_strict` refuses anything outside
//! the corner with `errors::FoldError::NotStrict`.
//!
//! One parameter set (m generators, m the number of variables) serves E and W: E has
//! length m, and W (length m − num_io − 1) is zero-padded up front to (0^p, w) with
//! p = num_io + 1 before committing, so the witness sits at exactly the indices it
//! occupies in Z = (io, u, w) -- that placement is what lets the decider settle the
//! witness part of Z̃(r_y) with one evaluation of W̄ at r_y itself. The paper's
//! pp_E(m) / pp_W(m−ℓ−1) size distinction collapses into one (divergence 6), which
//! with O(1)-sized commitments costs at most a 2× wider MSM, not the size class.
//! `commit_padded` is the only way a commitment is built here.
//!
//! Paper: Nova (ePrint 2021/370); Definition 12 (printed p. 14) -- the committed
//! instance/witness pair; Definition 11 (printed p. 14) -- the uncommitted relaxed R1CS
//! equation the satisfiability predicate checks.

pub const PAPER_REF: &str = "Nova (ePrint 2021/370); Definition 12 (printed p. 14) -- \
     the committed instance/witness; Definition 11 (printed p. 14) -- the relaxed equation";

use spartan_v1::field::{F, ONE, ZERO};
use spartan_v1::r1cs::{Instance, Shape, TripletMat};

use crate::errors::FoldError;
use crate::pcs::{self, Commitment, Params};

/// The folded side of a committed relaxed R1CS statement, Definition 12's tuple
/// (Ē, u, W̄, x), in the paper's order.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RelaxedInstance {
    /// Ē = Com(E): one group element, whatever E's length.
    pub e_commit: Commitment,
    /// The relaxation factor. u = 1 together with E = 0 is a strict R1CS instance.
    pub u: F,
    /// W̄ = Com(0^p, w): the witness is zero-padded up front to m before committing.
    pub w_commit: Commitment,
    /// The public IO, x. Its length is the structure's `num_io`.
    pub io: Vec<F>,
}

/// The witness side of Definition 12: (E, r_E, W, r_W).
///
/// The r_E / r_W slots are reserved for the §8 zero-knowledge transform and are always
/// zero today: commitments are unblinded (divergence 4).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RelaxedWitness {
    /// The error vector, length m.
    pub e: Vec<F>,
    /// Commitment randomness for E. Reserved, always zero.
    pub r_e: F,
    /// The witness, length m - num_io - 1.
    pub w: Vec<F>,
    /// Commitment randomness for W. Reserved, always zero.
    pub r_w: F,
}

impl RelaxedInstance {
    /// The strict -> relaxed direction: E = 0, r_E = r_W = 0, u = 1, both vectors
    /// committed under `pp`. The strict instance keeps its io; the structure (shape and
    /// matrices) is not stored here, exactly as in the paper, and `to_strict` takes it
    /// back from the caller.
    pub fn from_strict(pp: &Params, inst: &Instance, w: &[F]) -> (RelaxedInstance, RelaxedWitness) {
        let m = inst.shape.num_vars;
        assert_eq!(
            w.len(),
            m - inst.shape.num_io - 1,
            "witness length mismatch: the instance requires exactly {} witness entries, {} given",
            m - inst.shape.num_io - 1,
            w.len()
        );
        let e = vec![ZERO; m];
        let instance = RelaxedInstance {
            // Com(0^m) is exactly the identity under zero blinding -- no MSM needed.
            e_commit: Commitment::identity(),
            u: ONE,
            w_commit: commit_padded(pp, w),
            io: inst.io.clone(),
        };
        let witness = RelaxedWitness {
            e,
            r_e: ZERO,
            w: w.to_vec(),
            r_w: ZERO,
        };
        (instance, witness)
    }

    /// The relaxed -> strict direction, only at the corner u = 1, E = 0.
    ///
    /// "E = 0" is checked from Ē alone: with zero blinding (divergence 4), the binding
    /// commitment is the identity point exactly when the committed E was zero. The
    /// caller hands back the structure this instance was relaxed from; the returned
    /// `Instance` is rebuilt from it and the instance's own io.
    pub fn to_strict(
        &self,
        shape: Shape,
        a: TripletMat,
        b: TripletMat,
        c: TripletMat,
    ) -> Result<Instance, FoldError> {
        if self.u != ONE || self.e_commit != Commitment::identity() {
            return Err(FoldError::NotStrict);
        }
        Ok(Instance::new(shape, a, b, c, self.io.clone()))
    }

    /// Z = (io, u, w): the public block, then the relaxation factor, then the witness.
    pub fn z(&self, witness: &RelaxedWitness, m: usize) -> Vec<F> {
        assert_eq!(
            witness.w.len(),
            m - self.io.len() - 1,
            "witness length mismatch: {} given, {m} total with {} public entries",
            witness.w.len(),
            self.io.len()
        );
        let mut z = Vec::with_capacity(m);
        z.extend_from_slice(&self.io);
        z.push(self.u);
        z.extend_from_slice(&witness.w);
        z
    }

    /// Definition 12's satisfiability, checked exactly: both commitments open (Ē, W̄) and
    /// the relaxed equation holds on every row.
    ///
    /// The openings are exact because blinding is fixed at zero; they cost one
    /// re-commitment each, which is why this is a test and debug predicate, not a
    /// verifier path. The strict corner agrees with `spartan_v1`'s
    /// `Instance::is_satisfied` on the same assignment, and tests/relaxed.rs asserts that
    /// agreement as its oracle.
    pub fn is_satisfied(
        &self,
        pp: &Params,
        shape: &Shape,
        a: &TripletMat,
        b: &TripletMat,
        c: &TripletMat,
        witness: &RelaxedWitness,
    ) -> bool {
        assert!(shape.is_consistent(), "inconsistent shape: {shape:?}");
        assert_eq!(self.io.len(), shape.num_io, "io length mismatch");
        let m = shape.num_vars;
        assert_eq!(
            witness.w.len(),
            m - shape.num_io - 1,
            "witness length mismatch"
        );
        assert_eq!(witness.e.len(), m, "error vector length mismatch");

        let z = self.z(witness, m);
        let az = a.mac_vec(&z, m);
        let bz = b.mac_vec(&z, m);
        let cz = c.mac_vec(&z, m);
        let equation_holds = (0..m).all(|i| az[i] * bz[i] == self.u * cz[i] + witness.e[i]);
        let padded_w = {
            let mut v = vec![ZERO; m];
            v[m - witness.w.len()..].copy_from_slice(&witness.w);
            v
        };
        equation_holds
            && pcs::open(pp, &self.e_commit, &witness.e)
            && pcs::open(pp, &self.w_commit, &padded_w)
    }
}

/// Commits `values` under `pp`, zero-padding up front to the parameter length.
///
/// The padding is divergence 6 made concrete: the one m-dimensional parameter set
/// serves E (already length m) and W (length m − num_io − 1). W is padded with
/// p = num_io + 1 leading zeros, so the committed vector is (0^p, w) and the witness
/// sits at exactly the indices it occupies in Z = (io, u, w). That placement is what
/// lets the decider settle the witness part of Z̃(r_y) with one evaluation of W̄ at r_y
/// itself -- padding at the tail would misalign the indices and break the decider (the
/// M1 revision). The caller sees one entry point, and no caller can silently forget
/// the padding.
pub fn commit_padded(pp: &Params, values: &[F]) -> Commitment {
    assert!(
        values.len() <= pp.len(),
        "vector of {} entries does not fit parameters covering {}",
        values.len(),
        pp.len()
    );
    let mut padded = vec![ZERO; pp.len()];
    padded[pp.len() - values.len()..].copy_from_slice(values);
    pcs::commit(pp, &padded)
}
