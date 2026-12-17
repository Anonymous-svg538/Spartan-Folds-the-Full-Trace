//! The ways a fold, a chain or a decider proof is rejected.
//!
//! The variants must stay separate on purpose: collapsing them into one "invalid proof"
//! error loses the ability to tell a malformed message from a dishonest one, and the tamper
//! tests (`tests/decider.rs`, `tests/lying_prover.rs`) assert per-case behavior.
//!
//! This module is this crate's own design -- no paper fixes an error taxonomy -- which is
//! why it carries no `PAPER_REF`. The variants land with the milestone that first raises
//! them: `NotStrict` is M1's (relaxed); M3 (chain wire format and IO linkage), M4
//! (decider / outer proof) and M5 (`ChainHashMismatch`, the composed IVC module)
//! follow. M2 adds none: NIFS is pure algebra, and its tamper
//! set is rejected by the closure identity in tests, not by an error path.

/// Error type of the folding stack.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum FoldError {
    /// `RelaxedInstance::to_strict` met an instance outside the corner u = 1, E = 0:
    /// either u is not 1, or Ē does not open to the zero vector.
    NotStrict,
    /// The IO linkage across two chain steps broke: step `step`'s input half does not
    /// equal the previous step's output half (chain native replay, M3).
    ChainIoLinkage {
        /// The 1-based step whose input half did not link.
        step: usize,
    },
    /// The transmitted h_K does not equal the hash the verifier's own replay produced:
    /// the decider proof was made under a different context than this chain. Raised by
    /// `ivc::verify` before the decider runs (M5).
    ChainHashMismatch,
    /// A step instance or the folded statement does not hold on its rows. The chain
    /// prover refuses a fresh step that is not satisfied; the decider prover refuses a
    /// folded witness that does not satisfy the folded instance.
    Unsatisfied,
    /// A decider proof's sum-check message count disagrees with `log m`.
    DeciderRounds {
        /// The rounds the proof carries.
        rounds: usize,
        /// The rounds the instance demands, `log m`.
        challenges: usize,
    },
    /// One of the decider's final comparisons failed: the relaxed sum-check claim, the
    /// v_Z decomposition against the public block, or the merged matrix identity.
    DeciderClaim,
    /// A commitment evaluation proof did not verify: the claimed evaluation is not what
    /// the commitment opens to (Pedersen + the inner-product argument, M4.5).
    DeciderCommitment,
    /// The decider proof is malformed in a way no honest proof can be.
    DeciderMalformed {
        /// What is wrong, for the audit trail.
        reason: &'static str,
    },
}
