//! Nova-style folding (NIFS for committed relaxed R1CS) + a K-step folding chain + a Nova
//! §6-style decider, built on `spartan_v1`.
//!
//! What the crate does: fold K per-step R1CS instances into one running committed relaxed
//! R1CS instance whose size stays at m, then run a single decider proof on the folded
//! instance. The verifier natively replays the K fold verifications (there is no augmented
//! circuit) and then verifies the decider proof once.
//!
//! The proofs produced here are NOT zero-knowledge: commitments are unblinded (the r_E /
//! r_W slots are reserved and set to zero) and the decider's Spartan proof leaks the folded
//! witness; `docs/zk-gap.md` prices what Nova §8 would cost.
//!
//! Source: Nova: Recursive Zero-Knowledge Arguments from Folding Schemes (ePrint 2021/370 /
//! CRYPTO 2022). In scope: §3 (folding-scheme definitions), §4 (NIFS), §6 (the zkSNARK for
//! committed relaxed R1CS -- this crate's decider). Out of scope: §5 (curve cycles, the
//! augmented circuit, true IVC), §7 (circuit compression), §8 (the zk transform).
//!
//! Reading order for someone who has not seen the paper (`field`, `group`, `transcript`
//! and `r1cs` come from spartan_v1, consumed by git rev pin and never modified):
//!   pcs        the commitment layer: single-element Pedersen (Construction 6) and the
//!              Bulletproofs-style inner-product argument that evaluates it
//!   relaxed    committed relaxed R1CS: the instance/witness pair and the Z layout
//!   nifs       one folding step: cross term, commitments, commit-then-challenge
//!   chain      the K-step folding loop, the IO hash chain, the verifier's native replay
//!   decider    the Nova §6 protocol over spartan_v1's primitives, plus prove / verify
//!   proof      the outer proof = chain data + decider proof, and its byte format
//!   ivc        the composed protocol: the outer prover and verifier (fold chain, decider)
//!   errors     the rejection reasons, which must stay distinguishable
//!
//! Every module that implements part of the paper carries a `PAPER_REF` constant naming the
//! paper first ("Nova (ePrint 2021/370)"; the full citation is above), then the definition/
//! construction and the printed page it implements; the exceptions are the crate's own
//! designs (`errors`, `proof`).

pub mod chain;
pub mod decider;
pub mod errors;
pub mod ivc;
pub mod nifs;
pub mod pcs;
pub mod proof;
pub mod relaxed;
