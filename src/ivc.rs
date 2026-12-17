//! The composed IVC protocol: fold K steps into one running instance and prove it once.
//!
//! The paper's IVC verifier does two things: verify that the running instance is the
//! correct K-step fold, then run the decider on it. This module is exactly that
//! composition -- the outer prover and verifier that `examples/fib.rs` and the benches
//! used to hand-assemble at the call site:
//!
//! ```text
//! prove:  fold_chain -> chain_context(h_K ‖ z0) -> decider::prove
//! verify: replay -> h_K comparison -> chain_context(replayed h_K) -> decider::verify
//! ```
//!
//! The decider stays chain-agnostic: it proves and verifies a relaxed instance under
//! whatever context string it is given. This module is the only place the chain and the
//! decider meet, and it meets them through the context alone -- the verifier rebuilds
//! the context from its own replayed hash, so the decider proof binds the exact chain
//! the verifier saw rather than any hash the prover claims. Nothing the prover returns
//! is trusted except the wire bytes.
//!
//! This crate's variant is non-recursive: the verifier natively replays the K folds
//! instead of checking an augmented-circuit proof (divergence 1 in docs/divergences.md).

pub const PAPER_REF: &str =
    "Nova (ePrint 2021/370), §5.1, Construction 3's P/V (printed pp. 17-19) \
     composed with the §6.3 decider (printed pp. 26-27)";

use spartan_v1::field::F;
use spartan_v1::r1cs::Instance;

use crate::chain::{fold_chain, replay};
use crate::decider;
use crate::errors::FoldError;
use crate::nifs::Structure;
use crate::proof::{chain_context, Proof};

/// The outer prover: fold K fresh steps into one running instance, then prove the
/// folded instance with the decider under the chain's context h_K ‖ z0.
///
/// `step_fn` builds step `i`'s fresh instance from the state the previous step left;
/// the chain prover checks the IO linkage and the step's rows before folding. The
/// decider proof is over the chain's final running instance, so the whole computation
/// is certified by one decider proof instead of K.
pub fn prove(
    structure: &Structure,
    z0: &[F],
    state_len: usize,
    k: usize,
    mut step_fn: impl FnMut(usize, &[F]) -> Option<(Instance, Vec<F>)>,
) -> Result<Proof, FoldError> {
    let (data, running, witness, h_k) = fold_chain(structure, z0, state_len, |i, prev| {
        (i <= k).then(|| step_fn(i, prev)).flatten()
    })?;
    let context = chain_context(&h_k, z0);
    let decider_proof = decider::prove(structure, &running, &witness, &context)?;
    Ok(Proof {
        chain: data,
        h_k,
        decider: decider_proof,
    })
}

/// The outer verifier: replay the K folds, compare the transmitted h_K against the
/// replayed hash, rebuild the context from the replayed hash, then verify the decider
/// proof once.
pub fn verify(
    structure: &Structure,
    z0: &[F],
    state_len: usize,
    proof: &Proof,
) -> Result<(), FoldError> {
    let (replayed, replayed_h) = replay(structure, z0, state_len, &proof.chain)?;
    if replayed_h != proof.h_k {
        return Err(FoldError::ChainHashMismatch);
    }
    let context = chain_context(&replayed_h, z0);
    decider::verify(structure, &replayed, &context, &proof.decider)
}
