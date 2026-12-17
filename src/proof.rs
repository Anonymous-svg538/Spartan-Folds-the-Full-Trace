//! The outer proof and its byte format.
//!
//! The outer proof is the chain data (one fresh instance and one cross-term commitment
//! per step), the IO hash h_K, and the decider proof. The paper fixes neither the outer
//! proof nor a wire format, which is why this module carries no `PAPER_REF` -- this is
//! this crate's own design.
//!
//! h_K is derivable from the chain data, but it travels here: the verifier compares it
//! against its own replayed hash *before* running the decider, so a chain/decider
//! mismatch is a distinguishable rejection instead of a soft transcript divergence. The
//! decider's context is h_K ‖ z₀, built by [`chain_context`], so a decider proof binds
//! the exact chain and initial state it was made for.

use spartan_v1::field::F;
use spartan_v1::r1cs::Shape;

use crate::chain::ChainData;
use crate::decider::DeciderProof;

/// The decider's context: h_K followed by z₀, both fixed-length for a given chain, so
/// the concatenation is unambiguous. Prover and verifier build it the same way.
pub fn chain_context(h_k: &[u8; 32], z0: &[F]) -> Vec<u8> {
    let mut ctx = Vec::with_capacity(32 + z0.len() * 32);
    ctx.extend(h_k);
    for v in z0 {
        ctx.extend(v.to_bytes());
    }
    ctx
}

/// One outer proof: the chain data, the IO hash the chain produced, and the decider
/// proof over the chain's final running instance.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Proof {
    /// The per-step wire data, in step order.
    pub chain: ChainData,
    /// h_K, the chain's final IO hash.
    pub h_k: [u8; 32],
    /// The decider proof over the replayed running instance.
    pub decider: DeciderProof,
}

impl Proof {
    /// The wire form: the chain data, then h_K, then the decider proof.
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(self.byte_len());
        out.extend(self.chain.to_bytes());
        out.extend(self.h_k);
        out.extend(self.decider.to_bytes());
        out
    }

    /// `to_bytes`'s exact length.
    pub fn byte_len(&self) -> usize {
        self.chain.byte_len() + 32 + self.decider.byte_len()
    }

    /// The inverse of [`to_bytes`](Self::to_bytes). `None` when a part is malformed.
    pub fn from_bytes(bytes: &[u8], shape: &Shape) -> Option<Proof> {
        let chain_len = ChainData::byte_len_from_prefix(bytes, shape)?;
        // The count prefix is untrusted: a corrupted count must yield None, never an
        // out-of-range slice below.
        if bytes.len() < chain_len + 32 {
            return None;
        }
        let chain = ChainData::from_bytes(&bytes[..chain_len], shape)?;
        let h_k: [u8; 32] = bytes[chain_len..chain_len + 32]
            .try_into()
            .expect("32 bytes");
        let decider = DeciderProof::from_bytes(&bytes[chain_len + 32..], shape.num_vars)?;
        Some(Proof {
            chain,
            h_k,
            decider,
        })
    }
}
