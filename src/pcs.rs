//! The commitment layer: single-element Pedersen commitments (Construction 6) with a
//! Bulletproofs-style inner-product argument as the evaluation proof -- Nova §6.3's
//! PCBP slot, written over spartan_v1's `group` primitives.
//!
//! Construction 6 commits a vector with one group element, h^r · ∏ gᵢ^{xᵢ}. This crate
//! drops the blinding factor (r ≡ 0, divergence 4: no zero-knowledge claim), so a
//! commitment is exactly ∏ gᵢ^{xᵢ} and the zero vector's commitment is the identity
//! point. Binding holds under discrete log; hiding is deliberately absent.
//!
//! The evaluation proof: to show that the committed x evaluates to v at r, both sides
//! run the inner-product argument of Bulletproofs [Bünz et al. 2018, cited as [16] by
//! Nova §6.3] on the claim ⟨x, e⟩ = v, where e is the eq̃ table at r -- §6.3's exact
//! sentence: an inner product between the committed vector and the public vector
//! (r₁, 1−r₁) ⊗ ... ⊗ (r_log m, 1−r_log m). Proof size O(log m) points; prover O(m)
//! group ops; verifier one O(m) MSM -- the numbers §6.3 attributes to PCBP.
//!
//! This is the paper's §3 Protocol 2 with the second vector made public: the paper
//! argues P = g^a h^b u^{⟨a,b⟩} over two witness vectors a, b; here b is the public
//! eq̃ table, so the h-generator side disappears, the u-exponent carries ⟨x, e⟩, and
//! the base case sends only the a-side scalar (the verifier computes e's fold itself).
//! Theorem 1 of that paper covers the judgement: perfect completeness plus
//! witness-extended emulation extracting a valid witness or a non-trivial DLOG
//! relation among the generators.
//!
//! The argument keeps the invariant D = ⟨x, g⟩ + ⟨x, e⟩·U around each round's fold
//! (x' = c·x_L + c⁻¹·x_R, e' = c⁻¹·e_L + c·e_R, g' = c⁻¹·g_L + c·g_R,
//! D' = c²·L + D + c⁻²·R with L = ⟨x_L, g_R⟩ + ⟨x_L, e_R⟩·U and
//! R = ⟨x_R, g_L⟩ + ⟨x_R, e_L⟩·U); the verifier rebuilds the final generator with one
//! MSM over the challenge products instead of folding g round by round.
//!
//! Code names for these symbols: D is `d`, the commitment C is `c`, U is `pp.u`, x is
//! `values` (the prover) or implicit in `c` (the verifier), g are `pp.gens`, e is `e`,
//! and the round challenge is `c` in the prover but `ch` in the verifier (where `c`
//! is the commitment parameter).
//!
//! Paper: Nova (ePrint 2021/370); Construction 6 (printed p. 45); Lemma 11 (printed
//! p. 45); §6.3 (printed p. 27) for the Pedersen + Bulletproofs slot. The
//! inner-product argument itself is Bulletproofs' protocol, which Nova §6.3 cites
//! rather than reprints.

pub const PAPER_REF: &str = "Nova (ePrint 2021/370); Construction 6 (printed p. 45); \
     Lemma 11 (printed p. 45); §6.3 (printed p. 27) -- the Pedersen + Bulletproofs slot";

use spartan_v1::field::{F, ONE, ZERO};
use spartan_v1::group::{self, Point};
use spartan_v1::mle;
use spartan_v1::transcript::Transcript;

/// The seed of the value generators: "FoldSPar" as bytes, so a stale seed is
/// recognisable. Distinct from every seed spartan_v1 uses, so no relation is shared
/// across crates.
const SEED_GENS: u64 = 0x466f_6c64_5350_6172;
/// The seed of the argument's extra generator U: "FoldSPaU".
const SEED_U: u64 = 0x466f_6c64_5350_6155;

/// The public parameters: one generator per committed entry plus U, the inner-product
/// argument's extra generator. Derivation is deterministic from the public seeds; there
/// is no trapdoor and nothing to keep secret.
#[derive(Clone, Debug)]
pub struct Params {
    gens: Vec<Point>,
    u: Point,
}

impl Params {
    /// The number of entries the parameters commit to.
    pub fn len(&self) -> usize {
        self.gens.len()
    }

    /// Always false: parameters are never built for length zero.
    pub fn is_empty(&self) -> bool {
        self.gens.is_empty()
    }
}

/// Builds parameters for vectors of length `len` (which must be a power of two: the
/// argument halves it round by round). Deriving `len` generators costs one hash-to-point
/// per generator; both sides derive the same parameters from the same seeds.
pub fn setup(len: usize) -> Params {
    assert!(
        len.is_power_of_two(),
        "the committed vector must have a power-of-two length: {len}"
    );
    let gens = group::generators(SEED_GENS, len);
    let u = group::generators(SEED_U, 1)[0];
    Params { gens, u }
}

/// One group element: 32 bytes, whatever the vector length -- the O(1) size that
/// Theorem 1 assumes and Construction 6 provides.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Commitment(Point);

impl Commitment {
    /// Com(0) under zero blinding: the identity point, exactly.
    pub fn identity() -> Commitment {
        Commitment(Point::identity())
    }

    pub fn to_bytes(self) -> [u8; 32] {
        self.0.to_bytes()
    }

    pub fn from_bytes(bytes: [u8; 32]) -> Option<Commitment> {
        Point::from_bytes(bytes).map(Commitment)
    }
}

/// Com(x) = ∏ gᵢ^{xᵢ}, unblinded (Construction 6 with r = 0; divergence 4).
pub fn commit(pp: &Params, values: &[F]) -> Commitment {
    assert_eq!(
        values.len(),
        pp.gens.len(),
        "the parameter set commits to {} entries, got {}",
        pp.gens.len(),
        values.len()
    );
    Commitment(group::msm(values, &pp.gens))
}

/// Whether `values` opens `c`: recompute and compare. The paper's `PC.Open`.
pub fn open(pp: &Params, c: &Commitment, values: &[F]) -> bool {
    values.len() == pp.gens.len() && commit(pp, values) == *c
}

/// The linear combination `sum_i s_i·C_i` of commitments, in point arithmetic: the
/// fold's commitment equations Ē' = Ē₁ + r·T̄ + r²·Ē₂ and W̄' = W̄₁ + r·W̄₂ are exactly
/// this. Single-element commitments make each combination a handful of point ops.
pub fn lin_comb(cs: &[(F, &Commitment)]) -> Commitment {
    assert!(
        !cs.is_empty(),
        "a linear combination needs at least one term"
    );
    let mut acc = Point::identity();
    for (s, c) in cs {
        acc = acc + group::scale(*s, c.0);
    }
    Commitment(acc)
}

/// The inner-product argument's proof: one (L, R) pair per halving round plus the final
/// scalar. `rounds.len()` is log₂ of the committed vector's length.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct IpaProof {
    /// One (L, R) pair per round, first round first.
    pub rounds: Vec<(Point, Point)>,
    /// The folded vector's last scalar.
    pub x_final: F,
}

impl IpaProof {
    /// The wire form: each round's L and R points, then x_final. No length prefixes --
    /// the round count is log₂ of the vector length, known from the shape.
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(self.byte_len());
        for (l, r) in &self.rounds {
            out.extend(l.to_bytes());
            out.extend(r.to_bytes());
        }
        out.extend(self.x_final.to_bytes());
        out
    }

    /// `to_bytes`'s exact length.
    pub fn byte_len(&self) -> usize {
        (2 * self.rounds.len() + 1) * 32
    }

    /// The inverse of [`to_bytes`](Self::to_bytes), for `rounds` halving rounds. `None`
    /// on a wrong length or a non-canonical point.
    pub fn from_bytes(bytes: &[u8], rounds: usize) -> Option<IpaProof> {
        if bytes.len() != (2 * rounds + 1) * 32 {
            return None;
        }
        let mut rs = Vec::with_capacity(rounds);
        for k in 0..rounds {
            let l = Point::from_bytes(bytes[k * 64..k * 64 + 32].try_into().expect("32 bytes"))?;
            let r = Point::from_bytes(
                bytes[k * 64 + 32..k * 64 + 64]
                    .try_into()
                    .expect("32 bytes"),
            )?;
            rs.push((l, r));
        }
        let mut x = [0u8; 32];
        x.copy_from_slice(&bytes[rounds * 64..]);
        Some(IpaProof {
            rounds: rs,
            x_final: F::from_bytes(x)?,
        })
    }
}

/// The inner product of two same-length vectors.
fn inner(x: &[F], y: &[F]) -> F {
    assert_eq!(x.len(), y.len(), "inner product needs equal lengths");
    x.iter().zip(y).fold(ZERO, |acc, (a, b)| acc + *a * *b)
}

/// The prover side of the evaluation proof: runs the argument on ⟨x, e⟩ = v with
/// e = eq̃(·, r) and returns (v, proof). Each round's (L, R) pair is absorbed under
/// `label` before the round's challenge is drawn; x_final is absorbed at the end.
pub fn eval_prove(
    pp: &Params,
    values: &[F],
    point: &[F],
    label: &str,
    t: &mut Transcript,
) -> (F, IpaProof) {
    let n = values.len();
    assert!(n.is_power_of_two(), "length must be a power of two: {n}");
    assert_eq!(n, 1usize << point.len(), "one coordinate per cube bit");
    let v = mle::eval(values, point);

    let mut x = values.to_vec();
    let mut e = mle::eq_evals(point);
    // The generators fold alongside: L/R at round d+1 must be computed against the
    // generators folded in rounds 1..d, with the same weights the verifier's
    // challenge-product MSM rebuilds at the end.
    let mut g = pp.gens.clone();
    // The invariant: D = ⟨x, g⟩ + ⟨x, e⟩·U. The commitment C = ⟨x, g⟩ is the
    // statement's own commitment, recomputed here from the values.
    let mut d = group::msm(values, &pp.gens) + group::scale(v, pp.u);
    let mut rounds = Vec::with_capacity(point.len());

    while x.len() > 1 {
        let half = x.len() / 2;
        let (xl, xr) = x.split_at(half);
        let (el, er) = e.split_at(half);
        let (gl, gr) = g.split_at(half);
        let l = group::msm(xl, gr) + group::scale(inner(xl, er), pp.u);
        let r = group::msm(xr, gl) + group::scale(inner(xr, el), pp.u);
        t.absorb(label, &[l.to_bytes(), r.to_bytes()].concat());
        let c = t.challenge(label);
        let c_inv = c.inv().expect("a challenge is never zero");

        x = xl
            .iter()
            .zip(xr)
            .map(|(&a, &b)| a * c + b * c_inv)
            .collect();
        e = el
            .iter()
            .zip(er)
            .map(|(&a, &b)| a * c_inv + b * c)
            .collect();
        g = gl
            .iter()
            .zip(gr)
            .map(|(&a, &b)| group::scale(c_inv, a) + group::scale(c, b))
            .collect();
        let c2 = c * c;
        d = group::scale(c2, l) + d + group::scale(c2.inv().expect("c² is never zero"), r);
        rounds.push((l, r));
    }

    let x_final = x[0];
    // The prover never sends D -- the verifier rebuilds it from the received L/R
    // pairs. Keeping it here pays for itself as the honest-side invariant check: the
    // final identity is exactly what the verifier will demand, computed from honest
    // values, so a wrong fold weight in x, e, g, L, R or D fails right here in debug
    // builds instead of surfacing as a verifier rejection later.
    debug_assert_eq!(
        d,
        group::scale(x_final, g[0] + group::scale(e[0], pp.u)),
        "the honest fold must maintain the invariant d = <x, g> + <x, e>·U"
    );
    t.absorb_field(label, x_final);
    (v, IpaProof { rounds, x_final })
}

/// The verifier side: rebuilds every challenge, folds D and e, rebuilds the final
/// generator with one MSM over the challenge products, and checks the last identity
/// `d == x_final·(g_final + e_final·pp.u)` against the commitment `c`.
///
/// Why the last identity decides: `d` (the folded D) starts as the commitment `c`
/// plus `v·pp.u` (the claim side of the module doc's invariant ⟨x, g⟩ + ⟨x, e⟩·U),
/// which is honest exactly when `c` commits a vector whose inner product with `e` is
/// `v`. Each round's fold keeps the invariant (the module doc derives the weights),
/// and the received L/R enter `d` irreversibly -- a dishonest pair cannot be
/// compensated later, so the final identity can hold only if every round was honest,
/// i.e. the committed vector's inner product with `e` really is `v`.
pub fn eval_verify(
    pp: &Params,
    c: &Commitment,
    point: &[F],
    v: F,
    proof: &IpaProof,
    label: &str,
    t: &mut Transcript,
) -> bool {
    let n = pp.gens.len();
    assert!(n.is_power_of_two(), "length must be a power of two: {n}");
    assert_eq!(n, 1usize << point.len(), "one coordinate per cube bit");
    if proof.rounds.len() != point.len() {
        return false;
    }

    // The challenge products s: g_final = Σᵢ sᵢ·gᵢ, built round by round -- s doubles
    // each round, first half times c⁻¹, second half times c, in MSB-first bit order,
    // which is `mle::eq_evals`'s index order too.
    let mut s = vec![ONE];
    let mut e = mle::eq_evals(point);
    let mut d = c.0 + group::scale(v, pp.u);

    for &(l, r) in &proof.rounds {
        t.absorb(label, &[l.to_bytes(), r.to_bytes()].concat());
        let ch = t.challenge(label);
        let ch_inv = ch.inv().expect("a challenge is never zero");
        s = s.iter().flat_map(|&w| [w * ch_inv, w * ch]).collect();
        let half = e.len() / 2;
        let (el, er) = e.split_at(half);
        e = el
            .iter()
            .zip(er)
            .map(|(&a, &b)| a * ch_inv + b * ch)
            .collect();
        let ch2 = ch * ch;
        d = group::scale(ch2, l) + d + group::scale(ch2.inv().expect("c² is never zero"), r);
    }

    t.absorb_field(label, proof.x_final);
    let g_final = group::msm(&s, &pp.gens);
    let e_final = e[0];
    d == group::scale(proof.x_final, g_final + group::scale(e_final, pp.u))
}
