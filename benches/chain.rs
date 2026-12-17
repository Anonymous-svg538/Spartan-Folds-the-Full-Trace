//! The amortization curve's gate row: a K-step folding chain + decider against K
//! standalone Spartan proofs, at the gate defaults `m = 2^10, K = 2^8` (the `M` and
//! `K` environment variables override them for one-off runs at other sizes, e.g.
//! `M=1048576 K=4 cargo bench --bench chain`; the gate always runs the defaults).
//!
//! `harness = false`, so this is a plain program: `cargo bench --bench chain` runs it
//! and prints both sides' prover time, verifier time and total bytes. Single-threaded
//! by construction. The timings are printed, never asserted -- this machine varies;
//! the assertions are the wire facts: the chain part's byte length follows the
//! `(num_io + 2)·32 B` step formula and the outer proof's `byte_len` predicts
//! `to_bytes` (the transmitted/replayed h_K comparison lives inside `ivc::verify`,
//! and the component block below re-pins it on its own re-run). After the gate row,
//! the chain totals are split into their one-shot and per-step parts by re-running
//! the components once: folds + decider on the prover side, replay + decider on the
//! verifier side.
//!
//! The fixture is the synthetic power-of-p chain step of `benches/fold.rs`: a strict
//! step instance is the same object both sides consume, the chain folds K of them, and
//! the Spartan side proves and verifies each one separately.

use std::time::{Duration, Instant};

use spartan_folds_v1::chain::{fold_chain, replay};
use spartan_folds_v1::decider;
use spartan_folds_v1::ivc;
use spartan_folds_v1::nifs::Structure;
use spartan_folds_v1::proof::chain_context;
use spartan_v1::field::{F, ONE, ZERO};
use spartan_v1::protocol::{prove as spartan_prove, verify as spartan_verify};
use spartan_v1::r1cs::{Instance, Shape, TripletMat};

/// The gate defaults: `m = 2^10, K = 2^8`. The `M` and `K` environment variables
/// override them for one-off runs at other sizes (`M=1048576 K=4 cargo bench
/// --bench chain`); the gate always runs the defaults.
fn bench_sizes() -> (usize, usize) {
    let parse = |name: &str, default: usize| {
        std::env::var(name)
            .ok()
            .and_then(|v| v.parse().ok())
            .unwrap_or(default)
    };
    (parse("M", 1 << 10), parse("K", 1 << 8))
}

/// The synthetic step circuit at `m` variables (see the module doc for its shape).
fn bench_structure(m: usize) -> Structure {
    let shape = Shape::for_circuit(2, m - 4, 3 * (m - 4));
    let mut a = Vec::with_capacity(m - 4);
    let mut b = Vec::with_capacity(m - 4);
    let mut c = Vec::with_capacity(m - 4);
    for r in 0..m - 4 {
        a.push((r, r + 3, ONE));
        b.push((r, 0, ONE));
        c.push((r, r + 4, ONE));
    }
    Structure::new(
        shape,
        TripletMat::new(shape.num_vars, &a),
        TripletMat::new(shape.num_vars, &b),
        TripletMat::new(shape.num_vars, &c),
    )
}

/// One step: io = (p, p, 0), witness = (p, p^2, ...), all rows `z[r+3] * p = z[r+4]`.
fn step_instance(s: &Structure, p: F) -> (Instance, Vec<F>) {
    let m = s.shape().num_vars;
    let io = vec![p, p, ZERO];
    let w = (0..m - 4).map(|i| p.pow(i as u64 + 1)).collect();
    let inst = Instance::new(*s.shape(), s.a().clone(), s.b().clone(), s.c().clone(), io);
    (inst, w)
}

fn main() {
    let (m, k) = bench_sizes();
    let structure = bench_structure(m);
    let p = F::from_u64(2);
    let z0 = vec![p];

    // The folding side: K steps into one running instance, one decider, one proof.
    let t0 = Instant::now();
    let proof = ivc::prove(&structure, &z0, 1, k, |_, _| {
        Some(step_instance(&structure, p))
    })
    .expect("the honest chain folds and the honest decider proves");
    let chain_prover = t0.elapsed();

    let t1 = Instant::now();
    ivc::verify(&structure, &z0, 1, &proof).expect("the honest proof verifies");
    let chain_verifier = t1.elapsed();

    let chain_bytes = proof.byte_len();
    assert_eq!(
        chain_bytes,
        proof.to_bytes().len(),
        "byte_len predicts to_bytes"
    );
    assert_eq!(
        proof.chain.byte_len(),
        8 + k * (3 + 2) * 32,
        "the chain wire is 8 + K * (num_io + 2) * 32 bytes"
    );

    // The component split, measured by re-running each part once: the composed
    // ivc::prove/verify totals do not separate into K folds + 1 decider (prover) or
    // K-step replay + 1 decider (verifier), so the per-step numbers need this pass.
    // The per-step fold cost also lives in benches/fold.rs's table; this pass gives
    // the decider and replay parts that compose with it.
    let t2 = Instant::now();
    let (data, running, witness, h_k) = fold_chain(&structure, &z0, 1, |i, _| {
        (i <= k).then(|| step_instance(&structure, p))
    })
    .expect("the honest chain folds");
    let fold_total = t2.elapsed();

    let context = chain_context(&h_k, &z0);
    let t3 = Instant::now();
    let decider_proof = decider::prove(&structure, &running, &witness, &context)
        .expect("the honest decider proves");
    let decider_prove = t3.elapsed();

    let t4 = Instant::now();
    let (replayed, replayed_h) =
        replay(&structure, &z0, 1, &data).expect("the honest replay folds");
    let replay_total = t4.elapsed();
    assert_eq!(
        replayed_h, h_k,
        "the component replay reproduces the chain hash"
    );

    let t5 = Instant::now();
    decider::verify(
        &structure,
        &replayed,
        &chain_context(&replayed_h, &z0),
        &decider_proof,
    )
    .expect("the honest decider verifies");
    let decider_verify = t5.elapsed();

    // The Spartan side: K standalone proofs over the same step instances.
    let mut spartan_prover = Duration::ZERO;
    let mut spartan_verifier = Duration::ZERO;
    let mut spartan_bytes = 0usize;
    for _ in 0..k {
        let (inst, w) = step_instance(&structure, p);
        let t = Instant::now();
        let sp = spartan_prove(&inst, &w).expect("the step instance is satisfiable");
        spartan_prover += t.elapsed();
        let t = Instant::now();
        spartan_verify(&inst, &sp).expect("an honest Spartan proof verifies");
        spartan_verifier += t.elapsed();
        spartan_bytes += sp.byte_len();
    }

    // The header row is part of the printed artifact: no bare symbols, every column
    // names what it measures. circuit size (m) = the number of R1CS variables, K = the
    // steps the chain folds; the "N× one-by-one" columns sum the prove/verify time
    // and the bytes of N = K standalone step proofs, each checking one step witness
    // -- the one-by-one baseline the chain amortizes against. The step proofs are
    // Spartan's, but the table does not name the protocol; the concrete K enters the
    // header so the "×" columns read as a count of individual checks.
    let one_by_one_prove = format!("{k}× one-by-one prove");
    let one_by_one_verify = format!("{k}× one-by-one verify");
    let one_by_one_bytes = format!("{k}× one-by-one bytes");
    println!(
        "{:>17}  {:>9}  {:>12}  {:>12}  {:>21}  {:>22}  {:>12}  {:>21}",
        "m (circuit size)",
        "K (steps)",
        "chain prove",
        "chain verify",
        one_by_one_prove,
        one_by_one_verify,
        "chain bytes",
        one_by_one_bytes
    );
    println!(
        "{:>17}  {:>9}  {:>12}  {:>12}  {:>21}  {:>22}  {:>12}  {:>21}",
        m,
        k,
        format!("{:.2?}", chain_prover),
        format!("{:.2?}", chain_verifier),
        format!("{:.2?}", spartan_prover),
        format!("{:.2?}", spartan_verifier),
        chain_bytes,
        spartan_bytes,
    );

    // The chain totals split into their one-shot and per-step parts (from the
    // component pass above), and the one-by-one baseline reduced to per-proof
    // numbers, so the table reads against per-step and per-proof anchors without
    // mental division.
    println!(
        "chain prove = folds {:.2?} ({:.2?}/step) + decider prove {:.2?}",
        fold_total,
        fold_total / k as u32,
        decider_prove
    );
    println!(
        "chain verify = replay {:.2?} ({:.2?}/step) + decider verify {:.2?}",
        replay_total,
        replay_total / k as u32,
        decider_verify
    );
    println!(
        "one-by-one baseline, per proof: prove {:.2?}, verify {:.2?}, {} bytes",
        spartan_prover / k as u32,
        spartan_verifier / k as u32,
        spartan_bytes / k,
    );
}
