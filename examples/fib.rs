//! The fib demo: a K-step deterministic state-machine fold -- the `cubic.rs` of this
//! crate. The step circuit is fib over the state (a, b) -> (b, a+b), one multiplication
//! gate-free linear circuit (R1CS rows can be linear: (a + b - s)·1 = 0), so the demo
//! exercises the whole folding stack without a witness.
//!
//! Run it with the built-in K:
//!
//! ```text
//! cargo run --release --example fib          # K = 2^10
//! cargo run --release --example fib -- 2^13  # a bigger chain
//! cargo run --release --example fib -- 2^10 proof.bin   # + write the proof bytes
//! ```
//!
//! The second form writes the outer proof's bytes to `proof.bin` and, when run with a
//! `proof.bin` argument that exists, the demo re-reads nothing: fib's instance is
//! deterministic, so only the proof bytes are worth persisting, and this demo keeps the
//! read path to parsing its own bytes back (the round trip `tests/roundtrip.rs` pins).
//! The program prints K, the fib value reached, the proof size and the prove/verify
//! times; nothing here is a published benchmark number -- those come from M5's benches.

use std::time::Instant;

use spartan_folds_v1::ivc;
use spartan_folds_v1::nifs::Structure;
use spartan_folds_v1::proof::Proof;
use spartan_v1::field::{F, ONE, ZERO};
use spartan_v1::r1cs::{Instance, Shape, TripletMat};

/// The fib step circuit: io = (a, b, b, a+b, 0, 0, 0) over num_io = 7 (the public block
/// of 8 holds (io, 1)); two linear rows, (b - b_out)·1 = 0 and (a + b - s)·1 = 0, with
/// the constant 1 at index 7. m = 8, no witness.
fn fib_structure() -> Structure {
    let shape = Shape::for_circuit(4, 0, 8);
    let a = TripletMat::new(
        shape.num_vars,
        &[
            (0, 1, ONE),
            (0, 2, -ONE),
            (1, 0, ONE),
            (1, 1, ONE),
            (1, 3, -ONE),
        ],
    );
    let b = TripletMat::new(shape.num_vars, &[(0, 7, ONE), (1, 7, ONE)]);
    let c = TripletMat::new(shape.num_vars, &[]);
    Structure::new(shape, a, b, c)
}

/// One fib step: (a, b) -> (b, a+b).
fn fib_step(s: &Structure, prev: &[F]) -> (Instance, Vec<F>) {
    let io = vec![
        prev[0],
        prev[1],
        prev[1],
        prev[0] + prev[1],
        ZERO,
        ZERO,
        ZERO,
    ];
    let inst = Instance::new(*s.shape(), s.a().clone(), s.b().clone(), s.c().clone(), io);
    (inst, vec![])
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let k: usize = args.first().and_then(|s| s.parse().ok()).unwrap_or(1 << 10);
    let out_path = args.get(1).cloned();

    let s = fib_structure();
    let z0 = vec![F::from_u64(0), F::from_u64(1)]; // fib starts at (0, 1)

    let t0 = Instant::now();
    let proof = ivc::prove(&s, &z0, 2, k, |_i, prev| Some(fib_step(&s, prev)))
        .expect("the honest chain folds and the honest decider proves");
    let prove_time = t0.elapsed();

    // The verifier side: native replay of the K folds, then one decider verification.
    let t1 = Instant::now();
    ivc::verify(&s, &z0, 2, &proof).expect("the composed protocol accepts");
    let verify_time = t1.elapsed();

    let fib_k = proof.chain.steps.last().expect("K >= 1").io[3];
    println!("K = {k} steps, fib value = {fib_k:?}");
    println!(
        "proof: {:.1} KiB (chain {} B + decider {} B), prove {:?}, verify {:?}",
        proof.byte_len() as f64 / 1024.0,
        proof.chain.byte_len(),
        proof.decider.byte_len(),
        prove_time,
        verify_time
    );

    if let Some(path) = out_path {
        let bytes = proof.to_bytes();
        std::fs::write(&path, &bytes).expect("writing the proof bytes");
        let back = Proof::from_bytes(&bytes, s.shape()).expect("the bytes parse back");
        assert_eq!(back, proof);
        println!("wrote {} bytes to {path}", bytes.len());
    }
}
