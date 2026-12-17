//! The single-step fold's cost, component by component, for `m = 2^10 ... 2^20`.
//!
//! `harness = false`, so this is a plain program: `cargo bench --bench fold` runs it and
//! prints a table. One measurement per size, no warm-up and no repetitions -- these
//! numbers resolve the plan's per-step MSM accounting (two m-wide MSMs: the fresh
//! witness W̄ᵢ and the cross term T̄ᵢ), not differences of a few percent.
//! Single-threaded by construction.
//!
//! Three assertions make this file a gate member rather than a table nobody runs: the
//! fixture step holds on its rows (the chain's own per-step check), the cross term's
//! length is `m`, and the cross-term commitment is one group element. All are
//! machine-independent; the timings below are printed, never asserted.
//!
//! The fixture is a synthetic power-of-p chain step (num_io = 2 -> public block 4 ->
//! num_io = 3, rows `z[r+3] * z[0] = z[r+4]`), the same shape `benches/chain.rs` folds.

use std::time::Instant;

use spartan_folds_v1::nifs::{cross_term, fold_challenge, fold_instance, fold_witness, Structure};
use spartan_folds_v1::relaxed::{commit_padded, RelaxedInstance};
use spartan_v1::field::{F, ONE, ZERO};
use spartan_v1::r1cs::{Instance, Shape, TripletMat};
use spartan_v1::transcript::Transcript;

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
    // The header row is part of the printed artifact: no bare symbols. circuit size
    // (m) = the number of R1CS variables; "commit W̄" is the fresh witness commitment
    // inside from_strict; "commit cross" commits the cross term (one group element);
    // "challenge + fold" draws the challenge and folds both the instance and the
    // witness sides; "sum (per step)" adds the four columns. That sum is the fold's
    // The header row is part of the printed artifact: no bare symbols. circuit size
    // (m) = the number of R1CS variables; "commit W̄" is the fresh witness commitment
    // inside from_strict; "commit cross" commits the cross term (one group element);
    // "challenge + fold" draws the challenge and folds both the instance and the
    // witness sides; "sum (computed)" is the four inner measurements added up (plain
    // arithmetic, not itself a timer), and "measured step" is the outer timer over
    // the whole chain-loop iteration (row checks, instance construction and hashing
    // included) -- the same quantity the chain bench prints as its per-step number.
    // The gap between the two columns is the work the inner timers do not cover.
    println!(
        "{:>17}  {:>12}  {:>12}  {:>12}  {:>15}  {:>14}  {:>14}",
        "m (circuit size)",
        "commit W̄",
        "cross term",
        "commit cross",
        "challenge + fold",
        "sum (computed)",
        "measured step"
    );
    for s in [10u32, 12, 14, 16, 20] {
        let m = 1usize << s;
        let structure = bench_structure(m);
        // The running side, built once before the timed step, as in the chain's loop.
        let (inst1, w1) = step_instance(&structure, F::from_u64(2));
        let (i1, rw1) = RelaxedInstance::from_strict(structure.pp(), &inst1, &w1);

        // One full chain-loop iteration under the outer timer: the fresh instance,
        // the row checks, the two commitments and the challenge + fold, exactly as
        // fold_chain performs them. The inner timers split it into the four
        // components; the outer total is the measured per-step number.
        let t_step = Instant::now();
        let (inst, w) = step_instance(&structure, F::from_u64(2));
        let z = inst.z(&w);
        let (az, bz, cz) = inst.mac_vecs(&z);
        assert!(
            inst.rows_hold(&az, &bz, &cz),
            "the fixture step holds on its rows"
        );

        let t_w = Instant::now();
        let (i2, rw2) = RelaxedInstance::from_strict(structure.pp(), &inst, &w);
        let commit_w = t_w.elapsed();

        let t0 = Instant::now();
        let t = cross_term(
            structure.shape(),
            structure.a(),
            structure.b(),
            structure.c(),
            (&i1, &rw1),
            (&i2, &rw2),
        );
        let cross = t0.elapsed();

        let t1 = Instant::now();
        let t_commit = commit_padded(structure.pp(), &t);
        let commit = t1.elapsed();

        let t2 = Instant::now();
        let mut tr = Transcript::new(b"fold-spartan/nifs");
        let r = fold_challenge(&mut tr, &i1, &i2, &t_commit);
        let _fi = fold_instance(&i1, &i2, &t_commit, r);
        let _fw = fold_witness(&rw1, &rw2, &t, r);
        let fold = t2.elapsed();
        let step = t_step.elapsed();

        assert_eq!(t.len(), m, "the cross term has one entry per row");
        assert_eq!(
            t_commit.to_bytes().len(),
            32,
            "the cross-term commitment is one group element"
        );

        println!(
            "{:>17}  {:>12}  {:>12}  {:>12}  {:>15}  {:>14}  {:>14}",
            m,
            format!("{:.2?}", commit_w),
            format!("{:.2?}", cross),
            format!("{:.2?}", commit),
            format!("{:.2?}", fold),
            format!("{:.2?}", commit_w + cross + commit + fold),
            format!("{:.2?}", step),
        );
    }
}
