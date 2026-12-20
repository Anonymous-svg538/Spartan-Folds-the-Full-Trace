# Spartan-Folds-the-Full-Trace

> **This README is bilingual: the Chinese version comes first, the English original follows below.**
> 本 README 为双语：中文版在前，英文原文在后。

## 中文版

Nova 式折叠方案——NIFS 折叠链 + 终步 decider——的从论文出发的重新实现，构建在
[`spartan_v1`](https://github.com/Anonymous-svg538/Spartan-Commits-the-Full-Vector)的证明系统之上。

> **这里产生的证明不满足零知识性。** 承诺无盲化（见偏离 3）。

理论依据：*Nova: Recursive Zero-Knowledge Arguments from Folding Schemes*，
[论文](https://eprint.iacr.org/2021/370.pdf)。

**为什么叫 full-trace？** 本工程折叠**完整轨迹**，验证者重放整条轨迹来保证折叠诚实，而不是把轨迹压进 augmented circuit 的简洁见证（即下面的偏离 1）。

### 此工程各模块对应的论文内容以及与论文的偏离

| 模块               | 论文位置                                                                                    |
| ---------------- | --------------------------------------------------------------------------------------- |
| `pcs`            | Construction 6（p. 45，Pedersen 承诺）、Lemma 11（p. 45）、§6.3（p. 27，Pedersen + Bulletproofs 档） |
| `relaxed`        | Def 12（p. 14，承诺实例/见证对）、Def 11（p. 14，松弛R1CS）                                             |
| `nifs`           | Construction 1（p. 15）、Construction 2（p. 16）、Thm 3（p. 15）                                |
| `chain`          | §5.1 Construction 3 的 P/V（pp. 17–19）——没有 F′，见偏离 1                                       |
| `decider`        | Construction 5（pp. 23–25）、§6.3（pp. 26–27）、Thm 6（p. 27）                                  |
| `ivc`            | §5.1 Construction 3 的 P/V（pp. 17–19）与 §6.3 decider（pp. 26–27）的组合——外层协议本体                |
| `errors`、`proof` | —（自有设计）                                                                                 |

页码是 ePrint PDF 的印刷页脚（46 页）。

共六条主动偏离：

1. **没有augmented**（无 F′ / AUGMENT / s_F′）。折叠诚实性由验证者原生重放保证，代价是+64 B/步，没有简洁性，偏离原因是缺乏电路前端和曲线环等结构。
2. **单曲线 ristretto255**：只实例化 Theorem 6 的 PCBP 档，没有曲线环。
3. **不满足零知识**：承诺无盲化。
4. **采用的哈希函数是sha3 而非 Poseidon**：延续[`spartan_v1`](https://github.com/Anonymous-svg538/Spartan-Commits-the-Full-Vector)的设计
5. **E 与 W的承诺采用同一套参数**
6. **Z的结构为(io, u, w)** 而非论文的 (W, x, u)：公开块在前，u 占普通 R1CS 常数 1 的槽位，延续[`spartan_v1`](https://github.com/Anonymous-svg538/Spartan-Commits-the-Full-Vector)的设计。

### Benches数据

测试环境为单线程运行的 AMD Ryzen 7 9700X，128GB内存，Windows 11。论文Figure 1提供的实验数据来自于Azure F32s v2，16 核，64GB内存的测试环境。

**电路规模2^10，链的步数2^8情形的开销情况，与逐个验证的开销对比**，以下为`benches/chain.rs`的测试结果

|                        | 证明者时间开销 | 验证者时间开销 | 证明大小        |
| ---------------------- | ------- | ------- | ----------- |
| 折叠链                    | 3.71s   | 42.09ms | 44,136 B    |
| 2^8份证明使用Spartan_V1逐份验证 | 1.82s   | 1.03s   | 1,053,696 B |

与原论文所给结果的主要区别为，折叠链的证明者时间开销超过了逐份验证的，可能的理由是此工程尚未对MSM计算进行优化，而Spartan_V1已经对该计算进行优化。

**单步时间开销的大致构成**，以下`benches/fold.rs` 的测试结果：

| 电路规模（约束数） | 承诺W的时间开销 | 计算交叉项的时间开销 | 承诺交叉项的时间开销 | 选取挑战和折叠的时间开销 | 前四项之和    | 实际测量的单步时间开销 |
| --------- | -------- | ---------- | ---------- | ------------ | -------- | ----------- |
| 2^10      | 6.75ms   | 213.30µs   | 6.54ms     | 151.40µs     | 13.65ms  | 14.22ms     |
| 2^12      | 27.76ms  | 903.00µs   | 26.83ms    | 296.10µs     | 55.79ms  | 58.41ms     |
| 2^14      | 105.60ms | 3.22ms     | 106.67ms   | 943.90µs     | 216.43ms | 226.57ms    |
| 2^16      | 439.08ms | 12.09ms    | 440.22ms   | 3.17ms       | 894.57ms | 939.71ms    |
| 2^20      | 6.86s    | 181.84ms   | 6.94s      | 49.68ms      | 14.04s   | 14.84s      |

单步开销的大头是两条 m 宽 MSM（承诺W和承诺交叉项），两者占据了单步时间开销的大部分。


### 运行命令

```bash
cargo build
cargo bench --bench fold
cargo bench --bench chain
cargo run --release --example fib
cargo run --release --example fib -- <K> <out.bin>
```

- `cargo build` 构建本 crate 的调试版本。
- `cargo bench --bench fold` 测量单步折叠四个组成部分的时间开销，电路规模从 2^10 到 2^20——上面第二张表的数据来源。
- `cargo bench --bench chain` 测试电路规模为2^10时，2^8步折叠链的时间开销，与 2^8 份 Spartan 证明逐份验证对比。
- `cargo run --release --example fib` 跑 2^10 步的斐波那契计算折叠链实例，打印证明大小与证明者和验证者的时间开销；`-- <K> <out.bin>` 自定义步数并把证明字节写入指定文件——K 是任意合法的十进制整数（至少为 1；耗时与链数据随 K 线性增长），文件名与路径任意（相对当前目录或绝对路径），第二个参数可省略。

### 状态

生产代码（`src/` 九个模块）与 benches（`benches/fold.rs`、`benches/chain.rs`）、
示例（`examples/fib.rs`）已完成并公开。测试套件（`tests/`，61 个测试）、门禁脚本
（`scripts/`）正在人工审核，随后公开。

### 依赖

主 crate 恰好依赖两个 crate：`spartan_v1`（git rev pin，锁 8b30116——decider 的
sum-check 与域运算）与 `sha3`（链 transcript）。**禁止**任何已实现折叠 /
sum-check / R1CS 证明系统的 crate——折叠本身必须在本 crate 内。dev-dependencies：
`proptest`（性质测试）、`rand`（夹具 RNG）。

### 致谢

本实现、笔记与测试在 Hermes agent 框架（运行 DeepSeek 模型）协助下起草；每个
设计决定与每个发布数字都经作者核验。

### 许可证

MIT。见 `LICENSE`。

---

## English version

A from-paper reimplementation of a Nova-style folding scheme — a NIFS folding chain plus a terminal decider — built on the proof system of [`spartan_v1`](https://github.com/Anonymous-svg538/Spartan-Commits-the-Full-Vector).

> **The proofs produced here are not zero-knowledge.** The commitments are unblinded (divergence 3).

Basis: *Nova: Recursive Zero-Knowledge Arguments from Folding Schemes*, [paper](https://eprint.iacr.org/2021/370.pdf).

**Why "full-trace"?** This project folds the **full trace**; the verifier replays the whole trace to guarantee folding honesty, rather than compressing the trace into the succinct witness of an augmented circuit (divergence 1 below).

### The paper content each module implements, and divergences from the paper

| module            | paper location                                                                                                 |
| ----------------- | -------------------------------------------------------------------------------------------------------------- |
| `pcs`             | Construction 6 (p. 45, Pedersen commitments), Lemma 11 (p. 45), §6.3 (p. 27, the Pedersen + Bulletproofs tier) |
| `relaxed`         | Def 12 (p. 14, committed instance/witness pairs), Def 11 (p. 14, the relaxed R1CS)                             |
| `nifs`            | Construction 1 (p. 15), Construction 2 (p. 16), Thm 3 (p. 15)                                                  |
| `chain`           | §5.1 Construction 3's P/V (pp. 17–19) — no F′, see divergence 1                                                |
| `decider`         | Construction 5 (pp. 23–25), §6.3 (pp. 26–27), Thm 6 (p. 27)                                                    |
| `ivc`             | §5.1 Construction 3's P/V (pp. 17–19) combined with the §6.3 decider (pp. 26–27) — the outer protocol          |
| `errors`, `proof` | — (own designs)                                                                                                |


Pages are the printed page numbers of the ePrint PDF (46 pages).

Six deliberate divergences:

1. **No augmented circuit** (no F′ / AUGMENT / s_F′). Folding honesty is guaranteed by the verifier's native replay, at a cost of +64 B/step and no succinctness; the divergence is due to the lack of a circuit frontend and curve cycles.
2. **Single curve, ristretto255.** Only Theorem 6's PCBP tier is instantiated; no curve cycles.
3. **Not zero-knowledge.** The commitments are unblinded.
4. **sha3 instead of Poseidon**, following [`spartan_v1`](https://github.com/Anonymous-svg538/Spartan-Commits-the-Full-Vector)'s design.
5. **The commitments of E and W use the same parameter set.**
6. **Z has the structure (io, u, w)** instead of the paper's (W, x, u): the public block comes first, and u occupies the slot of the constant 1 of an ordinary R1CS, following [`spartan_v1`](https://github.com/Anonymous-svg538/Spartan-Commits-the-Full-Vector)'s design.

### Benches

The test environment is a single-threaded run on an AMD Ryzen 7 9700X with 128 GB of memory, on Windows 11. The experimental data in the paper's Figure 1 comes from an Azure F32s v2 with 16 cores and 64 GB of memory.

**Costs at circuit size 2^10 and 2^8 chain steps, compared with verifying one by one** — results from `benches/chain.rs`:

|                        | prover time | verifier time | proof size |
| ---------------------- | ------- | ------- | ----------- |
| the folding chain      | 3.71s   | 42.09ms | 44,136 B    |
| 2^8 proofs verified one by one with Spartan_V1 | 1.82s   | 1.03s   | 1,053,696 B |

The main difference from the paper's results is that the folding chain's prover time exceeds that of one-by-one verification; the likely reason is that this project has not yet optimized the MSM computation, while Spartan_V1 has.

**The rough composition of one step's time cost** — results from `benches/fold.rs`:

| circuit size (constraints) | committing W | computing the cross term | committing the cross term | sampling the challenge and folding | sum of the first four | measured step time |
| --------- | -------- | ---------- | ---------- | ------------ | -------- | ----------- |
| 2^10      | 6.75ms   | 213.30µs   | 6.54ms     | 151.40µs     | 13.65ms  | 14.22ms     |
| 2^12      | 27.76ms  | 903.00µs   | 26.83ms    | 296.10µs     | 55.79ms  | 58.41ms     |
| 2^14      | 105.60ms | 3.22ms     | 106.67ms   | 943.90µs     | 216.43ms | 226.57ms    |
| 2^16      | 439.08ms | 12.09ms    | 440.22ms   | 3.17ms       | 894.57ms | 939.71ms    |
| 2^20      | 6.86s    | 181.84ms   | 6.94s      | 49.68ms      | 14.04s   | 14.84s      |

The bulk of one step's cost is the two m-wide MSMs (committing W and committing the cross term); the two take up most of the step time.

### Running

```bash
cargo build
cargo bench --bench fold
cargo bench --bench chain
cargo run --release --example fib
cargo run --release --example fib -- <K> <out.bin>
```

- `cargo build` builds the debug version of this crate.
- `cargo bench --bench fold` measures the time costs of the four components of a single fold step, for circuit sizes from 2^10 to 2^20 — the source of the second table above.
- `cargo bench --bench chain` measures the time cost of a 2^8-step folding chain at circuit size 2^10, compared with verifying 2^8 Spartan proofs one by one.
- `cargo run --release --example fib` runs a 2^10-step Fibonacci folding-chain instance and prints the proof size and the prover's and verifier's time costs; `-- <K> <out.bin>` sets the step count and writes the proof bytes to a file of your choosing — K is any valid decimal integer (at least 1; time and chain data grow linearly with K), the file name and path are arbitrary (relative to the working directory, or absolute), and the second argument can be omitted.

### Status

The production code (nine modules in `src/`) with the benches (`benches/fold.rs`, `benches/chain.rs`) and the example (`examples/fib.rs`) is complete and published. The test suite (`tests/`, 61 tests), the gate scripts (`scripts/`) are under human review and will be published next.

### Dependencies

The main crate depends on exactly two crates: `spartan_v1` (git rev pin, locked to 8b30116 — the decider's sum-check and field arithmetic) and `sha3` (the chain transcript). **Forbidden**: any crate that already implements folding, sum-check, or an R1CS proof system — the folding itself must live in this crate. Dev-dependencies: `proptest` (property tests), `rand` (fixture RNG).

### Acknowledgments

This implementation, its notes and its tests were drafted with the assistance of the Hermes agent framework (running DeepSeek models); every design decision and every published number was verified by the author.

### License

MIT. See `LICENSE`.
