# trjitt — trustless jit for toly *(pronounced "tragedy")*

merry christmas to toly! `٩(◕‿◕)۶`

> *Three tragedies plague "verified" VM & JIT projects:*
> 1. **Per-program translation-validation crutches & disconnected proof islands** (`validateProg prog = true → ...` or shadow specifications detached from the deployed runtime) that pay a runtime checker tax on every compile, break on real mainnet CFG/realloc shapes, or leave vacuous hypotheses uninstantiated;
> 2. **Self-authored toy target ISAs & inverted callee mocks** where the same author writes `encode` and `step` — grading their own encoder homework while eliding W^X page permissions, ARMv8 non-coherent instruction caches, canonical LA48 virtual-address limits, Intel SDM undefined-flag nondeterminism, RDNA 2 asynchronous `vmcnt`/`lgkmcnt` queues, and real `spl_token_2022.so` bytecode semantics; and
> 3. **Naive functional compiler representations** (`Array (Option Insn)`, boxed `MProd` loop accumulators, materialized per-block heap arrays spilling out of L3 cache, and single-threaded emission) that make verified compilers orders of magnitude slower and heavier than systems compilers.

**`trjitt`** is a Lean `4.37.0-rc2` verified Solana sBPF (`v0..v3`) optimizing compiler, multi-mode native JIT runtime, proof-producing bytecode decompiler, and **RDNA 2 (`gfx1031`) GPU execution stack** targeting **`x86-64`** (AMD Zen 5 / Linux), **`ARMv8-A`** (Apple Silicon / Linux), and **AMD RDNA 2 GPUs** (Vulkan Wave32/Wave64 + direct `sBPF → gfx1031` machine code). The bulk quote library also runs on NVIDIA.

Across **`458` compiled `Trjitt` modules (`94,678` declarations, `64,369` theorems, `25,658` safe definitions, at `f8577ce`)** audited end-to-end by `lake exe trjitt-check-env`, every theorem depends strictly on Lean's three standard axioms (`[propext, Classical.choice, Quot.sound]`) — with **`0 sorry`**, **`0` custom axioms**, **`0` `bv_decide` / `native_decide` / `Lean.ofReduceBool`**, **`0` unused-premise warnings**, and **`0` runtime translation validators** on the CPU compiler path — anchored against unmodified external ISA specifications (**`leanprover/LNSym`** for ARMv8-A, **`ZellicX86.Spec`** for x86-64, and XML-derived **`Obend.Hardware.Gpu.Rdna2`** for AMD `gfx1031`).

It ships as a single drop-in shared library (`libleansvm_jit.{so,dylib}`) and CLI (`trjitt`) that plugs directly into **Agave** (`solana-sbpf` / `solana-program-runtime` / `LiteSVM`), **Firedancer** (`flamenco` `fd_vm_exec_notrace` / `libfd_exec_sol_compat.so`), and standalone C/Rust hosts (`include/lean_svm_jit.h`, `include/trjitt_host.h`).

- **Drop-in validator & block-producer integration brief:** [docs/drop-in-performance-multiplier.md](docs/drop-in-performance-multiplier.md)
- **Integration guide, C-ABI reference, and open proof roadmap:** [EXTERNAL_COLLABORATORS.md](EXTERNAL_COLLABORATORS.md)
- **Mainnet DeFi, simulation and analysis:**
  - [Five DeFi Venues of Slot `482,653,434`: Execution, Simulation and GPU Quotes](docs/mainnet-defi-5venue.md)
  - [Provider Simulation Engine: `simulateTransaction`, Bundles, Batched Quotes](docs/provider-simulation-engine.md)
  - [`libtrjitt_gpu_quote`: Bulk Quotes on a Vulkan GPU (AMD & NVIDIA)](docs/gpu-quote-library.md)
  - [Split Execution of Transactions That Contend on One Pool](docs/symbolic-pool-fission.md)
  - [Per-Slot Partial Evaluation](docs/per-slot-partial-evaluation.md) and [Static Contract Analysis](docs/static-contract-analysis.md)
  - [Zero-Stall Background Tiering](docs/zero-stall-tiering.md) and the [Native 8-Lane AVX-512 JIT](docs/avx512-native-simd8-jit.md)
- **Detailed benchmark & design reports:**
  - [Full-Validator Mainnet Block Replay (Agave, Firedancer Alpenglow Bank-Hash & RDNA 2)](docs/mainnet-full-validator-bench.md)
  - [Block-Producer Execution (`1T`/`8T` Agave & Firedancer) & 27-Slot Streaming Mainnet Chain](docs/validator-prod-bench.md)
  - [Single-Core Mainnet Slot `482,653,434` VM Isolation & Hardware PMU Counters](docs/mainnet-block-bench.md)
  - [x86-64 Compact Eager & On-the-Fly Lazy Native Code Memory](docs/native-memory.md)
  - [RDNA 2 All-On-GPU Persistent Ticket-DAG / CPI / Wave32-PDA Block Megakernel](docs/rdna2-block-megakernel.md)
  - [RDNA 2 Minimum-PC SIMT Reconvergence & Direct `sBPF → gfx1031` Compilation](docs/rdna2-gpu-bench.md)

---

## Headline Results at a Glance

### 1. Whole Compiled Programs, Proved on the x86-64 and ARMv8-A Models

These theorems are about the bytes the production emitters write, run from the C call to the return under `ZellicX86` and `LNSym`. If the reference interpreter halts, the native image returns with the same exit code, remaining compute units, halt pc and result; the one exception is a guest that ran out of the model's step bound first.

- **Transactions, with Solana's syscalls.** `solana_tx_run_mem` ([x86-64](Trjitt/Backend/X64TxRun.lean), [ARM64](Trjitt/Backend/Arm64TxRun.lean)) starts from read-only data, stack, heap and an input buffer with contents, plus up to 2,048 mapped accounts, each read-only, writable or copy-on-write. It covers the built-in memory, log, SHA-256, return-data, sysvar and derived-address syscalls. CPI is not among them.
- **Every verified program, unoptimized, on x86-64.** [`lifted_universal_run` and `lifted_universal_tx_run_mem`](Trjitt/Backend/X64LiftedRun.lean) need no block-by-block check. They hold for every sBPF version and every entry the verifier accepts, and ask only for an image under 2 GiB / 3. v1 and v2 programs may move `r10` out of the stack and make syscalls there. A program entered at the second slot of an `lddw` halts right behind the prologue ([`X64EmptyEntry`](Trjitt/Backend/X64EmptyEntry.lean)). Short loops that the emitter unrolls are included: [`spin_loop_run`](Trjitt/Backend/X64LoopSuperblockWitness.lean) runs one for every nonzero counter and every meter from 0 up.
- **Every image the C interface returns.** [`registries_export`](Trjitt/ExportsProved.lean) says that a compile call answers with an image of `compileFor`, the compiler of each target theorem, for both pipelines and any number of threads. `image_x64` and `image_arm64` say what running such an image does: back behind the call after some number of steps, with the interpreter's exit code, compute units, halt pc and result. They hold for every text the verifier accepts, of every sBPF version, `Quick` or `Full`, without a coverage check among the premises. What is left to assume is an image under 2 GiB / 3 (on ARM64: one whose branches reach, which any image under 1 MiB does), a call depth of at least one, no stack frame gaps, and a host that keeps the contract.
- **How that is reached.** The simulation covers most of what the optimizers write and not all. The compiler checks each block (`coverB` on x86-64, `fastB` on ARM64). A program that passes is compiled as it is. In any other, the memory operations of the rejected blocks are written out as plain checked accesses, which leaves the rest of the program optimized, and the check runs again. A proof carries the simulation back to the optimized program ([`X64Inst`](Trjitt/Backend/X64Inst.lean), [`Arm64TargetCompile`](Trjitt/Backend/Arm64TargetCompile.lean)). Of `388` distinct mainnet programs, the x86-64 check accepts `148` as they are under `Quick` and `154` under `Full`. It rejects `2,930` of `6,460,115` blocks and `2,607` of `7,176,484` (`0.05%` and `0.04%`). The check takes about as long as planning and emission do.
- **Transactions through the check.** `quick_solana_run_mem` and `full_solana_run_mem` add the final memory, for programs the check accepts as they are. On ARM64 the theorems of the same names ([`Arm64TxRun`](Trjitt/Backend/Arm64TxRun.lean)) take `arm64CoverB` and `stepperB`; programs with `callx` are included. Blocks of mainnet's SPL Token accepted today:

| Compiled as | x86-64 | ARM64 |
| :--- | :---: | :---: |
| Unoptimized | **`3,546 / 3,546`** | **`3,546 / 3,546`** |
| `Quick` (`optimizePackedQuick`) | **`3,546 / 3,546`** | **`3,546 / 3,546`** |
| `Full` (`optimizePackedFusedFull`) | **`3,644 / 3,644`** | `3,474 / 3,644` |

  The check is all or nothing for a program. On x86-64 SPL Token passes it in all three rows, so `quick_solana_run_mem` and `full_solana_run_mem` apply to its optimized images. On ARM64 it passes unoptimized and through `Quick`, not yet through `Full`. The counts are native evaluations of a check that is proved sound. They are not themselves kernel theorems.
- **Nothing left to assume, for a small program.** [`windowed_run`](Trjitt/Backend/X64WindowWitness.lean) takes a seven-slot program whose blocks share a window check, and proves the image right for every meter and every register value. The kernel evaluates the compiler and the check.
- **Final memory.** After `ok`, the `_mem` theorems also say what the C caller finds in memory: the guest's final bytes in every region and every mapped account. An account that a store made private is read through the pointer the table holds after the run. On x86-64 every transaction theorem says this. [`pair_run`](Trjitt/Backend/X64PairWitness.lean) is a concrete run: a fully optimized program stores two words into a copy-on-write account, and the caller finds them there.

**What the proofs caught.** Each of these was a real defect in shipped code generation, found while working on these proofs, and fixed with a regression test or theorem:

| Defect | Target | Fix |
| :--- | :--- | :---: |
| `or64 r1, 0; jeq r1, 0` skipped its compare and branched on stale flags | x86-64 | `c0e65db` |
| A copy-on-write store inside a guarded slice moved the account while a window register still held the old address | both, in the shared planner | `8c83ca2` |
| Two equal public keys could compare unequal when one crossed a region boundary (`Full`) | x86-64 | `a1f6210` |
| A trap in a block charging more than 65,535 units refunded only 16 bits of it | x86-64 | `ba3f6b9` |
| Macro fusion could swallow a branch target in a program without `callx` | both | `ba3f6b9` |
| An underfunded block that took the cheaper `csel` path reported out-of-compute with units left | ARM64 | `2091496` |
| Faults in the native cold replay skipped `halt_pc` and could jump to an unrelated address in images over 1 MiB | ARM64 | `2091496` |
| A call into the second slot of an `lddw` cut its block in half: `executionOverrun` for a program that returns `ok` | both | `9600b15`, `9222cee` |
| Unchecked `r10` accesses could leave the guest stack in v1/v2 programs that move `r10` themselves | both | `e2fef64` |

### 2. Plugged Into Real Block Producers (Agave `solana-program-runtime 4.3.2` & Firedancer `flamenco` `c1c84d9`)

- **17 / 17 Real Mainnet Blocks Replay to Exact Consensus Bank Hashes ([docs/mainnet-full-validator-bench.md](docs/mainnet-full-validator-bench.md)):**
  - Replaying captured Solana mainnet slot `482,653,434` (`557` signed txs, `30.75M` charged CU, `2,960` VM calls, `872` inner CPIs) and 16 consecutive mainnet slots `482,658,242..482,658,257` (`9,234` signed txs, `250.14M` charged CU, `29,988` VM calls) with real Alpenglow certificate verification:
    - All four `trjitt` modes (`Quick`, `Compact`, `Lazy`, `Full`) match **all 17 mainnet footer bank hashes** and produce **byte-identical serialized `BlockEffects`** to Firedancer's C interpreter, match Stock Agave JIT on every slot's transaction & account state digest (`1T` and `8T`), and agree **9,791 / 9,791** across Agave and Firedancer on transaction status and exact CU charge.
    - On warm full-block execution of mainnet slot `482,653,434` (`4.000 GHz` Zen 5): **`trjitt full` cuts Agave block execution from `124.66 ms → 67.91 ms` (`1.84×`)**, **`trjitt lazy` runs in `82.09 ms` (`1.52×`) using `9.38 MB` of active code vs. Agave's `236.49 MB` (`25.2×` smaller)**, and **`trjitt quick` cuts Firedancer's in-block VM time from `100.00 ms → 38.36 ms` (`2.61×`, cutting full `fd_solfuzz_block_ctx_exec` runtime `155.85 ms → 93.79 ms`, `1.66×`)**.
- **Up to `3.36×` (`1T`) / `2.56×` (`8T`) Higher Block-Producer TPS on Full `48M`-CU Blocks ([docs/validator-prod-bench.md](docs/validator-prod-bench.md)):**
  - Across `20 × 1,000` mainnet-density `48,000` CU/tx DeFi swap + PDA + Token-2022 `TransferFeeConfig` CPI blocks (`959.2M` CU, 100% identical 576-account state SHA-256 and per-tx CU sequence SHA-256 across all 216 CPU streams and the RX 6750 XT GPU):
    - **`8` Workers:** **Firedancer + `trjitt quick` reaches `177,493 TPS` (`6.07 ms` block `p50` — `2.56×` Stock Firedancer's `69,279 TPS`)**; **Agave `TransactionBatchProcessor` + `trjitt full` reaches `153,937 TPS` (`6.29 ms` block `p50` — `1.94×` Stock Agave's `79,148 TPS`)**.
    - **`1` Worker (`4.000 GHz` Zen 5):** **Firedancer + `trjitt quick` reaches `48,950 TPS` (`3.36×` Stock Firedancer's `14,558 TPS`)**; **Agave + `trjitt full` reaches `32,675 TPS` (`2.06×` Stock Agave's `15,872 TPS`)**.
- **Zero Missed `400 ms` Slots & `2.14×` Lower Retained Memory Across 27 Consecutive Mainnet Slots (`369` Contracts):**
  - On `slots 482,658,242..482,658,268` (`16,539` txs, `55,841` VM runs, `474.93M` VM CU, `105` cold contracts in Slot 1 + `264` arriving live across Slots 2..27):
    - **`TrjittLazy` (`1T` Zen 5):** **`0 / 27` slots `≥ 400 ms`** (Cold Slot 1 = **`348.7 ms`** vs. Stock Agave's `434.6 ms`; warm median **`62.5 ms`** vs. Agave's `77.3 ms`), **`40.51 MB`** active code (vs. Agave `750.0 MB`, `LeanJit` `356.1 MB`, `LeanLazy` `46.7 MB`), and **`617.7 MiB` retained process RSS** (`2.14×` lower than Stock Agave's `1,323.0 MiB` and `103 MiB` below `LeanLazy`'s `720.4 MiB`).
    - **`TrjittCompact` (`16T` auto-threaded):** **`0 / 27` slots `≥ 400 ms`** (`332.7 ms` Cold Slot 1, `297.2 MB` code).
    - **Cold `BPFLoaderUpgradeable::Upgrade` Deploy + First Signed Tx (`LiteSVM 0.18.3`):** On `jupiter_v6.so` (`2.89 MB` v3), **`trjitt-lazy` finishes deploy + verify + JIT + first signed tx commit in `6.50 ms` (`1.63%` of `400 ms` slot — `1.54×` faster than Stock Agave's `9.99 ms`, emitting `8,341 B` vs. `6.66 MB` = `799×` less code)**.

### 3. Pure VM Isolation on Mainnet Slot `482,653,434` (`106` ELFs, `2,960` Calls, `30.66M` CU)

- **Fastest Warm Execution, Fewest Instructions, Fewest Branch Misses, and Smallest Eager & Lazy Code ([docs/mainnet-block-bench.md](docs/mainnet-block-bench.md), [docs/native-memory.md](docs/native-memory.md)):**
  - **`trjitt quick`:** **`282.8M` retired instructions** (`9.22 insn/CU`, `285.6k` branch misses) — **`3.16×` fewer instructions than Stock Agave JIT (`894.3M`)**, **`2.41×` fewer than Firedancer C (`682.6M`)**, and **`14%` fewer than `lean-svm-jit` (`329.1M`)**, delivering **`2.04×` Agave JIT**, **`2.37×` Firedancer C**, and **`1.17×–1.20×` `lean-svm-jit`** throughput on isolated `4.000 GHz` Zen 5 (and dropping to **`28.90 ms`** warm on i9-12900 after XMM window/spill caching).
  - **Smallest Native Code Memory (Both Eager & Lazy):**
    - **`trjitt lazy` (`LEAN_SVM_MODE_ON_THE_FLY`):** **`0 B` upfront · `8.30–9.36 MB` active code** (`38.59 ms` warm, **`28.5 ms`** 16-thread preparation) — beating **`lean-svm-jit lazy` (`10.77 MB`)** and **`Agave JIT` (`235.81 MB`, `25×` larger)**.
    - **`trjitt compact` (`LEAN_SVM_MODE_COMPACT`):** **`92.99 MB` upfront across all 106 ELFs** (`jupiter_v6.so` = **`2.68 MB`**; **`274.6–336.1 ms`** 16-thread batch compile) — beating **`lean-svm-jit eager` (`110.99 MB`)** and **`Agave JIT` (`235.81 MB`)**.

### 4. RDNA 2 GPU Execution (`AMD Radeon RX 6750 XT`, `gfx1031`, 40 CUs / 2,560 Stream Processors)

- **All-On-GPU Persistent Resizable-BAR Block Megakernel ([docs/rdna2-block-megakernel.md](docs/rdna2-block-megakernel.md)):**
  - **`1,024`-tx single block (Ticket-DAG contention + 4-deep `Router → spl_token.so` CPI + Wave32 32-bump Edwards-25519 PDA):** **`2.61 ms` (`391,741 tx/s`)**; **`4,096`-tx dense block:** **`8.86 ms` (`462,540 tx/s`)**; **`32 × 1,024`-tx multi-block catch-up:** **`90.19 ms` (`354.81 blocks/s` — `> 140×` Solana's 2.5 blocks/s live rate)**.
  - **Validator-Aligned 20-Block Producer Streams (`0 / 20,000` mismatches, exact 576-account SHA-256 parity with Agave & Firedancer):**
    - **`W1` (`20 × 1,000` Token + `100 bps` Fee + 2-Hop CPI):** **`2.34 ms` median block = `419,859 TPS`** (full PCIe DMA) / **`409,776 TPS`** (BAR), `1.26 MiB` VRAM.
    - **`W2` (`20 × 1,000` full `48M`-CU AMM + Wave32 Edwards-25519 PDA + Fee CPI = `959.2M` CU):** **`8.05 ms` standalone `48M`-CU block** (`8.41 ms` stream median = **`111,299 TPS` · `5.34 GCU/s` · `111.3 blocks/s`**), `1.36 MiB` VRAM.
    - **Cold `2.89 MB` BAR Program Install + First 1,000-Tx Block:** **`1.20 ms` install + `4.65 ms` block = `5.85 ms` (`1.46%` of `400 ms` slot)**.
- **262,144-Lane Batch SIMT & Direct Lean `sBPF → gfx1031` Machine Code ([docs/rdna2-gpu-bench.md](docs/rdna2-gpu-bench.md)):**
  - `lean_proof_market.so` AOT @ `262,144` lanes: **`91.48 µs` (`2.87B` calls/s, `160 GCU/s`, `481×` CPU)**; `Fee`: **`93.68 µs` (`290.2 GCU/s`, `698×` CPU)**; `Helper`: **`5.44 µs` @ 65k (`12.05B` calls/s)**.
  - Direct Lean `trjitt-emit-direct-rdna2` (`0` Mesa shader compiler in TCB): **`985 / 985` `gfx1031` instructions byte-verified against `llvm-mc-19`**, **`2,621,440` hardware lanes executed with `0` mismatches** (`16.23 GCU/s` AMM quote).

### 5. Five Mainnet DeFi Venues, Simulation, and GPU Quotes

- **Execution ([docs/mainnet-defi-5venue.md](docs/mainnet-defi-5venue.md)):** Pump.fun, PumpSwap, a proprietary AMM, Meteora, and Raydium CLMM with Orca Whirlpool make `2,407` VM calls, `83.1%` of the slot's compute units. `trjitt quick` replays them in **`39.30 ms`** on one `4.000 GHz` Zen 5 core: **`2.03×`** the Agave JIT (`79.70 ms`) and **`2.47×`** Firedancer's interpreter (`97.11 ms`), every call checked against the recording.
  - A fast path in front of the account-region lookup (`emitX64ExtFast`) removed `16.2%` of `quick`'s instructions on the whole slot, and `22%` of `compact`'s and `lazy`'s on the five venues. Time fell less: `2–6%` for `quick`, `6–10%` for `compact` and `lazy`.
  - `trjitt_host_enable_region_mem` lets the library run the four memory syscalls itself. `full` then takes `25.53 ms` and `35.3%` fewer cycles than when the harness applies recorded effects. That is a saving at the host boundary, not a speedup over the Agave row, which did not get the same treatment.
- **Simulation engine ([docs/provider-simulation-engine.md](docs/provider-simulation-engine.md)):** reproduces **`262 / 262`** venue transactions that succeeded on chain, compute units and every account. On one thread it is **`2.7×–6.9×`** faster than stock LiteSVM `0.18.3`, which reproduces `258`. A new slot is derived from the last one: with 100 programs and 100,000 accounts the first quote is ready after `0.56 ms` (`p50`), with 1,000,000 accounts after `2.3 ms`.
- **GPU quotes ([docs/gpu-quote-library.md](docs/gpu-quote-library.md)):** `libtrjitt_gpu_quote` runs 16,384 variations of a call per batch, CPIs included. Host to host on the RX 6750 XT, every receipt checked:

  | Call | Quotes per second |
  | :--- | ---: |
  | PumpSwap swap, 7 CPIs | **`1.78 M`** |
  | Whirlpool swap with a Token-2022 fee, 3 CPIs | **`2.01 M`** |
  | Whirlpool swap, 2 CPIs | **`2.29 M`** |
  | Pump.fun buy, 2 CPIs | **`3.26 M`** |
  | Raydium CPMM, PDA search | **`3.84 M`** |

  An NVIDIA GeForce RTX 3080 returned bit-identical receipts for all `108,224` calls replayed on it.
- **Contention on one pool ([docs/symbolic-pool-fission.md](docs/symbolic-pool-fission.md)):** split execution records how a swap depends on the pool's bytes and keeps only that dependence in order. `65,536` real PumpSwap swaps on one pool, each from its own user, run at **`859,616` per second** on 16 virtual CPUs, `74×` in-order execution on one, with the same outcomes and the same account bytes.
- **In a validator ([emberian/emberdancer](https://github.com/emberian/emberdancer), Firedancer with `trjitt` inside):** 200 consecutive mainnet slots replay in **`2.75 s`**, `4.0×` upstream Firedancer on the same 8 tiles and `10.3×` upstream on one tile, with **`200 / 200`** signed bank hashes. One contested pool reaches `282,000` swaps per second on 8 cores against `4,870` for upstream, which cannot leave one core. Research software; it has not voted on mainnet.
- **Measured by someone else, and repeated:** in Bastian Milan's block race, 128 mainnet blocks on one core, his engine Fang is the fastest. We repeated it on a Zen 5 core with current versions: Fang took `1,626 ms` for the transactions, emberdancer `1,813 ms`, Agave `4.5.1` with `trjitt quick` `4,751 ms` (`4,547 ms` with a small host patch) and Agave alone `7,456 ms`. [Tables and limits](docs/running-block-race.md#results-on-the-blocks-of-the-race), [the first race](EXTERNAL_COLLABORATORS.md#5-contributors-external-benchmarks--acknowledgments).

---

## Architecture Overview

```text
  Raw sBPF v0..v3 ELF64 / .text (+ v0..v2 Registries)            Proof-Producing Bytecode Decompiler (`Trjitt/Decompile/*`)
        │  ElfReloc.loadRelocatedElf + LegacyRegistry                 • Whole-ELF Tarjan SCC `AutoLift` (16,338 blks on Token-2022)
        │  Sbpf.verifyProgramWithConfig (SIMD-0166..0377)             • Higher-order CPS CFs, spatial TLV algebra & CPI contracts
        │  + Zero-lift 1-pass `X64Lazy.scan` (0/106 fallbacks)        • All-paths SPL Token + universal Token-2022 Fee & TLV proofs
        ▼
  ┌────────────────────────────────────────────────────────────────────────────────────────────────────────────────────────┐
  │ 16-Byte Unboxed `PackedIr` (`Trjitt/Ir/*`, `FastByteSlab` @[csimp] unaligned LE loads/stores, 0 boxed `Insn` arrays)   │
  │ • `optimizePackedQuick`: Unboxed 4-table RPO Mealy walker (`copyProp ⊗ affineOrigins ⊗ spillForward ⊗ redFrameElim`)  │
  │   + early flow-slab release (`RC=1` in-place `slots`) + block-local `r10` frame & dual-window RCE                      │
  │ • `optimizePackedFusedFull`: + `DomWindowHoist` + `chainWindowPass` + 2-sweep CSR sparse-worklist DCE + 19 certified   │
  │   `MacroKind`s (`O(1)` bitset `noInteriorLeadersFast`) + `.fusedCmpBranch`                                             │
  └─────────────────────┬──────────────────────────────────────────────┬───────────────────────────────────────────────────┘
                        │ CPU Streamed `Plan ∘ Emit` Transducer        │ GPU Backends (`Trjitt/Gpu/*` + `gpu/*`)
                        │ (`-39.5%` compiler cache misses, auto-MT     │
                        │  `sched_getaffinity` via `ParallelEmit`)     ├──► 1. `SimtMasked`: `subgroupMin(pc)` Wave32/64 SIMT
                        ▼                                              │       + `obend-rdna2` `Decode` & `Waitcnt` audit
  ┌──────────────────────────────────────────────────────────┐         ├──► 2. `Rdna2Emit`: Direct Lean `sBPF → gfx1031` ISA
  │ • x86-64 Zen 5 (`X64Emit*`, `X64Xmm`, `LoopSuperblock`): │         │       compiler + `Rdna2AsyncModel` (`vmcnt`/`lgkmcnt`
  │   - `XMM5/6` clobber spills, `XMM7..12` 6-window victim  │         │       FIFOs & disjoint-lane weak-memory soundness)
  │     cache, `XMM13..15` write-through `Mem2Xmm` mirrors   │         └──► 3. `BlockMegakernel`: Resizable-BAR Ticket-DAG
  │   - `4×` metered loop superblocks + SSE2 `pubkeyEq`      │                 all-on-GPU block executor with 4-deep CPI
  │   - `X64Lazy` (24-blk loop regions, `r10`-alias + window │                 continuation queues, atomic rollback & Wave32
  │     coalescing) & `Compact` (bitmap-delta PC stream)     │                 32-bump SHA-256 / Edwards-25519 PDA search
  │   - `TRJITT_EXT_REGION_GROWABLE` direct-mapping realloc  │
  │ • ARMv8-A (`Arm64Emit*`, `Arm64WholeSim`):               │
  │   - Closed-form word sizing, `LDP`/`STP` pairs, `CBZ`,   │
  │     64-bit `pubkeyEq`, `W^X` + `dc cvau`/`ic ivau` cache │
  │ • 4-Lane Register-Major SIMD VM (`SimdBatch`: 2.29 Ginsn/s) & `5.31 ns` AVX2/NEON `fast_mem.h` leaf syscalls           │
  └──────────────────────────────────────────────────────────┘
```

---

## Deep Dive: Compiler, Runtime, GPU & Proof Engineering

### 1. Zero-Malloc Transducer Fusion, `XMM` Register Expansion & Default Multi-Threading
Lean 4 compiles pure functions with reference-counted in-place mutation (**FBIP**), but idiomatic functional loops silently allocate millions of short-lived heap closures and `MProd` tuples. Every hot pass in `trjitt` is engineered down to flat scalar C loops and audited mechanically across the compiled C IR by [scripts/check_lean_perf.py](scripts/check_lean_perf.py):

- **Scalar Frontend, Zero-Malloc `MachPlan`, and Streamed `Plan ∘ Emit` Transducer (`Trjitt/Sbpf.lean`, `Trjitt/Ir/FusedPipeline.lean`, `Trjitt/Backend/MachPlan.lean`, `Trjitt/Backend/X64Emit.lean`):**
  - Single-load bitpacked sBPF verification and scalar ELF64 relocation cut frontend latency by `55.5%`; unboxed 4-table RPO state packing and structurally recursive scalar `Reach` / `MachPlan` / `DirectEntries` loops eliminate `>1.5M` small-object allocations per compile.
  - Instead of materializing `~110,000` boxed `MachBlockPlan` and `Array MachSlice` objects across an ELF and spilling out of L3 cache, `compileX64FusedWithWorkers` streams x86-64 slices directly from compact 64-bit block headers into emission workers — cutting **106-ELF hardware cache misses by `39.5%` (`66.65M → 40.31M`)** in a benchmark of its own. The shipped compiler plans the whole program first, because the coverage check reads the plan.
- **Zen 5 GPR-to-`XMM` Register File Expansion (`Trjitt/Backend/X64Xmm.lean`, `X64EmitOps.lean`):**
  - With all 16 x86-64 GPRs pinned (`r0..r9`, `rbp = frameTop`, `r15 = cu`, `rdx = win0`, `rcx = win1`, `rsp`, `rax`), `trjitt` recruits otherwise-idle vector registers `xmm5..xmm15` across internal sBPF execution:
    - **`xmm5` / `xmm6`** hold clobbered `win0`/`win1` pointers across `MUL`/`DIV`/variable-shift instructions (`2`-cycle `MOVQ`, `0` Load/Store Queue ports, preserved across `EXT_REGION_COW` callbacks);
    - **`xmm7..xmm12`** form a 6-entry validated account-window victim cache across slices and blocks (replacing 7–12 instruction `roTbl`/`wrTbl` bounds checks with one 5-byte `MOVQ`);
    - **`xmm13..xmm15`** cache write-through 8-byte guest stack spills (`Mem2Xmm`), eliminating store-to-load forwarding stalls on reloaded guest frame slots.
- **`4×` Metered Loop Superblocks, 4-Lane SoA `SimdBatch`, and `5.31 ns` Native Memory Leaf:**
  - `Trjitt/Backend/LoopSuperblock.lean` unrolls hot single-block sBPF loops `4×` behind a private pre-debited loop entry with exact cold OOC deopt parity; `Trjitt/SimdBatch.lean` proves a 4-lane register-major SoA batch sBPF VM (`2.292 Ginsn/s`, `404/404` scalar `Sbpf.runFuel` projections); and `ffi/fast_mem.h` executes `≤ 128 B` `sol_memcpy_` / `sol_memset_` / `sol_memcmp_` in inline assembly (`5.31 ns/call`) without crossing Rust FFI.
- **Zero-Config Automatic Multi-Threading (`ffi/lean_svm_jit_cabi.c`, `Trjitt/Backend/ParallelEmit.lean`, `CAbiExports.lean`):**
  - `cabi_init_lean_runtime_once` auto-initializes Lean's task manager and queries `sched_getaffinity` (`TRJITT_THREADS` optional override): 1-CPU pinned benchmarks automatically take the zero-task serial path, while multi-core hosts automatically parallelize both **intra-contract** block planning (texts of `2,048` slots and more; `Compact` also emits in parallel) and **multi-ELF batch** compilation (`lean_svm_jit_compile_batch_with_mode`, Longest-Processing-Time-first `pthread` work-stealing for `Compact`/`Lazy` and adaptive `batchPerItemWorkers` avoiding nested `P × P` oversubscription), for `Quick` and `Full` proved byte-identical to single-thread compilation (`imageFor_eq`, `compileBatch_ordered`). Hot code is emitted by one thread: splitting it was about as fast, and is tested and not proved to write the same bytes.

### 2. Five x86-64 Compilation Policies (`Full`, `Quick`, `Tiered`, `Compact`, `Lazy`)
Select per handle via `lean_svm_jit_compile_program_with_mode` / `lean_svm_jit_compile_batch_with_mode` or globally via `TRJITT_OPT_PRESET=full|quick|tiered|compact|lazy` in `solana-sbpf`:

| Mode | Upfront Work | Native Code (`106` Slot ELFs) | Best Use Case |
| :--- | :--- | :---: | :--- |
| **`lazy`** (`on_the_fly`) | Raw 1-pass `v0..v3` operand & leader scan (`0` IR slot bytes, `0` native bytes) | **`0 B` → `8.30–9.36 MB`** active | Live online validators & cold deploys (`0/27` slots `≥ 400 ms` even on 1 core; `6.50 ms` cold `jupiter_v6.so` deploy + 1st tx) |
| **`compact`** | Multi-threaded linear block emission + 64-PC bitmap/byte-delta `callx` stream | **`92.99 MB`** | Dense eager caching under `100 MB` (`0/27` slots `≥ 400 ms` at `16T`, `2.55×` Stock Firedancer on `48M`-CU blocks) |
| **`quick`** | Single RPO Mealy pass + frame/window lowering + XMM cache + 1-pass `rel32` | **`187.02 MB`** | Maximum warm throughput with fast multi-core precompile (`177,493 TPS` in `8T` Firedancer, `2.61×` VM speedup on slot `482,653,434`) |
| **`full`** | + `DomWindowHoist` + 2-sweep CSR DCE + 19 `MacroKind`s + `4×` loops + `rel8` relaxation | **`248.34 MB`** | Pinned hot core contracts (`67.91 ms` = `1.84×` Stock Agave on full mainnet block `482,653,434`; `153,937 TPS` in `8T` Agave) |
| **`tiered`** | Starts `lazy`; promotes in the background to `quick` at `TRJITT_TIER1_CALLS` (default `2`) and `full` at `TRJITT_TIER2_CALLS` (default `64`), then drains/unmaps superseded RX pages | `0 B` → up to `248.34 MB` | Long-lived RPC / simulation workers with stable hot sets |

In `Trjitt/Backend/X64Lazy.lean`, **`lazy`** compiles 24-block loop-prioritized intraprocedural regions on demand under thread-safe W^X page publication (`0` locks held during guest execution or host callbacks), linking direct `rel32` branches to already-published fragments, tracking intra-block `r10` frame aliases into 1-instruction `[rbp + disp]` accesses, and coalescing consecutive same-base account accesses with exact single-step OOC/COW fault fallback.

### 3. RDNA 2 (`gfx1031`) GPU Architecture & All-On-GPU Block Megakernel

`trjitt` implements three complementary GPU execution layers on AMD RDNA 2 (`RX 6750 XT`, 40 CUs, Wave32/Wave64):

1. **Scalar-Uniform Minimum-PC SIMT Reconvergence (`Trjitt/Gpu/SimtMasked.lean`, [docs/rdna2-gpu-bench.md](docs/rdna2-gpu-bench.md)):**
   - Naive GPU bytecode interpreters diverge catastrophically at branches. `SimtMasked` elects `pc_cur = subgroupMin(pc)` into scalar unit registers (`SGPR`s), fetches the instruction word once via scalar memory (`SMEM` `s_buffer_load_dwordx2`), masks `EXEC` to lanes at `pc_cur`, and proves termination & lockstep refinement to `N` independent `Sbpf.runFuel` executions across acyclic and monotone loop schedules.
   - `obend-rdna2` disassembles the actual emitted `RADV` `gfx1031` ISA dumps (`9,977` instructions matched against `llvm-mc-19`) and runs static `Waitcnt` abstract interpretation (`22 / 22` planted `--nop` wait-counter removals rejected).
2. **Direct Verified Lean `sBPF → gfx1031` Machine-Code Compiler (`Trjitt/Gpu/Rdna2Emit.lean`, `Rdna2AsyncModel.lean`, `Rdna2Certify.lean`):**
   - To evict `glslc`, SPIR-V, Mesa NIR, and Mesa ACO from the compiler TCB on supported acyclic sBPF v3 programs, `trjitt-emit-direct-rdna2` lowers sBPF directly to raw `gfx1031` dwords in Lean (`2×32-bit` VGPR limbs with `v_add_co_u32` / `v_add_co_ci_u32` carry chains, Wave64 `EXEC` save-and-mask diamonds, OOB-guarded `buffer_load`/`buffer_store` descriptors, and explicit `s_waitcnt vmcnt(0) lgkmcnt(0)` barriers).
   - `Rdna2AsyncModel.lean` (`3,658` LoC) lifts `Obend`'s synchronous dword semantics to **asynchronous per-counter `vmcnt`/`lgkmcnt`/`vscnt` in-flight FIFOs** and **multi-wave weak memory**, proving `waitcnt_clean_async_refines_sync` and `compileSbpfToRdna2_sound`.
3. **All-On-GPU Persistent Resizable-BAR Block Megakernel (`Trjitt/Gpu/BlockMegakernel.lean`, `gpu/megakernel/`, [docs/rdna2-block-megakernel.md](docs/rdna2-block-megakernel.md)):**
   - Processes entire Dependent-Transaction Solana blocks in **one `vkQueueSubmit`** without bouncing to the host CPU on CPIs or account locks:
     - **Compact RAW/WAR/WAW Ticket-DAG Scheduler:** Host or producer streams `68–80 B/tx` wire records into `12 GiB` `DEVICE_LOCAL | HOST_VISIBLE` Resizable-BAR VRAM; transactions acquire per-account read/write tickets enforcing exact sequential consensus serializability (`megakernel_eq_seq_consensus` & `drain` mechanized in `BlockMegakernel.lean`).
     - **In-Shader Multi-Depth CPI & Atomic Rollback:** `sol_invoke_signed_c` (`Router → spl_token.so` / Token-2022 fee settlement) pushes a continuation frame onto per-wave state and stages writes in private transactional scratch, discarding hop-1 mutations automatically if hop-2 fails while retaining the fee-payer lamport debit.
     - **Wave32 Parallel Edwards-25519 PDA Derivation (`gpu/megakernel/pda.glsl`):** When a transaction invokes `sol_try_find_program_address`, all 32 lanes of a Wave32 evaluate bumps `255, 254, …, 224` **simultaneously** (in-register SHA-256 + `GF(2^{255}-19)` `y^2 → x^2` Legendre/Euler `p ≡ 5 mod 8` curve decompression check) and pick the highest off-curve bump via `subgroupBallot` + `subgroupBallotFindLSB` in one pass.

### 4. Whole-ELF Proof-Producing Bytecode Decompiler & Real Token-2022 Semantics (`Trjitt/Decompile/*`)
Rather than trusting hand-written token/CPI mocks that diverge from deployed Solana bytecode:
- **`AutoLift.lean` + `HigherOrderCF.lean` + `TlvAlgebra.lean` + `StepIndexedCpi.lean`:** Partition whole sBPF v0..v3 ELFs into Tarjan SCCs (`16,338` blocks, `284` cyclic SCCs, and `476` procedure summaries on deployed `spl_token_2022.so`) and lift machine code into higher-order CPS characteristic formulas.
- **`TransferPaths.lean` & `Token2022FullSpec.lean`:** Prove **every execution path** (success and every exact error code) of mainnet `spl_token.so` `Transfer` (`tag 3`) and `TransferChecked` (`tag 12`), plus **universally quantified `Sbpf.runFuel` theorems** over deployed mainnet `spl_token_2022.so` covering `≥ 170 B` `ImmutableOwner` ATAs, inductive `54n + 37`-step benign-prefix TLV extension scans, and exact 128-bit `__multi3` ceiling-division `TransferFeeConfig` (`∀ amt, rate ≤ 10,000 bps, cap`).

---

## Comprehensive Benchmarks

### 1. Real Mainnet Block Execution Inside Agave & Firedancer (`slot 482,653,434` & `slots 482,658,242..482,658,257`)

Full methodology and reproduction scripts: [docs/mainnet-full-validator-bench.md](docs/mainnet-full-validator-bench.md) (`scripts/solcap-block-bench/`). Every row executes the complete mainnet block (`557` signed txs, `456` ok / `101` failed, `30,752,086` charged CU, `2,960` VM calls) on an isolated `4.000 GHz` Zen 5 core (`Ryzen AI 9 HX PRO 370`, Linux `7.0.0-48`), matching all 17 Alpenglow consensus bank hashes and all 9,791 cross-engine transaction outcomes:

| Validator Runtime | Engine | Full-Block Warm Median (ms) | In-Block Runtime / VM Time (ms) | Speedup vs. Stock | Active Native Code (MB) | Parity Check |
| :--- | :--- | :---: | :---: | :---: | :---: | :--- |
| **Agave `4.3.2` (`LiteSVM 0.18.3`)** | Stock Agave JIT | `124.66` | `124.66` (block exec) | `1.00×` | `236.49` | Baseline |
| **Agave `4.3.2` (`LiteSVM 0.18.3`)** | **`trjitt full`** | **`67.91`** | **`67.91`** | **`1.84×`** | `248.35` | Exact tx + account digest |
| **Agave `4.3.2` (`LiteSVM 0.18.3`)** | **`trjitt quick`** | **`69.50`** | **`69.50`** | **`1.79×`** | `187.03` | Exact tx + account digest |
| **Agave `4.3.2` (`LiteSVM 0.18.3`)** | **`trjitt compact`** | **`76.73`** | **`76.73`** | **`1.62×`** | **`93.01`** | Exact tx + account digest |
| **Agave `4.3.2` (`LiteSVM 0.18.3`)** | **`trjitt lazy`** | **`82.09`** | **`82.09`** | **`1.52×`** | **`9.38` (`25.2×` smaller)** | Exact tx + account digest |
| **Firedancer `c1c84d9` (`sol_compat`)** | Stock `fd_vm` C | `226.25` (API) | `155.85` (block) / `100.00` (VM) | `1.00×` | `0.00` (interp) | 17/17 Alpenglow bank hashes |
| **Firedancer `c1c84d9` (`sol_compat`)** | **`trjitt quick`** | **`164.34`** (API) | **`93.79` (`1.66×`) / `38.36` (`2.61×` VM)** | **`1.38×` API / `2.61×` VM** | `187.02` | Byte-identical `BlockEffects` |
| **Firedancer `c1c84d9` (`sol_compat`)** | **`trjitt full`** | **`166.31`** (API) | **`95.91` (`1.62×`) / `39.94` (`2.50×` VM)** | **`1.36×` API / `2.50×` VM** | `248.34` | Byte-identical `BlockEffects` |
| **Firedancer `c1c84d9` (`sol_compat`)** | **`trjitt compact`** | **`174.24`** (API) | **`104.26` (`1.49×`) / `48.70` (`2.05×` VM)** | **`1.30×` API / `2.05×` VM** | **`93.00`** | Byte-identical `BlockEffects` |
| **Firedancer `c1c84d9` (`sol_compat`)** | **`trjitt lazy`** | **`177.21`** (API) | **`106.89` (`1.46×`) / `51.29` (`1.95×` VM)** | **`1.28×` API / `1.95×` VM** | **`9.37`** | Byte-identical `BlockEffects` |

### 2. Block-Producer Throughput (`W2` Full `48M`-CU Blocks, `20 × 1,000` Txs = `959.2M` CU) — CPU & RX 6750 XT GPU

Full methodology and `W1` payment tables: [docs/validator-prod-bench.md](docs/validator-prod-bench.md) and [docs/rdna2-block-megakernel.md](docs/rdna2-block-megakernel.md). All rows produce the exact 576-account post-state digest `c0744ae486257ec06f0cbe6e3abf42091d43d9b971564a01420052ba2a2f2097` (`2,707,031` withheld Token-2022 fee units):

| Execution Engine & Hardware | Workers | 20-Block Wall (ms) | Block `p50` (ms) | Block `p95` (ms) | Sustained TPS | vs. Stock Runtime |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: |
| **Agave `TransactionBatchProcessor` (Stock JIT)** | `1T` (`4.0 GHz` Zen 5) | `1,260.06` | `62.98` | `63.19` | `15,872` | `1.00×` |
| **Agave `TransactionBatchProcessor` + `trjitt full` (`quick`)** | `1T` (`4.0 GHz` Zen 5) | **`612.09`** (`617.25`) | **`30.58`** | **`30.77`** | **`32,675`** (`32,402`) | **`2.06×`** |
| **Firedancer `fd_runtime` (Stock `fd_vm` C)** | `1T` (`4.0 GHz` Zen 5) | `1,373.86` | `68.84` | `69.36` | `14,558` | `1.00×` |
| **Firedancer `fd_runtime` + `trjitt quick` (`compact`)** | `1T` (`4.0 GHz` Zen 5) | **`408.58`** (`539.51`) | **`20.38`** | **`21.57`** | **`48,950`** (`37,071`) | **`3.36×`** (`2.55×`) |
| **Agave `TransactionBatchProcessor` (Stock JIT)** | `8T` (`CPUs 4–11`) | `252.69` | `11.32` | `18.55` | `79,148` | `1.00×` |
| **Agave `TransactionBatchProcessor` + `trjitt full` (`quick`)** | `8T` (`CPUs 4–11`) | **`129.92`** (`134.26`) | **`6.29`** | **`7.70`** | **`153,937`** (`148,964`) | **`1.94×`** (`1.88×`) |
| **Firedancer `fd_runtime` (Stock `fd_vm` C)** | `8T` (`CPUs 4–11`) | `288.69` | `14.53` | `17.61` | `69,279` | `1.00×` |
| **Firedancer `fd_runtime` + `trjitt quick` (`compact`)** | `8T` (`CPUs 4–11`) | **`112.68`** (`133.01`) | **`6.07`** | **`6.54`** | **`177,493`** (`150,360`) | **`2.56×`** (`2.17×`) |
| **RDNA 2 RX 6750 XT GPU Megakernel (DMA / BAR)¹** | `40 CUs` (`120 × Wave32`) | **`179.70` / `182.86`** | **`8.60` / `8.41`** | **`11.08` / `11.48`** | **`111,299` / `109,376`** (`5.34 GCU/s`) | `1.61×` vs. C ref (`8.05 ms` 1-blk) |

¹ *The GPU Megakernel executes decoded wire records in VRAM (`1.36 MiB` VRAM, `78.8 MiB` host `VmHWM`) with specialized GLSL AMM/Token-2022/Wave32-PDA kernels + interpreted SPL Router CPI, whereas the CPU Agave & Firedancer rows execute full unmodified sBPF ELFs and bank transaction wrappers.*

### 3. Streaming 27-Slot Consecutive Mainnet Chain (`slots 482,658,242..482,658,268`, `369` Unique Contracts)

`16,539` mainnet txs, `55,841` VM calls, `474.93M` VM CU, persistent `ProgramCache` compiling newly arriving contracts live per slot ([docs/validator-prod-bench.md](docs/validator-prod-bench.md)):

| Engine | Config | Cold Slot 1 (ms) | Slots 2..27 `p50` (ms) | Slots `≥ 400 ms` | Σ Compile (ms) | Σ Pure Exec (ms) | Σ Total (ms) | Active Code (MB) | Retained RSS (MiB) |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| **`TrjittLazy`** | `1T` (`4.0 GHz`) | **`348.68`** | `62.55` | **`0 / 27`** | `377.35` | `1,841.79` | **`2,219.14`** | **`40.51`** | **`617.68`** |
| **Stock Agave JIT** | `1T` (`4.0 GHz`) | `434.58` | `77.31` | `1 / 27` | `1,187.38` | `1,476.30` | `2,663.68` | `749.95` | `1,323.00` |
| **`LeanJit` (eager)** | `1T` (`4.0 GHz`) | `437.08` | `49.71` | `1 / 27` | `1,248.66` | `740.02` | `1,988.68` | `356.13` | `1,043.68` |
| **`LeanLazy` (lazy)** | `1T` (`4.0 GHz`) | `190.74` | `40.05` | `0 / 27` | `369.56` | `969.66` | `1,339.21` | `46.71` | `720.36` |
| **Firedancer `fd_vm` C** | `1T` (`4.0 GHz`) | `88.92` | `49.96` | `0 / 27` | `172.93` | `1,454.57` | `1,627.50` | `0.00` | `301.28` |
| **`TrjittQuick` (pure exec #1)** | `1T` (`4.0 GHz`) | `6,473.94` | `360.09` | `12 / 27` | `19,382.39` | **`604.48` (`2.44×` Agave)** | `19,986.87` | `601.12` | `843.91` |
| **`TrjittFull`** | `1T` (`4.0 GHz`) | `12,168.71` | `693.53` | `19 / 27` | `36,275.40` | **`617.58` (`2.39×` Agave)** | `36,892.98` | `796.58` | `1,049.23` |
| **`TrjittLazy` (auto-MT)** | `16T` (`CPUs 4–11,16–23`) | **`335.71`** | `78.63` | **`0 / 27`** | **`189.33`** | `2,484.14` | **`2,673.47`** | **`40.51`** | **`684.11`** |
| **`TrjittCompact` (auto-MT)** | `16T` (`CPUs 4–11,16–23`) | **`332.68`** | `100.77` | **`0 / 27`** | `2,078.72` | `1,032.08` | **`3,110.80`** | **`297.19`** | `1,105.34` |
| **Stock Agave JIT** | `16T` (`CPUs 4–11,16–23`) | `530.00` | `103.96` | `1 / 27` | `1,449.01` | `1,996.14` | `3,445.15` | `748.12` | `1,321.16` |

### 4. Single-Slot VM Isolation, PMU Counters & Multi-Core Batch Compilation (`slot 482,653,434`, `106` ELFs)

Isolated single-core `4.000 GHz` Zen 5 warm replay ([docs/mainnet-block-bench.md](docs/mainnet-block-bench.md)) plus post-`6ae5f6a` memory/multi-core compilation ([docs/native-memory.md](docs/native-memory.md)):

| Engine | Zen 5 `4.0 GHz` Warm Median | Retired Instructions / Block | Cycles / CU | Branch Misses | Active Native Code | 16-Core Batch Compile (`106` ELFs) |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: |
| **`trjitt quick`** | **`49.22 ms`** (`28.90 ms` i9-12900) | **`282,765,230`** (`9.22 / CU`) | **`6.44`** | **`285,584`** | `187.02 MB` | **`1,259.6 ms`** (`5.19×` vs. `1T`) |
| **`trjitt full`** | **`51.61 ms`** (`29.40 ms` i9-12900) | **`297,363,663`** (`9.70 / CU`) | **`6.76`** | `321,939` | `248.34 MB` | **`1,961.8 ms`** (`5.57×` vs. `1T`) |
| **`trjitt compact`** | — (`39.08 ms` i9-12900) | — | — | — | **`92.99 MB` (#1 Eager)** | **`274.6–336.1 ms`** (`6.18×` vs. `1T`) |
| **`trjitt lazy`** | — (`38.59 ms` i9-12900) | — | — | — | **`9.36 MB` (#1 Overall)** | **`28.5–65.7 ms`** (`0 B` upfront) |
| `lean-svm-jit` (lazy / eager) | `57.52 ms` / `59.01 ms` | `329.09M` / `330.12M` | `7.53` / `7.73` | `777.9k` / `799.2k` | `10.77 MB` / `110.99 MB` | `114.6 ms` / `388.7 ms` (`1T`) |
| Stock Agave x86-64 JIT | `100.60 ms` | `894,281,854` (`29.16 / CU`) | `13.18` | `1,675,819` | `235.81 MB` | `373.6 ms` (`1T`) |
| Firedancer `fd_vm` C | `116.53 ms` | `682,596,187` (`22.26 / CU`) | `15.27` | `5,942,101` | `0 MB` (interp) | `51.4 ms` (`1T` verify) |
| Agave Rust Interpreter | `191.25 ms` | `2,329,413,671` (`75.97 / CU`) | `25.07` | `7,408,248` | `0 MB` (interp) | — |
| *Same-slot profiled `Clang -O3` oracle* | *`43.76 ms`* | *`208,327,334` (`6.79 / CU`)* | *`5.72`* | *`350,442`* | *`16.33 MB` (profiled paths)* | *(offline)* |

---

## Proof Architecture, Automated `.olean` Audit & Honest Proof Boundary

### 1. Whole-Environment Kernel Audit (`lake exe trjitt-check-env`)
Rather than relying solely on per-theorem tags that an edit could forget, [`Trjitt/EnvAudit.lean`](Trjitt/EnvAudit.lean) loads the compiled `.olean` environment and checks every declaration. The last audit of a complete build, at `f8577ce`, covered **`458` `Trjitt` modules, `94,678` declarations, `64,369` theorems and `25,658` safe definitions**. The tree has since grown to `657` Lean files under `Trjitt/`; the newer files have not been through a complete audit yet. `scripts/check_no_sins.py` reports `0` over all of them (no `sorry`, `bv_decide`, `native_decide` or `ofReduceBool`). The audit checks:
1. **Strict 3-Axiom Cone (`axiom.illegal`):** Every declaration's transitive `Lean.collectAxioms` cone lies inside `[propext, Classical.choice, Quot.sound]` (`0 sorryAx`, `0 Lean.ofReduceBool`, `0` custom axioms).
2. **Opaque Loop & Partial Barriers (`proof.opaque_loop_in_spec`):** Rejects public `*_sound`, `*_spec`, and `*_e2e` theorem statements referencing `partial` functions or `Lean.Loop.forIn` barriers.
3. **Vacuity & Unused-Premise Gates (`spec.vacuous_trivial`, `spec.unused`, `spec.uninhabited_class`):** Flags `False` or conclusion-repeating premises, unused propositional hypotheses (`0` warnings), and typeclass binders lacking global instances (`26` open markers at `f8577ce`, `21` of them for `VerifiedTarget`; see below).

### 2. Custom Pure-Kernel Tactic Stack (`Trjitt/Tactics/*`)
Because `scripts/check_no_sins.py` forbids `bv_decide` and `native_decide` (`Lean.ofReduceBool`), fixed-width machine proofs use kernel-checked symbolic tactics:
- **`BvArith.lean`, `BvFlags.lean` (`trjitt_bv_norm`, `trjitt_bv_arith`, `trjitt_bv_progress`, `trjitt_bv_flags`):** Normalizes `8/16/32/64/128`-bit `BitVec`/`UInt*`/`Int*` arithmetic to `toNat` atoms, turns disjoint bit fields (`|||`, `^^^`, shifted masks) into sums and quotients, splits wraparound, and reduces ARMv8 `NZCV` `ConditionHolds` and x86-64 `ZellicX86` `Rflags` to linear `omega` obligations (`0` `ofReduceBool`). `trjitt_bv_norm` stops at the normal form; the closers report the normalized residue when `omega` cannot finish.
- **`FrameSpec.lean`, `LnsymSim.lean`, `ZellicX86Sim.lean`:** `ZoneMap` / `CodeSliceAt` separation framing and symbolic multi-step decode/execution over unmodified `LNSym` and `ZellicX86` across all undefined-flag `QuietOracle` streams.
- **`StepWp.lean`:** `Fin 11` register reflection, bitmask-disjointness algebra, and the `Arm64Wp` / `X64Wp` weakest-precondition combinators.

### 3. What Is Mechanized Today vs. Open Proof Targets

**Mechanized**

1. **Loader and verifier.** `Sbpf.verifyProgramWithConfig` (`v0..v3`, `LegacyRegistry`) and the relocating ELF loader. `ElfReloc` applies three rules of Agave's and Firedancer's loaders it used to miss (function symbols outside `.text`, `R_BPF_64_RELATIVE` over a zero immediate, header and section checks), with a theorem for each refusal ([`ElfRelocLoaderProofs`](Trjitt/ElfRelocLoaderProofs.lean)). Parity with the runtime itself is tested: of `18,000` mutated files, `solana-sbpf` refused `4,086` under these rules and the loader accepted none of them.
2. **Optimizers.** `FastFrontend` → `PackedIr` equivalence, `optimizePackedQuick` and `optimizePackedFusedFull` with all 19 `MacroKind`s, for every program; the zero-malloc `@[csimp]` loops; and [`FrameBounds`](Trjitt/Ir/FrameBounds.lean), by which every unchecked frame access of a fixed-frame program stays in its stack.
3. **Parallel planning and batches.** `buildMachPlanWithWorkers_eq`, `imageFor_eq` and `compileBatch_ordered` give the bytes of sequential compilation. Hot code emitted by several threads (`Compact` only) is tested against the serial order; `ParallelEmit.parallel_blocks` proves the assembly of the ranges, not the branch widths and labels chosen in them.
4. **x86-64 images over `ZellicX86`.** Whole programs with internal calls, `callx`, syscalls, faults, underfunded blocks and failed window checks on the cold stepper or in a native copy, guarded and shared window checks, and windows and spills kept in vector registers, for the programs described in [the first section](#1-whole-compiled-programs-proved-on-the-x86-64-and-armv8-a-models). [`X64Safe.target`](Trjitt/Backend/X64Inst.lean) is the `VerifiedTarget` instance: for every program in the contract, `compileSafe` gives an image that simulates it, underfunded blocks included. It is what the C library calls.
5. **ARM64 images over `LNSym`.** Whole programs with calls, `callx`, syscalls, faults, arithmetic macros and constant division, underfunded blocks and failed window checks on the shared cold stepper, window checks with the resolver for mapped accounts, and adjacent accesses in one `ldp` or `stp`, with final memory.
6. **`Lazy` runtime parts.** Scan soundness, block lowering, `rel32` linking, helper offsets (`runtime_stage_offsets`), coalesced probes (`scanRun_covers_all`) and the probe contract of the linked image (`runtime_run_contract`).
7. **8-lane AVX-512 selection.** `native_run_sound`: any sequence of native blocks takes each lane along its own `Sbpf.runFuel` trace, memory, opmasks and metering included. It is about the selected operations. [`Avx512CodecSound`](Trjitt/Avx512CodecSound.lean) decodes the `EVEX` and opmask bytes: `decode_encode` and `decodeStream_encodeStream` recover every encodable instruction, and every sequence of them, from the encoder's bytes, and [`Avx512EmitSound`](Trjitt/Avx512EmitSound.lean) shows that what the emitter appends for ALU and arena operations (byte swaps excepted) decodes to the selected ones. What the processor does with those instructions, the scalar code between them and the runtime are not covered.
8. **Partial evaluation and static analysis.** Residual programs and contract summaries, with paths merged where they meet (`joinState_sound`).
9. **Split execution.** `50` axiom-gated theorems in `Trjitt/Decompile/PoolFission*.lean`: the three-phase executor returns the bank and outcomes of sequential execution, for any batch, plus two counterexamples that show which checks it needs. They are about the model; the C engine in `sim/` is tested against in-order execution. [`PoolFissionClmm`](Trjitt/PoolFissionClmm.lean) adds concentrated-liquidity pools (`clmm_split_batch_sound`): a reducer that moves the Q64.64 price once per swap and hands over at an initialized tick gives every account byte and outcome of the full tick walk. Its arithmetic is transcribed from the venue's source, not lifted from an image.
10. **GPU and decompiler.** `SimtMasked`, `BlockMegakernel`, `Rdna2AsyncModel` with `compileSbpfToRdna2_sound`, all paths of SPL Token `Transfer` and `TransferChecked`, and the universal Token-2022 fee and TLV theorems.

**Open**

1. **No global `VerifiedTarget` instance on ARM64**, and `EndToEnd.lean` takes the instance as a parameter. The contract states what compiled code relies on, and [`X64ContractGaps`](Trjitt/Backend/X64ContractGaps.lean) has a witness for each clause: handlers that change `r10` while halting, programs whose `callx` returns to no block start, and a call depth of zero are outside it. The verifier and both optimizer pipelines establish the clauses on programs.
2. **A theorem that the checks accept what the optimizers write.** Then no block would have to be written out and nothing checked at run time. Still rejected on x86-64: a load through the region lookup and a division by a register behind a window check, and a program with window checks of its own that compares one key in two adjacent blocks.
3. **ARM64, `Full`:** `170` of SPL Token's `3,644` blocks are compiled with their memory operations written out. `115` hand their windows to the next block, `43` hold a paired-load macro behind a window check, and `12` replay a slice in a native copy instead of on the shared stepper.
4. **Some loop superblocks**, at machine level. On x86-64 plain loops are proved, loops behind window guards and two-block loops are not. On AArch64 none are.
5. **`Lazy`, `Compact` and the 8-lane JIT, end to end.** Tested against the interpreter and mainnet recordings; no whole-program theorem.
6. **Trusted, not proved:** the C runtime (`ffi/*.c`, W^X pages, threads, syscall trampolines), the simulation and split-execution engines in `sim/` (the tapes they record for kept paths are certified one at a time where the path has no inner calls, [`FissionTapeSound`](Trjitt/Decompile/FissionTapeSound.lean)), the Rust adapters, Mesa and the GPU drivers, and the GLSL in `gpu/`. The host contracts in Lean are shown to be satisfiable by model hosts, not by the C code.

---

## Build, Audit & Quickstart

Requires Lean **`v4.37.0-rc2`** (`elan` selects `leanprover/lean4:v4.37.0-rc2` automatically via `lean-toolchain`):

```bash
# 1. Build the verified Lean library, drop-in C-ABI shared library, CLI, audit & direct RDNA2 emitter:
lake build Trjitt libleansvm_jit trjitt trjitt-check-env trjitt-emit-direct-rdna2

# 2. Run purity, C-IR FBIP performance, and compiled .olean environment audits:
python3 scripts/check_no_sins.py
python3 scripts/check_lean_perf.py
.lake/build/bin/trjitt-check-env Trjitt.Backend.Arm64WholeSim Trjitt.Gpu.Rdna2Emit Trjitt.CAbiExports

# 3. Co-simulate formal LNSym (ARMv8-A) & ZellicX86 (x86-64) specs against live silicon + 5,012 DiffFuzz runs:
.lake/build/bin/trjitt test-semantics
.lake/build/bin/trjitt fuzz 5000

# 4. Fetch the pinned mainnet ELF corpus and benchmark Quick / Full compilation & differential execution:
python3 scripts/fetch_mainnet_corpus.py
.lake/build/bin/trjitt bench-mainnet corpus/mainnet --exec --quick
.lake/build/bin/trjitt bench-mainnet corpus/mainnet --exec --full

# 5. Run inside solana-sbpf (select preset via TRJITT_OPT_PRESET=full|quick|tiered|compact|lazy):
SBPF_JIT_BACKEND=trjitt TRJITT_OPT_PRESET=lazy TRJITT_LIB="$PWD/.lake/build/lib/libleansvm_jit.so" \
  cargo test --release --features "jit trjitt-jit" --lib --test execution
SBPF_JIT_BACKEND=trjitt-sem TRJITT_LIB="$PWD/.lake/build/lib/libleansvm_jit.so" \
  cargo test --release --features "jit trjitt-jit" --test execution

# 6. Run RDNA 2 GPU suites (Linux Vulkan 1.3 / Mesa RADV gfx1031):
REPS=11 gpu/build_and_bench.sh
python3 gpu/run_direct_rdna2.py
gpu/megakernel/build_and_bench.sh --prod-suite
```

## License

Apache-2.0 (`LICENSE`, `NOTICE`). Vendored `leanprover/LNSym` (`Arm/`, `Specs/`, `Tactics/`) and `Zellic/x86-formal-verification-research` (`ZellicX86/`) retain their upstream Apache-2.0 notices.
