# `trjitt` as a Drop-In Solana Performance Multiplier

`trjitt` packages a Lean 4 verified optimizing sBPF (`v0..v3`) compiler and W^X native runtime behind a single self-contained shared library (`libleansvm_jit.{so,dylib}`, `dlopen`-ready with embedded runtime initialization and automatic `sched_getaffinity` worker-pool sizing).

Without changing guest Solana programs, consensus rules, account formats, or host syscall/CPI implementations, dropping `libleansvm_jit` into **Agave** (`solana-sbpf` / `solana-program-runtime` / `LiteSVM`) or **Firedancer** (`flamenco` `fd_vm_exec_notrace`) multiplies VM execution throughput by **`1.8×–3.4×`**, cuts retained program-cache code memory by **`2.5×–25×`**, and keeps cold on-chain smart-contract deployments well inside Solana's `400 ms` slot budget.

---

## 1. Where the Multiplier Lands (Measured Across Real Mainnet & Full-Load Workloads)

Every row below runs unmodified host syscalls, CPIs, and state-commit logic with **100% bit-exact state, CU, and bank-hash parity** against the stock runtime:

| Host & Workload | Stock Baseline | With Drop-In `trjitt` | Multiplier / Saving | Verification Gate |
| :--- | :--- | :--- | :--- | :--- |
| **Firedancer `c1c84d9` — In-Block VM Time** (`slot 482,653,434`, `557` mainnet txs, `2,960` calls) | `100.00 ms` (`fd_vm` C interp) | **`38.36 ms`** (`trjitt quick`) | **`2.61×` faster VM** (`1.66×` full block runtime: `155.85 → 93.79 ms`) | **17 / 17** Alpenglow footer bank hashes & byte-identical `BlockEffects` ([report](mainnet-full-validator-bench.md)) |
| **Agave `4.3.2` — Full Mainnet Block Execution** (`slot 482,653,434`, `30.75M` charged CU) | `124.66 ms` · `236.49 MB` code | **`67.91 ms`** (`full`) · **`69.50 ms`** (`quick`) · **`82.09 ms` @ `9.38 MB`** (`lazy`) | **`1.84×` faster block** (`full`) or **`1.52×` faster @ `25.2×` less code** (`lazy`) | **9,791 / 9,791** cross-engine tx status & CU parity ([report](mainnet-full-validator-bench.md)) |
| **Firedancer `fd_runtime` — `48M`-CU DeFi Blocks** (`20 × 1,000` txs = `959.2M` CU, AMM + PDA + Token-2022 CPI) | `14,558 TPS` (`1T`) · `69,279 TPS` (`8T`, `14.53 ms` `p50`) | **`48,950 TPS`** (`1T`) · **`177,493 TPS`** (`8T`, **`6.07 ms` `p50`**) (`quick`) | **`3.36×` (`1T`) · `2.56×` (`8T`)** | Exact 576-account SHA-256 `c0744ae4...` & 20k CU-stream SHA-256 ([report](validator-prod-bench.md)) |
| **Agave `TransactionBatchProcessor` — `48M`-CU DeFi Blocks** (`20 × 1,000` txs = `959.2M` CU) | `15,872 TPS` (`1T`) · `79,148 TPS` (`8T`, `11.32 ms` `p50`) | **`32,675 TPS`** (`1T`) · **`153,937 TPS`** (`8T`, **`6.29 ms` `p50`**) (`full`) | **`2.06×` (`1T`) · `1.94×` (`8T`)** | Exact 576-account SHA-256 `c0744ae4...` & 20k CU-stream SHA-256 ([report](validator-prod-bench.md)) |
| **27-Slot Consecutive Mainnet Stream** (`slots 482,658,242..268`, `369` contracts, `55,841` calls) | Stock Agave: `434.6 ms` cold Slot 1 (`1` missed slot), `750.0 MB` code, `1,323.0 MiB` retained RSS | **`TrjittLazy` (`1T`):** **`348.7 ms`** cold Slot 1 (**`0 / 27`** missed), **`40.5 MB`** code, **`617.7 MiB`** RSS; **`TrjittQuick`:** **`604.5 ms`** pure exec (vs. `1,476.3 ms`) | **`0` missed `400 ms` slots · `18.5×` less code · `2.14×` less RAM · `2.44×` pure VM speed** | `55,841 / 55,841` call, CU & account-byte parity ([report](validator-prod-bench.md)) |
| **Cold On-Chain `BPFLoaderUpgradeable::Upgrade`** (`jupiter_v6.so`, `2.89 MB` sBPF v3 + 1st signed tx) | Stock Agave: `9.99 ms` (`6.66 MB` code) | **`trjitt-lazy`:** **`6.50 ms`** (`1.63%` of `400 ms` slot, **`8,341 B`** active code) | **`1.54×` faster cold deploy · `799×` less active code** | Exact CU (`1,728`) & post-state SHA-256 ([report](validator-prod-bench.md)) |
| **Pure VM Microarchitecture** (`slot 482,653,434`, `106` ELFs, `4.000 GHz` Zen 5 PMU counters) | Agave: `894.3M` insns, `1.68M` br-misses; Firedancer: `682.6M` insns, `5.94M` br-misses; `lean-svm-jit`: `329.1M` insns | **`trjitt quick`:** **`282.8M` insns** (`9.22 / CU`), **`285.6k` br-misses**; **`compact`:** **`92.99 MB`**; **`lazy`:** **`8.30–9.36 MB`** | **`3.16×` fewer insns & `5.9×` fewer branch misses than Agave; smallest eager & lazy code** | `2,960 / 2,960` bit-exact calls ([report](mainnet-block-bench.md)) |

---

## 2. Why `trjitt` Retires `3.16×` Fewer Instructions Than Agave (Without LLVM Compile Latency)

Stock single-pass JITs (`solana-sbpf`'s `jit.rs`) translate one sBPF instruction at a time, checking compute-unit budgets, region bounds, and address translation on **every memory access and branch**. `trjitt` eliminates that per-instruction overhead in Lean's verified 16-byte unboxed `PackedIr` before emitting native code:

1. **Coalesced Block-Entry Compute Metering (`1 SUB + 1 JL` per basic block):** Charges the whole block's maximum CU once at block entry and reconstructs exact mid-block trap/OOC balances from a compact static refund table (`ColdOp64` cold stepper on `cu < blockMaxCu`).
2. **1-Instruction Stack & Guarded Dual-Window Memory (`[rbp + disp]`, `rdx`/`rcx` + `XMM7..XMM12` Victim Cache):**
   - Tracks `r10` and `r10 + const` frame aliases across copies/adjustments so guest stack accesses compile to a single native `[rbp + disp]` load or store (`0` bounds branches on fixed `4 KiB` frames).
   - Hoists and coalesces account/heap/rodata bounds checks to slice headers (`O(1)` 5-region stack `[roTbl, wrTbl]` lookup or branchless `CMOV` `O(log R)` `ext_regions` binary search), caching up to **8 validated host pointers** (`rdx`, `rcx`, plus 6 victim slots in `xmm7..xmm12`) and keeping clobber/guest spills in `xmm5..xmm6` and `xmm13..xmm15` (`0` L1D load/store queue pressure).
3. **Hardware RSB `CALL`/`RET`, 19 Superinstructions & `4×` Loop Superblocks:** Uses native x86-64 `CALL`/`RET` (unlocking the CPU's Return Stack Buffer instead of software call-frame dispatch), fuses 19 multi-instruction idioms (Granlund–Montgomery division, `LDP`/`STP` pairs, SSE2/NEON 32-byte `pubkeyEqBranch`, `csel`, `rot`, `u128` carry chains), and unrolls hot single-block loops `4×`.
4. **Native Direct-Mapping Account Growth (`TRJITT_EXT_REGION_GROWABLE`):** Supports Solana `SIMD-0033` direct-mapping `AccountInfo::realloc` guest stores out of the box — fast 1-instruction stores in-bounds, routing out-of-length stores on growable regions cleanly through the host's `FAULT_STORE_AV` (`AccessViolationHandler`) callback.

---

## 3. Recommended Production Deployment Matrix

Different Solana workloads sit at different points on the compile-latency vs. steady-state-throughput curve. Because all five `trjitt` modes share the exact same ABI, W^X arena manager, and `TrjittNativeCtx`, a host can select presets per workload — or combine **`lazy` online admission with background multi-core `quick`/`full` promotion**:

| Deployment Target | Recommended Policy | Why It Wins |
| :--- | :--- | :--- |
| **Live Mainnet Validator (`ReplayStage` / `BankingStage`)** | **`lazy` (`LEAN_SVM_MODE_ON_THE_FLY`)** on cold admission + **async background `quick`** promotion for hot contracts (`> N` calls/slot) | Guarantees **`0` missed `400 ms` slots** on uncached contract bursts (`6.50 ms` cold `jupiter_v6.so` deploy; `348.7 ms` 105-contract cold Slot 1 on 1 core; `28.5 ms` on 16 cores), cuts `ProgramCache` RAM by `2.14×`, and upgrades top CU-consuming contracts (`Jupiter`, `Meteora`, `Orca`, `Raydium`, `Token-2022`) to `2.0×–2.6×` warm execution speed off the critical path. |
| **Firedancer Execution Tiles (`fd_exec` / `flamenco`)** | **`quick`** (pre-warmed cache) + **`lazy`** (newly deployed / cold epoch entries) | Stock Firedancer (`c1c84d9`) interprets sBPF in C (`fd_vm_interp`). Replacing `fd_vm_exec_notrace` with `trjitt` delivers an immediate **`2.61×` in-block VM speedup** on real mainnet blocks and **`2.56×–3.36×` higher TPS** on `48M`-CU DeFi blocks while keeping Firedancer's C `fd_progcache`, `fd_vm_syscall_*`, and Alpenglow bank-hash pipeline intact. |
| **Memory-Constrained RPC Nodes & Historical Indexers** | **`compact` (`LEAN_SVM_MODE_COMPACT`)** or **`lazy`** | `compact` compiles all 106 slot programs upfront in **`274.6 ms`** on 16 threads into **`92.99 MB`** (`2.54×` smaller than Agave's `235.81 MB`); `lazy` holds all 369 contracts across 27 mainnet slots in **`32.6–40.5 MB`** of active native code. |
| **Jito Bundle Simulators, MEV Searchers & Counterfactual Replay** | **`quick` / `full`** on CPU, or **RDNA 2 GPU (`SimtMasked` / `BlockMegakernel`)** for massive fan-out | CPU `quick`/`full` replays `30.66M`-CU mainnet blocks in **`28.9–49.2 ms`** on 1 core; for `65k–262k` counterfactual parameter sweeps on one contract, the GPU backend reaches **`2.87B–12.05B` calls/s (`160–290 GCU/s`)**, and the persistent BAR Megakernel sustains **`111k–420k TPS`** across `20,000`-tx streams. |
| **Protocol CI, Fuzzing & Differential Spec Auditing** | **`SBPF_JIT_BACKEND=trjitt-sem`** (`TRJITT_HOST_FLAG_EXEC_SEMANTICS`) paired with **`trjitt`** | Executes Lean's formal `Trjitt.Sbpf.runFuel` specification *directly* behind the same `TrjittNativeCtx` and live Rust/C syscalls (`149/149` `solana-sbpf` `execution.rs` PASS), catching host/spec drift automatically. |

---

## 4. Three Drop-In Integration Recipes

### A. Agave / `solana-sbpf` / `LiteSVM` (Zero Call-Site Edits)

With the `trjitt-jit` feature enabled on `solana-sbpf` ([`emberian/sbpf` `trjitt-backend`](https://github.com/emberian/sbpf/tree/trjitt-backend)), point `TRJITT_LIB` at `libleansvm_jit.{so,dylib}` and select a preset:

```bash
export TRJITT_LIB="/path/to/trjitt/.lake/build/lib/libleansvm_jit.so"
export SBPF_JIT_BACKEND=trjitt          # or `trjitt-sem` for executable Lean specification
export TRJITT_OPT_PRESET=lazy           # `lazy` | `compact` | `quick` | `full` | `tiered`
# Optional: override automatic sched_getaffinity worker detection during batch compilation:
# export TRJITT_THREADS=16
```

For batch pre-warming when loading a snapshot's `ProgramCache`, call `solana_sbpf::trjitt_jit::compile_trjitt_batch(&[(elf_bytes, TrjittCompileMode::Quick), ...], loader)` to saturate all cores via `lean_svm_jit_compile_batch_with_mode`.

### B. Firedancer (`flamenco` `fd_vm_exec_notrace` Hook — ~120 Lines of C)

Firedancer funnels every sBPF invocation (top-level and nested CPI) through one function: `fd_vm_exec(vm)` → `fd_vm_exec_notrace(fd_vm_t * vm)` (`src/flamenco/runtime/program/fd_bpf_loader_program.c:506`), and its `fd_vm_input_region_t` descriptors map 1-to-1 onto `TrjittExtRegion` (`include/trjitt_host.h`). See [`scripts/solcap-block-bench/fd_vm_trjitt_hook.c`](../scripts/solcap-block-bench/fd_vm_trjitt_hook.c) for the complete Alpenglow-verified adapter:

```c
#include "trjitt_host.h"

/* 1. Compile once per (program_pubkey, deploy_slot, feature_slot, syscall_set) into your cache: */
TrjittHostConfig cfg = {
    .text_vaddr              = FD_VM_MEM_MAP_PROGRAM_REGION_START + vm->text_off,
    .max_call_depth          = 64,
    .stack_frame_size        = 4096,
    .enable_stack_frame_gaps = 0,
    .flags                   = TRJITT_HOST_FLAG_QUICK, /* or _LAZY / _COMPACT / 0 (Full) */
};
TrjittHostProgram *prog = NULL;
trjitt_host_compile_with_registries(
    (const uint8_t *)vm->text, vm->text_sz, vm->entry_pc, (uint32_t)vm->sbpf_version,
    &cfg, syscall_keys, n_syscalls, calldest_pairs, n_calldests, &prog);

/* 2. On each fd_vm_exec_notrace(vm), map vm->input_mem_regions[0..cnt) to TrjittExtRegion[]
 *    (setting TRJITT_EXT_REGION_COW on untouched writable accounts for Firedancer's touched-bit
 *    tracking and TRJITT_EXT_REGION_GROWABLE when address_space_reserved > region_sz), then run: */
int64_t exit_code = trjitt_host_exec(prog, &ctx);
```

### C. Standalone C / Rust / Python via `include/lean_svm_jit.h` (`dlopen`-Ready)

```c
#include "lean_svm_jit.h"

LeanSvmCompiledProgram *prog = NULL;
int64_t rc = lean_svm_jit_compile_program_with_mode(
    elf_bytes, elf_len, LEAN_SVM_MODE_ON_THE_FLY, &prog);
/* Thread-safe concurrent execution across validator worker threads: */
int64_t exit_status = lean_svm_jit_exec_program(prog, &jit_ctx);
```

---

## 5. What Becomes the New Solana TPS Bottleneck Once sBPF Execution Is `2.6×–3.4×` Faster?

Our full-block Firedancer (`sol_compat_block_execute_v1`) and Agave (`LiteSVM` / `TransactionBatchProcessor`) breakdowns on real mainnet blocks reveal the exact Amdahl wall once `trjitt` shrinks sBPF VM time from `100.00 ms → 38.36 ms`:

1. **Per-Transaction Account Setup, Serialization, CPI Account Translation & Commit (`~55 ms` / block in Firedancer, `~85%` of light-transfer `W1` blocks):**
   - Copying/marshaling `AccountInfo` metadata, checking post-instruction lamport conservation, ownership & read-only rules, and translating `sol_invoke_signed_{c,rust}` account views across CPI depths now takes **more CPU time than executing the guest sBPF bytecode itself**.
2. **Mainnet Hot-Account Write-Lock Serialization (`541` PoH entries → `550` batches for `557` txs on `slot 482,653,434`!):**
   - On real mainnet blocks, arbitrage and AMM orderflow pile onto the same top liquidity pools and oracle/mint accounts — limiting naive coarse-grained account-lock parallelism across threads (`8T` was no faster than `1T` on `slot 482,653,434`'s raw entry schedule, whereas conflict-free `W2` scaled from `48.9k → 177.5k TPS`!). Fine-grained sub-account / slot-delta concurrency and deterministic conflict-DAG scheduling are required to unlock multi-core & GPU parallelism on contentious DeFi blocks.
3. **State-Commitment & Consensus Cryptography (`LtHash` / BLAKE3 Merkle Fan-In, Ed25519 + BLS Alpenglow Votes, Reed–Solomon Turbine Coding):**
   - Upstream signature verification (`~173k–180k sigs/s` on 8 Zen 5c threads), 2,048-element homomorphic lattice hashing (`LtHash`) / BLAKE3 account delta hashing at slot freeze, and erasure coding for 100k+ TPS shred broadcast become the dominant fixed costs — all embarrassingly data-parallel workloads ideally suited for SIMD (`AVX-512`) and GPU co-processing alongside `trjitt`.
