# `trjitt` as a Drop-In Solana Performance Multiplier

`trjitt` packages a Lean 4 verified optimizing sBPF (`v0..v3`) compiler and W^X native runtime behind a `dlopen`-ready C-ABI shared library (`libleansvm_jit.{so,dylib}`) and a self-contained portable runtime bundle (`trjitt-runtime/`, built via `scripts/package_runtime.sh` with `$ORIGIN` `DT_RUNPATH` over `libleansvm_jit` + `libleanshared` and a strict `~45`-symbol C-ABI export allowlist — requiring **zero Lean, `elan`, or `lake` installation** on target validator or RPC hosts).

Without changing guest Solana programs, consensus rules, account formats, or host syscall/CPI implementations, integrating `trjitt` through release-pinned `solana-sbpf` adapters ([`adapters/`](../adapters/)) or Firedancer's `fd_vm_exec_notrace` hook multiplies warm VM execution throughput by **`1.8×–3.4×`**, cuts retained program-cache code memory by **`2.5×–25×`**, and keeps cold on-chain smart-contract admissions inside Solana's `400 ms` slot budget.

> **Proof & Product Scope Note:** The `PackedIr` optimizer (`Quick` & `Full`) and `MachPlan` lowering are 100% kernel-proved in Lean `4.37.0-rc2` (`0` `sorry`, `0` `bv_decide`), paired with `SupportedArm64Ir` whole-program `LNSym` proofs and component/block `ZellicX86` machine proofs; closing the global `VerifiedTarget` instances (`X64Lazy`, XMM/superblock glue, C host FFI, and GPU shaders) remains part of the open roadmap in [`EXTERNAL_COLLABORATORS.md`](../EXTERNAL_COLLABORATORS.md). GPU execution is positioned specifically for wide counterfactual quote batches (`>= 4,096` simulations) and bulk cryptographic verification rather than drop-in consensus validator replacement.

---

## 1. Where the Multiplier Lands (Measured Denominators & Harness Boundaries)

Every CPU row below delegates through the host's unmodified syscalls, CPIs, and state-commit logic. Note the explicit measurement denominator (pure in-block VM time vs. full block execution vs. outer harness API time) on each row:

| Host, Harness & Workload | Stock Baseline | With `trjitt` | Multiplier & Exact Denominator | Verification Gate |
| :--- | :--- | :--- | :--- | :--- |
| **Firedancer `c1c84d9` (`sol_compat` replay)** (`slot 482,653,434`, `557` mainnet txs, `2,960` calls) | `100.00 ms` VM (`fd_vm` C interp) · `155.85 ms` block | **`38.36 ms` VM** · **`93.79 ms` block** (`trjitt quick`) | **`2.61×` VM** · **`1.66×` full block** · **`1.38×` outer `sol_compat` API** (incl. snapshot setup/copy) | **17 / 17** Alpenglow footer bank hashes & byte-identical `BlockEffects` ([report](mainnet-full-validator-bench.md)) |
| **Agave `4.3.2` (warmed `LiteSVM 0.18.3` + `0.23.0` adapter)** (`slot 482,653,434`, `30.75M` charged CU) | `124.66 ms` · `236.49 MB` code | **`67.91 ms`** (`full`) · **`69.50 ms`** (`quick`) · **`82.09 ms` @ `9.38 MB` active code** (`lazy`) | **`1.84×` faster warmed block** (`full`) or **`1.52×` faster @ `25.2×` less active code** (`lazy`) | **9,791 / 9,791** cross-engine tx status & CU parity ([report](mainnet-full-validator-bench.md)) |
| **Firedancer `fd_runtime` — Conflict-Free `48M`-CU DeFi (`W2`)** (`20 × 1,000` txs = `959.2M` CU, AMM + PDA + Token-2022 CPI) | `14,558 TPS` (`1T`) · `69,279 TPS` (`8T`, `14.53 ms` `p50`) | **`48,950 TPS`** (`1T`) · **`177,493 TPS`** (`8T`, **`6.07 ms` `p50`**) (`quick`) | **`3.36×` (`1T`) · `2.56×` (`8T`)** on conflict-free `W2` harness | Exact 576-account SHA-256 `c0744ae4...` & 20k CU-stream SHA-256 ([report](validator-prod-bench.md)) |
| **Agave `TransactionBatchProcessor` — `48M`-CU DeFi (`W2`)** (`20 × 1,000` txs = `959.2M` CU) | `15,872 TPS` (`1T`) · `79,148 TPS` (`8T`, `11.32 ms` `p50`) | **`32,675 TPS`** (`1T`) · **`153,937 TPS`** (`8T`, **`6.29 ms` `p50`**) (`full`) | **`2.06×` (`1T`) · `1.94×` (`8T`)** on conflict-free `W2` harness | Exact 576-account SHA-256 `c0744ae4...` & 20k CU-stream SHA-256 ([report](validator-prod-bench.md)) |
| **27-Slot Consecutive Mainnet Stream** (`slots 482,658,242..268`, `369` contracts, `55,841` calls) | Stock Agave: `434.6 ms` cold Slot 1 (`1` missed slot), `750.0 MB` code, `1,323.0 MiB` retained RSS | **`TrjittLazy` (`1T`):** **`348.7 ms`** cold Slot 1 (**`0 / 27`** missed), **`40.5 MB`** active code, **`617.7 MiB`** total RSS; **`TrjittQuick`:** **`604.5 ms`** pure exec (vs. `1,476.3 ms`) | **`0` missed `400 ms` slots · `18.5×` less code · `2.14×` less total RSS · `2.44×` pure VM speed** | `55,841 / 55,841` call, CU & account-byte parity ([report](validator-prod-bench.md)) |
| **Cold On-Chain `BPFLoaderUpgradeable::Upgrade`** (`jupiter_v6.so`, `2.89 MB` sBPF v3 + 1st signed tx) | Stock Agave: `9.99 ms` (`6.66 MB` code) | **`trjitt-lazy`:** **`6.50 ms`** (`0 B` at admission → **`8,341 B`** active native code after 1st tx, plus retained verified scan state) | **`1.54×` faster cold deploy · `799×` less active code** | Exact CU (`1,728`) & post-state SHA-256 ([report](validator-prod-bench.md)) |
| **Pure VM Microarchitecture** (`slot 482,653,434`, `106` ELFs, `4.000 GHz` Zen 5 PMU counters) | Agave: `894.3M` insns, `1.68M` br-misses; Firedancer: `682.6M` insns, `5.94M` br-misses; `lean-svm-jit`: `329.1M` insns | **`trjitt quick`:** **`282.8M` insns** (`9.22 / CU`), **`285.6k` br-misses**; **`compact`:** **`92.99 MB`**; **`lazy`:** **`8.30–9.36 MB`** active code | **`3.16×` fewer insns & `5.9×` fewer branch misses than Agave** | `2,960 / 2,960` bit-exact calls ([report](mainnet-block-bench.md)) |
| **RDNA 2 Real-ELF Whirlpool Counterfactual Quote Sweep** (`orca_whirlpool.so`, transferred inputs + completion, RX 6750 XT RADV vs. `8T` CPU) | `8T` CPU: `27,673 swaps/s` (`1,024` batch) · `34,647 swaps/s` (`16,384` batch) | **RDNA 2 GPU:** `19,462 swaps/s` (`1,024`) · **`47,211 swaps/s`** (`4,096`) · **`65,394 swaps/s`** (`16,384`, `250.5 ms` wall) | **CPU wins `< 2k` batch; GPU wins `1.58×` @ `4k` and `1.89×` (`2.14×` fee-bearing) @ `16k` quotes** | Exact CU & post-account byte parity ([report](rdna2-elf-megakernel.md)) |

---

## 2. Why `trjitt` Retires `3.16×` Fewer Instructions Than Agave (Without LLVM Compile Latency)

Stock single-pass JITs (`solana-sbpf`'s `jit.rs`) translate one sBPF instruction at a time, checking compute-unit budgets, region bounds, and address translation on **every memory access and branch**. `trjitt` eliminates that per-instruction overhead in Lean's verified 16-byte unboxed `PackedIr` before emitting native code:

1. **Coalesced Block-Entry Compute Metering (`1 SUB + 1 JL` per basic block):** Charges the whole block's maximum CU once at block entry and reconstructs exact mid-block trap/OOC balances from a compact static refund table (`ColdOp64` cold stepper on `cu < blockMaxCu`).
2. **1-Instruction Stack & Guarded Dual-Window Memory (`[rbp + disp]`, `rdx`/`rcx` + `XMM7..XMM12` Victim Cache):**
   - Tracks `r10` and `r10 + const` frame aliases across copies/adjustments so guest stack accesses compile to a single native `[rbp + disp]` load or store (`0` bounds branches on fixed `4 KiB` frames).
   - Hoists and coalesces account/heap/rodata bounds checks to slice headers (`O(1)` 5-region stack `[roTbl, wrTbl]` lookup or branchless `CMOV` `O(log R)` `ext_regions` binary search), caching up to **8 validated host pointers** (`rdx`, `rcx`, plus 6 victim slots in `xmm7..xmm12`) and keeping clobber/guest spills in `xmm5..xmm6` and `xmm13..xmm15` (`0` L1D load/store queue pressure).
3. **Hardware RSB `CALL`/`RET`, 19 Superinstructions & `4×` Loop Superblocks:** Uses native x86-64 `CALL`/`RET` (unlocking the CPU's Return Stack Buffer instead of software call-frame dispatch), fuses 19 multi-instruction idioms (Granlund–Montgomery division, `LDP`/`STP` pairs, SSE2 or 64-bit 32-byte `pubkeyEqBranch`, `csel`, `rot`, `u128` carry chains), and unrolls hot single-block loops `4×`.
4. **Native Direct-Mapping Account Growth (`TRJITT_EXT_REGION_GROWABLE`):** Supports Solana `SIMD-0033` direct-mapping `AccountInfo::realloc` guest stores out of the box — fast 1-instruction stores in-bounds, routing out-of-length stores on growable regions cleanly through the host's `FAULT_STORE_AV` (`AccessViolationHandler`) callback.

---

## 3. Architecture & Mode Capability Matrix (Requested vs. Effective Policy)

Because x86-64 and AArch64 currently differ in on-demand `Lazy` / `Compact` backends, hosts should monitor `trjitt_host_active_preset(prog)` (or `solana_sbpf::trjitt_jit::runtime_stats()`) to distinguish requested vs. effective modes:

| Policy (`TRJITT_OPT_PRESET`) | x86-64 Effective Execution | AArch64 Effective Execution | Direct-Mapping `0`-Byte `realloc` & CoW |
| :--- | :--- | :--- | :--- |
| **`full`** (`0`) | Eager full `PackedIr` optimizer + XMM cache + superblocks | Eager full `PackedIr` optimizer + 64-bit `pubkeyEq` | Supported (`FAULT_STORE_AV` + retry) |
| **`quick`** (`TRJITT_HOST_FLAG_QUICK`) | Single-pass RPO + frame/window lowering + streamed emit | Single-pass RPO + frame/window lowering | Supported (`FAULT_STORE_AV` + retry) |
| **`lazy`** (`TRJITT_HOST_FLAG_LAZY`) | 1-pass scan at load (`0 B` upfront) + 24-block on-demand emit | Eager `Full` fallback | Supported (`FAULT_STORE_AV` + retry) |
| **`compact`** (`TRJITT_HOST_FLAG_COMPACT`) | Whole-text compact x86-64 + shared runtime helpers | Eager `Full` fallback | Supported (`FAULT_STORE_AV` + retry) |
| **`tiered`** (`TRJITT_HOST_FLAG_TIERED`) | `Lazy` admission → async bg `Quick` (`2` calls) → async bg `Full` (`64` calls) | `Quick` admission → async bg `Full` (`64` calls) | Supported (`FAULT_STORE_AV` + retry) |

> **Worker & Thread-Pool Sizing (`ffi/lean_svm_jit_cabi.c`):** On initialization, `cabi_effective_workers()` reads `TRJITT_THREADS` (or Linux `sched_getaffinity` CPU count), while Lean's task manager initializes to `max(effective, sysconf(_SC_NPROCESSORS_ONLN))` capped at `32` unless `TRJITT_THREADS` is explicitly set; background `Tiered`/`Async` promotion spawns `TRJITT_BG_THREADS` (`1..2` pthreads, `SCHED_IDLE` on `<= 2`-core pins). For equal-CPU-budget provider benchmarks, always set `TRJITT_THREADS` and `TRJITT_BG_THREADS` explicitly and account for background worker CPU time.

| Deployment Target | Recommended Policy | Why It Wins |
| :--- | :--- | :--- |
| **RPC Shadow Simulation & Bundle Evaluation (Helius / Triton / Jito)** | **`quick`** (pre-warmed cache, `TRJITT_REGION_MEM=0`, `TRJITT_INLINE_MEM=0`, stock fallback on miss) | Fast upfront compilation, **`1.8×–2.4×` faster warm VM execution**, zero background promotion jitter during A/B latency measurement, and 100% host syscall/log/return-data fidelity. |
| **Live Mainnet Replay Evaluation (`ReplayStage`)** | **`tiered`** (`Lazy -> bg Quick @ 2 -> bg Full @ 64` on x86-64) or **`lazy`** | **`0` missed `400 ms` slots** on uncached contract bursts (`6.50 ms` cold `jupiter_v6.so` deploy; `348.7 ms` 105-contract cold Slot 1 on 1 core), `2.14×` lower total RSS, and lock-free background promotion of hot DeFi contracts. |
| **Firedancer `sol_compat` & Execution Replay (`flamenco`)** | **`quick`** (pre-warmed cache) | Delivers a **`2.61×` in-block VM speedup** (`1.66×` full block, `1.38×` outer `sol_compat` API) over `fd_vm_interp` while preserving `fd_vm_syscall_*` and Alpenglow bank hashes. (Production sandboxed multi-tile launch requires pre-sandbox topology initialization and workspace-backed scratch rather than shell env vars alone.) |
| **Frozen-State Counterfactual Quote Sweeps (`>= 4,096` quotes)** | **RDNA 2 GPU (`gpu/elf_megakernel`)** for wide batches; **CPU `quick`** for `< 2,048` batches | At `16,384` independent Whirlpool swaps against frozen state, RDNA 2 reaches **`65,394 swaps/s`** vs. `34,647 swaps/s` on `8T` CPU (`1.89×–2.14×`, incl. host-to-GPU transfer & completion). Narrow or high-contention batches stay faster on CPU (`87k–177k TPS` CPU vs. `8.7k–11.8k TPS` single-pair GPU). |
| **Protocol CI, Fuzzing & Differential Spec Auditing** | **`SBPF_JIT_BACKEND=trjitt-sem`** (`TRJITT_HOST_FLAG_EXEC_SEMANTICS`) paired with **`trjitt`** | Executes Lean's formal `Trjitt.Sbpf.runFuel` specification *directly* behind `TrjittNativeCtx` and live Rust/C syscalls (`149/149` `solana-sbpf` `execution.rs` PASS). |

---

## 4. Three Drop-In Integration Recipes (Release-Pinned & Portable)

### A. Agave & Jito-Solana via Release-Pinned `[patch.crates-io]` Adapters (`Zero Lean Install Required`)

Cargo's `[patch.crates-io]` rules ignore overrides whose package version does not match the workspace's locked `solana-sbpf` requirement, and upstream `Config` / `Executable` signatures differ across Agave releases:

| Upstream Validator / Simulator Release | Required `solana-sbpf` | Maintained `trjitt` Adapter |
| :--- | :--- | :--- |
| **Agave `v4.3.2` / Jito-Solana `v4.3.2-jito` / `LiteSVM 0.18.3`** | `solana-sbpf = 0.23.0` | [`adapters/agave-4.3-sbpf-0.23/`](../adapters/agave-4.3-sbpf-0.23/) |
| **Agave `v4.5.0`–`v4.5.1` / Jito-Solana `v4.5.0-jito`–`v4.5.1-jito`** | `solana-sbpf = 0.27.0` | [`adapters/agave-4.5-sbpf-0.27/`](../adapters/agave-4.5-sbpf-0.27/) |
| **Post-`0.28.0` standalone `solana-sbpf` development** | `solana-sbpf = 0.28.0` | `emberian/sbpf` (`trjitt-backend` branch, 13-field upstream `Config` parity) |
| *(Earlier tags: `4.4.1` → `0.24.0`; `4.0.0` → `0.14.4`; `3.1.9` → `0.13.1`; `2.1.21` → `solana_rbpf 0.8.5`)* | Release-specific | Stage a matching release adapter via [`adapters/stage_adapters.py`](../adapters/stage_adapters.py) |

1. Package (once on a build host) and unpack the self-contained runtime closure on the target machine:
   ```bash
   ./scripts/package_runtime.sh ./trjitt-runtime
   # Verify clean dlopen + 256-thread foreign-TLS churn with LEAN_PATH & LD_LIBRARY_PATH unset:
   cc tests/runtime_bundle_churn.c -Itrjitt-runtime/include -ldl -lpthread -O2 -o /tmp/bundle_check
   env -u LEAN_PATH -u LD_LIBRARY_PATH /tmp/bundle_check "$PWD/trjitt-runtime/lib/libleansvm_jit.so"
   ```
2. Add the matching release-pinned `[patch.crates-io]` path to your Agave or Jito workspace `Cargo.toml` (`cargo build --release --locked` requires zero feature-edge or source edits):
   ```toml
   [patch.crates-io]
   solana-sbpf = { path = "/path/to/trjitt/adapters/agave-4.3-sbpf-0.23" } # or agave-4.5-sbpf-0.27
   ```
3. Run with explicit runtime discovery and zero-panic fallback protection:
   ```bash
   export TRJITT_RUNTIME_DIR="/opt/trjitt-runtime" # auto-discovers lib/libleansvm_jit.so + runtime/libleanshared.so
   export SBPF_JIT_BACKEND=trjitt                  # `agave` (default) | `trjitt` | `trjitt-sem` | `interpreter`
   export TRJITT_OPT_PRESET=quick                  # `quick` | `full` | `lazy` | `compact` | `tiered`
   export TRJITT_THREADS=4
   ```
   If `libleansvm_jit.so` is missing or fails ABI negotiation, the error is recorded once in `solana_sbpf::trjitt_jit::trjitt_runtime_status()` and execution degrades cleanly to stock Agave JIT with **zero panics**. Run `./adapters/verify_adapters.sh` to verify locked builds, positive `trjitt_invocations`, `0`-byte `realloc`, and RPC `logs`/`return_data` parity.

### B. Firedancer `flamenco` `fd_vm_exec_notrace` Replay Hook vs. Production Multi-Tile Integration

For standalone `sol_compat` block replay (`scripts/solcap-block-bench/fd_vm_trjitt_hook.c`, ~120 lines of C), hooking `fd_vm_exec_notrace(fd_vm_t * vm)` suffices. (A full sandboxed multi-tile validator integration exceeds 2,000 lines of C because Firedancer's tile launcher clears child environments and enforces strict `seccomp` filters — requiring pre-sandbox `privileged_init` library loading, explicit TOML topology configuration, workspace-allocated nested scratch, and immutable `(pubkey, deploy_slot, feature_slot, verified_image_hash)` cache identities):

```c
#include "trjitt_host.h"
#include <string.h>

/* 1. Compile once per verified bank-resolved image identity: */
TrjittHostConfig cfg = {
    .text_vaddr              = FD_VM_MEM_MAP_PROGRAM_REGION_START + vm->text_off,
    .max_call_depth          = 64,
    .stack_frame_size        = 4096,
    .enable_stack_frame_gaps = 0,
    .flags                   = TRJITT_HOST_FLAG_QUICK,
};
TrjittHostProgram *prog = NULL;
int64_t compile_rc = trjitt_host_compile_with_registries(
    (const uint8_t *)vm->text, vm->text_sz, vm->entry_pc, (uint32_t)vm->sbpf_version,
    &cfg, syscall_keys, n_syscalls, calldest_pairs, n_calldests, &prog);
if (compile_rc != 0 || prog == NULL) {
    return fd_vm_interp_exec(vm); /* Clean fallible fallback to C interpreter */
}

/* 2. Initialize TrjittNativeCtx (zeroing fault/exit fields), marshal sorted input_mem_regions
 *    into TrjittExtRegion[] (including 0-byte TRJITT_EXT_REGION_GROWABLE / _COW accounts), and run: */
TrjittNativeCtx ctx;
memset(&ctx, 0, sizeof(ctx));
/* ... populate ctx.regs, ctx.cu, stack/heap/rodata views, ext_regions_ptr/count, syscall_trampoline ... */
int64_t exec_rc = trjitt_host_exec(prog, &ctx);
if (exec_rc < 0) {
    /* e.g. -10 non-LA48 host buffer or TRJITT_HOST_NOT_READY (-11) */
    trjitt_host_free(prog);
    return fd_vm_interp_exec(vm);
}

/* 3. Release native RX mapping when retiring cache entry: */
trjitt_host_free(prog);
```

### C. Standalone C / Rust / Python via `include/lean_svm_jit.h` (`dlopen`-Ready)

```c
#include "lean_svm_jit.h"
#include <string.h>

if (lean_svm_jit_abi_version() != 0x000100000000000FULL) {
    return -1;
}
LeanSvmCompiledProgram *prog = NULL;
int64_t rc = lean_svm_jit_compile_program_with_mode(
    elf_bytes, elf_len, LEAN_SVM_MODE_QUICK, &prog);
if (rc != 0 || prog == NULL) {
    return rc;
}

LeanSvmJitContext jit_ctx;
memset(&jit_ctx, 0, sizeof(jit_ctx));
/* ... populate stack/heap/input pointers, regs[1], regs[10], and cu_remaining ... */
int64_t exit_status = lean_svm_jit_exec_program(prog, &jit_ctx);

/* Always release the compiled handle on retirement: */
lean_svm_jit_free_program(prog);
```

---

## 5. Helius & Major RPC Provider Shadow-Simulation Evaluation Playbook

For RPC, simulation, and bundle-engine operators (**Helius, Triton One, QuickNode, Jito Block Engine, Anza**), we recommend qualifying `trjitt` in production via a **non-authoritative x86-64 shadow-simulation worker** before routing live customer responses:

1. **Pin Exact Release & Conservative Flags:** Patch the exact `solana-sbpf` adapter matching your deployed tag (`agave-4.3-sbpf-0.23` or `agave-4.5-sbpf-0.27`), unpack `trjitt-runtime/` locally, and start with `SBPF_JIT_BACKEND=trjitt`, `TRJITT_OPT_PRESET=quick`, `TRJITT_REGION_MEM=0` and `TRJITT_INLINE_MEM=0` (preserving any custom/instrumented memory syscall hooks), and bounded `TRJITT_THREADS`. Keep stock Agave execution authoritative for customer responses.
2. **Fork Production-Shaped `simulateTransaction` Traffic & Diff Complete Responses:** Mirror a bounded sample of live `simulateTransaction` requests (exercising `sigVerify`, `replaceRecentBlockhash`, `innerInstructions`, `accounts` return snapshots, and varying commitment levels) against frozen bank state and require **zero mismatches** across:
   - `err` (exact `TransactionError` / `InstructionError` variant),
   - `logs` (exact byte sequence, ordering, and truncation),
   - `returnData` (`programId` and exact base64 bytes, including nested CPI clear/overwrite paths),
   - `innerInstructions` (ordered CPI trace and stack heights),
   - `unitsConsumed`, `fee`, `loadedAccountsDataSize`, `accounts` post-state bytes (including `0`-byte `AccountInfo::realloc` growth, shrink, and regrowth), and `replacementBlockhash` (including `None` vs. empty field serialization).
3. **Verify Positive Native Share & Equal-CPU Latency:** With `TRJITT_STATS=1` set, query `solana_sbpf::trjitt_jit::runtime_stats()` and `trjitt_runtime_status()` continuously to assert `loaded == true`, high native execution share (`trjitt_invocations / (trjitt_invocations + agave_invocations + interp_fallbacks) > 99%`), plateaued `active_code_bytes` + process RSS, and improved `p50` / `p95` / `p99` / `p99.9` simulation latency at **equal total CPU core budgets** (counting compiler threads).
4. **Yellowstone Geyser Committed Replay Check:** For Geyser/webhook pipelines, replay committed slots into a shadow recording consumer (with customer delivery suppressed) and diff transaction index, status metadata, ordered account writes, and slot notifications before promotion.

---

## 6. What Becomes the New Solana TPS Bottleneck Once sBPF Execution Is `2.6×–3.4×` Faster?

Our full-block Firedancer (`sol_compat_block_execute_v1`) and Agave (`LiteSVM` / `TransactionBatchProcessor`) breakdowns on real mainnet blocks reveal the exact Amdahl wall once `trjitt` shrinks sBPF VM time from `100.00 ms → 38.36 ms`:

1. **Per-Transaction Account Setup, Serialization, CPI Account Translation & Commit (`~55 ms` / block in Firedancer, `~85%` of light-transfer `W1` blocks):**
   - Copying/marshaling `AccountInfo` metadata, checking post-instruction lamport conservation, ownership & read-only rules, and translating `sol_invoke_signed_{c,rust}` account views across CPI depths now takes **more CPU time than executing the guest sBPF bytecode itself**.
2. **Mainnet Hot-Account Write-Lock Serialization (`541` PoH entries → `550` batches for `557` txs on `slot 482,653,434`!):**
   - On real mainnet blocks, arbitrage and AMM orderflow pile onto the same top liquidity pools and oracle/mint accounts — limiting naive coarse-grained account-lock parallelism across threads (`8T` was no faster than `1T` on `slot 482,653,434`'s raw entry schedule, whereas conflict-free `W2` scaled from `48.9k → 177.5k TPS`!). Fine-grained sub-account / slot-delta concurrency and deterministic conflict-DAG scheduling are required to unlock multi-core & GPU parallelism on contentious DeFi blocks.
3. **State-Commitment & Consensus Cryptography (`LtHash` / BLAKE3 Merkle Fan-In, Ed25519 + BLS Alpenglow Votes, Reed–Solomon Turbine Coding):**
   - Upstream signature verification (`~173k–180k sigs/s` on 8 Zen 5c threads), 2,048-element homomorphic lattice hashing (`LtHash`) / BLAKE3 account delta hashing at slot freeze, and erasure coding for 100k+ TPS shred broadcast become the dominant fixed costs — all embarrassingly data-parallel workloads ideally suited for SIMD (`AVX-512`) and GPU co-processing alongside `trjitt`.
