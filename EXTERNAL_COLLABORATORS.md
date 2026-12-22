# External Collaborators & Integration Guide (`trjitt`)

This guide documents the stable C-ABI, Rust host-VM, Firedancer `flamenco`, CLI, and Vulkan / RDNA 2 GPU integration surfaces of **`trjitt`** (*trustless jit for toly*), its build and `.olean` environment verification gates, what is **kernel-proved in Lean `4.37.0-rc2` (`37,921` theorems across `220` modules at commit `07b430f`; rerun `trjitt-check-env` for the current count)**, and the **open proof & systems roadmap**.

For measured Agave & Firedancer full-block, `48M`-CU producer, and 27-slot streaming mainnet multipliers and preset selection recipes, see **[docs/drop-in-performance-multiplier.md](docs/drop-in-performance-multiplier.md)**.

---

## 1. Build Targets & Mechanical Verification Gates

Requires Lean **`v4.37.0-rc2`** (`elan` selects `leanprover/lean4:v4.37.0-rc2` automatically from `lean-toolchain`):

```bash
# 1. Build the verified Lean library, drop-in C-ABI shared library, CLI, .olean auditor, and direct RDNA2 emitter:
lake build Trjitt libleansvm_jit trjitt trjitt-check-env trjitt-emit-direct-rdna2

# Produced artifacts:
#   .lake/build/lib/libleansvm_jit.so            (Linux ELF64, dlopen-ready with embedded rpath)
#   .lake/build/lib/libleansvm_jit.dylib         (macOS arm64)
#   .lake/build/bin/trjitt                       (CLI runner, 5,012-program fuzzer & ISA co-simulator)
#   .lake/build/bin/trjitt-check-env             (Whole-.olean kernel axiom, loop-barrier & vacuity auditor)
#   .lake/build/bin/trjitt-emit-direct-rdna2     (Direct verified sBPF -> AMD gfx1031 machine-code compiler)

# 2. Run mechanical proof-purity, representation, FBIP C-IR (219 modules), and .olean environment audits:
python3 scripts/check_no_sins.py
python3 scripts/check_lean_perf.py
lake env .lake/build/bin/trjitt-check-env Trjitt.Backend.Arm64WholeSim Trjitt.Gpu.Rdna2Emit Trjitt.CAbiExports

# 3. Run 10/10 C-ABI conformance tests (direct link + dlopen + multi-thread preset promotion):
cc tests/cabi_conformance.c -Iinclude -L.lake/build/lib -lleansvm_jit -ldl -lpthread \
   -Wl,-rpath,"$PWD/.lake/build/lib" -O3 -Wall -Wextra -Werror -o /tmp/cabi_conformance
/tmp/cabi_conformance --dlopen "$PWD/.lake/build/lib/libleansvm_jit.so"

# 4. Co-simulate formal LNSym (ARMv8-A) & ZellicX86 (x86-64) ISA specs against live silicon + 5,012 DiffFuzz runs:
.lake/build/bin/trjitt test-semantics
.lake/build/bin/trjitt fuzz 5000

# 5. Package a portable, zero-Lean-install-required `trjitt-runtime/` bundle & run 256-thread clean-env churn test:
./scripts/package_runtime.sh ./trjitt-runtime
cc tests/runtime_bundle_churn.c -Itrjitt-runtime/include -ldl -lpthread -O2 -Wall -Wextra -Werror -o /tmp/runtime_bundle_churn
env -u LEAN_PATH -u LD_LIBRARY_PATH /tmp/runtime_bundle_churn "$PWD/trjitt-runtime/lib/libleansvm_jit.so"

# 6. Verify release-pinned Agave/Jito `solana-sbpf` `[patch.crates-io]` adapters (`0.23.0` & `0.27.0`):
./adapters/verify_adapters.sh
```

> **Portable Runtime Closure, Symbol Isolation & Thread Lifecycle Note:**
> - **Symbol Allowlist (`jemalloc` Isolation):** `lakefile.lean` links `libleansvm_jit.{so,dylib}` with `ffi/libleansvm_jit.{version,exports}`, restricting dynamic exports strictly to `lean_svm_jit_*`, `litesvm_*`, `trjitt_host_*`, and `trjitt_simd_*` (count them with `nm -D --defined-only`; without the allowlist it was `18,714`), while `libleanshared.so` prefixes mimalloc (`mi_*`) under `RTLD_LOCAL`. `package_runtime.sh` writes the count for the library it packaged to `manifest.json` as `exported_symbol_count`.
> - **Portable `trjitt-runtime/` Closure:** `scripts/package_runtime.sh` bundles `include/{lean_svm_jit.h,trjitt_host.h,trjitt_simd_batch.h}`, `lib/libleansvm_jit.{so,dylib}`, the transitive `lib/runtime/libleanshared.{so,dylib}` closure patched to `$ORIGIN:$ORIGIN/runtime` `DT_RUNPATH` (zero producer paths), and `manifest.json` (`abi_version`, target triple, `glibc` baseline, SHA-256).
> - **Worker Sizing & Foreign-Thread TLS:** `cabi_init_lean_runtime_once` (`ffi/lean_svm_jit_cabi.c`) sizes `cabi_effective_workers()` from `TRJITT_THREADS` or Linux `sched_getaffinity`, while Lean's global task pool initializes to `max(effective, sysconf_cpus)` capped at `32` unless `TRJITT_THREADS` (`1..64`) is set. Background promotion uses `TRJITT_BG_THREADS` (`1..4`; default `2` with 8 or more workers, else `1`) and `TRJITT_BG_PROMO_WORKERS` (`1..16`) emission workers per job. Arbitrary foreign threads entering compilation, verification, or cold `Lazy` linking attach once via a `pthread_key_create` TLS slot (`lean_initialize_thread`) and detach cleanly on thread exit (`lean_finalize_thread`); warm native execution calls zero Lean functions.

---

## 2. Integration Surfaces

All integration entrypoints compile through the same single-source Lean 4 exports in [`Trjitt/CAbiExports.lean`](Trjitt/CAbiExports.lean).

### Surface A: `solana-sbpf` / Agave / Firedancer Host VM Embedding (`include/trjitt_host.h`)

Designed for production validator runtimes (`solana-sbpf`, Agave `TransactionBatchProcessor`, Firedancer `flamenco` `fd_vm_exec_notrace`) managing their own account memory mappings, copy-on-write / `AccountInfo::realloc` direct-mapping slices, and host syscall tables:

1. **Five Native Compilation Policies (`TrjittHostConfig.flags` / `TRJITT_OPT_PRESET` — Requested vs. Effective by ISA):**
   - **`0` (`full`, default — x86-64 & AArch64):** Full optimizing pipeline (`copyProp ⊗ affineOrigins ⊗ spillForward ⊗ redFrameStoreElim` 4-table RPO walker, `r10` frame & dual-window RCE, `DomWindowHoist`, `chainWindowPass`, 2-sweep CSR sparse-worklist DCE, 19 certified `MacroKind`s + `.fusedCmpBranch`, `XMM5..XMM15` window/spill cache on x86-64 / NEON `pubkeyEq` on AArch64, `4×` metered loop superblocks, and 2-pass `rel8` relaxation).
   - **`TRJITT_HOST_FLAG_QUICK` (`1 << 1`, `quick` — x86-64 & AArch64):** Single RPO forward pass + frame/window lowering + streamed `Plan ∘ Emit` transducer + 1-pass fixups (`-39.5%` compiler cache misses, fastest warm replay on general DeFi mixes).
   - **`TRJITT_HOST_FLAG_TIERED` (`1 << 2`, `tiered`):** On x86-64, admits in zero-lift `Lazy` (`< 2 ms`, `0` upfront code bytes), promotes asynchronously in the background to `Quick` at `TRJITT_TIER1_CALLS` (default `2`) and `Full` at `TRJITT_TIER2_CALLS` (default `64`); on AArch64, admits in `Quick` and promotes asynchronously to `Full` at `TRJITT_TIER2_CALLS`. Superseded `PROT_EXEC` pages drain and unmap lock-free once active readers complete.
   - **`TRJITT_HOST_FLAG_LAZY` (`1 << 3`, `lazy` / `on_the_fly` — native on x86-64; falls back to eager `Full` on AArch64):** On x86-64, runs a 1-pass zero-allocation `v0..v3` operand & leader scan (`0` `PackedIr` slot bytes, `0` upfront native bytes; `1.9 ms` on `jupiter_v6.so`), compiling 24-block loop-prioritized regions on demand (`8.30–9.38 MB` active code across all 106 programs of mainnet slot `482,653,434`). Query `trjitt_host_active_preset` and `trjitt_host_live_code_len` for effective policy and dynamic byte accounting.
   - **`TRJITT_HOST_FLAG_COMPACT` (`1 << 4`, `compact` — native on x86-64; falls back to eager `Full` on AArch64):** Multi-threaded linear x86-64 block emission with `r10`-alias fast-frame + window coalescing and a 64-PC bitmap + byte-delta `callx` directory (`92.99 MB` upfront across 106 mainnet ELFs; `274.6 ms` 16-thread batch compile).
   - **`TRJITT_HOST_FLAG_ASYNC` (`1 << 5`, x86-64 & AArch64) — a modifier, not a sixth policy:** Alone or with `QUICK` or `TIERED` (it is rejected with `LAZY` or `COMPACT`). `trjitt_host_compile_async` and `trjitt_host_compile_with_registries_async` copy the bytecode, queue the compilation and return without entering Lean. Until the first native generation is published, `trjitt_host_exec` and `trjitt_host_async_status` return `TRJITT_HOST_NOT_READY` (`-11`) and the host runs its own interpreter. `trjitt_host_is_ready` is the cheap probe, and `trjitt_host_tier_stats` fills `TrjittTierStats`. See [docs/zero-stall-tiering.md](docs/zero-stall-tiering.md).
   - **Bare `.text`:** pass `TrjittHostConfig.text_vaddr` explicitly, with the text section address your loader reports; `callx` targets count from it. The `cfg == NULL` defaults are for programs that need no particular address.
2. **Per-Slot Specialization (`trjitt_host_specialize_for_slot`):** Partially evaluates a program on a representative `TrjittNativeCtx` plus an `unknown_input_mask` (one byte per input byte, non-zero where the byte varies per call), and fills `TrjittSlotSpecInfo` (`certified`, `prefix_steps`, `kept_slots`, `path_slots`, `total_slots`). `certified == 0` means `*out` is the unspecialized program. The result may run only on contexts that match the template outside the mask, with the same region lengths and permissions and `ext_regions_count == 0`; the host must check this. Contract, theorem and measured limits: [docs/per-slot-partial-evaluation.md](docs/per-slot-partial-evaluation.md). `include/trjitt_host.h` also declares `trjitt_host_specialize_resume` (enter from a snapshot after the shared prefix), `trjitt_host_analyze_elf` ([docs/static-contract-analysis.md](docs/static-contract-analysis.md)) and the 8-lane AVX-512 `trjitt_host_*_simd8` functions.
3. **Execute Many (`trjitt_host_exec` over `TrjittNativeCtx`, `0x118` = 280 bytes; Release-Pinned Rust Adapters in [`adapters/`](adapters/)):**
   - **Release-Pinned Agave & Jito Adapters:** Use [`adapters/agave-4.3-sbpf-0.23/`](adapters/agave-4.3-sbpf-0.23/) (`solana-sbpf = 0.23.0` for Agave/Jito `v4.3.2` & `LiteSVM 0.18.3`) or [`adapters/agave-4.5-sbpf-0.27/`](adapters/agave-4.5-sbpf-0.27/) (`solana-sbpf = 0.27.0` for Agave/Jito `v4.5.0`–`v4.5.1`) via Cargo `[patch.crates-io]` — zero panics on missing/incompatible libraries, automatic `$TRJITT_LIB` / `$TRJITT_RUNTIME_DIR` / `$ORIGIN` discovery, dynamic page-rounded `mem_size()`, and clean fallback for legacy gapped `SBPFv0` and debugger/traced VMs.
   - **5 Flat 4 GiB Regions** (`rodata` at `0x1_0000_0000` or `0x0` in `v3`, `stack` at `0x2_0000_0000`, `heap` at `0x3_0000_0000`, `input` at `0x4_0000_0000`) with split read/write `(ptr, len)` views indexed in $O(1)$ via stack-resident `[roTbl, wrTbl]` tables, plus the `trjitt_host_regions_unchanged(ctx)` hint (`TRJITT_HOST_REGIONS_UNCHANGED`, `1 << 31`; a no-op on AArch64) for a fast return from non-resizing syscalls.
   - **Multi-Region `direct_mapping`, Copy-on-Write & `0`-Byte Account Realloc Growth (`TrjittExtRegion`, 32 bytes/entry, x86-64 & AArch64):**
     - Pass sorted subregions in `ext_regions_ptr[0..ext_regions_count)` (including initially `0`-byte writable or pending-COW accounts carrying an `AccessViolationHandler` payload).
     - **`TRJITT_EXT_REGION_WRITABLE` (`1 << 0`):** Direct in-bounds native stores (`1` instruction after window validation).
     - **`TRJITT_EXT_REGION_COW` (`1 << 1`):** Read-only pending-COW account (or untouched Firedancer account); first store invokes `ctx->syscall_trampoline(ctx)` with `fault_kind = TRJITT_FAULT_STORE_AV (2)`, refreshes `[roTbl, wrTbl]`, and retries seamlessly on both x86-64 and AArch64.
     - **`TRJITT_EXT_REGION_GROWABLE` (`1 << 2`):** Combinable with `TRJITT_EXT_REGION_WRITABLE` for Solana `SIMD-0033` direct-mapping accounts (including `0`-byte accounts grown via `AccountInfo::realloc` up to `10 KiB` `MAX_PERMITTED_DATA_INCREASE`) — in-bounds stores take the 1-instruction writable fast path, while stores past current `len` invoke `FAULT_STORE_AV` (`AccessViolationHandler`) to grow the account or fault cleanly with `AccessViolation` on both x86-64 and AArch64.
   - **Strictly Opt-In Native Leaf Memory Syscalls (`trjitt_host_enable_inline_mem` / `ffi/fast_mem.h`):** Executes `≤ 128 B` non-overlapping flat `sol_memcpy_`, `sol_memset_`, and `sol_memcmp_` (`10` CU) in `5.31 ns/call` inline assembly (x86-64 & AArch64); disabled by default so custom, instrumented, or traced host handlers are never bypassed without explicit certification. The Rust adapters opt in with `TRJITT_INLINE_MEM=1`.
4. **"Verify Your Code, Test Your Semantics" Dual Mode (`TRJITT_HOST_FLAG_EXEC_SEMANTICS`):**
   - `SBPF_JIT_BACKEND=trjitt-sem` runs unmodified `Trjitt.Sbpf.runFuel` (`Trjitt/ExecSemHost.lean`) directly behind `TrjittNativeCtx` and live host syscalls (`149/149` `solana-sbpf` `execution.rs` PASS).

### Surface B: `LiteSVM` / Batch ELF C ABI (`include/lean_svm_jit.h`)

Exports 15 `lean_svm_jit_*` and 4 `litesvm_*` entrypoints, including multi-mode and parallel batch extensions:
- `lean_svm_jit_compile_program_with_mode(elf, elf_len, mode, &out_prog)` (`LEAN_SVM_MODE_{FULL,ON_THE_FLY,QUICK,TIERED,COMPACT}`).
- `lean_svm_jit_compile_batch_with_mode(items, count, results)`: Saturates available cores across mixed-mode ELF batches (`ParallelEmit.orderedMap` for `Full`/`Quick`/`Tiered` + Longest-Processing-Time-first `pthread` work-stealing for `Compact`/`Lazy`), preserving deterministic input-order results.
- `lean_svm_jit_program_code_len(prog)` & `lean_svm_jit_program_code(prog, &len)`.

### Surface C: Transaction Simulation Engine (`include/trjitt_sim_engine.h`)

`trjitt_sim_*` runs `simulateTransaction`, ordered bundles and batched quotes against one immutable slot snapshot. It is C17 source on top of the library, so compile it into the host:

```bash
cc -std=c17 -O3 -pthread -Iinclude ffi/trjitt_simd_batch.c sim/trjitt_sim_engine.c host.c \
   -L.lake/build/lib -lleansvm_jit -Wl,-rpath,"$PWD/.lake/build/lib" -o host
```

- **Snapshot:** `trjitt_sim_snapshot_new`, then `_set_clock` / `_set_rent` / `_set_epoch_schedule` / `_add_blockhash` / `_add_account` / `_add_program` / `_add_alt`, then `_seal`. After sealing it is shared read-only between threads.
- **Worker (one per thread):** `trjitt_sim_worker_new`, `trjitt_sim_transaction`, `trjitt_sim_bundle`, `trjitt_sim_format_rpc_json`, `trjitt_sim_result_clear`.
- **Engine (worker pool):** `trjitt_sim_engine_new`, `trjitt_sim_batch_transactions`, `trjitt_sim_quote_batch` (`TRJITT_SIM_GEAR_*`). `trjitt_sim_engine_enable_gpu` opens `libtrjitt_gpu_quote` at run time for the GPU gear; quotes the GPU cannot decide are finished on the CPU, and without a GPU nothing changes.
- **Bounds:** 128 accounts per transaction, 255 per instruction, 4,096 dirty 64-byte lines and 768 touched accounts per simulation. Running out returns `TRJITT_SIM_ERR_OVERLAY_CAPACITY`, which is not a transaction outcome: route that request to a simulator without these bounds.

What was checked, and what is not covered: [docs/provider-simulation-engine.md](docs/provider-simulation-engine.md).

### Surface D: CLI Differential Replay & Whole-ELF Decompilation (`lake exe trjitt`)

```bash
# Differential native JIT vs. formal Sbpf.runFuel execution on serialized account blobs:
.lake/build/bin/trjitt run-elf <program.so> \
  --input-file <pre_accounts.bin> --output-file <post_accounts.bin> --cu 200000 --iters 1

# Benchmark Quick & Full compilation + execution across the pinned mainnet ELF corpus:
python3 scripts/fetch_mainnet_corpus.py
.lake/build/bin/trjitt bench-mainnet corpus/mainnet --exec --quick
.lake/build/bin/trjitt bench-mainnet corpus/mainnet --breakdown
```

### Surface E: Vulkan GPU Execution & All-On-GPU Block Megakernel (`gpu/`)

The Vulkan runners pick a device by capability, not by name: `shaderInt64`, the subgroup operations they use, and the requested subgroup width, reached either through `subgroupSizeControl` (RDNA `Wave32` / `Wave64`) or because it is the device's native width (NVIDIA `Warp32`). `gpu/build_and_bench.sh` takes the width from `SUBGROUP` (default `32`); the block megakernels and `gpu/aco_jit` need `32`. `TRJITT_GPU_DEVICE=<substring>` selects among several devices in the runners built on `gpu/trjitt_gpu_runner.c`. `gpu/megakernel/build_and_bench.sh` defaults `VK_DRIVER_FILES` to the RADV driver, so set it for other vendors. The figures below were measured on an AMD Radeon RX 6750 XT (RDNA 2, Mesa RADV). The quote library (`gpu/aco_jit`, [docs/gpu-quote-library.md](docs/gpu-quote-library.md)) was also checked and measured on an NVIDIA GeForce RTX 3080 (Ampere, `Warp32`, driver 610.88, Windows 11): all its suites pass, and the receipts of every quote Gear 3 submits for the 262 mainnet DeFi fixtures are bit for bit those of the AMD GPU. The other runners have no NVIDIA measurement. Item 2 emits `gfx1031` machine code and runs on RDNA 2 only.

1. **Wave32/Wave64 Minimum-PC Batch SIMT & AOT Runner (`gpu/build_and_bench.sh`):** Executes `65,536–262,144` parallel invocations via `subgroupMin(pc)` scalar-uniform instruction fetch (`2.87B–12.05B` calls/s, `160–290 GCU/s` on RX 6750 XT), audited by `obend-rdna2` `Decode` & `Waitcnt` (`9,977` `gfx1031` instructions).
2. **Direct Verified Lean `sBPF → gfx1031` Compiler (`python3 gpu/run_direct_rdna2.py`):** Invokes `trjitt-emit-direct-rdna2` (`Trjitt/Gpu/Rdna2Emit.lean`), byte-checks every emitted dword against `llvm-mc-19`, and executes Wave64 kernels directly on hardware (`2,621,440` lane checks, `0` mismatches).
3. **Persistent Resizable-BAR Block Megakernel (`gpu/megakernel/build_and_bench.sh --prod-suite`):** Executes dependent multi-account blocks (`68–80 B/tx` BAR records) with per-account RAW/WAR/WAW Ticket-DAG scheduling, 4-deep `sol_invoke_signed_c` CPI continuation queues, atomic error rollback, and Wave32 32-bump SHA-256 / Edwards-25519 PDA search (`419,859 TPS` on `W1` Token+Fee+CPI; `111,299 TPS` / `5.34 GCU/s` on `48M`-CU `W2` AMM+PDA+CPI blocks with exact 576-account SHA-256 parity against Agave & Firedancer).
4. **Bulk Quote Library (`gpu/aco_jit`, `libtrjitt_gpu_quote.{so,a}`):** Thousands of variations of one call per batch, CPIs and later instructions of the transaction included, as a C17 library that opens Vulkan at run time. The simulation engine uses it as Gear 3 (Surface C). `TRJITT_GPU_NEEDS_CPU` in a receipt means the device makes no claim about that call. What it covers, checks and rates on both GPUs: [docs/gpu-quote-library.md](docs/gpu-quote-library.md); on mainnet DeFi transactions: [docs/mainnet-defi-5venue.md](docs/mainnet-defi-5venue.md).

---

## 3. Mechanized Proof Map (at `07b430f`: `220` Modules · `59,731` Decls · `37,921` Theorems)

`lake env .lake/build/bin/trjitt-check-env` (`Trjitt/EnvAudit.lean`) inspects every compiled `.olean` constant (including private helpers and generated match/equation lemmas) to enforce `Lean.collectAxioms ⊆ [propext, Classical.choice, Quot.sound]`, zero `sorryAx`, zero `Lean.ofReduceBool` (`bv_decide` / `native_decide`), zero `partial`/`forIn` barriers in public `*_sound`/`*_spec`/`*_e2e` statements, and zero unused propositional premises (`0` warnings across all `37,921` theorems).

| Layer | Status | Key Modules & Mechanized Guarantees |
| :--- | :---: | :--- |
| **1. sBPF `v0..v3` Verifier, Semantics & `@[csimp]` Fast Decoders** | **100% Proved** | `Trjitt/Sbpf.lean`, `Trjitt/SbpfSem.lean`, `Trjitt/LegacyRegistry.lean`, `Trjitt/DiscreteExtRegions.lean` — Agave-conformant `v0..v3` static verifier, single-load `@[csimp]` `readRawWord_eq_fast`, multi-region `extRegions` disjointness & subsumption, and `Sbpf.runFuel`. |
| **2. 16-Byte `PackedIr`, `FastFrontend` & Zero-Malloc Passes** | **100% Proved** | `Trjitt/Ir/{PackedIr,PackedSem,FastFrontend,FusedPipeline,DomWindowHoist,DeadStoreAndCopyDce,SymbolicMacroRule,DirectEntries}.lean` — Universal `∀ prog` `OutcomeObsEq` soundness for `optimizePackedQuick` and `optimizePackedFusedFull` (4-table RPO walker, frame/window RCE, dominator hoisting, `chainWindowPass`, 2-sweep CSR sparse-worklist DCE, all 19 `MacroKind`s + `.fusedCmpBranch`, and `O(1)` bitset `noInteriorLeaders_eq_fast`). |
| **3. `MachPlan`, Streamed `Plan ∘ Emit`, `ParallelEmit` & `SimdBatch`** | **100% Proved** | `Trjitt/Backend/{Reach,ReachProofs,MachPlan,TargetAdequacy,ParallelEmit,CodeSep,TargetCfgSim}.lean`, `Trjitt/SimdBatch.lean` — `@[csimp]` zero-malloc `Reach.mask_eq_fast`, `buildMachPlan_leadersWf`, `buildMachPlanWithWorkers_eq`, streamed `compileX64FusedWithWorkers` byte equivalence, `ParallelEmit.parallel_blocks`, and 4-lane SoA `SimdBatch` projection soundness. |
| **4. Canonical Adequacy Contract & ARMv8-A `LNSym` `WholeSim`** | **Proved (`SupportedArm64Ir`)** | `Trjitt/Backend/{VerifiedTarget,Arm64VerifiedTarget,Arm64ProofBase,Arm64CoreSpecs,Arm64MacroProofs,Arm64MemCallProofs,Arm64WholeSim,ColdStepperProofs}.lean` — Refutes unmetered structural `MachPlanWf` (`no_universal_adequacy`), enforces `CanonicalPlanWf` + anti-vacuity ABI observers, and proves multi-block backward loops with live stack frame memory, `callImm` + `helperCalleeRet` callee-saved restoration, universal symbolic epilogue writeback, and underfunded `cu < blockMaxCu` OOC execution over `LNSym`. |
| **5. x86-64 `ZellicX86` Machine Specs & Branch Relaxation** | **Proved (Component + Block E2E)** | `Trjitt/Backend/{X64ProofBase,X64ConstDivProofs,X64MacroProofs,X64CondMacroProofs,X64MemCallProofs,RelaxationProofs,X64VerifiedTarget}.lean` — Per-op/macro/Granlund–Montgomery division/memory/call specs over `ZellicX86` (all `QuietOracle`s), 2-pass `rel8` relaxation soundness, and concrete `ZellicX86` end-to-end execution. |
| **6. Whole-ELF Bytecode Decompiler & Universal Token-2022 Specs** | **100% Proved** | `Trjitt/Decompile/{SymStep,SymPlan,AutoLift,HigherOrderCF,TlvAlgebra,StepIndexedCpi,TransferPaths,Token2022FullSpec,V3}.lean` — Tarjan SCC `AutoLift`, all-paths mainnet `spl_token.so` `Transfer` & `TransferChecked`, and universal `spl_token_2022.so` `TransferFeeConfig` (`∀ amt, rate ≤ 10,000 bps, cap`) & `54n + 37` inductive TLV loop theorems. |
| **7. RDNA 2 GPU Reconvergence, Megakernel & Async ISA Proofs** | **Proved (Model + Direct DAGs)** | `Trjitt/Gpu/{SimtMasked,BlockMegakernel,Rdna2AsyncModel,Rdna2Certify,Rdna2Emit}.lean` & `Trjitt/Gpu/Rdna2/*` — `subgroupMin(pc)` SIMT reconvergence, Ticket-DAG `megakernel_eq_seq_consensus` & `drain`, async `vmcnt`/`lgkmcnt`/`vscnt` FIFO `waitcnt_clean_async_refines_sync`, and `compileSbpfToRdna2_sound`. |
| **8. Pure-Kernel BitVec & Frame Tactic Suite** | **100% Proved** | `Trjitt/Tactics/{BvArith,BvFlags,FrameSpec,LnsymSim,ZellicX86Sim,StepWp}.lean` — `trjitt_bv_norm`, `trjitt_bv_arith`, `trjitt_bv_flags`, disjoint bit-field normalization, `ZoneMap` framing, and the `Arm64Wp` / `X64Wp` combinators. |

---

## 4. Open Proof & Systems Roadmap

1. **Close the Global `VerifiedTarget` Instances (`21` `P0 spec.uninhabited_class` markers in `trjitt-check-env`):**
   - **ARMv8-A (`Arm64WholeSim.lean` → `VerifiedTarget Arm64Arch`):** Cover the 4 remaining cases outside `SupportedArm64Ir` (AdvSIMD/FP `UMAXV`/`UCVTF`/`FCMP` in `emitNeonPubkey`, external C `callSyscall` ABI specification, indirect `callReg` `helperColdStep`, and unpromoted slow memory helpers).
   - **x86-64 (`X64VerifiedTarget.lean` → `VerifiedTarget X64Arch`):** Glue multi-block `ZellicX86` simulations across `X64Xmm` (`MOVQ xmm <-> gpr`), `LoopSuperblock`, and `TRJITT_EXT_REGION_GROWABLE`, eliminating the `[VerifiedTarget]` typeclass binder from `Trjitt/EndToEnd.lean`.
2. **Mechanize `X64Lazy` (`Lazy` & `Compact`) & Port On-Demand `Lazy`/`Compact` Emission to ARMv8-A:**
   - Done: whatever `X64Lazy.scan` accepts, `Sbpf.verifyProgramWithConfig` accepts with the same slot count and block leaders (`scan?_sound`, `verify_sound` in `Trjitt/Backend/X64LazySound.lean`). Open: mechanize 24-block on-demand `rel32` linking and window coalescing against `ZellicX86`, and add native ARMv8-A `Lazy` / `Compact` codegen (`TRJITT_EXT_REGION_GROWABLE` & `TRJITT_EXT_REGION_COW` store retry parity is now live on ARMv8-A).
3. **Full-Validator Integration (`emberian/emberdancer`):**
   - Non-blocking background promotion is in the library (`TRJITT_HOST_FLAG_TIERED`, `TRJITT_HOST_FLAG_ASYNC`). Open: zero-copy cross-CPI account descriptors, and hybrid CPU + GPU (`BLAKE3 → LtHash`, batch `Ed25519`, and pre-decoded multi-ELF GPU sBPF Megakernel) block execution.
