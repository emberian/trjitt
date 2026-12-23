# External Collaborators & Integration Guide (`trjitt`)

This guide documents the stable C-ABI, Rust host-VM, Firedancer `flamenco`, CLI, and Vulkan / RDNA 2 GPU integration surfaces of **`trjitt`** (*trustless jit for toly*), its build and `.olean` environment verification gates, what is **kernel-proved in Lean `4.37.0-rc2` (`64,369` theorems across `458` modules at commit `f8577ce`, the last complete audit; rerun `trjitt-check-env` for the current count)**, the **open proof & systems roadmap**, and [who and what this builds on](#5-contributors-external-benchmarks--acknowledgments).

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

# 2. Run mechanical proof-purity, representation, FBIP C-IR, and .olean environment audits:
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
   - **`0` (`full`, default — x86-64 & AArch64):** Full optimizing pipeline (`copyProp ⊗ affineOrigins ⊗ spillForward ⊗ redFrameStoreElim` 4-table RPO walker, `r10` frame & dual-window RCE, `DomWindowHoist`, `chainWindowPass`, 2-sweep CSR sparse-worklist DCE, 19 certified `MacroKind`s + `.fusedCmpBranch`, `XMM5..XMM15` window/spill cache on x86-64 / 64-bit `pubkeyEq` on AArch64, `4×` metered loop superblocks, and 2-pass `rel8` relaxation).
   - **`TRJITT_HOST_FLAG_QUICK` (`1 << 1`, `quick` — x86-64 & AArch64):** Single RPO forward pass + frame/window lowering + streamed `Plan ∘ Emit` transducer + 1-pass fixups (`-39.5%` compiler cache misses, fastest warm replay on general DeFi mixes).
   - **`TRJITT_HOST_FLAG_TIERED` (`1 << 2`, `tiered`):** On x86-64, admits in zero-lift `Lazy` (`< 2 ms`, `0` upfront code bytes), promotes asynchronously in the background to `Quick` at `TRJITT_TIER1_CALLS` (default `2`) and `Full` at `TRJITT_TIER2_CALLS` (default `64`); on AArch64, admits in `Quick` and promotes asynchronously to `Full` at `TRJITT_TIER2_CALLS`. Superseded `PROT_EXEC` pages drain and unmap lock-free once active readers complete.
   - **`TRJITT_HOST_FLAG_LAZY` (`1 << 3`, `lazy` / `on_the_fly` — native on x86-64; falls back to eager `Full` on AArch64):** On x86-64, runs a 1-pass zero-allocation `v0..v3` operand & leader scan (`0` `PackedIr` slot bytes, `0` upfront native bytes; `1.9 ms` on `jupiter_v6.so`), compiling 24-block loop-prioritized regions on demand (`8.30–9.38 MB` active code across all 106 programs of mainnet slot `482,653,434`). Query `trjitt_host_active_preset` and `trjitt_host_live_code_len` for effective policy and dynamic byte accounting.
   - **`TRJITT_HOST_FLAG_COMPACT` (`1 << 4`, `compact` — native on x86-64; falls back to eager `Full` on AArch64):** Multi-threaded linear x86-64 block emission with `r10`-alias fast-frame + window coalescing and a 64-PC bitmap + byte-delta `callx` directory (`92.99 MB` upfront across 106 mainnet ELFs; `274.6 ms` 16-thread batch compile).
   - **`TRJITT_HOST_FLAG_ASYNC` (`1 << 5`, x86-64 & AArch64) — a modifier, not a sixth policy:** Alone or with `QUICK` or `TIERED` (it is rejected with `LAZY` or `COMPACT`). `trjitt_host_compile_async` and `trjitt_host_compile_with_registries_async` copy the bytecode, queue the compilation and return without entering Lean. Until the first native generation is published, `trjitt_host_exec` and `trjitt_host_async_status` return `TRJITT_HOST_NOT_READY` (`-11`) and the host runs its own interpreter. `trjitt_host_is_ready` is the cheap probe, and `trjitt_host_tier_stats` fills `TrjittTierStats`. See [docs/zero-stall-tiering.md](docs/zero-stall-tiering.md).
   - **Bare `.text`:** pass `TrjittHostConfig.text_vaddr` explicitly, with the text section address your loader reports; `callx` targets count from it. The `cfg == NULL` defaults are for programs that need no particular address.
2. **Per-Slot Specialization (`trjitt_host_specialize_for_slot`):** Partially evaluates a program on a representative `TrjittNativeCtx` plus an `unknown_input_mask` (one byte per input byte, non-zero where the byte varies per call), and fills `TrjittSlotSpecInfo` (`certified`, `prefix_steps`, `kept_slots`, `path_slots`, `total_slots`). `certified == 0` means `*out` is the unspecialized program. The result may run only on contexts that match the template outside the mask, with the same region lengths and permissions and `ext_regions_count == 0`; the host must check this. Contract, theorem and measured limits: [docs/per-slot-partial-evaluation.md](docs/per-slot-partial-evaluation.md). `trjitt_host_specialize_resume` enters from a snapshot after the shared prefix. `trjitt_host_analyze_elf` returns a static summary for a whole class of calls: a compute bound, and the input bytes any path can read or write ([docs/static-contract-analysis.md](docs/static-contract-analysis.md)).
3. **Execute Many (`trjitt_host_exec` over `TrjittNativeCtx`, `0x118` = 280 bytes; Release-Pinned Rust Adapters in [`adapters/`](adapters/)):**
   - **Release-Pinned Agave & Jito Adapters:** Use [`adapters/agave-4.3-sbpf-0.23/`](adapters/agave-4.3-sbpf-0.23/) (`solana-sbpf = 0.23.0` for Agave/Jito `v4.3.2` & `LiteSVM 0.18.3`) or [`adapters/agave-4.5-sbpf-0.27/`](adapters/agave-4.5-sbpf-0.27/) (`solana-sbpf = 0.27.0` for Agave/Jito `v4.5.0`–`v4.5.1`) via Cargo `[patch.crates-io]` — zero panics on missing/incompatible libraries, automatic `$TRJITT_LIB` / `$TRJITT_RUNTIME_DIR` / `$ORIGIN` discovery, dynamic page-rounded `mem_size()`, and clean fallback for legacy gapped `SBPFv0` and debugger/traced VMs.
   - **5 Flat 4 GiB Regions** (`rodata` at `0x1_0000_0000` or `0x0` in `v3`, `stack` at `0x2_0000_0000`, `heap` at `0x3_0000_0000`, `input` at `0x4_0000_0000`) with split read/write `(ptr, len)` views indexed in $O(1)$ via stack-resident `[roTbl, wrTbl]` tables, plus the `trjitt_host_regions_unchanged(ctx)` hint (`TRJITT_HOST_REGIONS_UNCHANGED`, `1 << 31`; a no-op on AArch64) for a fast return from non-resizing syscalls.
   - **Multi-Region `direct_mapping`, Copy-on-Write & `0`-Byte Account Realloc Growth (`TrjittExtRegion`, 32 bytes/entry, x86-64 & AArch64):**
     - Pass sorted subregions in `ext_regions_ptr[0..ext_regions_count)` (including initially `0`-byte writable or pending-COW accounts carrying an `AccessViolationHandler` payload).
     - **`TRJITT_EXT_REGION_WRITABLE` (`1 << 0`):** Direct in-bounds native stores (`1` instruction after window validation).
     - **`TRJITT_EXT_REGION_COW` (`1 << 1`):** Read-only pending-COW account (or untouched Firedancer account); first store invokes `ctx->syscall_trampoline(ctx)` with `fault_kind = TRJITT_FAULT_STORE_AV (2)`, refreshes `[roTbl, wrTbl]`, and retries seamlessly on both x86-64 and AArch64.
     - **`TRJITT_EXT_REGION_GROWABLE` (`1 << 2`):** Combinable with `TRJITT_EXT_REGION_WRITABLE` for Solana `SIMD-0033` direct-mapping accounts (including `0`-byte accounts grown via `AccountInfo::realloc` up to `10 KiB` `MAX_PERMITTED_DATA_INCREASE`) — in-bounds stores take the 1-instruction writable fast path, while stores past current `len` invoke `FAULT_STORE_AV` (`AccessViolationHandler`) to grow the account or fault cleanly with `AccessViolation` on both x86-64 and AArch64.
   - **Strictly Opt-In Native Leaf Memory Syscalls (`trjitt_host_enable_inline_mem` / `ffi/fast_mem.h`):** Executes `≤ 128 B` non-overlapping flat `sol_memcpy_`, `sol_memset_`, and `sol_memcmp_` (`10` CU) in `5.31 ns/call` inline assembly (x86-64 & AArch64); disabled by default so custom, instrumented, or traced host handlers are never bypassed without explicit certification. The Rust adapters switch it on for a program once the host has charged it the standard price for a memory call.
   - **Opt-In Memory Syscalls on Direct-Mapped Accounts (`trjitt_host_enable_region_mem(h, base_cost, bytes_per_unit)`, `ffi/region_mem.h`):** For hosts that pass a region table. The library answers `sol_memcpy_`, `sol_memmove_`, `sol_memset_` and `sol_memcmp_` when every slice lies in one region it may use and the budget covers the charge (`10` and `250` for mainnet). Faults, slices across regions, pending copy-on-write and all other syscalls reach the host's callback unchanged. Leave it off when tracing. It needs a `TrjittHostCtx`, standard syscall hashes and a stack without frame gaps; the header has the full contract, and [docs/mainnet-defi-5venue.md](docs/mainnet-defi-5venue.md#memory-syscalls-on-direct-mapped-accounts) the measurements.
4. **Eight Calls at Once (`trjitt_host_*_simd8`, x86-64 with AVX-512):** `trjitt_host_simd8_available`, `trjitt_host_compile_simd8` or `trjitt_host_compile_simd8_elf`, then `trjitt_host_exec_simd8` over up to eight `TrjittNativeCtx`, each left as `trjitt_host_exec` would leave it alone. It pays off on compute-dense programs (`4.7×` scalar `quick` on a mixing loop) and loses on token transfers (`1.9×–3.5×` slower), so measure first: [docs/avx512-native-simd8-jit.md](docs/avx512-native-simd8-jit.md).
5. **"Verify Your Code, Test Your Semantics" Dual Mode (`TRJITT_HOST_FLAG_EXEC_SEMANTICS`):**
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

- **Program store:** `trjitt_sim_program_store_new` keeps compiled programs by ELF hash and mode, shared by reference across snapshots. Pass it to `trjitt_sim_snapshot_new_in_store`; `trjitt_sim_program_store_trim` drops what no snapshot uses.
- **Next slot:** `trjitt_sim_snapshot_derive_delta(parent, changed, count)` shares everything unchanged with the parent and compiles nothing. With 100 programs and 100,000 accounts the first quote on the new tip is ready after `0.56 ms` (`p50`), with 1,000,000 accounts after `2.3 ms`.
- **Snapshot:** `trjitt_sim_snapshot_new`, then `_set_clock` / `_set_rent` / `_set_epoch_schedule` / `_add_blockhash` / `_add_account` / `_add_program` / `_add_alt`, then `_seal`. After sealing it is shared read-only between threads.
- **Worker (one per thread):** `trjitt_sim_worker_new`, `trjitt_sim_transaction`, `trjitt_sim_bundle`, `trjitt_sim_format_rpc_json`, `trjitt_sim_result_clear`.
- **Engine (worker pool):** `trjitt_sim_engine_new`, `trjitt_sim_batch_transactions`, `trjitt_sim_quote_batch` (`TRJITT_SIM_GEAR_*`). `trjitt_sim_engine_enable_gpu` opens `libtrjitt_gpu_quote` at run time for the GPU gear; quotes the GPU cannot decide are finished on the CPU, and without a GPU nothing changes.
- **Bounds:** 128 accounts per transaction, 255 per instruction, 4,096 dirty 64-byte lines and 768 touched accounts per simulation. Running out returns `TRJITT_SIM_ERR_OVERLAY_CAPACITY`, which is not a transaction outcome: route that request to a simulator without these bounds.

- **Contended batches (`sim/pool_fission.h`):** `trjitt_fission_new` groups transactions that write one pool, `trjitt_fission_extract`, `_reduce` and `_post` run the three phases, and `trjitt_fission_results` and `trjitt_fission_changed_accounts` return what in-order execution would. Only `_reduce` is serial. `trjitt_path_store_*`, `trjitt_path_record` and `trjitt_path_run` keep recorded paths across batches, and across processes in a shared region, for use inside a validator. Transactions on a recorded path report no logs, return data or inner instructions. Design, checks and limits: [docs/symbolic-pool-fission.md](docs/symbolic-pool-fission.md).

What was checked, and what is not covered: [docs/provider-simulation-engine.md](docs/provider-simulation-engine.md). On mainnet transactions of five DeFi venues it reproduces `262 / 262` that succeeded on chain ([docs/mainnet-defi-5venue.md](docs/mainnet-defi-5venue.md)).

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
4. **Bulk Quote Library (`gpu/aco_jit`, `libtrjitt_gpu_quote.{so,a}`):** Thousands of variations of one call per batch, CPIs and later instructions of the transaction included, as a C17 library that opens Vulkan at run time. The simulation engine uses it as Gear 3 (Surface C). `TRJITT_GPU_NEEDS_CPU` in a receipt means the device makes no claim about that call. On the RX 6750 XT it quotes a 7-CPI PumpSwap swap at `1.78 M/s` and a 2-CPI Whirlpool swap at `2.29 M/s`, host to host. What it covers, checks and rates on both GPUs: [docs/gpu-quote-library.md](docs/gpu-quote-library.md); on mainnet DeFi transactions: [docs/mainnet-defi-5venue.md](docs/mainnet-defi-5venue.md).

---

## 3. Mechanized Proof Map (last complete audit, `f8577ce`: `458` Modules · `94,678` Decls · `64,369` Theorems)

`lake env .lake/build/bin/trjitt-check-env` (`Trjitt/EnvAudit.lean`) inspects every compiled `.olean` constant (including private helpers and generated match/equation lemmas) to enforce `Lean.collectAxioms ⊆ [propext, Classical.choice, Quot.sound]`, zero `sorryAx`, zero `Lean.ofReduceBool` (`bv_decide` / `native_decide`), zero `partial`/`forIn` barriers in public `*_sound`/`*_spec`/`*_e2e` statements, and zero unused propositional premises (`0` warnings). It also lists typeclasses nobody has instantiated: `26` markers at `f8577ce`, `21` of them for `VerifiedTarget` (see the [roadmap](#4-open-proof--systems-roadmap)). `scripts/check_no_sins.py` covers the newer files too: no `sorry`, `bv_decide`, `native_decide` or `ofReduceBool` in the `657` Lean files under `Trjitt/`.

| Layer | Status | Key Modules & Mechanized Guarantees |
| :--- | :---: | :--- |
| **1. sBPF `v0..v3` Verifier, Loader, Semantics & `@[csimp]` Fast Decoders** | **100% Proved** | `Trjitt/ElfReloc.lean` with `ElfReloc{,Loader,Sbpf}Proofs.lean` (a theorem for each file the loader refuses; agreement with `solana-sbpf` itself is tested), `Trjitt/Sbpf.lean`, `Trjitt/SbpfSem.lean`, `Trjitt/LegacyRegistry.lean`, `Trjitt/DiscreteExtRegions.lean` — Agave-conformant `v0..v3` static verifier, single-load `@[csimp]` `readRawWord_eq_fast`, multi-region `extRegions` disjointness & subsumption, and `Sbpf.runFuel`. |
| **2. 16-Byte `PackedIr`, `FastFrontend` & Zero-Malloc Passes** | **100% Proved** | `Trjitt/Ir/{PackedIr,PackedSem,FastFrontend,FusedPipeline,DomWindowHoist,DeadStoreAndCopyDce,SymbolicMacroRule,DirectEntries}.lean` — Universal `∀ prog` `OutcomeObsEq` soundness for `optimizePackedQuick` and `optimizePackedFusedFull` (4-table RPO walker, frame/window RCE, dominator hoisting, `chainWindowPass`, 2-sweep CSR sparse-worklist DCE, all 19 `MacroKind`s + `.fusedCmpBranch`, and `O(1)` bitset `noInteriorLeaders_eq_fast`). |
| **3. `MachPlan`, Streamed `Plan ∘ Emit`, `ParallelEmit` & `SimdBatch`** | **100% Proved** | `Trjitt/Backend/{Reach,ReachProofs,MachPlan,TargetAdequacy,ParallelEmit,CodeSep,TargetCfgSim}.lean`, `Trjitt/SimdBatch.lean` — `@[csimp]` zero-malloc `Reach.mask_eq_fast`, `buildMachPlan_leadersWf`, `buildMachPlanWithWorkers_eq`, streamed `compileX64FusedWithWorkers` byte equivalence, `ParallelEmit.parallel_blocks`, and 4-lane SoA `SimdBatch` projection soundness. |
| **4. ARMv8-A Images over `LNSym`** | **Whole programs, unoptimized; part of optimized** | `Trjitt/Backend/{Arm64WholeSim,Arm64ProgramSim,Arm64TxRun,Arm64Cold*}.lean` — `solana_tx_run_mem`: a covered program without `callx`, on a transaction with up to 2,048 accounts and the built-in syscalls, returns the interpreter's exit code, units, halt pc and result, and leaves its final bytes in the caller's memory. The check accepts `3,546 / 3,546` blocks of unoptimized SPL Token, `1,810 / 3,546` of `Quick` and `1,909 / 3,644` of `Full`. |
| **5. x86-64 Images over `ZellicX86`** | **Whole programs, unoptimized and optimized** | `Trjitt/Backend/{X64WholeSim,X64ProgramSim,X64TxRun,X64LiftedRun,X64WindowWitness}.lean` — `lifted_universal_tx_run_mem`: every verified program of every sBPF version without the optimizer (image under 2 GiB / 3). `quick_solana_run_mem`, `full_solana_run_mem`: every optimized program `coverB` accepts; SPL Token passes for `Quick` (`3,546 / 3,546`) and for `Full` (`3,644 / 3,644`). Same conclusion as on ARM64, final bytes of every region and account included. Also 2-pass `rel8` relaxation. |
| **6. Whole-ELF Bytecode Decompiler & Universal Token-2022 Specs** | **100% Proved** | `Trjitt/Decompile/{SymStep,SymPlan,AutoLift,HigherOrderCF,TlvAlgebra,StepIndexedCpi,TransferPaths,Token2022FullSpec,V3}.lean` — Tarjan SCC `AutoLift`, all-paths mainnet `spl_token.so` `Transfer` & `TransferChecked`, and universal `spl_token_2022.so` `TransferFeeConfig` (`∀ amt, rate ≤ 10,000 bps, cap`) & `54n + 37` inductive TLV loop theorems. |
| **7. RDNA 2 GPU Reconvergence, Megakernel & Async ISA Proofs** | **Proved (Model + Direct DAGs)** | `Trjitt/Gpu/{SimtMasked,BlockMegakernel,Rdna2AsyncModel,Rdna2Certify,Rdna2Emit}.lean` & `Trjitt/Gpu/Rdna2/*` — `subgroupMin(pc)` SIMT reconvergence, Ticket-DAG `megakernel_eq_seq_consensus` & `drain`, async `vmcnt`/`lgkmcnt`/`vscnt` FIFO `waitcnt_clean_async_refines_sync`, and `compileSbpfToRdna2_sound`. |
| **8. Pure-Kernel BitVec & Frame Tactic Suite** | **100% Proved** | `Trjitt/Tactics/{BvArith,BvFlags,FrameSpec,LnsymSim,ZellicX86Sim,StepWp}.lean` — `trjitt_bv_norm`, `trjitt_bv_arith`, `trjitt_bv_flags`, disjoint bit-field normalization, `ZoneMap` framing, and the `Arm64Wp` / `X64Wp` combinators. |
| **9. `Lazy` Runtime** | **Components** | `Trjitt/Backend/X64Lazy*.lean` — `verify_sound`, block lowering and metering, `rel32` linking, `runtime_stage_offsets`, `scanRun_covers_all`, `runtime_run_contract`. No whole-program theorem. |
| **10. 8-Lane AVX-512 Selection** | **Proved for the selected operations** | `Trjitt/Backend/{Simd8Select,Simd8SelectSound,Simd8MemCtrlProofs}.lean` — `native_run_sound`: every lane follows its own `Sbpf.runFuel` trace. Not the encoded bytes, and not `ffi/trjitt_simd8.c`. |
| **11. Partial Evaluation & Static Analysis** | **100% Proved** | `Trjitt/Ir/{SlotSpec*,JoinExplore}.lean`, `Trjitt/Analysis/*` — residual programs, snapshot resume and contract summaries, with paths merged at join points (`run_good`, `joinState_sound`). The host must check that a call matches the template. |
| **12. Split Execution on One Pool** | **Proved (Model)** | `Trjitt/Decompile/PoolFission{,Slice,Gpu,Witness}.lean` — `split_fission_batch_sound`, `concolic_split_execution_sound`: the three-phase executor equals sequential `execTx`. The C engine in `sim/` is tested against in-order execution, not proved. |

A block count is a native evaluation of a check that is proved sound. A program is covered only when all its blocks are.

---

## 4. Open Proof & Systems Roadmap

1. **`VerifiedTarget` instances.** x86-64 has one, `X64Safe.target`, without premises, and the C library calls its compiler. ARM64 has the same statement for every output of the two pipelines (`pipeline_adequate`), and no instance for arbitrary programs of the intermediate form. `Trjitt/Backend/X64ContractGaps.lean` shows why each clause of the contract is there.
2. **x86-64.**
   - A theorem that `coverB` accepts what the optimizers write. Today the compiler evaluates it for each program and writes out the memory operations of the blocks it rejects.
   - Machine-level loop superblocks on AArch64, and on x86-64 those behind window guards or of two blocks. Programs with manual frame bumps (v1, v2).
3. **ARM64.**
   - Window guards and the resolver loop over the account table. All missing `Full` blocks have them.
   - Transaction theorems for programs with `callx`.
4. **`Lazy`, `Compact` and 8-lane code, end to end**, against `ZellicX86` and a machine model of AVX-512 (none exists here). ARM64 has no `Lazy` or `Compact` code generator.
5. **The C, Rust and GLSL around the generated code** is trusted and tested: W^X pages, threads, syscall trampolines, `sim/`, the adapters, the GPU shaders and drivers.
6. **Speed inside Agave.** An outside comparison found the space between `trjitt` and a faster engine ([below](#5-contributors-external-benchmarks--acknowledgments)). The adapters now answer memory syscalls in the library, enter native code directly, and tell a host how much of stack and heap to clear. [docs/running-block-race.md](docs/running-block-race.md) has the measurements and how to repeat them.
7. **Full-Validator Integration ([`emberian/emberdancer`](https://github.com/emberian/emberdancer)):**
   - Done: 200 consecutive mainnet slots with `200 / 200` signed bank hashes in `2.75 s` on 8 tiles, `4.0×` upstream Firedancer on the same tiles, kept paths included. It has not voted on mainnet.
   - Non-blocking background promotion is in the library (`TRJITT_HOST_FLAG_TIERED`, `TRJITT_HOST_FLAG_ASYNC`). Open: zero-copy cross-CPI account descriptors, and hybrid CPU + GPU (`BLAKE3 → LtHash`, batch `Ed25519`, and pre-decoded multi-ELF GPU sBPF Megakernel) block execution.

---

## 5. Contributors, External Benchmarks & Acknowledgments

**Formal specifications**

- [`leanprover/LNSym`](https://github.com/leanprover/LNSym): the ARMv8-A semantics, by Shilpi Goel, Siddharth Bhat and contributors (Amazon). Vendored in `Arm/`, `Specs/` and `Tactics/`.
- [`Zellic/x86-formal-verification-research`](https://github.com/Zellic/x86-formal-verification-research): the x86-64 and Linux process semantics. Vendored in `ZellicX86/`.
- `Obend`: the RDNA 2 instruction decoder and wait-counter checks behind the GPU proofs and audits.

Pinned revisions and licenses are in [`NOTICE`](NOTICE).

**Runtimes and engines**

- [`aeyakovenko/lean-svm-jit`](https://github.com/aeyakovenko/lean-svm-jit) by Anatoly Yakovenko: the sBPF semantics here are adapted from it, and it is a baseline in the benchmarks.
- Anza's `agave` and `solana-sbpf`, and Jump's Firedancer: the behavior `trjitt` has to match, and the baselines it is measured against.
- LiteSVM: the oracle for the simulation engine. Mesa RADV: the compiler behind the GPU kernels.

**External benchmarks**

- [The block race](https://github.com/BastianMIllan/rattlesnake/tree/main/research/block-race) in Bastian Milan's `rattlesnake` replays 128 consecutive mainnet blocks (`484,198,511..484,198,638`, `28,868` transactions) on one Zen 4 core inside Agave `4.5.1`, with rules frozen beforehand and every bank hash checked. It ran `trjitt` at `07b430f`, preset `full`:

  | Engine | Transactions | vs. Agave | Inside programs | vs. Agave |
  | :--- | ---: | :---: | ---: | :---: |
  | Agave `4.5.1` (`solana-sbpf 0.27.0`) | `6,655 ms` | `1.00×` | `4,470 ms` | `1.00×` |
  | Agave with `solana-sbpf 0.32.0` | `5,586 ms` | `1.20×` | `3,469 ms` | `1.30×` |
  | `lean-svm-jit` | `5,369 ms` | `1.24×` | `3,321 ms` | `1.34×` |
  | **`trjitt full`** | **`4,768 ms`** | **`1.39×`** | **`2,729 ms`** | **`1.65×`** |
  | Fang, compiler only | `3,912 ms` | `1.69×` | `1,962 ms` | `2.26×` |
  | Fang | `1,512 ms` | `4.38×` | `868 ms` | `5.20×` |

  Fang, `rattlesnake`'s own engine, is the fastest: its compiler alone ran programs `1.39×` as fast as `trjitt`. In a separate series emberdancer, with `trjitt` inside and without kept paths, took `2,147 ms` against `6,975 ms` for Agave and `1,664 ms` for Fang.

  **Repeated with current versions** (`trjitt` `d3955df`, emberdancer `1513406`, 23 December 2026) on the same blocks, with the race's replay program and judge, one isolated Zen 5 core, 10 rounds, every run right:

  | Engine | Transactions | vs. Agave | Inside programs | vs. Agave |
  | :--- | ---: | :---: | ---: | :---: |
  | Agave `4.5.1` | `7,456 ms` | `1.00×` | `5,210 ms` | `1.00×` |
  | `trjitt quick`, adapter alone | `4,751 ms` | `1.57×` | `2,633 ms` | `1.99×` |
  | Fang, compiler only, host unchanged | `4,285 ms` | `1.74×` | `2,190 ms` | `2.39×` |
  | `trjitt quick` with our host patch | `4,547 ms` | `1.65×` | `2,502 ms` | `2.09×` |
  | Fang, compiler only, as raced | `4,043 ms` | `1.85×` | `2,046 ms` | `2.56×` |
  | emberdancer | `1,813 ms` | `4.16×` | `1,382 ms` | `3.79×` |
  | Fang | `1,626 ms` | `4.61×` | `978 ms` | `5.36×` |

  Fang is still the fastest, by `1.10×` over emberdancer where the first race had `1.29×`. Kept paths change nothing on these blocks. [All rows, intervals, limits and how to repeat it](docs/running-block-race.md#results-on-the-blocks-of-the-race).

  **Fang's machine code has a proof since 22 December 2026**, of another kind than `trjitt`'s. A [checker](https://github.com/BastianMIllan/rattlesnake/tree/main/fang) written and proved in [Rattle](https://github.com/anthropics/rattle) reads the x86-64 code of each program next to its bytecode before it may run. By its author's count it accepted all 622 programs in 208 blocks for which Fang writes code. The raced engine is older than the checker. We ran the newer one with the checker and without, and found no difference in speed. What each proof covers:

  | | `trjitt` | Fang |
  | :--- | :--- | :--- |
  | What is proved | the compiler; optimized plans pass a proved check per program | a checker that reads the finished code of each program |
  | Machine model | Zellic's x86-64 and LNSym's ARMv8-A, written by others | Rattle's x86-64 |
  | Targets | x86-64, ARMv8-A | x86-64 |
  | When units run out | fails as the specification does | may run on for some instructions, then fails with the same error |
  | Not proved | C and Rust runtime, syscalls | Rust runtime, syscalls, signature checks, account loading |

**AI co-authors.** Most commits were written with AI models, named in their `Co-Authored-By` trailers: Anthropic's Claude Opus 5.5, Claude Opus 5.6 and Claude Fable 5.2, OpenAI's GPT-6.3 Astra, Google's Gemini 4 Carbon and Gemini 4 Neon, and Moonshot AI's Kimi.

To report a result, a mismatch or a gap in a theorem statement, open an issue at [emberian/trjitt](https://github.com/emberian/trjitt/issues).
