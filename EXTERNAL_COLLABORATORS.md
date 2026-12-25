# Integrating trjitt, and what is proved about it

For people who put `trjitt` into a validator, a simulator or a benchmark, and for people who want to check or extend its proofs. The [README](README.md) says what `trjitt` is and how fast it is. This guide has the interfaces, the build and its checks, a map of the proofs, the open work, and [who and what this builds on](#5-contributors-external-benchmarks--acknowledgments).

Which preset suits which host: [docs/drop-in-performance-multiplier.md](docs/drop-in-performance-multiplier.md). How to measure it: [docs/running-block-race.md](docs/running-block-race.md).

- [1. Build and check](#1-build-and-check)
- [2. Interfaces](#2-interfaces)
- [3. Map of the proofs](#3-map-of-the-proofs)
- [4. Open work](#4-open-work)
- [5. Contributors, External Benchmarks & Acknowledgments](#5-contributors-external-benchmarks--acknowledgments)

---

## 1. Build and check

Lean `v4.37.0-rc2` is needed to build; `elan` picks it from `lean-toolchain`. Hosts that only load the library need no Lean (step 5).

```bash
# 1. The Lean library with its proofs, the C library, the command line tool, the audit, the RDNA 2 compiler:
lake build Trjitt libleansvm_jit trjitt trjitt-check-env trjitt-emit-direct-rdna2

#   .lake/build/lib/libleansvm_jit.so  (.dylib on macOS)   the library, for dlopen or linking
#   .lake/build/bin/trjitt                                 run, fuzz, benchmark
#   .lake/build/bin/trjitt-check-env                       the audit of every compiled declaration

# 2. Forbidden shortcuts, allocations in the generated C, and the audit:
python3 scripts/check_no_sins.py
python3 scripts/check_lean_perf.py
lake env .lake/build/bin/trjitt-check-env

# 3. Every test in tests/, with a line for each and the reason for what is skipped; or some of them by name:
python3 scripts/fetch_mainnet_corpus.py
tests/run_all.sh
tests/run_all.sh cabi_conformance runtime_bundle_churn

# 4. The machine models against this processor, and random programs against the interpreter:
.lake/build/bin/trjitt test-semantics
.lake/build/bin/trjitt fuzz 5000

# 5. A bundle that needs no Lean on the target machine (tests/run_all.sh makes one and tests it with 256 threads):
./scripts/package_runtime.sh ./trjitt-runtime

# 6. The adapters for solana-sbpf 0.23.0 and 0.27.0:
./adapters/verify_adapters.sh
```

About the library in a process that is not ours:

- **Symbols.** The library exports only the names in `ffi/libleansvm_jit.{version,exports}`, all of them beginning with `lean_svm_jit_`, `litesvm_` or `trjitt_`. The Lean runtime (`libleanshared`) is a second library beside it. If you use `dlopen`, open `libleansvm_jit` with `RTLD_LOCAL`; it finds the runtime itself.
- **The bundle.** `trjitt-runtime/` holds the headers, the library, the Lean runtime and `manifest.json` with the ABI version, `ctx_size_bytes`, target, `glibc` baseline, number of exported symbols and SHA-256 of each file. Its libraries find each other relative to themselves.
- **Threads.** Compilation uses as many workers as `TRJITT_THREADS` says, else as many CPUs as the process may use. Background compilation has threads of its own (`TRJITT_BG_THREADS`, 1 to 4, by default 2 with 8 or more workers and else 1; `TRJITT_BG_PROMO_WORKERS`, 1 to 16). A thread of the host that compiles, verifies, or links a cold `Lazy` region is registered with the Lean runtime the first time and released when it exits. Running warm native code calls no Lean function.

---

## 2. Interfaces

Every entry point compiles through the same Lean exports, [`Trjitt/CAbiExports.lean`](Trjitt/CAbiExports.lean).

### Surface A: a host with its own memory map (`include/trjitt_host.h`)

For Agave, Firedancer, and any host that maps accounts itself and answers system calls.

#### The context, and its size

`trjitt_host_exec` takes a `TrjittNativeCtx` that the host allocates. **It is `0x918` = 2,328 bytes. Until commit `573e1ac` (23 December 2026) it was 280 bytes.** A host built against an older header that loads a newer library hands over too small a structure, and compiled code or the library can read and write behind its end.

- `lean_svm_jit_abi_version()` did not change with the size, so it does not detect this. Compare `trjitt_host_ctx_size()` with your own `sizeof` when you load the library, and refuse to go on if they differ. Both adapters do that. For a host that embeds the context in a `TrjittHostCtx`, compare `trjitt_host_embed_ctx_size()` too.
- Take the header and the library from the same commit.
- Offsets `0x00` to `0xF0` are frozen. The fault details lie at `0xF8` to `0x104`, the region table's address and length at `0x108` and `0x110`, and from `0x118` on there is `uint32_t region_guess[512]`.

`region_guess` makes the lookup of accounts faster. For an address, word `(vaddr >> 13) % 512` says which entry of the region table to try first, one word per 8 KiB page.

- A guess is checked before it is used. Any content is safe, garbage and stale entries included, and the proofs assume nothing about it.
- The library writes to it: a lookup that had to search stores what it found. The array has to be writable memory of its own for each context that runs.
- After you change `ext_regions_ptr` or `ext_regions_count`, call `trjitt_host_guess_regions(ctx)`. This is optional and saves the first searches.
- There is no need to clear it, before the first run or between runs.

#### Presets

`TrjittHostConfig.flags`, or `TRJITT_OPT_PRESET` for the process:

| Flag | x86-64 | ARM64 |
| :--- | :--- | :--- |
| `0`, `full` (default) | All optimizer passes, all 19 fused idioms, short branches | The same passes, without the vector-register cache |
| `TRJITT_HOST_FLAG_QUICK` (`1 << 1`) | One optimizer pass; about as fast as `full` on mixed mainnet blocks | The same |
| `TRJITT_HOST_FLAG_TIERED` (`1 << 2`) | Starts as `lazy`; in the background `quick` after `TRJITT_TIER1_CALLS` calls (2) and `full` after `TRJITT_TIER2_CALLS` (64) | Starts as `quick`, then `full` |
| `TRJITT_HOST_FLAG_LAZY` (`1 << 3`) | Scans the text once (`1.9 ms` for `jupiter_v6.so`) and compiles regions of up to 24 blocks when they first run | Compiles with `full` |
| `TRJITT_HOST_FLAG_COMPACT` (`1 << 4`) | Linear emission with shared helpers; about half the code of `quick` | Compiles with `full` |

`trjitt_host_active_preset` tells which one a program really has, and `trjitt_host_live_code_len` how much code it holds now. Code that a better version replaced is unmapped when its last reader has left.

- `TRJITT_HOST_FLAG_ASYNC` (`1 << 5`) is a modifier, for `full`, `quick` and `tiered`. `trjitt_host_compile_async` and `trjitt_host_compile_with_registries_async` copy the bytecode, queue the work and return. Until native code is there, `trjitt_host_exec` returns `TRJITT_HOST_NOT_READY` (`-11`) and the host runs its own interpreter. `trjitt_host_is_ready` is the cheap question, `trjitt_host_tier_stats` the detailed one. See [docs/zero-stall-tiering.md](docs/zero-stall-tiering.md).
- If you compile a bare text section, set `TrjittHostConfig.text_vaddr` to the address your loader reports. Targets of `callx` count from it.
- `TrjittHostConfig.order` names blocks to place first, for code that runs together to lie together. It cannot make a program wrong. Not read by `lazy`. How to learn an order: [docs/block-order.md](docs/block-order.md).

#### Memory and accounts

- **Flat regions.** Read-only data (at `0x1_0000_0000`, or `0x0` in v3), stack, heap and input, each with separate lengths and pointers for reading and writing.
- **Accounts in place.** `ext_regions_ptr` points to a table of `TrjittExtRegion`, 32 bytes each, sorted by address. Flags of an entry:
  - `TRJITT_EXT_REGION_WRITABLE` (`1 << 0`): stores inside its length go straight to memory.
  - `TRJITT_EXT_REGION_COW` (`1 << 1`): the first store calls `ctx->syscall_trampoline(ctx)` with `fault_kind = TRJITT_FAULT_STORE_AV` (2). The host makes the account private and updates the entry, and the store is tried again.
  - `TRJITT_EXT_REGION_GROWABLE` (`1 << 2`), together with `WRITABLE`: a store past the current length makes the same call, so the host can grow the account (`AccountInfo::realloc`, at most 10 KiB) or let it fail. Accounts of length 0 work.
- `trjitt_host_regions_unchanged(ctx)` in a system-call handler says that no mapping changed, and saves the refresh. Never call it when answering a fault.
- **Memory system calls without the host.** Both are off unless you ask, because they bypass your handler. Leave them off when you trace.
  - `trjitt_host_enable_inline_mem`: `sol_memcpy_`, `sol_memset_` and `sol_memcmp_` up to 128 bytes, for hosts without a region table.
  - `trjitt_host_enable_region_mem(h, base_cost, bytes_per_unit)`: all four memory calls, with a region table, when every slice lies in one region it may use and the budget covers the charge (`10` and `250` on mainnet). Everything else reaches your handler unchanged. It needs a `TrjittHostCtx`, standard system-call hashes and a stack without frame gaps. Contract in the header, measurements in [docs/mainnet-defi-5venue.md](docs/mainnet-defi-5venue.md#memory-syscalls-on-direct-mapped-accounts).

#### Adapters for Agave and Jito

[`adapters/agave-4.3-sbpf-0.23/`](adapters/agave-4.3-sbpf-0.23/) replaces `solana-sbpf 0.23.0` (Agave and Jito `v4.3.2`, LiteSVM `0.18.3`), [`adapters/agave-4.5-sbpf-0.27/`](adapters/agave-4.5-sbpf-0.27/) replaces `0.27.0` (`v4.5.0` and `v4.5.1`), through `[patch.crates-io]`. If the library is missing or does not fit, they log it once and use Agave's own compiler. Programs of v0 with stack gaps and traced runs take that way too. See [adapters/README.md](adapters/README.md).

#### More entry points

- **Specialization for a slot** (`trjitt_host_specialize_slot` and `trjitt_host_specialize_slot_ext`; `trjitt_host_specialize_for_slot` and `trjitt_host_specialize_resume` are older and see no sysvars): give a representative context, the slot's sysvars, and masks with one byte per input byte (and, for `trjitt_host_specialize_slot_ext`, per direct-mapped external account subregion in `unknown_ext_masks`), non-zero where calls differ. `certified == 0` means you got the unspecialized program. The result may run only on contexts that match the template outside the masks, with the same region lengths and permissions (`trjitt_host_specialize_slot` requires `ext_regions_count == 0`, while `trjitt_host_specialize_slot_ext` specializes and snapshot-resumes directly over `ext_regions_ptr[0 .. ext_regions_count)` preserving 10 KiB growth gaps and per-subregion write flags). The library does not check that; the host must. [docs/per-slot-partial-evaluation.md](docs/per-slot-partial-evaluation.md).
- **Standalone proved C99 kernels** (`include/trjitt_token_kernel.h`, `include/trjitt_early.h`): header-only `static inline` functions emitted deterministically from [`Trjitt/Decompile/CKernel.lean`](Trjitt/Decompile/CKernel.lean) with zero Lean runtime dependency: SPL Token `Transfer`/`TransferChecked` cost & eligibility, and 4-tier early-execution account validation, overlay witnesses, and selective chunk commit ([docs/running-before-the-turn.md](docs/running-before-the-turn.md)).
- **Static summary** (`trjitt_host_analyze_elf`): for a whole class of calls, a bound on compute units and the input bytes any path can read or write. [docs/static-contract-analysis.md](docs/static-contract-analysis.md).
- **Eight calls at once** (`trjitt_host_*_simd8`, AVX-512): each lane ends as `trjitt_host_exec` would leave it. It is `4.7×` as fast as scalar `quick` on a compute loop and `1.9×–3.5×` slower on token transfers, so measure first. [docs/avx512-native-simd8-jit.md](docs/avx512-native-simd8-jit.md).
- **The Lean interpreter as an engine** (`TRJITT_HOST_FLAG_EXEC_SEMANTICS`, or `SBPF_JIT_BACKEND=trjitt-sem` in `solana-sbpf`): runs `Trjitt.Sbpf.runFuel`, the specification itself, behind the same context and your system calls. It declines a v0 stack with gaps between the frames, which `47` of the `149` execution tests of `solana-sbpf 0.27.0` want; the others pass.

### Surface B: whole ELF files (`include/lean_svm_jit.h`)

15 `lean_svm_jit_*` and 4 `litesvm_*` functions. `lean_svm_jit_compile_program_with_mode` takes a mode (`LEAN_SVM_MODE_{FULL,ON_THE_FLY,QUICK,TIERED,COMPACT}`), `lean_svm_jit_compile_batch_with_mode` compiles many programs on all cores and returns results in the order of the input, and `lean_svm_jit_program_code` gives the machine code.

The same header has the checker for synthesized traces. `trjitt_certify_fission_tape` returns 1 when a recorded trace is proved, 0 when it is refused. `trjitt_keep_run` records one run of a program that calls no other, proves the trace, and returns code for it that is checked too.

### Surface C: transaction simulation (`include/trjitt_sim_engine.h`)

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

- **Contended batches (`sim/pool_fission.h`):** `trjitt_fission_new` groups transactions that write one pool, `trjitt_fission_extract`, `_reduce` and `_post` run the three phases, and `trjitt_fission_results` and `trjitt_fission_changed_accounts` return what in-order execution would. Only `_reduce` is serial. `trjitt_path_store_*`, `trjitt_path_record`, `trjitt_path_run` and `trjitt_path_run_write` store, record and run synthesized traces across batches, and across processes in a shared region, for use inside a validator (`trjitt_path_run_write` runs a zero-copy pre-guard prologue over read-only account views and invokes a write callback lazily only after every guard holds; `TRJITT_SIM_HOST_NONCE` normalizes host-applied durable nonces). `trjitt_path_record` stores a trace only if the checker written in Lean proves it. Runs take no lock. The caller puts the accounts of lookup tables in their places first (`trjitt_sim_tx_resolve`). Transactions on a trace report no logs, return data or inner instructions. Design, checks and limits: [docs/symbolic-pool-fission.md](docs/symbolic-pool-fission.md).

What was checked, and what is not covered: [docs/provider-simulation-engine.md](docs/provider-simulation-engine.md). On mainnet transactions of five DeFi venues it reproduces `262 / 262` that succeeded on chain ([docs/mainnet-defi-5venue.md](docs/mainnet-defi-5venue.md)).

### Surface D: the command line

```bash
# One program on serialized accounts, native code against the Lean interpreter:
.lake/build/bin/trjitt run-elf <program.so> \
  --input-file <pre_accounts.bin> --output-file <post_accounts.bin> --cu 200000 --iters 1

# Mainnet programs: fetch, compile, run:
python3 scripts/fetch_mainnet_corpus.py
.lake/build/bin/trjitt bench-mainnet corpus/mainnet --exec --quick
.lake/build/bin/trjitt bench-mainnet corpus/mainnet --breakdown
```

### Surface E: Vulkan GPUs (`gpu/`)

The Vulkan runners pick a device by capability, not by name: `shaderInt64`, the subgroup operations they use, and the requested subgroup width, reached either through `subgroupSizeControl` (RDNA `Wave32` / `Wave64`) or because it is the device's native width (NVIDIA `Warp32`). `gpu/build_and_bench.sh` takes the width from `SUBGROUP` (default `32`); the block megakernels and `gpu/aco_jit` need `32`. `TRJITT_GPU_DEVICE=<substring>` selects among several devices in the runners built on `gpu/trjitt_gpu_runner.c`. `gpu/megakernel/build_and_bench.sh` defaults `VK_DRIVER_FILES` to the RADV driver, so set it for other vendors. The figures below were measured on an AMD Radeon RX 6750 XT (RDNA 2, Mesa RADV). The quote library (`gpu/aco_jit`, [docs/gpu-quote-library.md](docs/gpu-quote-library.md)) was also checked and measured on an NVIDIA GeForce RTX 3080 (Ampere, `Warp32`, driver 610.88, Windows 11): all its suites pass, and the receipts of every quote Gear 3 submits for the 262 mainnet DeFi fixtures are bit for bit those of the AMD GPU. The other runners have no NVIDIA measurement. Item 2 emits `gfx1031` machine code and runs on RDNA 2 only.

1. **Batches of one program** (`gpu/build_and_bench.sh`): 65,536 to 262,144 executions at a time. The shader compiler's output was decoded and its wait counters checked (`9,977` instructions).
2. **sBPF to `gfx1031` machine code** (`python3 gpu/run_direct_rdna2.py`): runs `trjitt-emit-direct-rdna2` (`Trjitt/Gpu/Rdna2Emit.lean`), compares every emitted word with `llvm-mc-19`, and executes the result (`2,621,440` lanes, no mismatch). Programs of v3 without loops.
3. **Whole blocks** (`gpu/megakernel/build_and_bench.sh --prod-suite`): dependent transactions in one submission, with ordering by account, inner calls, rollback and the search for derived addresses. `419,859` transactions per second on token payments and `111,299` on swap blocks of 48 M compute units, with the same final accounts as Agave and Firedancer. It runs kernels written for these workloads, not arbitrary programs.
4. **Bulk quotes** (`gpu/aco_jit`, `libtrjitt_gpu_quote.{so,a}`): Thousands of variations of one call per batch, CPIs and later instructions of the transaction included, as a C17 library that opens Vulkan at run time. The simulation engine uses it as Gear 3 (Surface C). `TRJITT_GPU_NEEDS_CPU` in a receipt means the device makes no claim about that call. On the RX 6750 XT it quotes a 7-CPI PumpSwap swap at `1.78 M/s` and a 2-CPI Whirlpool swap at `2.29 M/s`, host to host. What it covers, checks and rates on both GPUs: [docs/gpu-quote-library.md](docs/gpu-quote-library.md); on mainnet DeFi transactions: [docs/mainnet-defi-5venue.md](docs/mainnet-defi-5venue.md).

---

## 3. Map of the proofs

The last complete-build audit, at `0cdc353` (25 December 2026), covered `1,027` modules and `161,843` declarations with `0` P0 findings and `0` warnings (at `53db6dc` on 24 December: `1,024` modules, `158,602` declarations and `104,086` theorems, `0` P0 and `0` warnings; `HEAD` tracks `1,035` Lean files under `Trjitt/`). It found no axiom beyond Lean's three standard ones. What the audit checks is in the [README](README.md#the-audit).

| Part | State | Where, and what it says |
| :--- | :--- | :--- |
| 1. Loader, verifier, semantics | Proved; agreement with `solana-sbpf` tested | `Trjitt/Sbpf.lean`, `SbpfSem.lean`, `ElfReloc*.lean`, `LegacyRegistry.lean`, `DiscreteExtRegions.lean`. A theorem for each kind of file the loader refuses. |
| 2. Optimizers | Proved for every program | `Trjitt/Ir/`. `optimizePackedQuick` (single-pass linear frame/window lowering) and `optimizePackedFusedFull` keep the observable outcome; the in-place versions of all passes equal the plain ones; `RodataFold.lean` (`foldRodata_sound`) folds compile-time `.rodata` constant loads under `RodataPinned`. |
| 3. Plan, block order, threads | Proved | `Trjitt/Backend/{MachPlan,BlockOrder,ParallelEmit,TargetCfgSim}.lean`. Any layout hint places every block once; parallel planning and batches give sequential bytes. |
| 4. x86-64 images | Proved for whole programs, unoptimized, `Quick` and `Full` | `Trjitt/ExportsProved.lean` (`registries_export`, `image_x64`, `image_x64_ends`), `Trjitt/Backend/X64Inst.lean` (`X64Safe.target`), `X64TxRun.lean`, `X64MemCall*.lean` (shared wrapper-call `memcpy`/`memmove`/`memset`/`memcmp` routines). Nothing is checked at compile time: `covered_of_planned` (`X64PlannedCover.lean`) covers every program in the contract. |
| 5. ARM64 images | Proved for whole programs, unoptimized, `Quick` and `Full` | `Trjitt/ExportsProved.lean` (`image_arm64`, `image_arm64_ends`), `Trjitt/Backend/Arm64TargetCompile.lean` (`pipeline_adequate`), `Arm64TxRun.lean`. As on x86-64, `callx` included. Every planned block is covered (`Arm64PlannedCover.covered_of_planned`). A program with a conditional branch that does not reach gets no image (`-7`); none of 388 mainnet programs has one. |
| 6. Decompiler, token programs | Proved | `Trjitt/Decompile/{AutoLift,HigherOrderCF,TlvAlgebra,TransferPaths,Token2022FullSpec}.lean`. All paths of SPL Token's `Transfer` and `TransferChecked`; Token-2022 transfers with fees on one account layout, and the extension scan on others. |
| 7. RDNA 2 | Proved on models | `Trjitt/Gpu/`. Lanes that follow the smallest program counter; the block executor equals sequential execution; `compileSbpfToRdna2_sound` with asynchronous memory counters, for programs without loops. |
| 8. `Lazy` | Parts proved | `Trjitt/Backend/X64Lazy*.lean`. Scan, lowering, linking, helper offsets, contract of the linked image. No theorem about whole programs. |
| 9. 8-lane AVX-512 | Selection and encoding proved | `Trjitt/Backend/Simd8*.lean`, `Trjitt/Avx512{CodecSound,EmitSound}.lean`. No machine model of AVX-512, and nothing about `ffi/trjitt_simd8.c`. |
| 10. Partial evaluation, static analysis | Proved | `Trjitt/Ir/SlotSpec*.lean`, `JoinExplore.lean`, `Trjitt/Analysis/`. Generalized over direct-mapped `extRegions` (`SlotEnv.matches_ofExtRegions`, `specializeProg_ext_sound`, `snapshotResume_sound`). The host has to check that a call matches the template. |
| 11. Split execution | Proved as a model | `Trjitt/Decompile/PoolFission*.lean`, `Trjitt/PoolFissionClmm.lean`. The C engine in `sim/` is tested. |
| 12. Synthesized traces | Every trace is proved before it may run | `Trjitt/Decompile/FissionTape*.lean` (`certifyFissionTape_sound`, `certifyFissionTape_budget`), `TapeKept.lean` (`kept_sound`). Through calls between programs, addresses derived from any user's seeds, hashes, return data. The machine code a store makes of a trace is proved too (`TapeRun.lean`, `x64_paths_run`, `arm64_paths_run`). Not covered: the comparison of forms, the runtime's checks around programs, the C that sets up a run and stores its results. |
| 13. Merged trace graphs & monotonic handover | Proved by construction; off unless a host asks | `Trjitt/Decompile/Kind*.lean`, `Trjitt/SkewSpan.lean`: constructive synthesis (`KindSynth.synthesize`, `knit_follows`, `synthesized_sound`, `script_lies`, zero second-pass checker), runtime calls (`kept_kind_sound`), rollback (`undo_sound`, `kept_kind_clean`), built-in syscalls (`builtin_obeys`), and monotonic mid-execution handover to the compiled base image without rollback (`KindHandover`: `FollowsH.sound`, `handover_packed_resume_sound`, `handover_journal_commit_sound`, `knitH_follows`; `SkewSpan.stitchSkew`, `KindHandoverStitch.kindHandover_stitch_sound`). `KindTrace`, `KindBuild` and `KindLower` give advice and are not trusted. `ffi/kind_run.h` is C and tested. |
| 14. Standalone C99 kernels | Proved AST equality; C99 printer trusted & tested | `Trjitt/Decompile/CKernel.lean`, `TokenKernel.lean`, `EarlyKernel*.lean`, `VerifiedTokenFastPath.lean`. Typed first-order C99 AST (`CFn`, `CHeader`) proved equal to `TokenKernel` and 4-tier `EarlyKernel` (`transferFn_sound`, `changedOvFn_sound`, `accountTier_take_sound`), emitted deterministically to `include/trjitt_token_kernel.h` and `include/trjitt_early.h`. |
| 15. Tactics | | `Trjitt/Tactics/`. Fixed-width arithmetic, flags, memory framing and symbolic steps, without `bv_decide`. |

A count of blocks is a native evaluation of a check that is proved sound, not a kernel theorem.

---

## 4. Open work

1. **ARM64: branches that do not reach.** In an image over 1 MiB the reach of conditional branches is tested and not proved: an island's stubs are not counted in its budget, and a block longer than an island needs far branches to its stubs. A program with one that does not reach is not compiled (`-7`).
2. **`Lazy`, `Compact` and 8-lane code, end to end.** The last needs a machine model of AVX-512. ARM64 has no generator for `Lazy` or `Compact`.
3. **Specialization on real DeFi traffic.** Synthesized traces for more concentrated-liquidity swaps, and for transactions that create, resize or close accounts. Merged trace graphs that are much faster than the programs, and a validator that runs them. Partial evaluation for any trader and not one wallet, in less than seconds, and for Raydium CLMM and Meteora DAMM v2, where it prunes nothing. How the methods relate: [README](README.md#specializing-defi-four-methods-and-how-they-fit-together).
4. **Speed.** Fang is still faster inside programs ([below](#5-contributors-external-benchmarks--acknowledgments)). Inside Agave, much of the clock is the host's work around inner calls.
5. **C, Rust and GLSL** around the generated code are trusted and tested, not proved.
6. **[emberdancer](https://github.com/emberian/emberdancer).** It replays 200 consecutive mainnet slots with `200 / 200` signed bank hashes, on 8 tiles `3.2×` as fast as upstream with compiled programs. How the faster rows were measured, and with what: [README](README.md#in-emberdancer). It has not voted on mainnet. Open there: passing account descriptors through inner calls without copying, and GPU help for hashing and signatures.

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
  | `trjitt full` | `4,768 ms` | `1.39×` | `2,729 ms` | `1.65×` |
  | Fang, compiler only | `3,912 ms` | `1.69×` | `1,962 ms` | `2.26×` |
  | Fang | `1,512 ms` | `4.38×` | `868 ms` | `5.20×` |

  Fang, `rattlesnake`'s own engine, is the fastest: its compiler alone ran programs `1.39×` as fast as `trjitt`. In a separate series emberdancer, with `trjitt` inside and without synthesized traces, took `2,147 ms` against `6,975 ms` for Agave and `1,664 ms` for Fang.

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

  In that series Fang was `1.10×` as fast as emberdancer, where the first race had `1.29×`. Synthesized traces change nothing on these blocks.

  **Later the same day, with a [learned block order](docs/block-order.md)** (`trjitt` `9978fbf`, emberdancer `96eff5e`), a series of its own, 10 rounds. The race lets emberdancer replay the window once before the clock starts; Agave and Fang do not get that, so both cases are here:

  | Engine | Transactions | vs. Fang | Inside programs |
  | :--- | ---: | :---: | ---: |
  | Fang, as raced | `1,706 ms` | `1.00×` | `1,030 ms` |
  | emberdancer, window replayed once before | `1,651 ms` | `1.02×` | `1,223 ms` |
  | emberdancer, first replay of the window | `1,760 ms` | `0.96×` | `1,290 ms` |

  With the warm-up the two are level. Without it Fang is `1.04×` as fast and won every round. Inside programs Fang is `1.19×` as fast as emberdancer with its warm-up; emberdancer makes that up at the signatures and in the work around programs. [All rows, intervals, limits and how to repeat it](docs/running-block-race.md#results-on-the-blocks-of-the-race).

  **Fang's machine code has a proof since 22 December 2026**, of another kind than `trjitt`'s. A [checker](https://github.com/BastianMIllan/rattlesnake/tree/main/fang) written and proved in [Rattle](https://github.com/anthropics/rattle) reads the x86-64 code of each program next to its bytecode before it may run. By its author's count it accepted all 622 programs in 208 blocks for which Fang writes code. The raced engine is older than the checker. We ran the newer one with the checker and without, and found no difference in speed. What each proof covers:

  | | `trjitt` | Fang |
  | :--- | :--- | :--- |
  | What is proved | the compiler itself for every verified program (`covered_of_planned`, no per-program coverage check; ARM64 checks branch reachability in images over 1 MiB) | a checker that reads the finished code of each program |
  | Machine model | Zellic's x86-64, written by others; LNSym's ARMv8-A, also from outside, with a dozen instructions of ours | Rattle's x86-64 |
  | Targets | x86-64, ARMv8-A | x86-64 |
  | When units run out | fails as the specification does | may run on for some instructions, then fails with the same error |
  | Not proved | C and Rust runtime, syscalls | Rust runtime, syscalls, signature checks, account loading |

**AI co-authors.** Most commits were written with AI models, named in their `Co-Authored-By` trailers: Anthropic's Claude Opus 5.5, Claude Opus 5.6 and Claude Fable 5.2, OpenAI's GPT-6.3 Astra, Google's Gemini 4 Carbon and Gemini 4 Neon, and Moonshot AI's Kimi.

To report a result, a mismatch or a gap in a theorem statement, open an issue at [emberian/trjitt](https://github.com/emberian/trjitt/issues).
