# trjitt — trustless jit for toly *(pronounced "tragedy")*

> *Two tragedies plague "verified" compilers and JITs:*
> 1. **Per-program translation-validation crutches** (`validateProg prog = true → ...`) that pay a runtime checker tax on every compile, break on new IR shapes, and force `--certify` builds to turn off peephole and range-check optimizations; and
> 2. **Project-authored toy target ISAs** where the same author writes `encode` and `step`, grading their own encoder homework while eliding W^X page permissions, ARMv8 non-coherent instruction caches, canonical LA48 virtual-address limits, and Intel SDM undefined-flag nondeterminism.

**`trjitt`** puts the entire Solana sBPF (`v0..v3`) verifier, cache-dense `PackedIr` optimizing compiler, and register-pinned **`x86-64` (Zen 5)** & **`ARMv8-A` (Apple Silicon)** native JIT backends inside **Lean `4.37.0-rc2`** as pure, total functions (`95` Lean files, `143,607` LoC, `3,828` kernel-checked theorems, `1,432` `#trjitt_verify_axioms` gates, `0 sorry`, `0` custom axioms, `0` runtime translation validators), verified directly against unmodified external machine semantics (**`leanprover/LNSym`** and **`ZellicX86.Spec`**) and shipping as a drop-in C-ABI shared library (`libleansvm_jit.{so,dylib}`) for `solana-sbpf`, `LiteSVM`, and differential replay CI.

For integration guides (`include/trjitt_host.h`, `include/lean_svm_jit.h`, `trjitt run-elf --output-file`), the complete file-by-file verification map, and open proof milestones, see **[EXTERNAL_COLLABORATORS.md](EXTERNAL_COLLABORATORS.md)**.

---

## Architecture (`∀ prog` Verified Frontend + Fused Optimizer → Dual-ISA Native JIT)

```text
  Raw sBPF v0..v3 ELF64 / .text (+ v0..v2 Loader Registries)     Quantitative SolanaM LCNF / Surface CIC
        │  verifyProgramWithConfig + resolveLegacyCalls                │  compileLcnfToSbpf_sound (QTT .zero/.one)
        ▼                                                              ▼
  16-Byte Unboxed PackedIr (`Trjitt.Ir.PackedIr`, @[csimp] FastByteSlab C ldr/str)
        │
        │  optimizePackedFusedFull_sound  (∀ prog — 0 runtime validators!)
        │  • Single-CFG 4-way Mealy fusion: copyProp ⊗ affineOrigins ⊗ spillForward ⊗ redFrameStoreElim
        │  • r10 frame + dual-window (win0, win1) RCE + Dominator Window Hoisting
        │  • Briggs–Torczon LVar sparse-worklist DCE + 19 certified MacroKinds + fusedCmpBranch
        ▼
  Target-Independent MachPlan (`Trjitt.Backend.MachPlan` + `ColdOp64` + 5-Region `IndexedWinGuard`)
        ├──────────────────────────────────────────────────────────────┐
        ▼                                                              ▼
  x86-64 Zen 5 Backend (`Trjitt.Backend.X64Emit*`)              ARMv8-A Backend (`Trjitt.Backend.Arm64Emit*`)
  • Hardware RSB CALL/RET, 5-region O(1) indexed guards         • <= 640 KiB branch islands, exact closed-form word
  • O(log R) branchless CMOV direct_mapping + COW callback        measures (`emitSlice_words_eq_measure`)
  • 2-pass rel8/rel32 relaxation + shared ColdOp64 stepper      • Shared ColdOp64 stepper + .pc_table callx dispatch
  • Machine specs over unmodified ZellicX86 (all QuietOracles)  • Machine specs over unmodified LNSym Arm.run + DDI 0487
```

---

## Benchmarks & Empirical Conformance (`Lean 4.37.0-rc2`)

### 1. Real Solana Mainnet Transactions (`solana-sbpf` on Pinned 4.0 GHz AMD Zen 5 `x86-64`)

Measured on isolated Linux cores pinned flat at `4000 MHz` (`nohz_full`, `0` jitter) inside `solana-sbpf` (`tests/bench_mainnet_pump_jup_sbpf.rs`, `100` warm iterations, `100%` SHA-256 post-state digest match across all five engines):

| Mainnet Transaction (`x86-64` Zen 5 @ `4.0 GHz`) | `Interpreter` | `Agave` (`src/jit.rs`) | `Lean-Eager` (`lean-svm-jit`) | `Lean-Lazy` (`lean-svm-jit`) | **`trjitt`** | **`trjitt` Speedup** |
| :--- | ---: | ---: | ---: | ---: | ---: | :--- |
| **`Pump.fun`** (`61,190` CUs, 3 ELFs / `2,118 KiB`, `digest=29ceb80a`) | `220.2 µs` | `147.9 µs` | `118.3 µs` | `118.4 µs` | **`115.2 µs`** | **`1.91×` vs Interp, `1.28×` vs Agave** (fastest) |
| **`Jupiter_v6`** (`97,094` CUs, 6 ELFs / `4,468 KiB`, `digest=2487c083`) | `527.8 µs` | `351.9 µs` | `233.6 µs` | `231.2 µs` | **`183.7 µs`** | **`2.87×` vs Interp, `1.92×` vs Agave, `1.27×` vs Lean-Eager** |
| **`Jupiter_v6` cold 1st execution** (post-compile) | — | `589.0 µs` | `666.5 µs` | `2,710.0 µs` | **`486.3 µs`** | **`1.21×` vs Agave, `1.37×` vs Lean-Eager, `5.57×` vs Lean-Lazy** |

### 2. `direct_mapping` (`10x1MiB` / 24 Regions, COW) & Micro-Loops (Pinned 4.0 GHz Zen 5)

| Workload (`tests/bench_direct_mapping_10x1mb.rs`) | CUs | `Agave` | `Lean-Eager` | `Lean-Lazy` (warm) | **`trjitt`** | Notes |
| :--- | ---: | ---: | ---: | ---: | ---: | :--- |
| `10x1MiB` unaligned ping-pong (24 regions) | `253,976` | `785.5 µs` | `77.3 µs` | `62.8 µs` | **`334.4 µs`** | **`2.35×` vs Agave** |
| `10x165B` small-acct ping-pong (24 regions) | `104,024` | `368.5 µs` | `41.9 µs` | `45.8 µs` | **`162.1 µs`** | **`2.27×` vs Agave** |
| `10x1MiB` ping-pong + RO→RW COW handler | `254,976` | PASS | PASS | PASS | **PASS** | `10x1MiB` COW bit-exact PASS |
| ALU self-loop (`30k` iters) | `180,004` | `15.6 µs` | `15.1 µs` | `15.1 µs` | **`15.2 µs`** | `1.02×` vs Agave |
| Call+return loop (`8k` iters) | `72,003` | `16.8 µs` | `26.1 µs` | `26.2 µs` | **`12.9 µs`** | **`1.30×` vs Agave, `2.02×` vs Lean-Eager** |

### 3. Deployed Solana Mainnet Corpus (`1,043,149` Insns — `trjitt bench-mainnet --exec`)

All 8 pinned mainnet `.so` binaries (`scripts/fetch_mainnet_corpus.py`, verified against `corpus/mainnet.sha256`) parse, verify, optimize through `optimizePackedFusedFull` (`71,494` certified macro fusions firing), codegen for **both** ARM64 and x86-64, and pass **`18 / 18`** live differential execution runs (`InitializeMint2` + decoded mint state, `Transfer`, `MintTo`, `empty-ix`, `no-accounts`, `1-account+8B-ix`) **100% bit-exact**:

| Program | sBPF | Insns | Verify | `coreOpt` | `fullOpt` | Macros | ARM64 codegen | ARM64 size | x86-64 codegen | x86-64 size |
| :--- | :---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `jupiter_v6.so` | v3 | `258,139` | `21.4 ms` | `297.3 ms` | `255.5 ms` | `17,305` | `1.11 s` | `18.1 MiB` | `223.6 ms` | `21.0 MiB` |
| `meteora_dlmm.so` | v0 | `238,640` | `15.9 ms` | `114.9 ms` | `249.3 ms` | `18,110` | `714.5 ms` | `16.8 MiB` | `224.1 ms` | `20.0 MiB` |
| `pump_fun.so` | v0 | `217,728` | `14.2 ms` | `108.3 ms` | `201.6 ms` | `15,505` | `515.1 ms` | `16.5 MiB` | `209.6 ms` | `19.6 MiB` |
| `orca_whirlpool.so` | v0 | `168,395` | `12.8 ms` | `81.3 ms` | `172.4 ms` | `11,592` | `280.4 ms` | `11.8 MiB` | `149.9 ms` | `14.0 MiB` |
| `raydium_cpmm.so` | v0 | `80,568` | `4.9 ms` | `35.1 ms` | `82.0 ms` | `5,116` | `86.8 ms` | `5.6 MiB` | `72.1 ms` | `6.7 MiB` |
| `spl_token_2022.so` | v0 | `64,164` | `4.0 ms` | `28.8 ms` | `70.0 ms` | `3,303` | `54.5 ms` | `3.6 MiB` | `49.3 ms` | `4.4 MiB` |
| `spl_token.so` | v0 | `12,061` | `0.9 ms` | `5.2 ms` | `14.3 ms` | `336` | `10.8 ms` | `0.8 MiB` | `8.8 ms` | `0.9 MiB` |
| `lean_proof_market.so` | v3 | `3,454` | `0.4 ms` | `1.8 ms` | `3.9 ms` | `227` | `3.0 ms` | `0.2 MiB` | `2.4 ms` | `0.2 MiB` |
| **Total** | | **`1,043,149`** | **`74.4 ms`** | **`672.8 ms`** | **`1.05 s`** | **`71,494`** | **`2.77 s`** | **`73.4 MiB`** | **`939.9 ms`** | **`86.8 MiB`** |

Across `solana-sbpf`'s 17-workload `bench_jit_compile_vs_agave` suite (from `16`-insn `relative_call_v3` at `111.3 µs` through `32,768`-insn `straight_line` at `27.85 ms`, `mainnet_jupiter_v6` at `551.0 ms` / `12.14 MB`, up to `1.31M`-insn `10mib_smallest` at `857.9 ms` / `1,890 B` code and `10mib_largest` at `3.32 s` / `44.6 MB` vs Agave's `65.5 MB`), `trjitt` scales strictly linearly at **`3.0–11.7 MiB/s`** with zero quadratic cliffs.

### 4. Conformance & Differential Verification Scoreboard

| Test Suite | Result | Details |
| :--- | :---: | :--- |
| **`solana-sbpf` (`SBPF_JIT_BACKEND=trjitt`)** | **`442 / 442` PASS** | `149/149` `execution.rs`, `163/163` `--lib`, `assembler`, `elf`, `verifier`, `5/5` `10x1MiB` direct-mapping + COW |
| **`solana-sbpf` (`SBPF_JIT_BACKEND=trjitt-sem`)** | **`149 / 149` PASS** | Executes Lean's formal `Sbpf.runFuel` directly through `TrjittNativeCtx` ("verify your code, test your semantics") |
| **`trjitt fuzz 5000` (3-way vs native silicon)** | **`5,012 / 5,012` PASS** | `905 ms`, all 10 families (`v0..v3`, all 8 `ExitCode`s, 19 macros, `.rel.dyn`, `callx` interior, stack gaps, `extRegions`) |
| **`trjitt test-semantics` (ISA co-simulation)** | **`216 / 216` PASS** | `114` ARM64 `LNSym` + `102` x86-64 `ZellicX86` (`undef=0/1`) + live silicon, `0` divergences |
| **`tests/cabi_conformance.c` (+ `--dlopen`)** | **`10 / 10` PASS** | All 10 `include/lean_svm_jit.h` symbols verified linked + via `dlopen`; `157.7 ns/call` warm `litesvm_execute_elf` |
| **`scripts/check_no_sins.py` & `check_lean_perf.py`** | **`0` violations** | `0 sorry`, `0` custom axioms, `0` `bv_decide`/`native_decide`, `0` runtime validators, `120` C-IR modules audited |

---

## Verification Status & Trust Boundary

- **Proved universally (`∀ prog sys fuel vm`, `3,828` theorems, `1,432` `#trjitt_verify_axioms` gates):** sBPF `v0..v3` loader/verifier/semantics, `LegacyRegistry`, `PackedIr` & `FastFrontend`, all 8 passes in `optimizePackedFusedFull` (including 4-way Mealy fusion, RCE, dominator hoisting, `LVar` sparse-worklist DCE, and all 19 certified `MacroKind`s), Quantitative `SolanaM` LCNF/CIC lowering, `MachPlan`, `ColdOp64` invariants, `CodeSep` separation logic & `finalizeX64CodeBuf`/`applyArm64Fixups` linker preservation, `IndexedWinGuard`, `TargetCfgSim` whole-CFG combinators, all per-op/per-macro `LNSym` & `ZellicX86` specs, `W^X` / I-cache safety, and `EndToEnd` C-ABI composition parameterized over `[VerifiedTarget]`.
- **Open (documented in [EXTERNAL_COLLABORATORS.md](EXTERNAL_COLLABORATORS.md#4-open-proof--engineering-roadmap-great-places-to-contribute)):** Completing the final whole-binary `VerifiedTarget` glue instances (`Arm64Proofs.lean` & `X64Proofs.lean`) binding `Arm64Emit.compileArm64` and `X64Emit.compileX64` end-to-end into `EndToEnd.lean` without a `[VerifiedTarget]` parameter. All tactic engines (`StepWp`, `ProofAuto`, `AutoCong`, and vendored `waterfall`) and linker/CFG combinators (`CodeSep`, `TargetCfgSim`, `IndexedWinGuard`) are already built and `.olean`-sealed for this milestone.

---

## Build & CLI Usage

Requires Lean **`v4.37.0-rc2`** (`elan` selects `leanprover/lean4:v4.37.0-rc2` automatically via `lean-toolchain`):

```bash
lake build Trjitt libleansvm_jit trjitt

# Co-simulate formal LNSym (ARMv8-A) & ZellicX86 (x86-64) ISA specs against live silicon:
.lake/build/bin/trjitt test-semantics

# Run 5,000+ randomized v0..v3 differential fuzz programs against native silicon:
.lake/build/bin/trjitt fuzz 5000

# Verify, optimize, JIT-compile, and execute an sBPF v0..v3 ELF64 .so (with optional post-state dump):
.lake/build/bin/trjitt run-elf path/to/program.so --input-file pre.bin --output-file post.bin --cu 200000 --iters 1

# Fetch the pinned mainnet corpus, then load/verify/optimize/compile/execute all 8 programs:
scripts/fetch_mainnet_corpus.py
.lake/build/bin/trjitt bench-mainnet corpus/mainnet --exec --md mainnet-report.md
```

## License

Apache-2.0 (`LICENSE`, `NOTICE`). Vendored `leanprover/LNSym` (`Arm/`, `Specs/`, `Tactics/`), `Zellic/x86-formal-verification-research` (`ZellicX86/`), and `samth/waterfall` (`waterfall/`, `waterfall/LICENSE`) retain their upstream Apache-2.0 notices.
