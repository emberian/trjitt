# trjitt — trustless jit for toly *(pronounced "tragedy")*

merry christmas to toly! the GPU backend in here is kickass, but I hit the AI usage wall before the readme could be updated and ... well ... you weren't a good enough boy to earn an *effortful* christmas present.

# BEGIN AI SLOP: BEWARNED

> *Three tragedies plague "verified" JIT compilers:*
> 1. **Per-program translation-validation crutches** (`validateProg prog = true → ...`) that pay a runtime checker tax on every compile, break on new CFG/IR shapes, and force certified builds to disable peephole and range-check optimizations;
> 2. **Self-authored toy target ISAs** where the same author writes `encode` and `step`, grading their own encoder homework while eliding W^X page permissions, ARMv8 non-coherent instruction caches, canonical LA48 virtual-address limits, and Intel SDM undefined-flag nondeterminism; and
> 3. **Naive functional compiler representations** (`Array (Option Insn)`, boxed `List BitVec` code buffers, `RC=2` record-update clones, and eta-expanded closures) that make verified compilers orders of magnitude slower than systems compilers and drown every proof in boilerplate.

**`trjitt`** is a Lean `4.37.0-rc2` verified Solana sBPF (`v0..v3`) optimizing JIT compiler targeting **`x86-64`** (AMD Zen 5 / Linux) and **`ARMv8-A`** (Apple Silicon / Linux). It puts the ELF64 relocation loader, Agave-conformant `v0..v3` verifier, cache-dense 16-byte `PackedIr` fused optimizer, target-independent `MachPlan` + `ColdOp64` planner, and register-pinned dual-ISA native code generators inside Lean as **pure, total functions** — with **`0 sorry`**, **`0` custom axioms**, **`0` `bv_decide`/`native_decide`**, **`0` mirror emitters**, and **`0` runtime translation validators** — anchored directly against unmodified external ISA semantics (**`leanprover/LNSym`** and **`ZellicX86.Spec`**).

It ships as a single drop-in shared library (`libleansvm_jit.{so,dylib}`) and CLI (`trjitt`) embedding directly into [`solana-sbpf`](https://github.com/aeyakovenko/sbpf/pull/1) (`SBPF_JIT_BACKEND=trjitt` and `SBPF_JIT_BACKEND=trjitt-sem`), `LiteSVM` (`include/lean_svm_jit.h`), and differential transaction replay CI (`trjitt run-elf --input-file ... --output-file ...`).

- **Integration guide, C-ABI reference, and open proof roadmap:** [EXTERNAL_COLLABORATORS.md](EXTERNAL_COLLABORATORS.md)
- **Live `solana-sbpf` backend PR:** [`aeyakovenko/sbpf#1`](https://github.com/aeyakovenko/sbpf/pull/1)

---

## Highlights at a Glance

- **Faster than Agave, `Lean-Eager`, and `Lean-Lazy` on real Solana mainnet transactions (`x86-64` Zen 5 @ `4.0 GHz` flat):**
  - **`Pump.fun`** (`61,190` CUs, 3 ELFs): **`115.2 µs`** warm median (`1.91×` vs Interpreter, `1.28×` vs Agave, fastest overall; `100%` SHA-256 digest match).
  - **`Jupiter_v6`** (`97,094` CUs, 6 ELFs): **`183.7 µs`** warm median (`2.87×` vs Interpreter, `1.92×` vs Agave, `1.27×` vs `Lean-Eager`; cold 1st execution `486.3 µs` also beats Agave `589.0 µs`, `Lean-Eager` `666.5 µs`, and `Lean-Lazy` `2,710.0 µs`).
- **`442 / 442` `solana-sbpf` conformance** under `SBPF_JIT_BACKEND=trjitt` (`149/149` `execution.rs`, `163/163` unit tests, `assembler`, `elf`, `verifier`, `5/5` `10x1MiB` `direct_mapping` + copy-on-write) **AND `149 / 149` `execution.rs` PASS** under `SBPF_JIT_BACKEND=trjitt-sem` (*"verify your code, test your semantics"* — running Lean's formal `Sbpf.runFuel` directly through `TrjittNativeCtx`).
- **`5,012 / 5,012` 3-way differential fuzz programs** (`905 ms`), **`216 / 216` ISA co-simulation cases** (`LNSym` + `ZellicX86` vs live silicon), **`10 / 10` `include/lean_svm_jit.h` C-ABI tests** (+ `dlopen`, `157.7 ns/call` warm), and **`8 / 8` deployed mainnet `.so` monoliths** (`1,043,149` instructions, `18/18` bit-exact native runs).
- **Compiled proof audit** checks every theorem and safe definition in the built Trjitt modules against the three allowed axioms, including private helpers and generated declarations.

---

## Compiler Architecture

```text
  Raw sBPF v0..v3 ELF64 / .text (+ v0..v2 Loader Registries)       Quantitative SolanaM LCNF / Surface CIC
        │  ElfReloc.loadRelocatedElf + LegacyRegistry                    │  CicSound + QTT LinearCheck (.zero / .one)
        │  Sbpf.verifyProgramWithConfig (SIMD-0166..0377)                │  compileLcnfToSbpf_sound (ParallelMoves)
        ▼                                                                ▼
  ┌──────────────────────────────────────────────────────────────────────────────────────────────────────────┐
  │ 16-Byte Unboxed `PackedIr` (`Trjitt/Ir/PackedIr.lean`, `FastByteSlab` @[csimp] 1-insn C ldr/str)        │
  │ Single-pass `verifyRawToPackedFast = verifyRawToPacked` + universal `runPackedIrFuel_lift_eq_sbpf`      │
  └────────────────────────────────────────────────────┬─────────────────────────────────────────────────────┘
                                                       │  optimizePackedFusedFull_sound (∀ prog, 0 validators!)
                                                       │  1. Single shared `(cfg, flow, mprot)` summary
                                                       │  2. 4-way Mealy fusion (`HeaderRpoSpec.fuse`):
                                                       │     copyProp ⊗ affineOrigins ⊗ spillForward ⊗ redFrameStoreElim
                                                       │  3. `r10` dynamic frame + dual-window `(win0, win1)` RCE
                                                       │  4. Dominator window hoisting (`DomWindowHoist`)
                                                       │  5. `LVarU16Slab` Briggs–Torczon sparse-worklist DCE
                                                       │  6. 19 certified `MacroKind`s + `.fusedCmpBranch` (`MacroRules`)
                                                       ▼
  ┌──────────────────────────────────────────────────────────────────────────────────────────────────────────┐
  │ Target-Independent `MachPlan` (`Trjitt/Backend/MachPlan.lean`, `ColdOp.lean`, `IndexedWinGuard.lean`)   │
  │ • Coalesced block-entry CU accounting (`1 SUB + 1 JL` / block) + exact mid-block trap refund tables     │
  │ • 1-branch guarded dual-window slices (`SliceKind.plain | guarded1 | guarded2`)                         │
  │ • Shared 8-byte `ColdOp64` bytecode pool for cold OOC, window-deopt, and `.pc_table`-tagged mid-`callx` │
  └────────────────────────────────────┬────────────────────────────────────────┬────────────────────────────┘
                                       ▼                                        ▼
  x86-64 Zen 5 Backend (`X64Emit*` + `X64ColdStepper`)         ARMv8-A Backend (`Arm64Emit*` + `Arm64ColdStepper`)
  • Hardware RSB `CALL`/`RET` + `O(1)` unwind from any depth   • Hardware `BL`/`RET` + `<= 640 KiB` branch islands
  • 5-region `O(1)` stack `[roTbl, wrTbl]` indexed guards      • Exact closed-form word counts (`emitSlice_words_eq_measure`)
  • Out-of-line branchless `CMOV` `O(log R)` `ext_regions`     • 1-cycle preheader-hoisted `RORV` + `LDP`/`STP` pairs
  • `EXT_REGION_COW` callback + live table refresh             • 5-region `O(1)` indexed guards + `ext_regions` helper
  • 2-pass `rel8`/`rel32` relaxation (`finalizeX64CodeBuf`)    • `W^X` + ARMv8 non-coherent I-cache (`dc cvau`/`ic ivau`)
  • Machine specs over unmodified `ZellicX86` (all oracles)    • Machine specs over unmodified `LNSym` + DDI 0487 div/msub
```

---

## Deep Dive: Key Engineering & Verification Techniques

### 1. Concrete Lean 4 Runtime Efficiency (Zero "Functional Compiler Tax")
Lean 4 compiles pure code with reference-counted in-place mutation (**FBIP**), but naive functional code silently destroys it. Every hot data structure in `trjitt` is engineered to compile down to flat, unboxed C loops and audited mechanically by `scripts/check_lean_perf.py`:

- **16-Byte Unboxed `PackedIr` + `@[csimp]` `FastByteSlab` (`Trjitt/Ir/PackedIr.lean`, `Trjitt/FastByteSlab.lean`):** Every sBPF/IR slot lives in a contiguous 16-byte `ByteArray` (`0` boxed `Array (Option Insn)` arrays anywhere in the pipeline). `baReadU16LE`/`baWriteU32LE`/`baWriteU64LE` compile via `@[csimp]` to single-instruction C `ldr`/`str` primitives while remaining 100% proved equal to pure Lean byte operations.
- **Zero-Allocation Dataflow Tables (`Trjitt/ArenaSlabs.lean`, `Trjitt/Ir/FusedPipeline.lean`, `Trjitt/Ir/FastLiveness.lean`):**
  - `FastCopyTable` packs all 11 guest copy-equivalences into a single unboxed `UInt64` register (`0` heap allocations).
  - `SlotCache` and `OriginTable` use `O(1)` active-bitmask / generation-stamped clears (`curGen + 1`, eliminating 80,000+ `zeroByteArray` allocations per compile on `jupiter_v6.so`) and `O(1)` empty fast-exits on kills and diamond meets.
  - `LVarU16Slab` + Briggs–Torczon `CsrPreds` sparse worklist computes backward liveness in `O(changed edges)` instead of `O(k · N)` full sweeps, proved bit-for-bit equal to the full-sweep least fixpoint by antisymmetry (`livenessFixpoint_eq_sparseWorklist`).
  - Ghost proof fields in RPO accumulators are wrapped in `Erased` (compiled to `lean_box(0)` so `RC=1` in-place mutation is preserved), and pass entrypoints are arity-1 concrete-return wrappers to prevent Lean 4 LCNF arity-merging from hoisting `buildExactFlow` into inner loops.
- **Linear-Destructured `CodeBuf` + Bulk `ByteArray.copySlice` (`Trjitt/Backend/FastFinalize.lean`):** All emitter state updates destructure `CodeBuf` / `EmitState` linearly (`0` `{ b with bytes := ... }` `RC=2` clones across 120 audited C-IR modules), and x86-64 `rel8` branch relaxation copies straight-line spans via bulk `memcpy` (`exact := false`) and 1-store `baWriteU32LE` patching.

### 2. Single-CFG 4-Way Mealy Fusion & 19 Certified Hardware Superinstructions
- **`HeaderRpoSpec.fuse` (`Trjitt/Ir/FusedPipeline.lean`):** Rather than running separate passes that repeatedly rebuild CFG and liveness tables, `FusedPipeline` composes four forward dataflow analyses (`copyProp ⊗ affineOrigins ⊗ spillForward ⊗ redFrameStoreElim`) as a single RPO Mealy transducer over one shared `(cfg, flow, mprot)` summary, with cross-block diamond `meet` and universal `OutcomeObsEq` preservation proved once by product-invariant lifting.
- **Symbolic Macro Verification (`Trjitt/Ir/SymbolicMacroRule.lean`, `Trjitt/Ir/WindowRefinement.lean`, `Trjitt/Ir/MacroRules.lean`):** All **19 `MacroKind` superinstructions** — `rot64Imm`, `rot32Imm`, `csel64`, `boolCset64`, `satSub64`, `uMin64`, `uMax64`, `zextShift64`, `sextShift64`, `ubfx64`, `shiftAdd64`, `leaImm64`, `u128Add`, `u128Sub`, Granlund–Montgomery `constUdiv64`/`constUdiv32`, 32-byte `pubkeyEqBranch`, `winLoadPair64`, `winStorePair64` — plus `.fusedCmpBranch` are proved via compositional symbolic window refinement (`StutterTrace` + `LiveQuotientRel`) with exact Solana consensus CU metering on both taken and not-taken paths, including mid-macro out-of-compute halt PCs.

### 3. Shared `ColdOp64` Bytecode Stepper & `.pc_table`-Tagged Mid-Block `callx`
In real Solana DeFi binaries (`jupiter_v6.so` has `264,934` slots, `214,298` of which are interior non-leader slots), emitting native cold handlers for out-of-compute blocks, window-guard deopts, and interior `callx` landing pads bloats code size by `3–4×` and generates `>1M` branch fixups.

`trjitt` solves all three with one compact **8-byte `ColdOp64` bytecode interpreter** emitted once per binary (`Trjitt/Backend/ColdOp.lean`, `X64ColdStepper.lean`, `Arm64ColdStepper.lean`):
- **OOC & Window Deopt:** Qualify for a 10–15 byte stub indexing `.cold_raw_pool` directly over optimized `ir.slots` (un-windowing `.fastWin*`, `.fastFrame*`, `.frameBump`, `.nop 1`, and `.winLoadPair64`/`.winStorePair64` with exact `DEOPT` CU refund restoration around `EXT_REGION_COW` stores).
- **Interior `callx` (`.callReg`):** Because `.pc_table` sits at the end of `CodeBuf`, every hot `.directLeader` target has a strictly negative signed 32-bit displacement (`< 0`). Interior non-leader slots and `.empty` (`LDDW` 2nd slots) store a positive tagged word offset `0x40000000 | wordOff` (`> 0`, `0` interior machine code, `0` interior fixups!), dispatching straight into `coldMidShared` on `test eax, eax; jns`. On `jupiter_v6.so`, this cut x86-64 code size by **50.6%** (`26.24 MB → 12.14 MB`) and fixups by **72.4%** (`1,415,198 → 389,881`).

### 4. Separation-Logic Code Ownership & Whole-CFG Combinators
- **`CodeSep` (`Trjitt/Backend/CodeSep.lean`):** Separates **Phase A** (linker/fixup/relaxation establishing persistent `CodeSliceAt`, `Arm64WordsAt`, and `X64BytesAt` predicates directly on production `applyArm64Fixups` and `finalizeX64CodeBuf`) from **Phase B** (Hoare operational stepping with zero mention of `CodeBuf` or `fixups`).
- **`TargetCfgSim` (`Trjitt/Backend/TargetCfgSim.lean`):** Factors block-entry coalesced CU accounting (`cu_preDeduct_invariant`, `cu_fault_refund_exact`, `cu_pure_ooc_formula`) and fast-path ↔ cold-stepper splicing once into `MachPlanTargetSimSpec → CoalescedBlockSimSpec → PackedSegmentSimSpec`.

### 5. Custom Lean 4 Proof Automation (`Trjitt/Tactics/*` + Vendored `waterfall`)
To keep compiler proofs concise and avoid hand-unrolling ISA steppers or register-frame boilerplate, `trjitt` ships an 8-module Lean `MetaM` tactic library (~538 KB) plus in-tree vendored [`samth/waterfall`](https://samth.github.io/waterfall/) (ported to Lean `4.37.0-rc2`):

| Module | Tactics & Commands | What It Automates |
| :--- | :--- | :--- |
| **`Core.lean`** | `trjitt_reg_frame`, `trjitt_ext_reg`, `trjitt_sim_step`, `trjitt_bitfield` | Register-file non-interference, bitfield extraction, and lockstep simulation goals. |
| **`LnsymSim.lean`** | `trjitt_lnsym_decode`, `trjitt_lnsym_state_frame`, `trjitt_lnsym_step`, `trjitt_lnsym_run` | Symbolic ARMv8-A decode, multi-step `Arm.run` unfolding, and register/flag/memory framing over unmodified `LNSym`. |
| **`ZellicX86Sim.lean`** | `trjitt_x86_req`, `trjitt_x86_decode`, `trjitt_x86_step` | Intel SDM 15-byte decode, `QuietOracle` undefined-flag `Req` resolution, and `ZellicX86.run` stepping. |
| **`FrameSpec.lean`** | `trjitt_frame`, `trjitt_split_hyps`, `trjitt_arm64_seq`, `trjitt_x64_seq` | Sequential Hoare-style composition of multi-instruction ARM64 and x86-64 gadgets with automatic frame threading. |
| **`StepWp.lean`** | `trjitt_fin_reg`, `trjitt_pull_frame`, `trjitt_pull_frame_goal` | Weakest-precondition register-read normalization and automated frame-invariant extraction for IR window proofs. |
| **`ProofAuto.lean`** | `trjitt_invert_step`, `trjitt_mono_bfs`, `trjitt_prefix_chain`, `trjitt_wp_step`, `trjitt_wp_run`, `trjitt_portfolio`, `trjitt_auto` | `DiscrTree`-indexed `register_trjitt_{preorder,mono,step_spec}` databases, BFS preorder/prefix-chain transport, and multi-strategy WP discharging. |
| **`AutoCong.lean`** | `@[trjitt_autocong]`, `#trjitt_autocong`, `trjitt_congr`, `trjitt_crush_core` | Automated projection-footprint congruence synthesizer (pre-derived across 23 core compiler functions) eliminating manual congruence lemmas. |
| **`Waterfall.lean` + `waterfall/`** | `trjitt_waterfall`, `trjitt_waterfall?` | In-tree vendored `samth/waterfall` proof-search engine wired into `trjitt_portfolio` / `trjitt_crush_core` for minimal-boilerplate proof closure. |

### 6. "Verify Your Code, Test Your Semantics" (`SBPF_JIT_BACKEND=trjitt-sem`)
Formal verification proves that an implementation refines a specification, but cannot by itself prove that the specification matches Agave's production VM. Setting `TRJITT_HOST_FLAG_EXEC_SEMANTICS` (`SBPF_JIT_BACKEND=trjitt-sem` in `solana-sbpf`) executes Lean's formal `Trjitt.Sbpf.runFuel` directly behind `TrjittNativeCtx` and the host `syscall_trampoline` (`Trjitt/ExecSemHost.lean`), running upstream `solana-sbpf`'s `execution.rs` suite directly against the formal spec (`149 / 149` PASS).

---

## Comprehensive Benchmarks (`Lean 4.37.0-rc2`)

All `x86-64` measurements below were captured on Linux `x86-64` (AMD Ryzen AI 9 HX PRO 370 Zen 5, isolated cores pinned flat at `4000 MHz`, `nohz_full`, `<0.1%` run-to-run jitter).

### 1. Real Solana Mainnet Transactions (`solana-sbpf` Replay)

100 warm iterations per engine; **100% SHA-256 post-execution account digest agreement** across all five engines (`tests/bench_mainnet_pump_jup_sbpf.rs`):

| Mainnet Transaction (`x86-64` Zen 5 @ `4.0 GHz`) | `Interpreter` | `Agave` (`src/jit.rs`) | `Lean-Eager` (`lean-svm-jit`) | `Lean-Lazy` (`lean-svm-jit`) | **`trjitt`** | **`trjitt` Speedup** |
| :--- | ---: | ---: | ---: | ---: | ---: | :--- |
| **`Pump.fun`** (`61,190` CUs, 3 ELFs / `2,118 KiB`, `digest=29ceb80a`) | `220.2 µs` | `147.9 µs` | `118.3 µs` | `118.4 µs` | **`115.2 µs`** | **`1.91×` vs Interp, `1.28×` vs Agave** (fastest) |
| **`Jupiter_v6`** (`97,094` CUs, 6 ELFs / `4,468 KiB`, `digest=2487c083`) | `527.8 µs` | `351.9 µs` | `233.6 µs` | `231.2 µs` | **`183.7 µs`** | **`2.87×` vs Interp, `1.92×` vs Agave, `1.27×` vs Lean-Eager** |
| **`Jupiter_v6` cold 1st execution** (post-compile) | — | `589.0 µs` | `666.5 µs` | `2,710.0 µs` | **`486.3 µs`** | **`1.21×` vs Agave, `1.37×` vs Lean-Eager, `5.57×` vs Lean-Lazy** |

### 2. Multi-Region `direct_mapping` (`10x1MiB` / 24 Regions, COW) & Micro-Loops

Measured via `tests/bench_direct_mapping_10x1mb.rs`:

| Workload | CUs | `Agave` | `Lean-Eager` | `Lean-Lazy` (warm) | **`trjitt`** | Notes |
| :--- | ---: | ---: | ---: | ---: | ---: | :--- |
| `10x1MiB` unaligned ping-pong (24 regions) | `253,976` | `785.5 µs` | `77.3 µs` | `62.8 µs` | **`334.4 µs`** | **`2.35×` vs Agave** |
| `10x165B` small-acct ping-pong (24 regions) | `104,024` | `368.5 µs` | `41.9 µs` | `45.8 µs` | **`162.1 µs`** | **`2.27×` vs Agave** |
| `10x1MiB` sequential scan+write (24 regions) | `1,310,784` | `1,195.0 µs` | `143.6 µs` | `110.6 µs` | `1,373.1 µs` | `O(log R)` binary search per `*p++` (*MRU cache is an open perf win*) |
| `10x1MiB` random load+store (24 regions) | `520,006` | `585.2 µs` | `174.3 µs` | `173.4 µs` | `599.1 µs` | `0.98×` vs Agave |
| `10x1MiB` ping-pong + RO→RW COW handler | `254,976` | PASS | PASS | PASS | **PASS** | `10x1MiB` COW bit-exact PASS |
| ALU self-loop (`30k` iters) | `180,004` | `15.6 µs` | `15.1 µs` | `15.1 µs` | **`15.2 µs`** | `1.02×` vs Agave |
| Call+return loop (`8k` iters) | `72,003` | `16.8 µs` | `26.1 µs` | `26.2 µs` | **`12.9 µs`** | **`1.30×` vs Agave, `2.02×` vs Lean-Eager** |

### 3. Compile-Time Scaling (`17`-Workload `bench_jit_compile_vs_agave`, Pinned Zen 5)

`trjitt` runs its full verified Lean `optimizePackedFusedFull` + `MachPlan` + `X64Emit` pipeline eagerly in pure Lean (`3.0–11.7 MiB/s`, strictly linear `O(N)` with zero quadratic cliffs up to `10 MiB` / `1.31M` instructions). It is currently slower to compile cold than Rust `Agave` (`~400 MiB/s`) or `Lean-Lazy` (deferred block compilation), while producing competitive or smaller code on pathological workloads (`1,890 B` vs `6.59 MB` on `10mib_smallest`; `44.6 MB` vs `65.5 MB` on `10mib_largest`):

| Workload | `.text` (`insns`) | `trjitt` compile | `trjitt` throughput | `trjitt` code | `Agave` code | `Lean-Eager` code |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: |
| `relative_call_sbpfv3` | `128 B` (`16`) | `111.3 µs` | `1.10 MiB/s` | `5,548 B` | `3,981 B` | `4,856 B` |
| `straight_line` | `256 KiB` (`32,768`) | `27.85 ms` | `8.98 MiB/s` | `397.3 KB` | `233.9 KB` | `135.7 KB` |
| `many_functions` | `320 KiB` (`40,956`) | `70.30 ms` | `4.44 MiB/s` | `1.36 MB` | `826.7 KB` | `405.7 KB` |
| `mixed_2mib_realistic` | `2.0 MiB` (`262,144`) | `565.69 ms` | `3.54 MiB/s` | `11.21 MB` | `5.97 MB` | `2.99 MB` |
| `mainnet_spl_token` | `100 KiB` (`12,826`) | `32.00 ms` | `3.06 MiB/s` | `835.1 KB` | `377.9 KB` | `182.2 KB` |
| `mainnet_token_2022` | `519 KiB` (`66,455`) | `157.75 ms` | `3.21 MiB/s` | `3.37 MB` | `1.65 MB` | `822.1 KB` |
| `mainnet_pump_fun` | `1.72 MiB` (`225,645`) | `488.21 ms` | `3.53 MiB/s` | `11.85 MB` | `6.09 MB` | `2.78 MB` |
| `mainnet_jupiter_v6` | `1.91 MiB` (`249,766`) | `550.99 ms` | `3.46 MiB/s` | `12.14 MB` | `6.24 MB` | `2.73 MB` |
| `10mib_smallest` | `10.0 MiB` (`1,310,720`) | `857.85 ms` | `11.66 MiB/s` | **`1,890 B`** | `6.59 MB` | `7.87 MB` |
| `10mib_largest` | `10.0 MiB` (`1,310,720`) | `3.32 s` | `3.02 MiB/s` | **`44.57 MB`** | `65.54 MB` | `31.46 MB` |

### 4. Deployed Mainnet Corpus (`1,043,149` Insns — `trjitt bench-mainnet corpus/mainnet --exec`)

All 8 pinned mainnet `.so` binaries (`scripts/fetch_mainnet_corpus.py`, SHA-256 pinned in `corpus/mainnet.sha256`) load, verify, optimize (`71,494` macros firing), emit **both** ARM64 and x86-64 native code, and pass **`18 / 18`** live differential execution runs (`spl_token` `InitializeMint2` + decoded mint state, `Transfer`, `MintTo`, `empty-ix`, plus `no-accounts` and `1-account+8B-ix` across all monoliths) **100% bit-exact**:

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

### 5. Conformance & Differential Verification Scoreboard

| Test Suite | Result | Details |
| :--- | :---: | :--- |
| **`solana-sbpf` (`SBPF_JIT_BACKEND=trjitt`)** | **`442 / 442` PASS** | `149/149` `execution.rs`, `163/163` `--lib`, `assembler`, `elf`, `verifier`, `5/5` `10x1MiB` direct-mapping + COW |
| **`solana-sbpf` (`SBPF_JIT_BACKEND=trjitt-sem`)** | **`149 / 149` PASS** | Formal `Sbpf.runFuel` directly behind `TrjittNativeCtx` and host syscalls |
| **`trjitt fuzz 5000` (3-way vs native silicon)** | **`5,012 / 5,012` PASS** | `905 ms`; all 10 families (`v0..v3`, all 8 `ExitCode`s, 19 macros, `.rel.dyn`, interior `callx`, stack gaps, `extRegions`) |
| **`trjitt test-semantics` (ISA co-simulation)** | **`216 / 216` PASS** | `114` ARM64 `LNSym` + `102` x86-64 `ZellicX86` (`undef=0/1`) + live silicon, `0` divergences |
| **`tests/cabi_conformance.c` (+ `--dlopen`)** | **`10 / 10` PASS** | All 10 `include/lean_svm_jit.h` entrypoints verified linked + via `dlopen`; `157.7 ns/call` warm `litesvm_execute_elf` |
| **`scripts/check_no_sins.py` & `check_lean_perf.py`** | **`0` violations** | `0 sorry`, `0` custom axioms, `0` `bv_decide`/`native_decide`, `0` runtime validators, `120` C-IR modules audited |

---

## Trusted Computing Base & Honest Proof Boundary

### Authoritative Machine Semantics & TCB Anchors

| Layer | Module / Pin | Semantic Owner & Role |
| :--- | :--- | :--- |
| **ARMv8-A (`AArch64`) ISA** | `Arm/*` (`leanprover/LNSym` @ `9dbef107d4`) | Amazon `awslabs` / Lean FRO hardware-cosimulated ARMv8-A decoder & stepper, vendored unmodified (`Arm64ExtStepper` adds ARM DDI 0487 `UDIV`/`SDIV`/`MSUB` where upstream leaves `Unimplemented`). |
| **x86-64 + Linux 6.18 ISA** | `ZellicX86/Spec/*` (`Zellic/x86-formal-verification-research` @ `5f8ed375bc`) | Full 15-byte Intel SDM decoder, instruction semantics with explicit undefined-flag `Req` oracles (`QuietOracle`), canonical `LA48`/`LA57` + page-permission `.fetch`, vendored unmodified. |
| **W^X, `LA48` & C-ABI Glue** | `Trjitt/CostedIsa.lean`, `ffi/trjitt_ffi.c`, `ffi/lean_svm_jit_cabi.c` | Structural `W^X` (`not_write_and_exec`) & ARMv8 weak I-cache model paired with the C runner (`MAP_JIT` / `mmap(RW)→mprotect(RX)` + `sys_icache_invalidate` / `dc cvau`+`ic ivau`+`isb`). |
| **3-Axiom Kernel Gate** | `Trjitt/EnvAudit.lean`, `Trjitt/AxiomGate.lean` | The environment audit enforces `Lean.collectAxioms ⊆ [propext, Classical.choice, Quot.sound]`. Individual `#trjitt_verify_axioms` commands give earlier feedback while editing. |

### What Is Proved Today vs. Open Work

- **100% Universally Proved (`∀ prog sys fuel vm`, `3,828` theorems in `.olean`s today):**
  1. sBPF `v0..v3` decoder/verifier/semantics, ELF64 loader, and `v0..v2` `LegacyRegistry`,
  2. 16-byte `PackedIr`, `@[csimp]` `FastByteSlab`, single-pass `FastFrontend`, and `runPackedIrFuel_lift_eq_sbpf`,
  3. The entire production optimizer `optimizePackedFusedFull` (4-way Mealy fusion, `r10` frame & dual-window RCE, dominator hoisting, `LVar` sparse-worklist DCE, all 19 certified `MacroKind`s + `.fusedCmpBranch`),
  4. Quantitative `SolanaM` LCNF / surface CIC lowering (`QTT` `.zero` erasure & `.one` linear `GuestMem`),
  5. Target-independent `MachPlan`, `ColdOp64` alignment & prefix invariants, `IndexedWinGuard`, `CodeSep` separation logic & production `applyArm64Fixups` / `finalizeX64CodeBuf` relaxation linker preservation, `TargetCfgSim` whole-CFG combinators,
  6. Direct per-op & per-macro `LNSym` and `ZellicX86` machine specs (`Arm64{CoreSpecs,MacroProofs}`, `X64{ProofBase,ConstDiv,Macro,CondMacro,MemCall}Proofs`),
  7. `CAbiExports` → `EndToEnd` composition parameterized over `[VerifiedTarget Arch MState packedSemantics]`.
- **Open (well-scoped collaborator targets in [EXTERNAL_COLLABORATORS.md](EXTERNAL_COLLABORATORS.md#4-open-proof--engineering-roadmap-great-places-to-contribute)):**
  - Closing the two final whole-binary `VerifiedTarget` glue instances (`Trjitt/Backend/Arm64Proofs.lean` and `Trjitt/Backend/X64Proofs.lean`) over `TargetCfgSim.MachPlanTargetSimSpec` + `CodeSep` and specializing `EndToEnd.lean` onto concrete `compileArm64`/`compileX64` with `∃ ms0` host-state realizability witnesses. All tactic engines (`StepWp`, `ProofAuto`, `AutoCong`, vendored `waterfall`) and linker/CFG combinators are already built and `.olean`-sealed.

---

## Native compilation presets

The C ABI defaults to **full**. Set `TRJITT_OPT_PRESET=quick` to reduce cold compilation work, or `TRJITT_OPT_PRESET=tiered` (alias `auto`) to start quick and promote a frequently used handle. Both presets use the same verifier, guest context, calling convention and machine planner.

| Policy | Initial code | What happens on repeated use |
|---|---|---|
| `full` | Fused forward pass, frame and window lowering, dominator window reuse, dead-definition elimination, macro fusion and x64 branch relaxation | Reuse full code |
| `quick` | Fused forward pass, frame and window lowering, one x64 rel32 fixup pass | Reuse quick code |
| `tiered` | Quick code | The eighth execution compiles and publishes full code synchronously. Concurrent callers can finish on quick. A failed promotion leaves quick active. |

For a per-program choice, call `lean_svm_jit_compile_program_with_mode(elf, len, mode, &handle)` with `LEAN_SVM_MODE_FULL`, `LEAN_SVM_MODE_QUICK` or `LEAN_SVM_MODE_TIERED`. Raw-code hosts can set `TRJITT_HOST_FLAG_QUICK` or `TRJITT_HOST_FLAG_TIERED` in `TrjittHostConfig.flags`. A host with an existing heat profile can choose full immediately for known hot images. Profile accuracy affects cost only. The Lean preservation theorem quantifies over the preset.

Tiering trades memory for safe concurrent publication. Until promotion, the handle keeps the input and registries. After promotion it keeps both executable mappings until release. `trjitt_host_fn_ptr` returns NULL for tiered programs so calls pass through the heat counter. The borrowed host code slice stays on the initial image. `trjitt_host_active_preset` reports the active choice. Finish all calls before freeing a handle.

The planner follows direct control flow from the entry, including call targets and return continuations. Any indirect call disables pruning. [ReachProofs](Trjitt/Backend/ReachProofs.lean) proves coverage of every leader visited in packed execution. The [end-to-end results](Trjitt/EndToEnd.lean) share the target simulation assumptions described above.

For one-off replays, start with quick and count promotion time when comparing policies. On [slot 482,653,434](docs/mainnet-block-bench.md), 28 programs reached eight calls during the first replay. Only 15 of the 106 images had no indirect call. In both presets, pruning removed four blocks across two of those images. The `--breakdown` block counts use each preset’s own optimized leaders and conservatively include all blocks when dispatch is indirect.

## Proof checks

Run `python3 scripts/check_no_sins.py --env` to build all Trjitt sources and check the compiled environment. For a warm build, `lake exe trjitt-check-env` scans the existing Trjitt objects. Pass module names to restrict the audit to their import closure. For example, after `lake build Trjitt.Tactics.BvArithTest`, run `lake exe trjitt-check-env --json Trjitt.Tactics.BvArithTest`.

A forbidden axiom or an instance binder whose class has no global instances produces a P0 finding and a failing exit status. The instance check considers the whole imported environment, so a narrower module selection can change the result. It checks registration at the class level. It cannot establish that every parameter choice has an instance. Warnings identify direct loop or opaque runtime references and suspicious premises in public `_sound`, `_spec` and `_e2e` statements.

Import `Trjitt.Tactics.BvArith` or `Trjitt.Tactics.ProofAuto` for `trjitt_bv_arith` and `trjitt_bv_flags`. The former translates fixed-width arithmetic into integer and natural-number constraints. The latter first reduces x86 RFLAGS and ARM NZCV conditions. See [the arithmetic tests](Trjitt/Tactics/BvArithTest.lean) for window bounds, carry chains and saturation.

## Build & Quickstart

Requires Lean **`v4.37.0-rc2`** (`elan` selects `leanprover/lean4:v4.37.0-rc2` automatically via `lean-toolchain`):

```bash
# Build the verified Lean library, drop-in shared library, and CLI:
lake build Trjitt libleansvm_jit trjitt

# Verify mechanical purity & FBIP performance gates (0 violations):
python3 scripts/check_no_sins.py
python3 scripts/check_lean_perf.py

# Co-simulate formal LNSym (ARMv8-A) & ZellicX86 (x86-64) specs against live silicon:
.lake/build/bin/trjitt test-semantics

# Run 5,000+ randomized v0..v3 differential fuzz programs against native silicon:
.lake/build/bin/trjitt fuzz 5000

# Verify, optimize, JIT-compile, and differentially replay a Solana ELF64 .so:
.lake/build/bin/trjitt run-elf path/to/program.so \
  --input-file pre_accounts.bin --output-file post_accounts.bin --cu 200000 --iters 1

# Fetch the pinned mainnet corpus and run dual-ISA compile + differential execution:
scripts/fetch_mainnet_corpus.py
.lake/build/bin/trjitt bench-mainnet corpus/mainnet --exec --full --md mainnet-report.md
.lake/build/bin/trjitt bench-mainnet corpus/mainnet --exec --quick

# Compare x64 presets from verification to finalized bytes, excluding ELF loading.
# The two rows per image repeat the timing pair. The cold pool includes descriptors.
.lake/build/bin/trjitt bench-mainnet corpus/mainnet --breakdown

# Run inside solana-sbpf (native JIT or executable formal semantics):
SBPF_JIT_BACKEND=trjitt     TRJITT_LIB="$PWD/.lake/build/lib/libleansvm_jit.so" cargo test --release --features "jit trjitt-jit" --lib --test execution
SBPF_JIT_BACKEND=trjitt-sem TRJITT_LIB="$PWD/.lake/build/lib/libleansvm_jit.so" cargo test --release --features "jit trjitt-jit" --test execution
```

## License

Apache-2.0 (`LICENSE`, `NOTICE`). Vendored `leanprover/LNSym` (`Arm/`, `Specs/`, `Tactics/`), `Zellic/x86-formal-verification-research` (`ZellicX86/`), and `samth/waterfall` (`waterfall/`, `waterfall/LICENSE`) retain their upstream Apache-2.0 notices.
