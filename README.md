# trjitt — trustless jit for toly *(pronounced "tragedy")*

> *Runtime translation validation is a tragedy: you write an unverified compiler, pay a per-program runtime checker tax on every compile, disable your own peephole optimizations whenever `--certify` is turned on, and only get byte-level proofs on pure-ALU islands.*
>
> **`trjitt` puts the optimizing Solana sBPF (`v0..v3`) JIT compiler itself in Lean 4.36.0 and proves universal (`∀ prog`) forward simulation once and for all in the Lean kernel — powered by custom `Lean.Elab.Tactic` proof automation.**

---

## Architecture & Verification Philosophy

1. **Universal Compiler Verification (`∀ prog`), Zero Translation Validation**
   - Every optimization pass and native machine-code emitter (`AArch64` and `x86-64`) is a pure total function in Lean 4.36.0 accompanied by a universal `∀ prog` refinement theorem against Agave 4.x / `solana-sbpf` 0.26.0 operational semantics (`Trjitt.Sbpf`).
   - **Strict Kernel Axiom Discipline:** `0 sorry`, `0 bv_decide`, `0 native_decide`, `0 Lean.ofReduceBool` — strictly standard Lean axioms `[propext, Classical.choice, Quot.sound]`.

2. **Metaprogrammed Forward-Simulation & ISA Tactics (`Trjitt.Tactics`)**
   - Rather than hand-unrolling tens of thousands of lines of `cases` boilerplate (or punting to runtime validators), `Trjitt.Tactics` implements custom `Lean.Elab.Tactic` proof automation for:
     - Symbolic single-instruction & multi-instruction `Arm64` / `X64` stepping across arbitrary guest register assignments and immediates,
     - Encode/decode bitfield roundtrip discharge into pure kernel terms,
     - Register-file & memory-region frame non-interference (`FramePreserved`).

3. **Universally Verified Optimizing Passes (`Trjitt.Pass`)**
   - **`ParallelMoves` (`execMoves_spec`):** Zero-`partial` cycle-breaking parallel register/slot move scheduler achieving simultaneous assignment in `≤ (3 * n) / 2` moves and `≤ n / 2` temp slots.
   - **`Peephole` (`CmpBranch` & ALU/Load Fusion):** Universally proved instruction fusion — optimizations stay *enabled* in verified builds.
   - **`WindowedRce` & Dynamic `r10` Frame Tracking:** Coalesced range-check elimination over shared base pointers without 64-bit wraparound hazards, plus sBPF `v1`/`v2` dynamic stack-frame tracking.

4. **W^X + Weak-ICache Hardware Process Model (`Trjitt.CostedIsa`) & In-Process Native Runner (`ffi/trjitt_ffi.c`)**
   - `Trjitt.CostedIsa` models structural W^X page permissions (`PagePerm.not_write_and_exec`, `rwxPage_rejected`) and explicit ARMv8 non-coherent instruction caches (`writeThenExecWithoutFlush_traps` until `flushIcache`).
   - A minimal ~140-line C11 trampoline (`ffi/trjitt_ffi.c`) maps the exact `ByteArray` produced by Lean's verified compiler into a strict W^X page (`MAP_JIT` + `pthread_jit_write_protect_np` + `sys_icache_invalidate` on Apple Silicon; two-phase `mmap(RW)` → `mprotect(RX)` + `__builtin___clear_cache` on Linux) and executes it natively in-process for differential testing against `SbpfSem` and `CLOCK_MONOTONIC` `ns/CU` benchmarks.

---

## Quick Start

```bash
lake build
lake exe trjitt
```

## License

Apache-2.0 (`LICENSE`, `NOTICE`).
