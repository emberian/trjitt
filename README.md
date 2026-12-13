# trjitt — trustless jit for toly *(pronounced "tragedy")*

> *Two tragedies plague "verified" JITs: (1) runtime translation-validation crutches that pay a per-compile checker tax and disable peephole optimizations under `--certify`, and (2) project-authored toy target ISA models where the compiler team grades its own encoder homework.*
>
> **`trjitt` puts the optimizing Solana sBPF (`v0..v3`) JIT compiler itself in Lean 4.36.0 and proves universal (`∀ prog`) forward simulation directly against externally authored, byte-level authoritative machine semantics (`leanprover/LNSym` ARMv8-A and `ZellicX86` Intel SDM / Linux 6.18 x86-64) — enforced by a compile-time 3-axiom allowlist gate.**

---

## Authoritative Semantic Anchors (Zero Project-Authored Toy Host ISAs)

1. **ARMv8-A (`AArch64`) Target Machine — `leanprover/LNSym` (`Arm.Exec`, `Arm.Decode`):**
   - Vendored verbatim at `9dbef107d4ffc5d1e9b0816c5b3f70d97c4de57e` (Amazon `awslabs` / Lean FRO, Apache-2.0), hardware-cosimulated across billions of physical ARMv8 instruction runs.
   - Wrapped by `Trjitt.CostedIsa` (`PagePerm.not_write_and_exec` W^X + ARMv8 non-coherent I-cache `writeThenExecWithoutFlush_traps` / `flushIcache_clean`).
2. **x86-64 + Linux 6.18 Process Target Machine — `ZellicX86.Spec` (`ZellicX86.step`, `ZellicX86.Decode.decode`):**
   - Vendored verbatim at `5f8ed375bc60d7d140415061bad01d491e497f0e` (`Zellic/x86-formal-verification-research`, Apache-2.0): full 15-byte prefix/REX/VEX/ModRM/SIB/opcode-map byte-stream decoding from virtual memory at `rip`, explicit Intel SDM undefined-flag nondeterminism, canonical LA48/LA57 + page-permission fetch checks, and Linux `mmap`/`mprotect` virtual memory semantics.
3. **Solana sBPF `v0..v3` Guest Semantics — `Trjitt.Sbpf` & `Trjitt.SbpfSem`:**
   - 1:1 interoperable with `aeyakovenko/lean-svm-jit` (Agave 4.x / `solana-sbpf` 0.26.0, SIMD-0166/0173/0174/0178/0189/0377).
4. **Compile-Time Allowlist Axiom Gate (`Trjitt.AxiomGate`):**
   - `#trjitt_verify_axioms` inspects `Lean.collectAxioms` in `MetaM` and rejects any declaration outside `{propext, Classical.choice, Quot.sound}` (catching `sorryAx`, `Lean.ofReduceBool`, and Lean 4.29+ per-goal `_native.bv_decide.*` / `_native.native_decide.*` axioms).

---

## Metaprogrammed Simulation Tactics & Universally Verified (`∀ prog`) Passes

- **`Trjitt.Tactics.Core`:** Custom `MetaM` `simproc` kernel proof-term synthesizers (`trjittExtractShiftSimproc`, `trjittAndMaskSimproc`, `trjittUshrSimproc`, `trjittU32ShlSimproc`, `trjittU32ShrSimproc`), `trjitt_reg_frame`, and `trjitt_bitfield`.
- **`Trjitt.Pass.Ir` (`liftSbpf_exact`):** Meter-exact sBPF optimization IR preserving Solana consensus CU accounting across instruction fusion and guarded memory/frame fast-paths.
- **`Trjitt.Pass.ParallelMoves` (`execMoves_spec`):** Zero-`partial` cycle-breaking parallel register/slot move compiler (`≤ (3 * n) / 2` moves, `≤ n / 2` temp slots).
- **`Trjitt.NativeExec` (`ffi/trjitt_ffi.c`):** Strict W^X (`MAP_JIT` + `pthread_jit_write_protect_np` + `sys_icache_invalidate` on Apple Silicon; two-phase `mmap(RW)` → `mprotect(RX)` on Linux) native runner.

## Quick Start

```bash
lake build
lake exe trjitt
```

## License

Apache-2.0 (`LICENSE`, `NOTICE`).
