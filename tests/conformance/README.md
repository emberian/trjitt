# sBPF Conformance Suite (`Trjitt.SbpfSem` vs. `solana-sbpf 0.28.0`)

Z3-synthesized, coverage-guided differential conformance suite comparing `Trjitt.Sbpf` / `Trjitt.SbpfSem` against the reference Rust `solana-sbpf 0.28.0` verifier and interpreter across sBPF versions V0–V3.

## What It Checks

Across 5 cumulative rounds (**695 distinct test cases**):
- **150 / 150 (100%)** named `solana-sbpf` interpreter opcode arms (`124 / 124` distinct opcode bytes)
- **88 / 88 (100%)** conditional jump taken and fall-through outcomes across all 4 versions
- **15** distinct `RequisiteVerifier` rejection classes
- **LLVM source-based coverage on `solana-sbpf 0.28.0`** (Round 5):
  - `verifier.rs`: **99.14%** lines (`231/233`), **98.50%** regions, **100%** functions
  - `interpreter.rs`: **98.71%** lines (`382/387`), **97.59%** regions, **100%** functions
  - `memory_region.rs`: **67.55%** lines (`381/564`), **66.40%** regions, **70.31%** functions
- **Exact lockstep comparison:** verification verdict, halt/trap class, final `pc`, `r0`–`r10`, consumed CU, watched memory words, and memory fault direction/address/size.

## Prerequisites

- Rust toolchain (`cargo`, `rustc`) + optional `rustup component add llvm-tools` for `./run_cov.sh`
- Python 3 with `z3-solver` (`pip install z3-solver`)
- Built `trjitt` `.olean`s (`lake build Trjitt.SbpfSem Trjitt.SvmSyscalls` in repo root)

## Usage

```bash
cd tests/conformance
./run_oracle.sh        # Runs all 5 rounds (695 cases) and verifies 695/695 agreement
./run_cov.sh 5         # Collects LLVM source-based coverage report for Round 5
```
