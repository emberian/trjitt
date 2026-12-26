-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Decompile.CKernel

/-! `trjitt-kernel-c [--check]`, run by `scripts/kernel_c.py` in the root of the repository: writes the C headers of the kernels, or compares them. -/

def main (args : List String) : IO UInt32 :=
  Trjitt.Decompile.CKernel.cli args
