#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Writes the standalone C99 kernel headers from the proved first-order specifications in Trjitt/Decompile/CKernel.lean.

For hosts that call the decision kernels in a process without the Lean runtime. Each C function is emitted
deterministically by `Trjitt.Decompile.CKernel.CHeader.emit` from an AST whose `CFn.eval` semantics is proved equal
to `TokenKernel` (`include/trjitt_token_kernel.h`) and `EarlyKernel` (`include/trjitt_early.h`), with no `lean -c`
output scraping or regular-expression rewriting.

  scripts/kernel_c.py            write the headers
  scripts/kernel_c.py --check    verify that the headers match CKernel.emit

The work is done by the Lake executable `trjitt-kernel-c` (Trjitt/KernelCMain.lean). `lake exe` brings it up to date first, so
that --check never compares the headers with an older CKernel.lean. TRJITT_KERNEL_C names a finished executable to run instead.
"""
import os
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent


def main() -> int:
    exe = os.environ.get("TRJITT_KERNEL_C")
    cmd = [exe] if exe else ["lake", "exe", "trjitt-kernel-c"]
    return subprocess.run([*cmd, *sys.argv[1:]], cwd=ROOT).returncode


if __name__ == "__main__":
    sys.exit(main())
