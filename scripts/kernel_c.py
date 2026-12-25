#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Writes the standalone C99 kernel headers from the proved first-order specifications in Trjitt/Decompile/CKernel.lean.

For hosts that call the decision kernels in a process without the Lean runtime. Each C function is emitted
deterministically by `Trjitt.Decompile.CKernel.CHeader.emit` from an AST whose `CFn.eval` semantics is proved equal
to `TokenKernel` (`include/trjitt_token_kernel.h`) and `EarlyKernel` (`include/trjitt_early.h`), with no `lean -c`
output scraping or regular-expression rewriting.

  scripts/kernel_c.py            write the headers
  scripts/kernel_c.py --check    verify that the headers match CKernel.emit
"""
import os
import shlex
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
OLEAN = ROOT / ".lake" / "build" / "lib" / "lean" / "Trjitt" / "Decompile" / "CKernel.olean"


def main() -> int:
    if not OLEAN.exists():
        subprocess.run(["lake", "build", "Trjitt.Decompile.CKernel"], cwd=ROOT, check=True)
    lean_cmd = shlex.split(os.environ.get("LEAN", "lake env lean"))
    proc = subprocess.run(
        [*lean_cmd, "--run", "scripts/KernelC.lean", *sys.argv[1:]],
        cwd=ROOT,
    )
    return proc.returncode


if __name__ == "__main__":
    sys.exit(main())
