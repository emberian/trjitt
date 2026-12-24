#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Writes include/trjitt_token_kernel.h: Trjitt/Decompile/TokenKernel.lean as the Lean compiler puts it in C.

For hosts that call the kernel in a process without the library. The functions are copied from the output of
`lean -c`; only their linkage and the five one-line helpers of lean.h that they use are written here.

  scripts/token_kernel_c.py            write the header
  scripts/token_kernel_c.py --check    compare it with what Lean makes of the source now
  scripts/token_kernel_c.py --c FILE   take FILE as the output of `lean -c`
"""
import re
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
OUT = ROOT / "include" / "trjitt_token_kernel.h"
WANTED = ("trjitt_token_transfer_cost", "trjitt_token_transfer_checked_cost")
HELPERS = {
    "lean_uint8_dec_eq": "static inline uint8_t lean_uint8_dec_eq(uint8_t a, uint8_t b) { return a == b; }",
    "lean_uint64_dec_eq": "static inline uint8_t lean_uint64_dec_eq(uint64_t a, uint64_t b) { return a == b; }",
    "lean_uint64_dec_le": "static inline uint8_t lean_uint64_dec_le(uint64_t a, uint64_t b) { return a <= b; }",
    "lean_uint64_add": "static inline uint64_t lean_uint64_add(uint64_t a, uint64_t b) { return a + b; }",
    "lean_uint64_sub": "static inline uint64_t lean_uint64_sub(uint64_t a, uint64_t b) { return a - b; }",
}


def lean_c() -> str:
    with tempfile.TemporaryDirectory() as d:
        out = Path(d) / "k.c"
        subprocess.run(["lake", "env", "lean", "-c", out, "Trjitt/Decompile/TokenKernel.lean"], cwd=ROOT, check=True)
        return out.read_text()


def header(c: str) -> str:
    bodies = []
    for name in WANTED:
        m = re.search(rf"^LEAN_EXPORT (uint64_t {name}\([^;{{]*\)\{{\n.*?)^LEAN_EXPORT", c, re.M | re.S)
        if not m:
            sys.exit(f"{name} is not in the output of lean -c")
        bodies.append("static inline " + m.group(1).rstrip())
    text = "\n\n".join(bodies)
    used = set(re.findall(r"\b(?:lean|l)_\w+(?=\()", text))
    if used - set(HELPERS):
        sys.exit(f"the kernel needs more of the Lean runtime than it did: {sorted(used - set(HELPERS))}")
    helpers = "\n".join(h.replace("lean_", "trjitt_token_", 1) for n, h in HELPERS.items() if n in used)
    text = text.replace("\n_start:\n", "\n")
    text = re.sub(r"\blean_(uint\w+)(?=\()", r"trjitt_token_\1", text)
    return f"""/* SPDX-License-Identifier: Apache-2.0 */
/* Written by scripts/token_kernel_c.py from Trjitt/Decompile/TokenKernel.lean. Do not edit.
 * What the answers mean is `transfer_instr` and `checked_instr` in Trjitt/Decompile/VerifiedTokenFastPath.lean. */
#ifndef TRJITT_TOKEN_KERNEL_H
#define TRJITT_TOKEN_KERNEL_H

#include <stdint.h>

{helpers}

{text}

#endif
"""


def main() -> None:
    args = sys.argv[1:]
    c = Path(args[args.index("--c") + 1]).read_text() if "--c" in args else lean_c()
    new = header(c)
    if "--check" in args:
        if OUT.read_text() != new:
            sys.exit(f"{OUT.relative_to(ROOT)} is not what Lean makes of TokenKernel.lean")
        print("the token kernel header is up to date")
        return
    OUT.write_text(new)
    print(f"{OUT.relative_to(ROOT)}: {len(new.splitlines())} lines")


main()
