#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Writes the kernels, functions of machine words that are proved in Lean, as C headers: what the Lean compiler makes of them.

For hosts that call them in a process without the library. The functions are copied from the output of `lean -c`; only
their names and linkage, the one-line helpers of lean.h that they use, and the type of a table are written here. A table
of words, a ByteArray in Lean, is a pointer to its first word.

  scripts/kernel_c.py            write the headers
  scripts/kernel_c.py --check    compare them with what Lean makes of the sources now
"""
import re
import subprocess
import sys
import tempfile
from dataclasses import dataclass
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
HELPERS = {
    "lean_uint8_dec_eq": "static inline uint8_t lean_uint8_dec_eq(uint8_t a, uint8_t b) { return a == b; }",
    "lean_uint64_dec_eq": "static inline uint8_t lean_uint64_dec_eq(uint64_t a, uint64_t b) { return a == b; }",
    "lean_uint64_dec_lt": "static inline uint8_t lean_uint64_dec_lt(uint64_t a, uint64_t b) { return a < b; }",
    "lean_uint64_dec_le": "static inline uint8_t lean_uint64_dec_le(uint64_t a, uint64_t b) { return a <= b; }",
    "lean_uint64_add": "static inline uint64_t lean_uint64_add(uint64_t a, uint64_t b) { return a + b; }",
    "lean_uint64_sub": "static inline uint64_t lean_uint64_sub(uint64_t a, uint64_t b) { return a - b; }",
}


@dataclass
class Kernel:
    source: str
    out: str
    prefix: str  # of every name in the header
    wanted: dict[str, str]  # the name in Lean's output: what stands before the function in the header
    about: str


TOKEN = Kernel(
    "Trjitt/Decompile/TokenKernel.lean", "include/trjitt_token_kernel.h", "trjitt_token",
    {"trjitt_token_transfer_cost": "", "trjitt_token_transfer_checked_cost": ""},
    """/* Written by scripts/kernel_c.py from Trjitt/Decompile/TokenKernel.lean. Do not edit.
 * What the answers mean is `transfer_instr` and `checked_instr` in Trjitt/Decompile/VerifiedTokenFastPath.lean. */""")

EARLY = Kernel(
    "Trjitt/Decompile/EarlyKernel.lean", "include/trjitt_early.h", "trjitt_early",
    {
        "l_Trjitt_Decompile_EarlyKernel_differ": "/* The first index from i on, and below n, at which the tables differ, or UINT64_MAX. */",
        "l_Trjitt_Decompile_EarlyKernel_changed": """/* Which of the n accounts that the transaction names, the fee payer first, has not the name that the run saw. 0 only if
 * the fee payer is the only one. UINT64_MAX: every account has its name, and the result may be taken as it is. */""",
        "trjitt_early_least": """/* The room of a balance: the least and the most that it may have been when the run began, for every question about it to
 * be answered as it was. A run begins with 0 and UINT64_MAX. For each question whether there is at least x, when there was
 * `now` and the run had begun with `start`: least = trjitt_early_least(least, start, now, x), and most likewise, whatever
 * the answer was. Whether d > 0 can be added is the question x = 0 - d. When the run sees the balance itself, both become
 * `start`. */""",
        "trjitt_early_most": "",
        "trjitt_early_payer": """/* changed answered 0: may the result be taken? `same`, 0 or 1: owner, flags, length and data are as the run saw them.
 * `balance`: what there is now. */""",
        "trjitt_early_balance": """/* And the balance to store, when the run began with `start` and left `left`. Also for a transaction that failed: `left` is
 * then what the fee left. */""",
    },
    """/* Written by scripts/kernel_c.py from Trjitt/Decompile/EarlyKernel.lean. Do not edit.
 *
 * A transaction ran before its turn, on copies of its accounts. May its result be taken at the turn?
 *
 *   i = trjitt_early_changed(names of the copies, names now, n);
 *   if (i == UINT64_MAX) store the accounts as the run left them;
 *   else if (i == 0 && trjitt_early_payer(same, least, most, balance now))
 *     store them so, with trjitt_early_balance(start, left, balance now) for the fee payer;
 *   else run the transaction.
 *
 * `all_take` and `first_take` in Trjitt/Decompile/EarlyKernelSound.lean: this is what running it now gives. The caller
 * answers for the rest, which is `Named` and `Noted` there and `VersionTurn` in EarlyHost.lean:
 *   - an account with the same name is the same account, and all that the run read is an account in the table or fixed for
 *     the block. The status cache and the limits of the block are asked at the turn;
 *   - every question about the fee payer's balance is in the room, and so is everything else that saw it, a line in a log
 *     among it. A question that every balance answers alike, such as whether two sums that both have it in them are equal,
 *     need not be;
 *   - at the end of the run, with `left`, the questions x = 0 and x = 1 are too, or the rent minimum for 1: an account
 *     that is left with nothing is gone, its owner and data with it.
 * No allocation, no lock, no state. tests/early_kernel.c holds it against the definitions of EarlyRun.lean. */""")


def lean_c(k: Kernel) -> str:
    with tempfile.TemporaryDirectory() as d:
        out = Path(d) / "k.c"
        subprocess.run(["lake", "env", "lean", "-c", out, k.source], cwd=ROOT, check=True)
        return out.read_text()


def header(k: Kernel, c: str) -> str:
    bodies = []
    for name, doc in k.wanted.items():
        m = re.search(rf"^LEAN_EXPORT (uint\d+_t {name}\([^;{{]*\)\{{\n.*?)^LEAN_EXPORT", c, re.M | re.S)
        if not m:
            sys.exit(f"{name} is not in the output of lean -c")
        body = m.group(1).rstrip()
        if "goto _start" not in body:
            body = body.replace("\n_start:\n", "\n")
        bodies.append((doc + "\n" if doc else "") + "static inline " + body)
    text = "\n\n".join(bodies)
    text = re.sub(r"\(\(uint64_t const \*\)lean_sarray_cptr\((\w+)\)\)", r"\1", text).replace("lean_object*", "uint64_t const *")
    for name in k.wanted:
        text = re.sub(rf"\b{name}\b", f"{k.prefix}_{name.rsplit('_', 1)[1]}" if name.startswith("l_") else name, text)
    used = set(re.findall(r"\b(?:lean|l)_\w+", text))
    if used - set(HELPERS):
        sys.exit(f"{k.source} needs more of the Lean runtime than it did: {sorted(used - set(HELPERS))}")
    helpers = "\n".join(h.replace("lean_", k.prefix + "_", 1) for n, h in HELPERS.items() if n in used)
    text = re.sub(r"\blean_(uint\w+)(?=\()", rf"{k.prefix}_\1", text)
    guard = Path(k.out).name.upper().replace(".", "_")
    return f"""/* SPDX-License-Identifier: Apache-2.0 */
{k.about}
#ifndef {guard}
#define {guard}

#include <stdint.h>

{helpers}

{text}

#endif
"""


def main() -> None:
    stale = []
    for k in (TOKEN, EARLY):
        new, out = header(k, lean_c(k)), ROOT / k.out
        if "--check" not in sys.argv[1:]:
            out.write_text(new)
            print(f"{k.out}: {len(new.splitlines())} lines")
        elif not out.exists() or out.read_text() != new:
            stale.append(f"{k.out} is not what Lean makes of {k.source}")
    if stale:
        sys.exit("\n".join(stale))
    if "--check" in sys.argv[1:]:
        print("the headers of the kernels are up to date")


main()
