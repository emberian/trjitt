#!/usr/bin/env python3
"""tests/runtime_init.py [LIBRARY]: the library leaves Lean's elaborator uninitialized (`runtimeInit` in lakefile.lean). Linux.

The linker shows that every constant of this repository that the library reads is initialized. This is the same for the
functions it borrows from libleanshared: walk their code, collect the constants they and their callees read, and look at those
in a process that initialized `Init` and `Std` and nothing of `Lean`. One that is still empty would be read as a null pointer.
"""
import bisect
import ctypes
import re
import subprocess
import sys


def out(*cmd):
    return subprocess.run(cmd, capture_output=True, text=True, check=True).stdout


lib = sys.argv[1] if len(sys.argv) > 1 else ".lake/build/lib/libleansvm_jit.so"
shared = out("lean", "--print-prefix").strip() + "/lib/lean/libleanshared.so"
wanted = [line.split()[-1].split("@")[0] for line in out("nm", "-D", "--undefined-only", lib).splitlines()]
elaborator = [w for w in wanted if re.match(r"initialize_Lean(_|$)|lean_initialize$", w)]
if elaborator:
    sys.exit(f"RED: the library still initializes {elaborator}")

syms, at, words = {}, {}, []
for line in out("nm", "-S", "--defined-only", shared).splitlines():
    f = line.split()
    if len(f) == 4:
        start, size = int(f[0], 16), int(f[1], 16)
        syms[f[3]] = (start, size, f[2])
        at.setdefault(start, f[3])
        if f[2] in "bB":
            words.append((start, size, f[3]))
words.sort()
starts = [w[0] for w in words]
got = [(int(m[1], 16), int(m[2], 16)) for m in re.finditer(r"\s\.got(?:\.plt)?\s+\w+\s+([0-9a-f]+)\s+[0-9a-f]+\s+([0-9a-f]+)", out("readelf", "-SW", shared))]


def word_at(x):
    i = bisect.bisect_right(starts, x) - 1
    return words[i][2] if i >= 0 and x < words[i][0] + max(words[i][1], 1) else None


todo = [w for w in wanted if w.startswith("l_") and w in syms]
print(f"{len(todo)} functions borrowed from Lean's library")
seen, reads, unseen = set(), {}, []
while todo:
    name = todo.pop()
    if name in seen or syms[name][2] not in "tTwW":
        continue
    seen.add(name)
    start, size, _ = syms[name]
    for line in out("objdump", "-d", "--no-show-raw-insn", f"--start-address={start:#x}", f"--stop-address={start + size:#x}", shared).splitlines():
        if m := re.search(r"\b(?:call|jmp|b|bl)\w*\s+(?:0x)?([0-9a-f]+) <", line):
            callee = at.get(int(m[1], 16), "")
            if callee.startswith(("l_", "_init_l_")):
                todo.append(callee)
        elif m := re.search(r"# (?:0x)?([0-9a-f]+) <", line):
            x = int(m[1], 16)
            word, code = word_at(x), at.get(x, "")
            if word and word.startswith("l_"):
                reads.setdefault(word, name)
            elif code.startswith("l_") and syms[code][2] in "tT":
                todo.append(code)            # a closure over it
            elif any(a <= x < a + n for a, n in got):
                unseen.append((name, line.strip()))
if unseen:
    sys.exit(f"RED: {len(unseen)} references go through a table this test does not follow, the first {unseen[0]}")

at_first_use = {w for w in reads if w.endswith("_once") or w + "_once" in syms}
lean = ctypes.CDLL(shared, mode=ctypes.RTLD_GLOBAL)
lean.lean_initialize_runtime_module()
for f in ("initialize_Init", "initialize_Std"):
    getattr(lean, f).restype = ctypes.c_void_p
    getattr(lean, f)(ctypes.c_uint8(1))
base = ctypes.cast(lean.lean_initialize_runtime_module, ctypes.c_void_p).value - syms["lean_initialize_runtime_module"][0]
empty = [w for w in reads if w not in at_first_use and not any(ctypes.string_at(base + syms[w][0], max(1, syms[w][1])))]
print(f"{len(seen)} functions reached, {len(reads)} constants read, {len(at_first_use)} of them made at first use")
for w in empty:
    print(f"RED: {w} is read by {reads[w]} and never initialized")
sys.exit(bool(empty))
