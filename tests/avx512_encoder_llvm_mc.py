#!/usr/bin/env python3
"""Byte-for-byte cross-check of Trjitt.Emit.X64Avx512Encoder against llvm-mc.

    python3 tests/avx512_encoder_llvm_mc.py [--vectors FILE] [--llvm-mc PATH]

Without --vectors it runs `lake env lean --run tests/Avx512EncoderVectors.lean` to produce
them. Each vector is an Intel-syntax instruction and the bytes the Lean encoder emits for it;
llvm-mc assembles the same text (`--show-encoding`) and every byte must match. Exit status is
non-zero on any mismatch, on an instruction llvm-mc rejects, or on a count mismatch.
"""
import argparse
import os
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
MATTR = "+avx512f,+avx512dq,+avx512bw,+avx512vl,+bmi"
ENC = re.compile(r"encoding: \[([^\]]*)\]")


def find_llvm_mc(explicit):
    if explicit:
        return explicit
    for cand in ("llvm-mc", "/opt/homebrew/opt/llvm/bin/llvm-mc", "/usr/local/opt/llvm/bin/llvm-mc"):
        path = shutil.which(cand) or (cand if os.path.isfile(cand) else None)
        if path:
            return path
    for ver in range(30, 13, -1):
        path = shutil.which(f"llvm-mc-{ver}")
        if path:
            return path
    sys.exit("llvm-mc not found (pass --llvm-mc)")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--vectors")
    ap.add_argument("--llvm-mc", dest="llvm_mc")
    ap.add_argument("--show", type=int, default=10, help="mismatches to print")
    args = ap.parse_args()

    tmp = tempfile.mkdtemp(prefix="avx512-enc-")
    vectors = args.vectors
    if not vectors:
        vectors = os.path.join(tmp, "vectors.tsv")
        subprocess.run(
            ["lake", "env", "lean", "--run", "tests/Avx512EncoderVectors.lean", vectors],
            cwd=ROOT, check=True, stdout=subprocess.DEVNULL)

    cases = []
    with open(vectors) as f:
        for line in f:
            text, hexbytes = line.rstrip("\n").split("\t")
            cases.append((text, hexbytes))

    asm = os.path.join(tmp, "vectors.s")
    with open(asm, "w") as f:
        f.write(".intel_syntax noprefix\n")
        for text, _ in cases:
            f.write(text + "\n")

    mc = find_llvm_mc(args.llvm_mc)
    proc = subprocess.run(
        [mc, "-triple=x86_64", f"-mattr={MATTR}", "--show-encoding", asm],
        capture_output=True, text=True)
    if proc.returncode != 0:
        errs = [l for l in proc.stderr.splitlines() if "error" in l]
        print(f"llvm-mc rejected {len(errs)} instruction(s); first:")
        for l in proc.stderr.splitlines()[:6]:
            print("  " + l)
        return 1

    got = []
    for line in proc.stdout.splitlines():
        m = ENC.search(line)
        if m:
            got.append("".join(b.strip()[2:].rjust(2, "0") for b in m.group(1).split(",")).lower())
    if len(got) != len(cases):
        print(f"count mismatch: {len(cases)} vectors, llvm-mc encoded {len(got)}")
        return 1

    bad = [(t, ours, theirs) for (t, ours), theirs in zip(cases, got) if ours != theirs]
    mnemonics = sorted({t.replace("{evex} ", "").split()[0] for t, _ in cases})
    print(f"{len(cases)} instruction instances, {len(mnemonics)} mnemonics, "
          f"{len(cases) - len(bad)} identical to llvm-mc, {len(bad)} different")
    for text, ours, theirs in bad[: args.show]:
        print(f"  DIFF {text}: lean {len(ours) // 2} bytes, llvm-mc {len(theirs) // 2} bytes, "
              f"first differing byte index "
              f"{next((i // 2 for i in range(0, min(len(ours), len(theirs)), 2) if ours[i:i+2] != theirs[i:i+2]), min(len(ours), len(theirs)) // 2)}")
    shutil.rmtree(tmp, ignore_errors=True)
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
