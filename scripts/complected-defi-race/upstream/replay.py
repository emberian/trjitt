#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Run each selected contestant once for correctness, printing counts only."""
import argparse
import hashlib
import json
import os
import re
import struct
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
SRC = HERE if (HERE / "verify_receipts.py").exists() else HERE.parent
sys.path.insert(0, str(SRC))
from verify_receipts import b58

BIN = Path(os.environ.get("BIN", HERE / "bin"))
WORK = Path(os.environ.get("WORK", HERE / "work"))


def check_ember(log, blocks, txs, digest):
    result = re.search(r"result: .*? slots (\d+) txns (\d+) .*? hashes (\S+)", log)
    counts = re.search(r"receipts: (\d+) of (\d+) compared, (\d+) different, (\d+) messages missed", log)
    if not (result and counts and re.search(r"\bpass\s*$", log, re.M)):
        raise ValueError("incomplete Emberdancer result")
    if result.groups() != (str(blocks), str(txs), digest):
        raise ValueError(f"expected {blocks} blocks, {txs} transactions and digest {digest}, got {result.groups()}")
    if tuple(map(int, counts.groups())) != (txs, txs, 0, 0):
        raise ValueError(counts.group())
    if "falling back to --vm-mode interp" in log:
        raise ValueError("JIT library unavailable")
    return "error, fee and units"


def check_rust(log, blocks, txs, fang):
    if f"RIGHT {blocks} bank hashes and {txs} receipts" not in log:
        raise ValueError("missing or incomplete verdict")
    data = json.loads(next(line[7:] for line in log.splitlines() if line.startswith("RESULT ")))
    if data["judge"]["receipts"] != txs:
        raise ValueError("receipt count differs")
    if not fang:
        return "full receipts"
    check = data["fang"]["checker"]
    if check["mode"] != 2 or check["refused"] or not check["accepted"] or check["accepted"] != check["asked"]:
        raise ValueError(f"checker mode {check['mode']}, accepted {check['accepted']}, refused {check['refused']}")
    return f"full receipts, checker accepted {check['accepted']} of {check['asked']}"


def main():
    table = {}
    for line in (HERE / "contestants.txt").read_text().splitlines():
        if line.strip() and not line.startswith("#"):
            name, exe, *args = line.split()
            table[name] = exe, args
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("window", type=Path)
    parser.add_argument("names", nargs="*", help="defaults to all contestants")
    args = parser.parse_args()
    window = args.window.resolve()
    subprocess.run(["sha256sum", "--check", "--quiet", "SHA256SUMS"], cwd=window, check=True)
    rows = (window / "slots.idx").read_bytes()
    blocks = len(rows) // 384 - 1
    txs = sum(struct.unpack_from("<I", rows, p + 48)[0] for p in range(384, len(rows), 384))
    digest = b58(hashlib.sha256(b"".join(rows[p + 224:p + 256] for p in range(384, len(rows), 384))).digest())
    cpus = list(map(str, sorted(os.sched_getaffinity(0))[:16]))
    tokens = dict(ember_cpus=",".join(cpus), later_cpus=",".join(cpus[1:] * 2),
                  stream_cpus=",".join(cpus[1:8]) + "/" + cpus[0])
    WORK.mkdir(parents=True, exist_ok=True)
    for name in args.names or table:
        if name not in table:
            parser.error(f"unknown contestant {name}")
        exe, settings = table[name]
        ember = name == "emberdancer"
        cmd = [(HERE if ember else BIN) / exe, window]
        env = os.environ.copy()
        for raw in settings:
            item = raw.format(**tokens)
            if item.startswith("--"):
                cmd.append(item)
            else:
                key, val = item.split("=", 1)
                env[key] = val
        with tempfile.TemporaryDirectory(dir=WORK) as run:
            if not ember:
                cmd.append(f"--files={run}")
            proc = subprocess.run(cmd, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                                  text=True, errors="replace")
        try:
            if proc.returncode:
                raise ValueError(f"exit {proc.returncode}")
            if ember:
                note = check_ember(proc.stdout, blocks, txs, digest)
            else:
                note = check_rust(proc.stdout, blocks, txs, name == "fang")
        except (KeyError, StopIteration, ValueError) as e:
            for line in proc.stdout.splitlines():
                if not line.startswith("RESULT ") and re.search(r"WRONG|differ[s ]|panic|ERR |fatal|failure|banks full|[Ee]rror:|failed", line):
                    print(line, file=sys.stderr)
            raise SystemExit(f"NOT RIGHT {name} {e}") from None
        print(f"RIGHT {name} {blocks} bank hashes and {txs} transactions ({note})", flush=True)


if __name__ == "__main__":
    main()
