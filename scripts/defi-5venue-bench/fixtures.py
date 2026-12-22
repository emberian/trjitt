#!/usr/bin/env python3
"""Cut one live transaction fixture per venue transaction.

    fixtures.py RECORDS BLOCKCTX VENUES OUT

Runs gpu/elf_megakernel/capture.py --transaction for every transaction of every basket
written by venues.py. BLOCKCTX is the captured block context the records were dumped from;
it and RECORDS are only read. A fixture holds the accounts the transaction read, the slot's
sysvars and the instructions; the `.post` file beside it holds the accounts after the
transaction executed on chain. The capture tool covers transactions that succeed, name at
most 40 accounts per instruction and 60 in total and whose top-level programs are sBPF,
System transfers or ComputeBudget. OUT/fixtures.csv says which transactions it took.
"""
import csv
import subprocess
import sys
from pathlib import Path

records, blockctx, venues, out = map(Path, sys.argv[1:5])
capture = Path(__file__).resolve().parents[2] / "gpu/elf_megakernel/capture.py"
rows = []
for v in csv.DictReader(open(venues / "venues.csv")):
    d = out / v["venue"]
    d.mkdir(parents=True, exist_ok=True)
    txs = sorted((p.name for p in (venues / v["venue"]).iterdir() if p.name.startswith("tx")),
                 key=lambda s: int(s[2:]))
    for tx in txs:
        with open(records / tx / "runs.tsv") as f:
            top = [r for r in csv.DictReader(f, delimiter="\t") if r["depth"] == "0"]
        r = subprocess.run([sys.executable, "-B", str(capture), str(records), str(blockctx),
                            f'{tx}/run-{top[0]["run"]}.bin', str(d / f"{tx}.bin"), "--transaction"],
                           capture_output=True, text=True)
        ok = r.returncode == 0 and (d / f"{tx}.post").exists()
        if not ok:
            for stale in (d / f"{tx}.bin", d / f"{tx}.post"):
                stale.unlink(missing_ok=True)
        why = "" if ok else (r.stderr.strip().splitlines() or ["?"])[-1][:80]
        rows.append({"venue": v["venue"], "tx": tx, "fixture": int(ok),
                     "top_level": len(top), "reason": why})
with open(out / "fixtures.csv", "w", newline="") as f:
    w = csv.DictWriter(f, rows[0].keys(), lineterminator="\n")
    w.writeheader()
    w.writerows(rows)
for v in dict.fromkeys(r["venue"] for r in rows):
    mine = [r for r in rows if r["venue"] == v]
    print(f'{v:9} {sum(r["fixture"] for r in mine):4} of {len(mine):4} transactions captured')
