#!/usr/bin/env python3
"""Cut one live transaction fixture per venue transaction.

    fixtures.py RECORDS BLOCKCTX VENUES OUT [JOBS]

Runs gpu/elf_megakernel/capture.py --transaction for every transaction of every basket
written by venues.py, JOBS at a time. BLOCKCTX is the captured block context the records were
dumped from; it and RECORDS are only read. A fixture holds the accounts the transaction read,
the slot's sysvars and the instructions; the `.post` file beside it holds the accounts after
the transaction executed on chain. The capture tool covers transactions that succeed and whose
top-level instructions are sBPF programs, ComputeBudget requests or the System instructions it
lists. OUT/fixtures.csv says which transactions it took and why it left the others.
"""
import csv
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

records, blockctx, venues, out = map(Path, sys.argv[1:5])
jobs = int(sys.argv[5]) if len(sys.argv) > 5 else 4
capture = Path(__file__).resolve().parents[2] / "gpu/elf_megakernel/capture.py"
with open(records / "txns.tsv") as f:
    succeeded = {f'tx{r["tx"]}': r["ok"] == "true" for r in csv.DictReader(f, delimiter="\t")}


def cut(venue, tx):
    d = out / venue
    with open(records / tx / "runs.tsv") as f:
        top = [r for r in csv.DictReader(f, delimiter="\t") if r["depth"] == "0"]
    row = {"venue": venue, "tx": tx, "fixture": 0, "top_level": len(top), "reason": "failed on chain"}
    if not succeeded[tx]:
        return row
    r = subprocess.run([sys.executable, "-B", str(capture), str(records), str(blockctx),
                        f'{tx}/run-{top[0]["run"]}.bin', str(d / f"{tx}.bin"), "--transaction"],
                       capture_output=True, text=True)
    if r.returncode == 0 and (d / f"{tx}.post").exists():
        return row | {"fixture": 1, "reason": ""}
    for stale in (d / f"{tx}.bin", d / f"{tx}.post"):
        stale.unlink(missing_ok=True)
    return row | {"reason": (r.stderr.strip().splitlines() or ["?"])[-1][:80]}


work = []
for v in csv.DictReader(open(venues / "venues.csv")):
    (out / v["venue"]).mkdir(parents=True, exist_ok=True)
    work += [(v["venue"], tx) for tx in
             sorted((p.name for p in (venues / v["venue"]).iterdir() if p.name.startswith("tx")),
                    key=lambda s: int(s[2:]))]
with ThreadPoolExecutor(jobs) as pool:
    rows = list(pool.map(lambda w: cut(*w), work))
with open(out / "fixtures.csv", "w", newline="") as f:
    w = csv.DictWriter(f, rows[0].keys(), lineterminator="\n")
    w.writeheader()
    w.writerows(rows)
for v in dict.fromkeys(r["venue"] for r in rows):
    mine = [r for r in rows if r["venue"] == v]
    print(f'{v:9} {sum(r["fixture"] for r in mine):4} of {len(mine):4} transactions captured')
