#!/usr/bin/env python3
"""Split a recorded block into the five DeFi venue baskets.

    venues.py RECORDS OUT

RECORDS is a directory written by the block dumper (`order.txt`, `elf/`, `txN/run-M.bin`,
`txN/runs.tsv`; see docs/mainnet-block-bench.md). A transaction belongs to a venue when any
of its invocations, top level or through CPI, runs one of the venue's anchor programs. The
basket keeps every invocation of those transactions in recorded order, so the token, fee and
router programs a venue drags along are measured with it.

OUT/<venue>/ is a records directory the replay runner accepts unchanged: `order.txt` lists
the basket, `elf` and `txN` are symbolic links into RECORDS. Nothing is copied and RECORDS is
only read. OUT/venues.csv and OUT/programs.csv describe what each basket contains.
"""
import collections
import csv
import os
import sys
from pathlib import Path

VENUES = [
    ("pump", "Pump.fun bonding curve", ["6EF8rrecthR5Dkzon8Nwu78hRvfCKubJ14M5uBEwF6P"]),
    ("pumpswap", "PumpSwap AMM", ["pAMMBay6oceH9fJKBRHGP5D4bD4sWpmSwMn52FMfXEA"]),
    ("propamm", "Prop AMM", ["dammHkt7jmytvbS3nHTxQNEcP59aE57nxwV21YdqEDN"]),
    ("meteora", "Meteora DAMM v2 and DLMM", ["cpamdpZCGKUy5JxQXB4dcpGPiikHawvSWAd6mEn1sGG",
                                              "LBUZKhRxPF3XUpBCjp4YzTKgLccjZhTSDM9YuVaPwxo"]),
    ("clmm", "Raydium CLMM and Orca Whirlpool", ["CAMMCzo5YL8w4VFF8KVHrK22GGUsp5VTaW7grrKgrWqK",
                                                   "whirLbMiicVdio4qvUfM5KAg6Ct8VwpYzGff3uctyCc"]),
]

# Programs reported by name in programs.csv. Anything else keeps its address.
NAMES = {
    "ATokenGPvbdGVxr1b2hvZbsiqW5xWH25efTNsLJA8knL": "Associated Token Account",
    "TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA": "SPL Token",
    "TokenzQdBNbLqP5VEhdkAS6EPFLC1PHnBqCXEpPxuEb": "Token-2022",
    "pfeeUxB6jkeY1Hxd7CsFCAjcbHA9rWtchMGdZ6VojVZ": "Pump fee program",
    "JUP6LkbZbjS1jKKwapdHNy74zcZ3tLUZoi5QNyVTaV4": "Jupiter v6",
    "6EF8rrecthR5Dkzon8Nwu78hRvfCKubJ14M5uBEwF6P": "Pump.fun",
    "pAMMBay6oceH9fJKBRHGP5D4bD4sWpmSwMn52FMfXEA": "PumpSwap",
    "dammHkt7jmytvbS3nHTxQNEcP59aE57nxwV21YdqEDN": "Prop AMM",
    "cpamdpZCGKUy5JxQXB4dcpGPiikHawvSWAd6mEn1sGG": "Meteora DAMM v2",
    "LBUZKhRxPF3XUpBCjp4YzTKgLccjZhTSDM9YuVaPwxo": "Meteora DLMM",
    "CAMMCzo5YL8w4VFF8KVHrK22GGUsp5VTaW7grrKgrWqK": "Raydium CLMM",
    "whirLbMiicVdio4qvUfM5KAg6Ct8VwpYzGff3uctyCc": "Orca Whirlpool",
}


def read_runs(records: Path, tx: str):
    """Per-invocation rows of one transaction, keyed by run index."""
    rows = {}
    with open(records / tx / "runs.tsv", newline="") as f:
        for r in csv.DictReader(f, delimiter="\t"):
            syscalls = collections.Counter()
            for item in filter(None, (r.get("syscalls") or "").split(",")):
                name, count = item.rsplit(":", 1)
                syscalls[name] += int(count)
            rows[int(r["run"])] = {
                "depth": int(r["depth"]), "steps": int(r["steps"]), "status": int(r["status"]),
                "cu": int(r["cu"]) - int(r["cu_left"]), "regions": int(r["regions"]),
                "syscalls": syscalls,
            }
    return rows


def main():
    records, out = Path(sys.argv[1]).resolve(), Path(sys.argv[2])
    order = [line.split() for line in (records / "order.txt").read_text().splitlines()]
    by_tx = collections.OrderedDict()
    for key, path in order:
        tx, run = path.split("/")
        by_tx.setdefault(tx, []).append((key, path, int(run[4:-4])))
    runs = {tx: read_runs(records, tx) for tx in by_tx}

    out.mkdir(parents=True, exist_ok=True)
    summary, programs, taken = [], [], collections.Counter()
    for slug, title, anchors in VENUES:
        txs = [tx for tx, inv in by_tx.items() if any(k in anchors for k, _, _ in inv)]
        d = out / slug
        d.mkdir(exist_ok=True)
        for name in ["elf"] + txs:
            link = d / name
            if not link.is_symlink():
                os.symlink(records / name, link)
        lines, per_prog = [], collections.OrderedDict()
        tot = collections.Counter()
        syscalls = collections.Counter()
        for tx in txs:
            taken[tx] += 1
            for key, path, run in by_tx[tx]:
                r = runs[tx][run]
                lines.append(f"{key} {path}")
                p = per_prog.setdefault(key, collections.Counter())
                p["calls"] += 1
                p["top"] += r["depth"] == 0
                p["steps"] += r["steps"]
                p["syscalls"] += sum(r["syscalls"].values())
                tot["calls"] += 1
                tot["top"] += r["depth"] == 0
                tot["steps"] += r["steps"]
                tot["failed"] += r["status"] != 0
                tot["regions"] += r["regions"]
                syscalls.update(r["syscalls"])
        (d / "order.txt").write_text("\n".join(lines) + "\n")
        n_sys = sum(syscalls.values())
        summary.append({
            "venue": slug, "title": title, "anchors": " ".join(anchors), "transactions": len(txs),
            "invocations": tot["calls"], "top_level": tot["top"], "failed": tot["failed"],
            "programs": len(per_prog), "vm_cu": tot["steps"], "syscalls": n_sys,
            "mean_regions": round(tot["regions"] / max(tot["calls"], 1), 2),
            "pda_syscalls": syscalls["sol_try_find_program_address"] + syscalls["sol_create_program_address"],
            "cpi_syscalls": syscalls["sol_invoke_signed_rust"] + syscalls["sol_invoke_signed_c"],
            "mem_syscalls": sum(syscalls[s] for s in ("sol_memcpy_", "sol_memmove_", "sol_memcmp_", "sol_memset_")),
        })
        for key, p in sorted(per_prog.items(), key=lambda kv: -kv[1]["steps"]):
            programs.append({
                "venue": slug, "program": key, "name": NAMES.get(key, ""), "calls": p["calls"],
                "top_level": p["top"], "vm_cu": p["steps"], "syscalls": p["syscalls"],
                "cu_share": round(100.0 * p["steps"] / max(tot["steps"], 1), 2),
            })

    for name, rows in (("venues.csv", summary), ("programs.csv", programs)):
        with open(out / name, "w", newline="") as f:
            w = csv.DictWriter(f, rows[0].keys(), lineterminator="\n")
            w.writeheader()
            w.writerows(rows)
    all_steps = sum(r["steps"] for t in runs.values() for r in t.values())
    covered = sum(runs[tx][run]["steps"] for tx in taken for _, _, run in by_tx[tx])
    shared = sum(1 for c in taken.values() if c > 1)
    for s in summary:
        print(f'{s["venue"]:9} {s["transactions"]:4} tx {s["invocations"]:5} calls {s["vm_cu"]:9} CU '
              f'{s["programs"]:3} programs {s["syscalls"]:6} syscalls')
    print(f"{len(taken)} of {len(by_tx)} transactions, {100.0 * covered / all_steps:.2f}% of VM CU; "
          f"{shared} transactions sit in two baskets")


if __name__ == "__main__":
    main()
