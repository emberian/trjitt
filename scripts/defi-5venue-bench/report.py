#!/usr/bin/env python3
"""Summarize run.sh logs.

    report.py OUT [BASELINE_OUT]

Writes OUT/execution.csv (one row per venue and engine: warm medians of time and of the
user-mode counters the runner reads around each pass) and OUT/compile.csv (emitted bytes and
compile time per venue and engine), then prints both as Markdown. With BASELINE_OUT, also
prints the per-venue change of each engine against that earlier run.
"""
import collections
import csv
import statistics
import sys
from pathlib import Path

ORDER = ["Trjitt", "Quick", "Lazy", "Compact", "Tiered", "Agave", "Firedancer", "Rust", "Llvm"]
LABEL = {"Trjitt": "trjitt full", "Quick": "trjitt quick", "Lazy": "trjitt lazy",
         "Compact": "trjitt compact", "Tiered": "trjitt tiered", "Agave": "Agave x86-64 JIT",
         "Firedancer": "Firedancer C", "Rust": "Agave interpreter", "Llvm": "LLVM, profiled"}


def parse(path: Path):
    blocks = collections.defaultdict(list)       # engine -> [(round, ns, ins, cy, br, bm, dram)]
    compiled = collections.defaultdict(lambda: [0, 0])  # engine -> [bytes, ns]
    active = collections.defaultdict(dict)       # engine -> {round: bytes}
    loaded = verified = None
    for line in path.read_text().splitlines():
        f = line.split(",")
        if f[0] == "block":
            blocks[f[2]].append((int(f[1]), *map(int, f[3:9])))
        elif f[0] == "compile":
            compiled[f[2]][0] += int(f[3])
            compiled[f[2]][1] += int(f[4])
        elif f[0] == "active":
            active[f[2]][int(f[1])] = active[f[2]].get(int(f[1]), 0) + int(f[4])
        elif f[0] == "loaded":
            loaded = (int(f[1]), int(f[2]))
        elif f[0] == "verified":
            verified = (int(f[1]), int(f[2]))
    return blocks, compiled, active, loaded, verified


def summarize(out: Path):
    venues = list(csv.DictReader(open(out / "venues.csv")))
    execution, compilation = [], []
    for v in venues:
        log = out / f'{v["venue"]}.log'
        if not log.exists():
            continue
        blocks, compiled, active, loaded, verified = parse(log)
        assert verified and loaded and verified[0] == loaded[0] == int(v["invocations"]), log
        calls, cu = int(v["invocations"]), int(v["vm_cu"])
        for e in sorted(blocks, key=ORDER.index):
            rows = blocks[e]
            first = [r for r in rows if r[0] == 0][0]
            warm = [r[1:] for r in rows if r[0] > 0]
            if e == "Tiered":
                # Passes that overlap a background promotion are not steady state: keep the
                # passes after the last change of the active code size.
                sizes = active[e]
                last = max((r for r in sizes if r > 0 and sizes[r] != sizes[r - 1]), default=0)
                warm = [r[1:] for r in rows if r[0] > last] or warm
            ns, ins, cy, br, bm, dram = (statistics.median(c) for c in zip(*warm))
            execution.append({
                "venue": v["venue"], "engine": e, "warm_passes": len(warm),
                "first_ms": round(first[1] / 1e6, 3), "warm_median_ms": round(ns / 1e6, 4),
                "warm_min_ms": round(min(w[0] for w in warm) / 1e6, 4),
                "ns_per_call": round(ns / calls, 1), "ns_per_cu": round(ns / cu, 4),
                "instructions": int(ins), "cycles": int(cy), "branches": int(br),
                "branch_misses": int(bm), "dram_io_fills": int(dram),
                "insn_per_cu": round(ins / cu, 3), "ipc": round(ins / cy, 3),
            })
        for e in sorted(compiled, key=ORDER.index):
            b, ns = compiled[e]
            live = max(active[e].values()) if active.get(e) else b
            compilation.append({
                "venue": v["venue"], "engine": e, "programs": loaded[1], "code_bytes": b,
                "active_bytes": live, "compile_ms": round(ns / 1e6, 3),
            })
    for name, rows in (("execution.csv", execution), ("compile.csv", compilation)):
        with open(out / name, "w", newline="") as f:
            w = csv.DictWriter(f, rows[0].keys(), lineterminator="\n")
            w.writeheader()
            w.writerows(rows)
    return venues, execution, compilation


def table(head, rows):
    print("| " + " | ".join(head) + " |")
    print("|" + "|".join("---" if i == 0 else "---:" for i in range(len(head))) + "|")
    for r in rows:
        print("| " + " | ".join(str(x) for x in r) + " |")
    print()


def main():
    out = Path(sys.argv[1])
    venues, execution, compilation = summarize(out)
    by = {(r["venue"], r["engine"]): r for r in execution}
    for v in venues:
        rows = [r for r in execution if r["venue"] == v["venue"]]
        if not rows:
            continue
        agave = by.get((v["venue"], "Agave"))
        print(f'### {v["title"]} ({v["transactions"]} transactions, {v["invocations"]} invocations, '
              f'{int(v["vm_cu"]):,} CU)\n')
        table(["Engine", "Warm median ms", "ns/call", "ns/CU", "Instructions", "Cycles", "Branch misses",
               "Insn/CU", "vs Agave JIT"],
              [[LABEL[r["engine"]], f'{r["warm_median_ms"]:.3f}', f'{r["ns_per_call"]:,.0f}',
                f'{r["ns_per_cu"]:.3f}', f'{r["instructions"]:,}', f'{r["cycles"]:,}',
                f'{r["branch_misses"]:,}', f'{r["insn_per_cu"]:.2f}',
                f'{agave["warm_median_ms"] / r["warm_median_ms"]:.2f}×' if agave else ""] for r in rows])
    print("### Compilation\n")
    table(["Venue", "Engine", "Programs", "Code bytes", "Active bytes", "Compile ms"],
          [[r["venue"], LABEL[r["engine"]], r["programs"], f'{r["code_bytes"]:,}',
            f'{r["active_bytes"]:,}', f'{r["compile_ms"]:,.1f}'] for r in compilation])
    if len(sys.argv) > 2:
        _, base, _ = summarize(Path(sys.argv[2]))
        old = {(r["venue"], r["engine"]): r for r in base}
        print("### Change against the baseline run\n")
        table(["Venue", "Engine", "Instructions", "Cycles", "Warm median ms"],
              [[r["venue"], LABEL[r["engine"]],
                f'{100.0 * (r["instructions"] / o["instructions"] - 1):+.2f}%',
                f'{100.0 * (r["cycles"] / o["cycles"] - 1):+.2f}%',
                f'{100.0 * (r["warm_median_ms"] / o["warm_median_ms"] - 1):+.2f}%']
               for r in execution for o in [old.get((r["venue"], r["engine"]))] if o])


if __name__ == "__main__":
    main()
