"""Reconcile LLVM's file totals with line counts and deduplicated code regions."""
import json
import re
import sys
from itertools import groupby
from pathlib import Path


def ranges(lines):
    result = []
    for _, group in groupby(enumerate(sorted(lines)), lambda p: p[1] - p[0]):
        ns = [n for _, n in group]
        result.append(str(ns[0]) if len(ns) == 1 else f"{ns[0]}-{ns[-1]}")
    return ", ".join(result)


def summarize(folder):
    data, = json.loads((folder / "export.json").read_text())["data"]
    misses = {}
    for line in (folder / "show.txt").read_text().splitlines():
        if line.endswith(".rs:") and line.startswith("/"):
            current = misses[line[:-1]] = []
        elif hit := re.match(r"^ *(\d+)\| *0\|", line):
            current.append(int(hit[1]))
    report = {}
    for source in data["files"]:
        path = source["filename"]
        totals = source["summary"]
        # A generic function may be compiled for multiple types. LLVM reports a
        # source region once, hit if any instantiation executed it.
        counts = {}
        for fn in data["functions"]:
            for a,b,c,d,n,idx,_,kind in fn["regions"]:
                if kind == 0 and fn["filenames"][idx] == path:
                    key = a,b,c,d
                    counts[key] = counts.get(key, 0) + n
        zero = sorted(k for k,n in counts.items() if n == 0)
        assert len(counts) == totals["regions"]["count"]
        assert len(zero) == totals["regions"]["notcovered"]
        assert len(misses[path]) == totals["lines"]["count"] - totals["lines"]["covered"]
        report[Path(path).name] = dict(summary=totals, uncovered_lines=misses[path],
            line_ranges=ranges(misses[path]), uncovered_regions=zero,
            region_start_lines=ranges(set(r[0] for r in zero)))
    assert set(report) == {"interpreter.rs", "verifier.rs", "memory_region.rs"}
    (folder / "summary.json").write_text(json.dumps(report, indent=2) + "\n")


if __name__ == "__main__":
    summarize(Path(sys.argv[1]))
