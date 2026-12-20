"""Check the complete run matrix before printing any timing rows."""

from pathlib import Path
from statistics import median
from math import ceil
import sys

if not __debug__:
    raise RuntimeError("assertions required")
root = Path(sys.argv[1])
modes = ["stock", "quick", "compact", "lazy", "full"]
tables = {"ag": [], "fd": [], "chain": []}
agave = {}
firedancer = {}
summaries = {}


def rows(prefix):
    return [line.split() for line in lines if line.startswith(prefix)]


def times(a):
    steady = sorted(a[1:])
    return [
        a[0],
        median(steady),
        steady[ceil(0.95 * len(steady)) - 1],
        max(steady),
        sum(a),
    ]


def counter(name):
    values = [
        int(s[0].replace(",", ""))
        for s in map(str.split, lines)
        if len(s) > 1 and s[1] == name + ":u"
    ]
    assert len(values) == 1
    return values[0] / 1e10


for runtime, threads in [("ag", 1), ("ag", 8), ("fd", 1), ("fd", 16)]:
    for mode in modes:
        for kind in (["chain"] if threads == 16 else ["warm", "chain"]):
            path = root / f"{runtime}-{threads}-{mode}-{kind}"
            lines = path.read_text().splitlines()
            if threads == 1:
                assert "# bench.rc=0" in lines, path
            slots = rows("482")
            warm = kind == "warm"
            ids = [482653434] * 11 if warm else list(range(482658242, 482658258))
            assert [int(r[0]) for r in slots] == ids, path
            assert [int(r[1]) for r in slots] == (
                list(range(11)) if warm else [0] * 16
            ), path
            if runtime == "ag":
                for r in slots:
                    slot = int(r[0])
                    observed = r[2:6] + [r[13]]
                    assert r[4] == "0" and observed == agave.setdefault(
                        slot, observed
                    ), (path, slot)
                    assert int(r[11 if mode == "stock" else 12]) > 0
                    assert int(r[12 if mode == "stock" else 11]) == 0
                    summaries[slot] = list(map(int, (r[2], r[3], r[5])))
                wall = [float(r[7]) + float(r[8]) for r in slots]
                mem = max(int(r[10]) for r in slots) / 1024
                code = int(slots[-1][9]) / 1e6
                if warm:
                    tables["ag"].append(
                        [
                            threads,
                            mode,
                            float(slots[0][6]),
                            float(slots[0][7]),
                            float(slots[0][8]),
                            median(float(r[8]) for r in slots[1:]),
                            code,
                        ]
                    )
            else:
                trace = rows("tx ")
                cursor = 0
                for slot, row, vm in zip(ids, slots, rows("VM ticks"), strict=True):
                    assert row[4:8] == ["error", "False", "footer", "True"], (
                        path,
                        slot,
                    )
                    n = int(vm[4])
                    tx = trace[cursor : cursor + n]
                    cursor += n
                    assert [int(t[1]) for t in tx] == list(range(n))
                    assert tx == firedancer.setdefault(slot, tx), (path, slot)
                    assert summaries[slot] == [
                        n,
                        sum(t[2] == "0" for t in tx),
                        sum(int(t[5]) for t in tx),
                    ], (path, slot)
                assert cursor == len(trace) and not rows("cancel")
                wall = [float(r[2]) for r in slots]
                mem = max(int(r[9]) for r in slots) / 1024
                code = 0
                if mode != "stock":
                    (stats,) = rows("native calls")
                    assert int(stats[2]) == (11 * 2960 if warm else 29988)
                    code = int(stats[6]) / 1e6
                if warm:
                    inner = rows("runtime ")[1:]
                    assert len(inner) == 10
                    mhz = median(int(x[3]) / int(x[1]) * 1000 for x in inner)
                    ticks = median(int(x[2]) for x in rows("VM ticks")[1:]) / 1e6
                    tables["fd"].append(
                        [
                            mode,
                            wall[0],
                            median(wall[1:]),
                            median(int(x[1]) for x in inner) / 1e6,
                            ticks,
                            ticks * 1000 / mhz,
                            counter("instructions"),
                            counter("cycles"),
                            code,
                        ]
                    )
            if not warm:
                tables["chain"].append(
                    [runtime, threads, mode, *times(wall), code, mem]
                )

assert len(firedancer) == len(agave) == 17
for table in tables.values():
    for row in table:
        print(
            "| "
            + " | ".join(f"{x:,.2f}" if isinstance(x, float) else str(x) for x in row)
            + " |"
        )
    print()
