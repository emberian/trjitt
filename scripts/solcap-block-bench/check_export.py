"""Check the exported GPU workload against both CPU runners, one slot at a time."""

from array import array
from hashlib import sha256
import os
from pathlib import Path
import sys

if not __debug__ or sys.byteorder != "little":
    raise RuntimeError("requires little-endian Python with assertions")

root = Path(sys.argv[1])
caps = Path(os.environ["SOLCAP_DIR"])
print(
    "slot\ttx\tok\tcu\tcpi\tfooter_bank_hash\tblock_effects_sha256\tagave_sha256\tschedule_sha256"
)
for name in ("warm", "chain"):
    ag = (root / f"ag-1-stock-{name}").read_text().splitlines()
    fd = (root / f"fd-1-stock-{name}").read_text().splitlines()
    tx = iter(line.split() for line in fd if line.startswith("tx "))
    for row in (s.split() for s in ag if s.startswith("482")):
        if row[1] != "0":
            continue
        slot, n, ok, cu = map(int, [row[0], row[2], row[3], row[5]])
        path = Path(f"{slot}.sched")
        raw = path.read_bytes()
        words = array("I", raw)
        assert list(words[:2]) == [slot, n] and len(words) == 4 + words[3]
        at = 4
        total = success = cpis = 0
        for i in range(n):
            cost, locks, inner, passed = words[at : at + 4]
            rec = next(tx)
            assert [i, cost, bool(passed)] == [
                int(rec[1]),
                int(rec[5]),
                rec[2] == "0",
            ], (slot, i)
            total += cost
            success += passed
            cpis += inner
            at += 4 + 17 * locks + inner
        assert (at, total, success) == (len(words), cu, ok)
        side = (
            caps
            / (f"block-{slot}" if name == "warm" else "chain2-482658242")
            / f"block-{slot}.footer"
        )
        bank = side.read_bytes()[16:48]
        pb = (root / "effects" / f"{slot}.pb").read_bytes()
        assert pb[0] == 16
        j = 1
        while pb[j] >= 128:
            j += 1
        assert pb[j + 1 : j + 35] == bytes([26, 32]) + bank
        print(
            slot,
            n,
            ok,
            cu,
            cpis,
            bank.hex(),
            sha256(pb).hexdigest(),
            row[13],
            sha256(raw).hexdigest(),
            sep="\t",
        )
