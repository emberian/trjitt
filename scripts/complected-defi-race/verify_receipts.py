#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""The judge. It shares no code with any engine and needs only Python 3.9 or newer.

    verify_receipts.py fixture FIXTURE [PROGRAMS]     is the fixture whole, are its signatures good?
    verify_receipts.py run FIXTURE RUN                did a run give what the reference gave?
    verify_receipts.py audit FIXTURE RUN              does this judge notice every kind of wrong run?
    verify_receipts.py stats FIXTURE [DEPS] [--json]  what is in the fixture, and how parallel is it?

RUN is a directory with receipts.bin and slots.txt (README.md, "Format"). DEPS is the deps.bin of an adapter
that can tell which earlier transactions a transaction really sees. Signatures are checked if the
`cryptography` package is there. Exit status 1: something is wrong.
"""
import hashlib
import json
import struct
import sys
from collections import Counter, defaultdict
from pathlib import Path

KINDS = ["arbitrage", "hot pools", "shared slab", "payer bursts", "deep math", "account churn"]
ROW = 40
FIELDS = [("error", 0, 16), ("fee", 16, 24), ("payer balance", 24, 32), ("compute units", 32, 36)]
B58 = "123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz"


def b58(b):
    n, s = int.from_bytes(b, "big"), ""
    while n:
        n, r = divmod(n, 58)
        s = B58[r] + s
    return "1" * (len(b) - len(b.lstrip(b"\0"))) + s


def compact(b, p):
    v = s = 0
    while True:
        c = b[p]
        p += 1
        v |= (c & 127) << s
        if c < 128:
            return v, p
        s += 7


def read_accounts(fixture):
    """address -> (executable, owner, lamports, data)"""
    b = (fixture / "accounts.bin").read_bytes()
    assert b[:8] == b"STORMACC", "accounts.bin: not a fixture"
    n, p, out = struct.unpack_from("<I", b, 8)[0], 12, {}
    for _ in range(n):
        lamports, size = struct.unpack_from("<QQ", b, p + 65)
        out[b[p + 1:p + 33]] = (b[p], b[p + 33:p + 65], lamports, b[p + 81:p + 81 + size])
        p += 81 + size
    assert p == len(b), "accounts.bin: bytes left over"
    return out


class Tx:
    def __init__(self, kind, wire, tables):
        self.kind, self.wire = kind, wire
        n, p = compact(wire, 0)
        self.signatures = [wire[p + 64 * i:p + 64 * i + 64] for i in range(n)]
        p += 64 * n
        self.message = wire[p:]
        v0 = wire[p] >= 128
        p += v0
        signed, ro_signed, ro = wire[p:p + 3]
        n, p = compact(wire, p + 3)
        self.keys = [wire[p + 32 * i:p + 32 * i + 32] for i in range(n)]
        self.writable = [i < signed - ro_signed if i < signed else i < n - ro for i in range(n)]
        p += 32 * n
        self.lifetime = wire[p:p + 32]
        n, p = compact(wire, p + 32)
        self.instructions = []
        for _ in range(n):
            program = wire[p]
            m, p = compact(wire, p + 1)
            accounts = wire[p:p + m]
            size, p = compact(wire, p + m)
            self.instructions.append((program, accounts, wire[p:p + size]))
            p += size
        if v0:
            n, p = compact(wire, p)
            looked_up = ([], [])
            for _ in range(n):
                table = tables[wire[p:p + 32]]
                p += 32
                for side in looked_up:
                    m, p = compact(wire, p)
                    side += [table[i] for i in wire[p:p + m]]
                    p += m
            self.keys += looked_up[0] + looked_up[1]
            self.writable += [True] * len(looked_up[0]) + [False] * len(looked_up[1])
        assert p == len(wire), "transaction: bytes left over"
        assert len(set(self.keys)) == len(self.keys), "transaction: an account named twice"


def read_slots(fixture):
    """(slot, blockhash, [Tx]) in order"""
    tables = {k: [d[i:i + 32] for i in range(56, len(d), 32)] for k, (_, owner, _, d) in read_accounts(fixture).items()
              if b58(owner).startswith("AddressLookupTab1e")}
    b = (fixture / "slots.bin").read_bytes()
    assert b[:8] == b"STORMSLT", "slots.bin: not a fixture"
    p = 12
    for _ in range(struct.unpack_from("<I", b, 8)[0]):
        slot, blockhash, n = struct.unpack_from("<Q", b, p)[0], b[p + 40:p + 72], struct.unpack_from("<I", b, p + 72)[0]
        p += 76
        txs = []
        for _ in range(n):
            size = struct.unpack_from("<H", b, p + 1)[0]
            txs.append(Tx(b[p], b[p + 3:p + 3 + size], tables))
            p += 3 + size
        yield slot, blockhash, txs
    assert p == len(b), "slots.bin: bytes left over"


def rows(b):
    assert len(b) % ROW == 0, "receipts.bin: not a whole number of records"
    return [b[i:i + ROW] for i in range(0, len(b), ROW)]


def check_fixture(fixture, programs=None):
    f = json.loads((fixture / "fixture.json").read_text())
    for name, want in f["sha256"].items():
        assert hashlib.sha256((fixture / name).read_bytes()).hexdigest() == want, f"{name}: another SHA-256"
    accounts = read_accounts(fixture)
    for p in f["programs"]:
        assert any(b58(k) == p["address"] and a[0] for k, a in accounts.items()), f'{p["file"]}: no program account'
        if programs:
            assert hashlib.sha256((programs / p["file"]).read_bytes()).hexdigest() == p["sha256"], f'{p["file"]}: another SHA-256'
    try:
        from cryptography.exceptions import InvalidSignature
        from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PublicKey
    except ImportError:
        Ed25519PublicKey = None
    receipts, digests = rows((fixture / "oracle/receipts.bin").read_bytes()), json.loads((fixture / "oracle/slots.json").read_text())
    at = signatures = nonces = 0
    seen, recent = set(), []
    for (slot, blockhash, txs), d in zip(read_slots(fixture), digests, strict=True):
        recent = (recent + [blockhash])[-150:]
        assert (d["slot"], d["transactions"]) == (slot, len(txs)), f"slot {slot}: another number of transactions"
        for i, t in enumerate(txs):
            where = f"slot {slot} transaction {i}"
            assert t.signatures[0] not in seen, f"{where}: a transaction twice"
            seen.add(t.signatures[0])
            program, _, data = t.instructions[0]
            if t.keys[program] == bytes(32) and data == b"\4\0\0\0":
                nonces += 1
            else:
                assert t.lifetime in recent, f"{where}: unknown blockhash"
            assert receipts[at + i][36] == t.kind, f"{where}: receipt of another kind"
            assert len(t.wire) <= 1232, f"{where}: longer than a packet"
            if Ed25519PublicKey:
                for s, k in zip(t.signatures, t.keys):
                    try:
                        Ed25519PublicKey.from_public_bytes(k).verify(s, t.message)
                    except InvalidSignature:
                        raise AssertionError(f"{where}: bad signature") from None
                    signatures += 1
        units = sum(struct.unpack_from("<I", r, 32)[0] for r in receipts[at:at + len(txs)])
        assert units == d["units"], f"slot {slot}: units do not add up"
        at += len(txs)
    assert at == len(receipts), "receipts left over"
    print(f"fixture is whole: {len(digests)} slots, {at} transactions, {nonces} on durable nonces, "
          + (f"{signatures} good signatures" if Ed25519PublicKey else "signatures NOT checked (no cryptography package)"))


def differences(fixture, receipts, slots):
    """What a run got wrong, as text."""
    want = rows((fixture / "oracle/receipts.bin").read_bytes())
    digests = json.loads((fixture / "oracle/slots.json").read_text())
    out = []
    if len(receipts) != len(want) * ROW:
        out.append(f"{len(receipts) / ROW:g} receipts, not {len(want)}")
    where = [(d["slot"], i) for d in digests for i in range(d["transactions"])]
    for (slot, i), w, g in zip(where, want, rows(receipts[:len(receipts) // ROW * ROW])):
        if w[:36] != g[:36]:
            out += [f"slot {slot} transaction {i} ({KINDS[w[36] - 1]}): {name} {g[a:b].hex()}, not {w[a:b].hex()}"
                    for name, a, b in FIELDS if w[a:b] != g[a:b]]
    lines = slots.split("\n")[:-1]
    if len(lines) != len(digests):
        out.append(f"{len(lines)} slots, not {len(digests)}")
    for line, d in zip(lines, digests):
        w = f'{d["slot"]} {d["transactions"]} {d["units"]} {d["changed_accounts"]} {d["sha256"]}'
        if line != w:
            out.append(f'slot {d["slot"]}: accounts differ at its end ({line} instead of {w})')
    return out


def check_run(fixture, run):
    bad = differences(fixture, (run / "receipts.bin").read_bytes(), (run / "slots.txt").read_text())
    n = len((fixture / "oracle/receipts.bin").read_bytes()) // ROW
    if bad:
        print("\n".join(bad[:20]) + (f"\n... {len(bad)} in all" if len(bad) > 20 else ""))
        print("NOT RIGHT")
        return 1
    print(f"RIGHT: {n} of {n} receipts and the changed accounts of every slot")
    return 0


def audit(fixture, run):
    """A judge that says RIGHT to everything is worth nothing: damage a right run in every place."""
    receipts, slots = (run / "receipts.bin").read_bytes(), (run / "slots.txt").read_text()
    assert not differences(fixture, receipts, slots), "audit needs a run that is right"
    n, missed = len(receipts) // ROW, 0
    for i in range(0, n, max(1, n // 200)):
        for name, a, _ in FIELDS:
            b = bytearray(receipts)
            b[i * ROW + a] ^= 1
            if len(differences(fixture, bytes(b), slots)) != 1:
                missed += 1
                print(f"missed: {name} of receipt {i}")
    lines = slots.split("\n")[:-1]
    for i, line in enumerate(lines):
        wrong = line[:-1] + ("0" if line[-1] != "0" else "1")
        missed += len(differences(fixture, receipts, "\n".join(lines[:i] + [wrong] + lines[i + 1:]) + "\n")) != 1
    missed += not differences(fixture, receipts[:-ROW], slots)
    missed += not differences(fixture, receipts, "\n".join(lines[:-1]) + "\n")
    print("the judge noticed every damage" if not missed else f"the judge missed {missed}")
    return missed != 0


def chain(preds, units):
    """Longest chain in transactions, and in units, of transactions that wait for `preds`."""
    depth, finish = [], []
    for p, u in zip(preds, units):
        depth.append(1 + max((depth[q] for q in p), default=0))
        finish.append(u + max((finish[q] for q in p), default=0))
    return max(depth, default=0), max(finish, default=0)


def stats(fixture, deps=None, as_json=False):
    f = json.loads((fixture / "fixture.json").read_text())
    receipts = rows((fixture / "oracle/receipts.bin").read_bytes())
    effects, e = (fixture / "oracle/effects.bin").read_bytes(), 0
    seen_by, s = deps.read_bytes() if deps else None, 0
    kinds = defaultdict(Counter)
    slots, programs, per_slot = Counter(), Counter(), []
    at = 0
    for slot, _, txs in read_slots(fixture):
        rs = receipts[at:at + len(txs)]
        at += len(txs)
        units = [struct.unpack_from("<I", r, 32)[0] for r in rs]
        locks, touched, chunks, seen = [], [], [], []
        writer, readers = {}, defaultdict(list)        # declared locks
        changer, chunk_changer = {}, defaultdict(dict)  # what really changed
        locked_units = Counter()
        for i, (t, r, u) in enumerate(zip(txs, rs, units)):
            k = kinds[t.kind]
            k["transactions"] += 1
            k["failed"] += r[0] != 0
            k["units"] += u
            k["bytes"] += len(t.wire)
            for program, _, _ in t.instructions:
                programs[b58(t.keys[program])] += 1
            p = set()
            for key, w in zip(t.keys, t.writable):
                if key in writer:
                    p.add(writer[key])
                if w:
                    p.update(readers.pop(key, ()))
                    writer[key] = i
                    locked_units[key] += u
                else:
                    readers[key].append(i)
            p.discard(i)
            locks.append(p)
            touched.append({changer[key] for key in t.keys if key in changer})
            written = [key for key, w in zip(t.keys, t.writable) if w]
            assert effects[e] == len(written), "effects.bin does not fit"
            e += 1
            for key in written:
                n = struct.unpack_from("<H", effects, e)[0]
                e += 2 + 4 * n
                k["write locks"] += 1
                k["changed"] += n != 0
                if n:
                    changer[key] = i
            if seen_by:
                n = struct.unpack_from("<H", seen_by, s)[0]
                seen.append(struct.unpack_from(f"<{n}H", seen_by, s + 2))
                s += 2 + 2 * n
        row = {"slot": slot, "transactions": len(txs), "units": sum(units), "hottest account units": max(locked_units.values(), default=0)}
        for name, preds in [("locks", locks), ("changed", touched)] + ([("seen", seen)] if seen_by else []):
            depth, longest = chain(preds, units)
            row[name] = {"chain": depth, "chain units": longest, "bound": round(sum(units) / max(longest, 1), 2)}
        per_slot.append(row)
    assert e == len(effects), "effects.bin: bytes left over"
    assert not seen_by or s == len(seen_by), "deps.bin does not fit"
    if as_json:
        print(json.dumps({"fixture": {k: f[k] for k in ("seed", "slots", "units_per_slot")}, "kinds": {KINDS[k - 1]: dict(c) for k, c in sorted(kinds.items())},
                          "top level calls": dict(programs.most_common()), "slots": per_slot}, indent=1))
        return
    total = sum((c for c in kinds.values()), Counter())
    print(f'{"":14} {"txs":>8} {"failed":>8} {"units/tx":>9} {"units":>7} {"write locks":>12} {"left alone":>11}')
    for k, c in sorted(kinds.items()) + [(0, total)]:
        print(f'{KINDS[k - 1] if k else "all":14} {c["transactions"]:8} {c["failed"] / c["transactions"]:8.1%} {c["units"] / c["transactions"]:9.0f} '
              f'{c["units"] / total["units"]:7.1%} {c["write locks"]:12} {1 - c["changed"] / c["write locks"]:11.1%}')
    mean = lambda g: sum(map(g, per_slot)) / len(per_slot)
    print(f'\n{len(per_slot)} slots, a slot has {mean(lambda r: r["transactions"]):.0f} transactions and {mean(lambda r: r["units"]) / 1e6:.1f} M units; '
          f'most units behind one write lock in a slot: {max(r["hottest account units"] for r in per_slot) / 1e6:.1f} M')
    print(f'\n{"a transaction waits for the earlier ones that":58} {"longest chain":>14} {"its units":>10} {"total / chain":>14}')
    names = {"locks": "hold a lock that conflicts with its own", "changed": "changed an account that it names", "seen": "changed bytes that it reads or overwrites"}
    for name, text in names.items():
        if name in per_slot[0]:
            print(f'{text:58} {mean(lambda r: r[name]["chain"]):14.0f} {mean(lambda r: r[name]["chain units"]) / 1e6:8.1f} M {mean(lambda r: r[name]["bound"]):13.2f}x')


def main():
    a = [x for x in sys.argv[1:] if x != "--json"]
    if len(a) < 2 or a[0] not in ("fixture", "run", "audit", "stats") or (a[0] in ("run", "audit") and len(a) != 3):
        sys.exit(__doc__)
    paths = [Path(x) for x in a[1:]]
    try:
        if a[0] == "stats":
            return stats(*paths, as_json="--json" in sys.argv)
        return {"fixture": check_fixture, "run": check_run, "audit": audit}[a[0]](*paths)
    except AssertionError as e:
        print(f"NOT RIGHT: {e}")
        return 1


if __name__ == "__main__":
    sys.exit(main())
