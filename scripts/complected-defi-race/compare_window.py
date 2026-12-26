#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Compare signed transactions and common receipt fields at the same ledger position.

    compare_window.py FIXTURE WINDOW [--legacy ORIGINAL_FIXTURE]

FIXTURE is the STORMSLT file set generated with --window-v3. ORIGINAL_FIXTURE
is a separate run without that option. Run verify_receipts.py fixture on both
and reread check on the window to check signatures, hashes and nonce chains.
"""
import argparse
import ctypes
import hashlib
import json
import struct
from pathlib import Path

from verify_receipts import FIELDS, ROW, b58, compact, read_accounts, read_slots


def require(ok, message):
    if not ok:
        raise ValueError(message)


def number(b, offset, width=8):
    require(offset + width <= len(b), "short record")
    return int.from_bytes(b[offset:offset + width], "little")


def wires(frame, row, txs):
    lib = ctypes.CDLL("libzstd.so.1")
    lib.ZSTD_decompress.argtypes = [ctypes.c_void_p, ctypes.c_size_t, ctypes.c_char_p, ctypes.c_size_t]
    lib.ZSTD_decompress.restype = ctypes.c_size_t
    size = number(row, 296)
    out = ctypes.create_string_buffer(size)
    require(lib.ZSTD_decompress(out, size, frame, len(frame)) == size, "bad zstd frame")
    block = out.raw
    count = number(block, 0, 4)
    require(count == number(row, 20, 4) and count >= 3, "component count")
    lengths = struct.unpack_from(f"<{count}I", block, 4)
    p = (4 + count * 4 + 7) & ~7
    require(p + sum(lengths) == size, "component lengths")
    i = 0
    p += lengths[0]  # header
    for length in lengths[1:-2]:  # leave footer and tick to reread
        batch = block[p:p + length]
        p += length
        at = 8
        for _ in range(number(batch, 0)):
            n = number(batch, at + 40)
            at += 48
            for _ in range(n):
                # The length comes from the independent STORMSLT framing. An
                # extra or missing byte also fails the end-of-batch check.
                require(i < len(txs), "extra transaction in window")
                end = at + len(txs[i].wire)
                yield batch[at:end]
                at = end
                i += 1
        require(at == len(batch), "entry batch has trailing or missing bytes")


def without_lifetime(tx):
    message = tx.message
    n, p = compact(message, 3 + int(message[0] >= 128))
    p += n * 32
    require(message[p:p + 32] == tx.lifetime, "lifetime offset")
    return message[:p], message[p + 32:]


def check_accounts(fixture, window, programs):
    index = (window / "accounts.idx").read_bytes()
    data = (window / "accounts.bin").read_bytes()
    require(len(index) % 104 == 0, "account index length")
    accounts = {}
    for p in range(0, len(index), 104):
        row = index[p:p + 104]
        if row[93]:
            off, n = number(row, 80), number(row, 88, 4)
            accounts[row[:32]] = row[92], row[32:64], number(row, 64), data[off:off + n]
    for key, account in read_accounts(fixture).items():
        require(accounts.get(key) == account, f"parent account differs at {b58(key)}")
    by_id = {b58(k): a for k, a in accounts.items()}
    for program in programs:
        exe, owner, _, elf = by_id[program["address"]]
        require(exe, f"{program['file']} is not executable")
        if b58(owner).startswith("BPFLoaderUpgradeab1e"):
            require(len(elf) == 36 and elf[:4] == bytes([2, 0, 0, 0]), "invalid Program")
            exe, owner2, _, d = accounts[elf[4:]]
            require(not exe and owner == owner2 and d[:4] == bytes([3, 0, 0, 0]), "invalid ProgramData")
            elf = d[45:]
        require(hashlib.sha256(elf).hexdigest() == program["sha256"], f"{program['file']} digest")


def compare(fixture, window, legacy):
    manifest = json.loads((fixture / "fixture.json").read_text())
    slots = manifest["slots"]
    check_accounts(fixture, window, manifest["programs"])
    idx = (window / "slots.idx").read_bytes()
    require(slots > 0 and len(idx) == (slots + 1) * 384, "slot count")
    expected = (fixture / "oracle/receipts.bin").read_bytes()
    actual = (window / "receipts.bin").read_bytes()
    if legacy:
        original = json.loads((legacy / "fixture.json").read_text())
        for key in ("seed", "units_per_slot", "programs", "features", "slots"):
            require(manifest[key] == original[key], f"legacy {key} differs")
        require((legacy / "accounts.bin").read_bytes() == (fixture / "accounts.bin").read_bytes(),
                "legacy initial accounts differ")
        old = iter(read_slots(legacy))
        old_receipts = (legacy / "oracle/receipts.bin").read_bytes()
        require(len(old_receipts) == len(expected), "legacy receipt count")

    total = changed = count = 0
    with (window / "blocks.bin").open("rb") as blocks:
        for count, (slot, tip, txs) in enumerate(read_slots(fixture), 1):
            row = idx[384 * count:384 * (count + 1)]
            pos = 384 * (count - 1) + 256
            require(number(row, 0) == slot and number(row, 40) == total and number(row, 48, 4) == len(txs),
                    f"slot {slot} order or count")
            require(tip == idx[pos:pos + 32], f"slot {slot} blockhash")
            if legacy:
                prior, _, others = next(old)
                require((prior, len(others)) == (slot, len(txs)), f"legacy slot {slot} order or count")
            blocks.seek(number(row, 24))
            stream = wires(blocks.read(number(row, 32)), row, txs)
            for i, tx in enumerate(txs):
                where = f"slot {slot} transaction {i}"
                wire = next(stream, None)
                require(wire is not None, f"{where} missing")
                if wire != tx.wire:
                    off = next((j for j, (x, y) in enumerate(zip(wire, tx.wire)) if x != y), len(wire))
                    raise ValueError(f"{where} wire differs at byte {off}")
                rec = expected[total * ROW:(total + 1) * ROW]
                got = actual[total * 72:(total + 1) * 72]
                if legacy:
                    other = others[i]
                    require(tx.kind == other.kind and without_lifetime(tx) == without_lifetime(other),
                            f"{where} legacy message differs outside lifetime")
                    if tx.lifetime == other.lifetime:
                        require(tx.wire == other.wire, f"{where} signature changed without lifetime change")
                    else:
                        changed += 1
                    prior_rec = old_receipts[total * ROW:(total + 1) * ROW]
                    require(prior_rec == rec, f"{where} legacy receipt {prior_rec.hex()} vs {rec.hex()}")
                for field, a, b in FIELDS:
                    if rec[a:b] != got[a:b]:
                        raise ValueError(f"{where} {field} differs, fixture {rec.hex()} vs window {got.hex()}")
                total += 1
            require(next(stream, None) is None, f"slot {slot} extra transaction")
    require(count == slots and len(expected) == total * ROW and len(actual) == total * 72, "record counts")
    if legacy:
        require(next(old, None) is None, "legacy extra slot")
    print(f"RIGHT {slots} slots, {total} byte-identical transactions, {total} matching receipts "
          "(error, fee, payer balance, units)")
    if legacy:
        print(f"Of {total} legacy transactions, {total - changed} are identical, "
              f"{changed} changed only in lifetime and signature, all receipt rows identical")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("fixture", type=Path)
    parser.add_argument("window", type=Path)
    parser.add_argument("--legacy", type=Path)
    try:
        compare(**vars(parser.parse_args()))
    except (ValueError, AssertionError, KeyError, StopIteration, IndexError, struct.error) as e:
        raise SystemExit(f"NOT RIGHT {e}") from None
