#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Run the comparator on a good fixture, then require specific one-byte faults to fail."""
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

from verify_receipts import FIELDS, read_slots


def main(fixture, window, legacy):
    command = [sys.executable, Path(__file__).with_name("compare_window.py")]

    def check(args, expected):
        run = subprocess.run(command + args, capture_output=True, text=True)
        if run.returncode != 1 or not run.stderr.startswith("NOT RIGHT ") or expected not in run.stderr:
            raise SystemExit(f"expected refusal for {expected}, got {run.returncode} {run.stdout} {run.stderr}")
        print(f"Detected {expected}")

    def damaged(src, name, offset, root):
        # Copy only the affected file. A new temporary directory for every fault.
        dest = root / str(offset)
        dest.mkdir()
        for p in src.iterdir():
            if p.name == name:
                copy = dest / name
                shutil.copyfile(p, copy)
                with copy.open("r+b") as f:
                    f.seek(offset)
                    byte = f.read(1)[0]
                    f.seek(offset)
                    f.write(bytes([byte ^ 1]))
            else:
                (dest / p.name).symlink_to(p.resolve())
        return dest

    subprocess.run(command + [fixture, window, "--legacy", legacy], check=True)
    slot, _, txs = next(read_slots(fixture))
    where = f"slot {slot} transaction 0"
    with tempfile.TemporaryDirectory() as d:
        root = Path(d)
        # 12 byte file header, 76 byte slot header, kind and u16 length.
        wire = 12 + 76 + 3
        bad = damaged(fixture, "slots.bin", wire + 1, root)
        check([bad, window], f"{where} wire differs at byte 1")
        # Change the payer key in the original message, outside the permitted fields.
        tx = txs[0]
        key = len(tx.wire) - len(tx.message) + tx.message.index(tx.keys[0])
        bad = damaged(legacy, "slots.bin", wire + key, root)
        check([fixture, window, "--legacy", bad], f"{where} legacy message differs outside lifetime")
        for field, start, _ in FIELDS:
            bad = damaged(window, "receipts.bin", start, root)
            check([fixture, bad], f"{where} {field} differs")


if __name__ == "__main__":
    if len(sys.argv) != 4:
        sys.exit("usage: audit_window.py FIXTURE WINDOW LEGACY")
    main(*map(Path, sys.argv[1:]))
