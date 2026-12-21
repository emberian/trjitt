#!/usr/bin/env python3
"""Cut the Whirlpool USDC/SOL pool preimage out of a captured Jupiter route.

Input: the SVMRUN04 record of the top-level Jupiter instruction of transaction
302 in slot 482,653,434 (`tx302/run-4.bin`), plus the 144 sysvar bytes that
`gpu/elf_megakernel/capture.py` reads from the block context (clock, rent,
epoch schedule, each padded to 48 bytes), as hex.

Output: AFLFIX01, sysvars[144], count u32, then per account
  role u8, executable u8, key[32], owner[32], lamports u64, len u32, data.
Roles name what the harness clones per pool; see ROLES.
"""
import struct
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "gpu/elf_megakernel"))
sys.path.insert(0, str(ROOT / "scripts/block-replay"))
from capture import read_run  # noqa: E402
from census import base58  # noqa: E402

# Position in the captured instruction's account list -> role.
ROLES = {15: 1,   # whirlpool
         16: 2,   # mint A (wrapped SOL)
         17: 3,   # mint B (USDC)
         19: 4,   # vault A
         21: 5,   # vault B
         22: 6, 23: 7, 24: 8,  # tick arrays 0..2
         25: 9,   # oracle
         8: 10}   # Jupiter event authority


def main():
    run, sysvars, out = Path(sys.argv[1]), bytes.fromhex(sys.argv[2]), Path(sys.argv[3])
    assert len(sysvars) == 144
    tx, program, accounts, metas, payload, *_ = read_run(run)
    assert tx == 302 and base58(program).startswith("JUP6") and len(metas) == 26
    assert base58(accounts[metas[10] & 0xffffff][0][:32]).startswith("whirLb")
    rows = []
    for pos, role in sorted(ROLES.items(), key=lambda kv: kv[1]):
        hdr, exe, val = accounts[metas[pos] & 0xffffff]
        lamports, = struct.unpack_from("<Q", hdr, 64)
        rows.append(struct.pack("<BB", role, exe) + bytes(hdr[:64]) +
                    struct.pack("<QI", lamports, len(val)) + bytes(val))
        print(role, base58(hdr[:32]), "owner", base58(hdr[32:64]), "len", len(val))
    out.write_bytes(b"AFLFIX01" + sysvars + struct.pack("<I", len(rows)) + b"".join(rows))
    print("instruction", payload.hex())


if __name__ == "__main__":
    main()
