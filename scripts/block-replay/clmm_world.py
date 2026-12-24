# SPDX-License-Identifier: Apache-2.0
"""Collect the transactions of consecutive blocks that call Orca Whirlpool or Raydium CLMM at top level.

    clmm_world.py BLOCKCTX_DIR OUT.wld

BLOCKCTX_DIR holds block-SLOT.blockctx files of consecutive slots, where an account comes with the first slot that needs
it, as it was before that slot. OUT.wld has the transactions in order, every account they name in that state, and the ELF of
every program among those, in the layout of `tests/clmm_world.h`, for `tests/clmm_batch_conformance.c`.
"""
import struct
import sys
from pathlib import Path

from census import base58, fields

VENUES = ('whirLbMiicVdio4qvUfM5KAg6Ct8VwpYzGff3uctyCc', 'CAMMCzo5YL8w4VFF8KVHrK22GGUsp5VTaW7grrKgrWqK')


def packed(buf):
    """A packed repeated varint field."""
    out, v, shift = [], 0, 0
    for b in buf:
        v |= (b & 127) << shift
        shift += 7
        if b < 128:
            out.append(v)
            v = shift = 0
    return out


def pad(b):
    return b + bytes(-len(b) % 8)


def main():
    accounts, txs = {}, []
    for path in sorted(Path(sys.argv[1]).glob('block-*.blockctx')):
        slot, index = int(path.stem.split('-')[1]), 0
        for tag, row in fields(path.read_bytes()):
            if tag == 2:
                a = dict(fields(row))
                accounts[a[1]] = (a.get(2, 0), a[6], a.get(4, 0), a.get(9, b''))
            elif tag == 1:
                message = list(fields(dict(fields(row))[1]))
                keys = [v for k, v in message if k == 3]
                ixs = [dict(fields(v)) for k, v in message if k == 6]
                if any(base58(keys[i.get(1, 0)]) in VENUES for i in ixs):
                    txs.append((slot, index, message, keys, ixs))
                index += 1
    named = {}
    for _, _, message, keys, _ in txs:
        named.update(dict.fromkeys(keys))
        for lookup in (dict(fields(v)) for k, v in message if k == 7):
            named[lookup[1]] = None
            if lookup[1] in accounts:
                table = accounts[lookup[1]][3]
                for i in packed(lookup.get(2, b'')) + packed(lookup.get(3, b'')):
                    named[table[56 + 32*i:88 + 32*i]] = None
    programs = {}
    for k in named:
        if k in accounts and accounts[k][2]:
            data = accounts[k][3]
            if len(data) == 36 and data[:4] == b'\2\0\0\0' and data[4:] in accounts:
                data = accounts[data[4:]][3][45:]
            if data[:4] == b'\x7fELF':
                programs[k] = data
    present = [k for k in named if k in accounts]
    out = [b'CLMMWLD1', struct.pack('<4I', len(present), len(programs), len(txs), 0)]
    for name in ('SysvarC1ock', 'SysvarRent', 'SysvarEpochSchedu1e'):
        out.append(next(a[3] for k, a in accounts.items() if base58(k).startswith(name)).ljust(48, b'\0'))
    for k, elf in programs.items():
        out.append(k + struct.pack('<Q', len(elf)) + pad(elf))
    for k in present:
        lamports, owner, executable, data = accounts[k]
        out.append(k + owner + struct.pack('<QQII', lamports, len(data), executable, 0) + pad(data))
    for slot, index, message, keys, ixs in txs:
        header = dict(fields(next(v for k, v in message if k == 2)))
        config = dict(fields(next((v for k, v in message if k == 9), b'')))         # of a v1 message
        lookups = [dict(fields(v)) for k, v in message if k == 7]
        b = struct.pack('<QII4BIIII', slot, index, next((v for k, v in message if k == 8), 0), header[1], header.get(2, 0),
                        header.get(3, 0), len(keys), config.get(2, 0), config.get(4, 0), len(ixs), len(lookups)) + b''.join(keys)
        for i in ixs:
            metas, data = packed(i.get(2, b'')), i.get(3, b'')
            b += struct.pack('<III', i.get(1, 0), len(metas), len(data)) + bytes(metas) + data
        for l in lookups:
            writable, readonly = packed(l.get(2, b'')), packed(l.get(3, b''))
            b += l[1] + struct.pack('<II', len(writable), len(readonly)) + bytes(writable) + bytes(readonly)
        out.append(pad(b))
    Path(sys.argv[2]).write_bytes(b''.join(out))
    print(len(txs), 'transactions,', len(present), 'accounts,', len(named) - len(present), 'not in the files,', len(programs), 'programs')


if __name__ == '__main__':
    main()
