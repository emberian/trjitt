"""Build a live instruction fixture from SVMRUN04 and its solcap block context.

The postimage is a separate file. No event stream is passed to the executor.
"""
import argparse
from pathlib import Path
import struct
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "scripts/block-replay"))
from census import Reader, base58, fields


def context(path, tx):
    values = {}
    count = 0
    instructions = []
    for tag, row in fields(path.read_bytes()):
        if tag == 1:
            if count == tx:
                msg = list(fields(dict(fields(row))[1]))
                keys = [v for k, v in msg if k == 3]
                for k, v in msg:
                    if k == 6:
                        ix = dict(fields(v))
                        pid = keys[ix[1]]
                        metas = [keys[i] for i in ix[2]] if not any(pid) else ix[2]
                        instructions.append((pid, metas, ix[3]))
            count += 1
        elif tag == 2:
            a = dict(fields(row))
            for prefix in ('SysvarC1ock', 'SysvarRent', 'SysvarEpochSchedu1e'):
                if base58(a[1]).startswith(prefix):
                    values[prefix] = a[9]
    assert instructions
    clock = bytearray(values['SysvarC1ock'])
    slot = int(path.stem.split('-')[1])
    assert struct.unpack_from('<Q', clock)[0] + 1 == slot
    struct.pack_into('<Q', clock, 0, slot)
    return instructions, b''.join(x.ljust(48, b'\0') for x in
                    (clock, values['SysvarRent'], values['SysvarEpochSchedu1e']))


def account_image(data):
    pos = 8
    accounts, metas, starts = [], [], []
    for _ in range(struct.unpack_from('<Q', data)[0]):
        if data[pos] != 255:
            metas.append(metas[data[pos]])
            pos += 8
            continue
        size = struct.unpack_from('<Q', data, pos+80)[0]
        flags = (data[pos+1] << 25) | (data[pos+2] << 24)
        metas.append(len(accounts) | flags)
        accounts.append((data[pos+8:pos+80], data[pos+3], data[pos+88:pos+88+size]))
        starts.append(pos)
        pos += 96 + 10240 + ((size+7) & ~7)
    return accounts, metas, starts, pos + 8


def read_run(path):
    b = Reader(path)
    _, depth, _, _, tx, *_ = b.words(11)
    assert depth == 0
    b.blob()
    regs = b.words(b.count())
    cu, heap, _, n = b.words(4)
    regions, data = [], bytearray()
    for _ in range(n):
        addr, reserved, _, _ = b.words(4)
        chunk = b.blob()
        regions.append(addr)
        data.extend(bytes(addr - len(data)))
        data.extend(chunk)
    accounts, metas, starts, ix = account_image(data)
    assert regs[2] == (4 << 32) + ix and len(metas) <= 40
    size = struct.unpack_from('<Q', data, ix-8)[0]
    assert size <= 4 * (62 - len(metas))
    payload = data[ix:ix+size]
    key = data[ix+size:ix+size+32]
    for _ in range(b.count()):
        b.words(12)
        for _ in range(b.count()):
            addr, chunk = b.count(), b.blob()
            # Foreign accounts can stay read-only to the parent even when
            # a CPI changes their data. Such regions lack a final blob.
            if addr >> 32 == 4:
                off = addr & 0xffffffff
                data[off:off+len(chunk)] = chunk
        b.words(b.count())
    status, _, r0, left = b.words(4)
    assert not status and not r0
    for _ in range(b.count()):
        start = regions[b.count()]
        chunk = b.blob()
        data[start:start+len(chunk)] = chunk
    posts = []
    for pos in starts:
        new = struct.unpack_from('<Q', data, pos+80)[0]
        posts.append(data[pos+40:pos+88] + data[pos+88:pos+88+new])
    return tx, key, accounts, metas, payload, heap, cu, left, posts


def packet(program, metas, payload, heap):
    assert len(metas) <= 40 and len(payload) <= 4 * (62 - len(metas))
    header = struct.pack('<8I', program, len(metas), 0xffffffff, len(payload), 0xffffffff, 0, 0, 0)
    # Long instructions borrow unused trailing meta slots.
    width = max(88, (len(payload) + 3) & ~3)
    return (header + struct.pack(f'<{len(metas)}I', *metas).ljust(248-width, b'\0') +
            payload.ljust(width, b'\0') + struct.pack('<II', 0, heap))


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('records', type=Path)
    ap.add_argument('blockctx', type=Path)
    ap.add_argument('run')
    ap.add_argument('output', type=Path)
    ap.add_argument('--transaction', action='store_true')
    ap.add_argument('--fee', action='store_true',
                    help='counterfactual transfer-fee extensions for tx285')
    a = ap.parse_args()

    first = read_run(a.records / a.run)
    tx, key, _, _, payload, _, budget, _, _ = first
    instructions, sysvars = context(a.blockctx, tx)
    assert any(k == key and v == payload for k, _, v in instructions)
    if a.transaction:
        import csv
        folder = a.records / f'tx{tx}'
        with (folder / 'runs.tsv').open() as stream:
            runs = [read_run(folder / f"run-{r['run']}.bin")
                    for r in csv.DictReader(stream, delimiter='\t') if r['depth'] == '0']
        assert runs[0][1] == key and runs[0][6] == budget
    else:
        runs = [first]
        instructions = [(key, [], payload)]
    # Only the first observed preimage of a key is loaded. Later snapshots
    # contribute to validation, never to the GPU bank.
    programs, accounts, posts, index = [], [], {}, {}
    for _, prog, rows, _, _, _, _, _, after in runs:
        if prog not in programs:
            programs.append(prog)
        for (hdr, exe, val), post in zip(rows, after):
            k = bytes(hdr[:32])
            if k not in index:
                index[k] = len(accounts)
                accounts.append((hdr, exe, val))
            posts[k] = post
            if exe and any(k) and k not in programs:
                programs.append(k)
    if a.fee:
        assert not a.transaction and tx == 285 and base58(key).startswith('whirLb')
        # Token-2022 TransferFeeConfig, with identical older/newer schedules.
        # The destination and vault must also carry TransferFeeAmount.
        fee = struct.pack('<QQH', 0, 5000, 100)
        for j in (5, 7, 8):
            hdr, exe, val = accounts[j]
            assert base58(hdr[32:64]).startswith('TokenzQdBN')
            assert len(val) == (681 if j == 5 else 179)
            assert val[165] == (1 if j == 5 else 2)
            tag, ext = (1, bytes(72) + fee * 2) if j == 5 else (2, bytes(8))
            pos = 166
            while pos < len(val):
                kind, width = struct.unpack_from('<HH', val, pos)
                assert kind and kind != tag
                pos += 4 + width
            assert pos == len(val)
            val += struct.pack('<HH', tag, len(ext)) + ext
            accounts[j] = hdr, exe, val
    headers, arena, expected = bytearray(), bytearray(), bytearray()
    for hdr, exe, val in accounts:
        cap = (len(val) + (0 if exe else 10240) + 3) & ~3
        off = len(accounts)*96 + len(arena)
        headers += hdr + struct.pack('<6I', len(val), exe, off//4, cap, 0, 0)
        arena += val.ljust(cap, b'\0')
        expected += posts[bytes(hdr[:32])]
    packets = []
    heap, seen = first[5], set()
    cursor = 0
    for pid, ids, data in instructions:
        if base58(pid).startswith('ComputeBudget'):
            tag = data[0]
            assert tag in (1, 2, 3) and tag not in seen
            seen.add(tag)
            assert len(data) == (9 if tag == 3 else 5)
            arg = int.from_bytes(data[1:], 'little')
            if tag == 1:
                assert 32768 <= arg <= 262144 and arg % 1024 == 0
                heap = arg
            elif tag == 2:
                limit = min(arg, 1400000)
            else:
                print('unit price (micro-lamports)', arg)
            packets.append(packet(253, [], data, heap))
            continue
        if not any(pid):
            # A direct System transfer. Resolve its indices via the static
            # keys verified against the instruction's first account view.
            assert len(ids) == 2 and data[:4] == struct.pack('<I', 2)
            assert all(k in index for k in ids)
            metas = [index[ids[0]] | (3 << 24), index[ids[1]] | (1 << 24)]
            program = 254
        else:
            _, prog, rows, local, ix, size, _, _, _ = runs[cursor]
            assert prog == pid and data == ix and size == heap
            program = programs.index(prog)
            metas = [(m & 0xff000000) | index[bytes(rows[m & 0xffffff][0][:32])] for m in local]
            cursor += 1
        packets.append(packet(program, metas, data, heap))
    assert cursor == len(runs)
    budget += 150 * len(seen)
    if 2 in seen:
        assert budget == limit
    with a.output.open('wb') as f:
        f.write(struct.pack('<5I', len(programs), len(accounts), len(headers)+len(arena),
                            budget, 0 if a.fee else budget-runs[-1][7]))
        f.write(sysvars + b''.join(programs) + headers + arena + b''.join(packets))
    if not a.fee:
        a.output.with_suffix('.post').write_bytes(expected)
    print(a.run, base58(key), 'accounts', len(accounts), 'instructions', len(packets),
          'cu', 'counterfactual' if a.fee else budget-runs[-1][7])


if __name__ == '__main__':
    main()
