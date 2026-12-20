"""Join captured ELF bytes to executable accounts. Check the run tree and count exclusive CUs."""
import csv
import hashlib
import struct
import sys
from collections import Counter, defaultdict
from pathlib import Path


def base58(data):
    n = int.from_bytes(data, 'big')
    out = ''
    while n:
        n, d = divmod(n, 58)
        out = '123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz'[d] + out
    return '1' * (len(data) - len(data.lstrip(b'\0'))) + out


def fields(buf):
    p = 0

    def var():
        nonlocal p
        v = shift = 0
        while True:
            b = buf[p]
            p += 1
            v |= (b & 127) << shift
            if b < 128:
                return v
            shift += 7

    while p < len(buf):
        tag, wire = divmod(var(), 8)
        if wire == 0:
            yield tag, var()
        else:
            length = var() if wire == 2 else {1: 8, 5: 4}[wire]
            yield tag, buf[p:p + length]
            p += length
    assert p == len(buf)


def programs(ctx):
    accounts = {}
    transactions = 0
    builtins = Counter()
    for tag, row in fields(ctx.read_bytes()):
        if tag == 2:
            a = dict(fields(row))
            accounts[a[1]] = a
        elif tag == 1:
            transactions += 1
            msg = list(fields(dict(fields(row))[1]))
            keys = [v for k, v in msg if k == 3]
            for k, v in msg:
                if k == 6:
                    builtins[base58(keys[dict(fields(v))[1]])] += 1
    images = defaultdict(list)
    for key, a in accounts.items():
        if not a[4]:
            continue
        data = a[9]
        if data.startswith(b'\x02\0\0\0') and len(data) == 36 and data[4:] in accounts:
            data = accounts[data[4:]][9][45:]
        if data.startswith(b'\x7fELF'):
            images[data].append(key)
    print('transactions', transactions, 'accounts', len(accounts), 'ELFs', len(images))
    print('top-level instructions', builtins.most_common(12))
    return images, transactions


class Reader:
    def __init__(self, f):
        self.buf = f.read_bytes()
        assert self.buf[:8] == b'SVMRUN04'
        self.p = 8

    def words(self, n):
        self.p += 8 * n
        return struct.unpack_from('<' + str(n) + 'Q', self.buf, self.p - 8 * n)

    def count(self):
        return self.words(1)[0]

    def blob(self):
        n = self.count()
        self.p += n
        return self.buf[self.p - n:self.p]


def main(ctx, path):
    images, count = programs(ctx)
    if not path:
        return
    slot, tx_count, bank = (path / 'bank.txt').read_text().split()
    assert int(tx_count) == count and ctx.stem == 'block-' + slot
    print('bank', base58(bytes.fromhex(bank)))
    rows = list(csv.DictReader((path / 'txns.tsv').read_text().splitlines(), delimiter='\t'))
    assert len(rows) == count
    print('vote', Counter(r['vote'] for r in rows), 'success', Counter(r['ok'] for r in rows),
          'transaction CUs', sum(int(r['cu']) for r in rows))
    info, totals = {}, defaultdict(Counter)
    regions, statuses = Counter(), Counter()
    paths = []
    elf_dir = path / 'elf'
    elf_dir.mkdir(exist_ok=True)
    for tx, row in enumerate(rows):
        assert tx == int(row['tx'])
        runs = []
        for index in range(int(row['runs'])):
            name = f'tx{tx}/run-{index}.bin'
            b = Reader(path / name)
            i, depth, parent, event, t, ver, entry, off, h, slots, vas = b.words(11)
            assert (i, t, vas) == (index, tx, 1)
            elf = b.blob()
            candidates = images[elf]
            assert candidates, name
            program, = candidates
            key = base58(program)
            if key not in info:
                info[key] = (ver, len(elf), slots, hashlib.sha256(elf).hexdigest())
                (elf_dir / (key + '.so')).write_bytes(elf)
            assert info[key][:3] == (ver, len(elf), slots)
            regs = b.words(b.count())
            cu, heap, stack, n = b.words(4)
            regions[n] += 1
            sizes = []
            writable = []
            for j in range(n):
                addr, reserve, write, host = b.words(4)
                if write:
                    writable.append(j)
                data = b.blob()
                sizes.append(len(data))
            # ABIv1 can append account pointers after the program ID.
            assert program in data, name
            events = b.count()
            changes = debit = permissions = 0
            children = {}
            for j in range(events):
                k, pc, *args = b.words(7)
                before, after, r0, err, child, edits = b.words(6)
                debit += before - after
                if child != 2**64 - 1:
                    children[j] = child
                for _ in range(edits):
                    b.count()
                    b.blob()
                shapes = b.words(b.count())
                assert len(shapes) == n
                new = [word % 2**63 for word in shapes]
                flags = [i for i, word in enumerate(shapes) if word >> 63]
                permissions += flags != writable
                writable = flags
                changes += new != sizes
                sizes = new
            status, steps, r0, left = b.words(4)
            statuses[status, r0 if status else 0] += 1
            for _ in range(b.count()):
                j = b.count()
                data = b.blob()
                writable.remove(j)
            assert not writable and len(b.blob()) == stack and len(b.blob()) == heap
            assert b.p == len(b.buf) and cu >= left
            c = totals[key]
            c.update(calls=1, top=int(depth == 0), cu=cu - left, steps=steps,
                     syscalls=events, vm_cu=cu - left - debit, resized=changes, permissions=permissions)
            if depth:
                caller, level, links = runs[parent]
                assert level + 1 == depth and links.pop(event) == index
                totals[caller]['cu'] -= cu - left
            else:
                assert parent == event == 2**64 - 1
            runs.append((key, depth, children))
            paths.append(f'{key} {name}')
        assert all(not links for _, _, links in runs)
    assert len(list(path.glob('tx*/run-*.bin'))) == len(paths)
    print('regions', regions, 'exits', statuses)
    total = sum(totals.values(), Counter())
    assert total['cu'] == sum(int(r['cu']) - int(r['cu_left'])
                             for tx in range(count)
                             for r in csv.DictReader((path / f'tx{tx}/runs.tsv').read_text().splitlines(),
                                                     delimiter='\t') if int(r['depth']) == 0)
    print('totals', total)
    (path / 'order.txt').write_text(''.join(x + '\n' for x in paths))
    with (path / 'census.csv').open('w') as f:
        w = csv.writer(f, lineterminator='\n')
        cols = 'calls top cu steps syscalls vm_cu resized permissions'.split()
        w.writerow(['program', 'version', 'bytes', 'slots', 'sha256'] + cols)
        for key in sorted(info, key=lambda k: -totals[k]['cu']):
            w.writerow([key, *info[key], *(totals[key][k] for k in cols)])


if __name__ == '__main__':
    main(Path(sys.argv[1]), Path(sys.argv[2]) if len(sys.argv) > 2 else None)
