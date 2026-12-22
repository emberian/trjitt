"""Build a live instruction fixture from SVMRUN04 and its solcap block context.

The postimage is a separate file. No event stream is passed to the executor.
"""
import argparse
import hashlib
from pathlib import Path
import struct
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "scripts/block-replay"))
from census import Reader, base58, fields


SYSTEM = bytes(32)
LAST_RESTART_SLOT = bytes.fromhex('06a7d5171906dde1cd3f947dcab4c8f4f4f51bad0f9813b800d289471fc00000')
RECENT_BLOCKHASHES = bytes.fromhex('06a7d517192c568ee08a845f73d29788cf035c3145b21ab344d8062ea9400000')
SIGNER, WRITABLE = 2 << 24, 1 << 24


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


def context(path, tx):
    """The transaction's instructions as (program, [(key, flags)], data), the slot's sysvars, and
    a function giving any account as it was before the block, as (lamports, owner, executable, data)."""
    before, message, count = {}, None, 0
    for tag, row in fields(path.read_bytes()):
        if tag == 1:
            if count == tx:
                message = list(fields(dict(fields(row))[1]))
            count += 1
        elif tag == 2:
            a = dict(fields(row))
            before[a[1]] = (a.get(2, 0), a[6], a.get(4, 0), a.get(9, b''))
    header = dict(fields(next(v for k, v in message if k == 2)))
    keys = [v for k, v in message if k == 3]
    signers, static = header[1], len(keys)
    flags = [(SIGNER if i < signers else 0) |
             (WRITABLE if (i < signers - header.get(2, 0) if i < signers else i < static - header.get(3, 0)) else 0)
             for i in range(static)]
    lookups = [dict(fields(v)) for k, v in message if k == 7]
    for field, flag in ((2, WRITABLE), (3, 0)):
        for l in lookups:
            table = before[l[1]][3]
            for i in packed(l.get(field, b'')):
                keys.append(table[56 + 32*i:88 + 32*i])
                flags.append(flag)
    instructions = []
    for k, v in message:
        if k == 6:
            ix = dict(fields(v))
            instructions.append((keys[ix.get(1, 0)], [(keys[i], flags[i]) for i in packed(ix.get(2, b''))],
                                 ix.get(3, b'')))
    assert instructions
    sysvar = {name: next(a[3] for k, a in before.items() if base58(k).startswith(name))
              for name in ('SysvarC1ock', 'SysvarRent', 'SysvarEpochSchedu1e')}
    clock = bytearray(sysvar['SysvarC1ock'])
    slot = int(path.stem.split('-')[1])
    assert struct.unpack_from('<Q', clock)[0] + 1 == slot
    struct.pack_into('<Q', clock, 0, slot)
    return instructions, b''.join(x.ljust(48, b'\0') for x in
                    (clock, sysvar['SysvarRent'], sysvar['SysvarEpochSchedu1e'])), before


# An account as (lamports, owner, data). Programs keep their own `executable` flag beside it.
ABSENT = (0, SYSTEM, b'')


def system_op(metas, data):
    """What a System instruction does to each account it changes, as {key: [(step, argument)]}."""
    op = struct.unpack_from('<I', data)[0]
    key = [k for k, _ in metas]
    steps = {}

    def add(k, *step):
        steps.setdefault(k, []).append(step)

    def move(source, target, amount):
        if source != target:
            add(source, 'lamports', -amount)
            add(target, 'lamports', amount)

    if op in (0, 3):                                    # CreateAccount, CreateAccountWithSeed
        at = 4 if op == 0 else 44 + struct.unpack_from('<Q', data, 36)[0]
        amount, space = struct.unpack_from('<QQ', data, at)
        move(key[0], key[1], amount)
        add(key[1], 'allocate', space)
        add(key[1], 'assign', data[at+16:at+48])
    elif op == 1:                                       # Assign
        add(key[0], 'assign', data[4:36])
    elif op == 2:                                       # Transfer
        move(key[0], key[1], struct.unpack_from('<Q', data, 4)[0])
    elif op == 4:                                       # AdvanceNonceAccount
        assert key[1] == RECENT_BLOCKHASHES
        add(key[0], 'nonce', None)
    elif op == 8:                                       # Allocate
        add(key[0], 'allocate', struct.unpack_from('<Q', data, 4)[0])
    elif op in (9, 10):                                 # AllocateWithSeed, AssignWithSeed
        at = 44 + struct.unpack_from('<Q', data, 36)[0]
        if op == 9:
            add(key[0], 'allocate', struct.unpack_from('<Q', data, at)[0])
            at += 8
        add(key[0], 'assign', data[at:at+32])
    elif op == 11:                                      # TransferWithSeed
        move(key[0], key[2], struct.unpack_from('<Q', data, 4)[0])
    else:
        raise AssertionError(f'System instruction {op} at top level')
    return steps


def step_forward(state, step, arg, blockhash):
    lamports, owner, data = state
    if step == 'lamports':
        assert lamports + arg >= 0, 'System transfer of more than the account holds'
        return lamports + arg, owner, data
    if step == 'allocate':
        assert not data and owner == SYSTEM
        return lamports, owner, bytes(arg)
    if step == 'assign':
        assert owner == SYSTEM
        return lamports, arg, data
    # nonce: version, state, authority, durable nonce, lamports per signature
    assert len(data) == 80 and data[:8] == struct.pack('<II', 1, 1)
    durable = hashlib.sha256(b'DURABLE_NONCE' + blockhash[:32]).digest()
    return lamports, owner, data[:40] + durable + blockhash[32:40]


def step_back(state, step, arg):
    lamports, owner, data = state
    if step == 'lamports':
        return lamports - arg, owner, data
    if step == 'allocate':
        assert data == bytes(arg)
        return lamports, owner, b''
    assert step == 'assign' and owner == arg, f'cannot undo {step}'
    return lamports, SYSTEM, data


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


def read_run(path, callee=False):
    b = Reader(path)
    _, depth, _, _, tx, *_ = b.words(11)
    assert callee or depth == 0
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
    assert regs[2] == (4 << 32) + ix
    size = struct.unpack_from('<Q', data, ix-8)[0]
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
    """One instruction: 8 header words, the metas, and the data right before the last two words.
    288 bytes, or for an instruction that does not fit, a larger multiple given in header word 2."""
    width = max(88, (len(payload) + 3) & ~3)
    narrow = len(metas) <= 40 and len(payload) <= 4 * (62 - len(metas))
    size = 288 if narrow else -(-(40 + 4*len(metas) + width) // 288) * 288
    header = struct.pack('<8I', program, len(metas), 0xffffffff if narrow else size, len(payload), 0xffffffff, 0, 0, 0)
    return (header + struct.pack(f'<{len(metas)}I', *metas).ljust(size-40-width, b'\0') +
            payload.ljust(width, b'\0') + struct.pack('<II', 0, heap))


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('records', type=Path)
    ap.add_argument('blockctx', type=Path)
    ap.add_argument('run')
    ap.add_argument('output', type=Path)
    ap.add_argument('--transaction', action='store_true')
    ap.add_argument('--callee', action='store_true',
                    help='RUN is a call another program made; cut it as a transaction of its own')
    ap.add_argument('--fee', action='store_true',
                    help='counterfactual transfer-fee extensions for tx285')
    a = ap.parse_args()

    assert not (a.callee and a.transaction)
    first = read_run(a.records / a.run, a.callee)
    tx, key, _, _, payload, heap, budget, _, _ = first
    instructions, sysvars, before = context(a.blockctx, tx)
    assert a.callee or any(k == key and v == payload for k, _, v in instructions)
    if a.transaction:
        import csv
        folder = a.records / f'tx{tx}'
        with (folder / 'runs.tsv').open() as stream:
            table = list(csv.DictReader(stream, delimiter='\t'))
        runs = [read_run(folder / f"run-{r['run']}.bin") for r in table if r['depth'] == '0']
        assert runs[0][1] == key and runs[0][6] == budget
    else:
        runs = [first]
        instructions = [(key, [], payload)]

    # The transaction in order: ComputeBudget requests, System instructions and VM entries.
    events, cursor, limit, seen = [], 0, None, set()
    for pid, metas, data in instructions:
        if base58(pid).startswith('ComputeBudget'):
            tag = data[0]
            assert tag in (1, 2, 3, 4) and tag not in seen
            seen.add(tag)
            size = 9 if tag == 3 else 5     # what follows is ignored on chain
            assert len(data) >= size
            arg = int.from_bytes(data[1:size], 'little')
            if tag == 1:
                assert 32768 <= arg <= 262144 and arg % 1024 == 0 and arg == heap
            elif tag == 2:
                limit = min(arg, 1400000)
            elif tag == 3:
                print('unit price (micro-lamports)', arg)
            events.append(('budget', data))
        elif pid == SYSTEM:
            events.append(('system', metas, data, system_op(metas, data)))
        else:
            run = runs[cursor]
            assert run[1] == pid and run[4] == data and run[5] == heap, 'the recorded VM entries do not match the message'
            events.append(('run', run))
            cursor += 1
    assert cursor == len(runs)

    # Units: every builtin instruction takes 150, and each VM entry starts from what is left.
    lead = next(i for i, e in enumerate(events) if e[0] == 'run')
    budget += 150 * lead
    assert limit in (None, budget)
    left = budget
    for e in events:
        if e[0] == 'run':
            assert e[1][6] == left, 'units at a VM entry'
            left = e[1][7]
        else:
            left -= 150

    # Each account before the transaction: its first observed preimage, with the System steps
    # that came before it undone. An account no VM entry observes is taken from the block's start.
    programs, order, start, meta, undo = [], [], {}, {}, {}
    for e in events:
        if e[0] == 'system':
            for k, _ in e[1]:
                if k not in meta and k not in order:
                    order.append(k)
            for k, steps in e[3].items():
                if k not in start:
                    undo.setdefault(k, []).extend(steps)
        elif e[0] == 'run':
            _, prog, rows, _, _, _, _, _, _ = e[1]
            if prog not in programs:
                programs.append(prog)
            for hdr, exe, val in rows:
                k = bytes(hdr[:32])
                if k not in order:
                    order.append(k)
                if k not in start:
                    state = (int.from_bytes(hdr[64:72], 'little'), bytes(hdr[32:64]), bytes(val))
                    for step, arg in reversed(undo.get(k, [])):
                        state = step_back(state, step, arg)
                    start[k], meta[k] = state, exe
                if exe and any(k) and k not in programs:
                    programs.append(k)
    unobserved = [k for k in order if k not in start]
    for k in unobserved:
        lamports, owner, exe, val = before.get(k, (0, SYSTEM, 0, b''))
        start[k], meta[k] = (lamports, owner, val), exe

    # Run it forward. Every VM entry must find exactly the accounts this predicts.
    blockhash = before[RECENT_BLOCKHASHES][3][8:48]
    state = dict(start)
    for e in events:
        if e[0] == 'system':
            for k, steps in e[3].items():
                for step, arg in steps:
                    state[k] = step_forward(state[k], step, arg, blockhash)
        elif e[0] == 'run':
            _, _, rows, _, _, _, _, _, after = e[1]
            for (hdr, _, val), post in zip(rows, after):
                k = bytes(hdr[:32])
                now = (int.from_bytes(hdr[64:72], 'little'), bytes(hdr[32:64]), bytes(val))
                assert state[k] == now, f'{base58(k)} at a VM entry'
                state[k] = (int.from_bytes(post[32:40], 'little'), bytes(post[:32]), bytes(post[48:]))
    # Programs read this sysvar by syscall. A fixture has no field for it, so it brings the account.
    if a.transaction and any('sol_get_last_restart_slot' in r['syscalls'] or 'sol_get_sysvar' in r['syscalls'] for r in table):
        if LAST_RESTART_SLOT not in start:
            lamports, owner, exe, val = before[LAST_RESTART_SLOT]
            order.append(LAST_RESTART_SLOT)
            start[LAST_RESTART_SLOT] = state[LAST_RESTART_SLOT] = (lamports, owner, val)
            meta[LAST_RESTART_SLOT] = exe
    index = {k: i for i, k in enumerate(order)}
    accounts = [(k + start[k][1] + struct.pack('<Q', start[k][0]), meta[k], start[k][2]) for k in order]
    posts = {k: v[1] + struct.pack('<QQ', v[0], len(v[2])) + v[2] for k, v in state.items()}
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
    for e in events:
        if e[0] == 'budget':
            packets.append(packet(253, [], e[1], heap))
        elif e[0] == 'system':
            packets.append(packet(254, [index[k] | f for k, f in e[1]], e[2], heap))
        else:
            _, prog, rows, local, ix, _, _, _, _ = e[1]
            metas = [(m & 0xff000000) | index[bytes(rows[m & 0xffffff][0][:32])] for m in local]
            packets.append(packet(programs.index(prog), metas, ix, heap))
    with a.output.open('wb') as f:
        f.write(struct.pack('<5I', len(programs), len(accounts), len(headers)+len(arena),
                            budget, 0 if a.fee else budget-left))
        f.write(sysvars + b''.join(programs) + headers + arena + b''.join(packets))
    if not a.fee:
        a.output.with_suffix('.post').write_bytes(expected)
    print(a.run, base58(key), 'accounts', len(accounts), 'unobserved', len(unobserved), 'instructions', len(packets),
          'cu', 'counterfactual' if a.fee else budget-left)


if __name__ == '__main__':
    main()
