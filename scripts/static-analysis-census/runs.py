import struct, sys, os, hashlib
def parse(path, full=False):
    b = open(path,'rb').read()
    p = [0]
    def take(n):
        v = b[p[0]:p[0]+n]; p[0] += n; return v
    def word(): return struct.unpack('<Q', take(8))[0]
    def blob(): n = word(); return take(n)
    assert take(8) == b'SVMRUN04'
    index = word(); take(24); tx = word(); version = word(); entry = word(); take(16); slots = word()
    assert word() == 1
    elf = blob(); assert word() == 16
    regs = [word() for _ in range(11)]; take(40)
    cu = word(); heap = word(); stack = word()
    regions = []
    for _ in range(word()):
        off = word(); reserved = word(); writable = word() == 1; residue = word(); initial = blob()
        regions.append((off, reserved, writable, initial))
    nev = word()
    r = dict(index=index, tx=tx, version=version, entry=entry, slots=slots,
             regs=regs, cu=cu, heap=heap, stack=stack, regions=regions, nevents=nev)
    if not full: return r
    keys = []
    for _ in range(nev):
        key = word() & 0xffffffff; word()
        for _ in range(5): word()
        word(); word(); word(); word(); word()
        for _ in range(word()):
            word(); blob()
        assert word() == len(regions)
        for _ in range(len(regions)): word()
        keys.append(key)
    status = word(); word(); r0 = word(); left = word()
    expected = {}
    for _ in range(word()):
        i = word(); expected[i] = blob()
    r.update(keys=keys, status=status, r0=r0, left=left, expected=expected)
    return r
def flatten(regions):
    end = max(off + len(ini) for off, _, _, ini in regions)
    buf = bytearray(end); cover = bytearray(end); wr = bytearray(end)
    for off, res, w, ini in regions:
        buf[off:off+len(ini)] = ini
        for i in range(off, off+len(ini)): cover[i] = 1; wr[i] = 1 if w else 0
    return bytes(buf), bytes(cover), bytes(wr)
def layout(buf, disc):
    """Walk the serialized input (Agave ABI with the trailing account-pointer table).
    Returns (mask, accts, ixoff, ixlen): mask[i]=1 for per-call bytes; accts = [(hdr, dup, datalen, flags)]."""
    n = len(buf); mask = bytearray(n)
    cnt = struct.unpack_from('<Q', buf, 0)[0]
    cur = 8; accts = []
    for i in range(cnt):
        m = buf[cur]
        if m != 0xFF:
            accts.append((cur, m, 0, (0, 0, 0))); cur += 8; continue
        flags = tuple(buf[cur+1:cur+4]); dl = struct.unpack_from('<Q', buf, cur+80)[0]
        for j in range(cur+8, cur+80): mask[j] = 1       # key, owner, lamports
        for j in range(cur+88, cur+88+dl): mask[j] = 1   # data
        accts.append((cur, 0xFF, dl, flags))
        cur = cur + 88 + dl + 10240 + ((8 - dl % 8) % 8) + 8
    ixl = struct.unpack_from('<Q', buf, cur)[0]; cur += 8
    ixoff = cur
    for j in range(cur+min(disc, ixl), cur+ixl): mask[j] = 1
    cur += ixl + 32
    cur = (cur + 7) & ~7
    if cur != n:
        assert cur + 8*cnt == n, (cur, cnt, n)
    return bytes(mask), accts, ixoff, ixl
def shape_key(r, buf, mask, accts, ixoff, ixl, disc):
    h = hashlib.sha256()
    h.update(struct.pack('<QQQ', r['stack'], r['heap'], len(buf)))
    h.update(struct.pack('<11Q', *r['regs']))
    h.update(mask)
    h.update(bytes(b for b, m in zip(buf, mask) if not m))
    return h.hexdigest()[:20]
def write_shape(path, r, buf, mask, cover, wr, accts, ixoff, ixl):
    with open(path, 'wb') as f:
        f.write(b'TSHAPE01')
        f.write(struct.pack('<11Q', *r['regs']))
        f.write(struct.pack('<QQQ', r['stack'], r['heap'], len(buf)))
        for arr in (buf, mask, cover, wr): f.write(arr)
        f.write(struct.pack('<QQQ', len(accts), ixoff, ixl))
        for hdr, dup, dl, flags in accts:
            f.write(struct.pack('<QQQQ', hdr, dup, dl, flags[0] | (flags[1] << 8) | (flags[2] << 16)))
if __name__ == '__main__':
    r = parse(sys.argv[1])
    print({k: v for k, v in r.items() if k != 'regions'})
    for off, res, w, ini in r['regions'][:60]:
        print(f"  off={off:8d} len={len(ini):7d} reserved={res:7d} w={int(w)}")
    buf, cover, wr = flatten(r['regions'])
    print("flat", len(buf), "covered", sum(cover))
    try:
        mask, accts, ixoff, ixl = layout(buf, int(sys.argv[2]) if len(sys.argv) > 2 else 1)
        print(accts, ixoff, ixl); print("unknown bytes", sum(mask))
    except Exception as e:
        print("layout fail", repr(e))
