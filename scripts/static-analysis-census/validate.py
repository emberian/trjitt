# validate.py <records dir> <census.tsv> <footprint dir> <disc width>: confront every certified summary with the
# recorded execution of each call it covers (compute units, exit status, written bytes, syscalls made).
import sys, os, collections
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import runs
rec, census, foot, width = sys.argv[1], sys.argv[2], sys.argv[3], int(sys.argv[4])
MODELED = {0xb6fc1a11, 0x686093bb, 0x207559bd, 0x5c2a3178, 0x52ba5096, 0x7ef088ca}
MODELED |= {int(x, 16) for x in sys.argv[5:]}
hdr = open(census).readline().rstrip('\n').split('\t')
rows = {}
for l in open(census).readlines()[1:]:
    d = dict(zip(hdr, l.rstrip('\n').split('\t')))
    if int(d['disc_width']) == width: rows[(d['program'], d['shape'])] = d
order = [l.split() for l in open(os.path.join(rec, 'order.txt'))]
n = cert = 0; bad = collections.Counter(); worst = 0; examples = []
stat = collections.Counter(); margin = []
for prog, path in order:
    r = runs.parse(os.path.join(rec, path), full=True)
    buf, cover, wr = runs.flatten(r['regions'])
    mask, accts, ixoff, ixl = runs.layout(buf, width)
    key = runs.shape_key(r, buf, mask, accts, ixoff, ixl, width)
    d = rows.get((prog, key)); n += 1
    if d is None: bad['shape-missing'] += 1; continue
    if d['status'] != 'certified': continue
    cert += 1
    fp = open(os.path.join(foot, f"{prog[:8]}-d{width}-{key}.shape.foot"), 'rb').read()
    writes = fp[:len(buf)]
    used = r['cu'] - r['left']; maxcu = int(d['max_cu'])
    stat[r['status']] += 1
    if used > maxcu: bad['cu-exceeds-bound'] += 1; examples.append((path, 'cu', used, maxcu))
    margin.append(maxcu - used)
    if r['cu'] < maxcu:
        stat['budget below max_cu (no-fault claim does not apply)'] += 1
    elif r['status'] not in (0, 2): bad['fault-status'] += 1; examples.append((path, 'status', r['status']))
    if any(k not in MODELED for k in r['keys']): bad['unmodeled-syscall-executed'] += 1; examples.append((path, 'sys', [hex(k) for k in r['keys']]))
    for i, exp in r['expected'].items():
        off, _, w, ini = r['regions'][i]
        for j in range(min(len(ini), len(exp))):
            if ini[j] != exp[j] and not writes[off + j]:
                bad['write-outside-footprint'] += 1; examples.append((path, 'write', off + j)); break
        if len(exp) != len(ini): bad['region-resized'] += 1
print(f"calls {n}, covered by a certified shape {cert}")
print("recorded exit status of covered calls:", dict(stat))
print("mismatches:", dict(bad) if bad else "none")
if margin: print(f"compute bound slack (max_cu - used): min {min(margin)}, median {sorted(margin)[len(margin)//2]}, max {max(margin)}")
for e in examples[:8]: print("  ", e)
