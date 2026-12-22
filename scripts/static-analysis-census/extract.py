# extract.py <records dir> <out dir>: one exemplar shape file per (program, disc width, shape), plus index.tsv
import sys, os, collections
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import runs
rec, out = sys.argv[1], sys.argv[2]
os.makedirs(out, exist_ok=True)
TOKEN = ('TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA', 'TokenzQdBNbLqP5VEhdkAS6EPFLC1PHnBqCXEpPxuEb')
order = [l.split() for l in open(os.path.join(rec, 'order.txt'))]
idx = collections.OrderedDict(); fails = 0
for prog, path in order:
    r = runs.parse(os.path.join(rec, path))
    buf, cover, wr = runs.flatten(r['regions'])
    for disc in (1, 8):
        try:
            mask, accts, ixoff, ixl = runs.layout(buf, disc)
        except Exception as e:
            fails += 1; print("layout-fail", prog, path, repr(e), file=sys.stderr); break
        key = runs.shape_key(r, buf, mask, accts, ixoff, ixl, disc)
        k = (prog, disc, key)
        if k not in idx:
            fn = f"{prog[:8]}-d{disc}-{key}.shape"
            runs.write_shape(os.path.join(out, fn), r, buf, mask, cover, wr, accts, ixoff, ixl)
            idx[k] = [fn, 0, path, len(accts), ixl, buf[ixoff:ixoff+min(disc, ixl)].hex(), r['cu'], r['nevents']]
        idx[k][1] += 1
with open(os.path.join(out, 'index.tsv'), 'w') as f:
    f.write("program\tdisc_width\tshape\tfile\tcalls\texemplar\taccounts\tix_len\tdisc\tcu_limit\tsyscalls_exemplar\n")
    for (prog, disc, key), v in idx.items():
        f.write("\t".join([prog, str(disc), key] + [str(x) for x in v]) + "\n")
print("runs", len(order), "shapes", len(idx), "layout fails", fails)
