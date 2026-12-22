# census.py <records dir> <shapes dir> <analyzer> <out.tsv> [disc widths...]: run the analyzer per program over its shapes
import sys, os, subprocess, collections, time
rec, shapes, exe, out = sys.argv[1:5]
widths = set(sys.argv[5:]) or {'1', '8'}
footdir = os.path.join(os.path.dirname(os.path.abspath(out)), 'foot'); os.makedirs(footdir, exist_ok=True)
rows = [l.rstrip('\n').split('\t') for l in open(os.path.join(shapes, 'index.tsv'))][1:]
by = collections.OrderedDict()
for r in rows:
    if r[1] in widths: by.setdefault((r[0], r[1]), []).append(r)
with open(out, 'w') as f:
    f.write("program\tdisc_width\tshape\tcalls\taccounts\tix_len\tdisc\tstatus\tmax_cu\tsteps\tforks\texits\tread_bytes\twritten_bytes\tread_unmapped\twritten_unmapped\twritten_readonly\tnever_written_mask\tunread_lamports_mask\tunread_amount_mask\tanalysis_us\thost_calls\tdetail\tdetail_pc\tdetail_spent\tdetail_insn\n")
    for (prog, w), rs in by.items():
        elf = os.path.join(rec, 'elf', prog + '.so')
        files = [os.path.join(shapes, r[3]) for r in rs]
        t0 = time.time()
        try:
            p = subprocess.run([exe, elf, '--budget', '400000', '--fuel', '400000', '--footprints', footdir] + files, capture_output=True, text=True, timeout=600)
            lines = [l for l in p.stdout.splitlines() if not l.startswith('#')]
            hdr = [l for l in p.stdout.splitlines() if l.startswith('#program')]
        except subprocess.TimeoutExpired:
            lines, hdr = [], []
        res = {l.split('\t')[0]: l.split('\t')[1:] for l in lines}
        for r, fn in zip(rs, files):
            v = res.get(fn, ['crash'] + ['-'] * 18)
            f.write('\t'.join([prog, w, r[2], r[4], r[6], r[7], r[8]] + v) + '\n')
        f.flush()
        print(prog[:12], w, len(rs), "shapes", f"{time.time()-t0:.2f}s", hdr[0].split('\t')[2:] if hdr else 'NOHDR', file=sys.stderr)
