"""Validate a complete run and emit public CSVs without local paths or raw VM state."""
import csv
import statistics as st
import sys
from pathlib import Path


def write(path, rows):
    with path.open('w') as f:
        w = csv.DictWriter(f, list(rows[0]), lineterminator='\n')
        w.writeheader()
        w.writerows(rows)


def metrics(v):
    return dict(zip(['instructions', 'cycles', 'branches', 'branch_misses', 'dram_io_fills'],
                    map(int, v), strict=True))


def main(record_dir, log, out):
    programs = list(csv.DictReader((record_dir / 'census.csv').read_text().splitlines()))
    cu = sum(int(p['cu']) for p in programs)
    calls = sum(int(p['calls']) for p in programs)
    keys = {p['program'] for p in programs}
    text, compiled, times = {}, {}, {}
    blocks = {}
    active = {}
    engines = None
    count = None
    for line in log.read_text().splitlines():
        tag, *a = line.split(',')
        if tag == 'engines':
            assert engines is None and len(set(a)) == len(a)
            engines = a
        elif tag == 'active':
            i, name, key, size = a
            index = (int(i), name, key)
            assert index not in active
            active[index] = int(size)
        elif tag == 'verified':
            assert count is None
            count, rounds = map(int, a)
        elif tag == 'compile':
            key, name, size, ns, *pmu = a
            assert (key, name) not in compiled
            compiled[key, name] = {'code_bytes': int(size), 'compile_ns': int(ns), **metrics(pmu)}
        elif tag == 'text':
            key, slots, insns = a
            assert key not in text
            text[key] = int(slots), int(insns)
        elif tag == 'program':
            i, name, key, ns = a
            index = (int(i), name, key)
            assert index not in times and key in keys
            times[index] = int(ns)
        elif tag == 'block':
            i, name, ns, *pmu = a
            index = (int(i), name)
            assert index not in blocks
            blocks[index] = dict(round=int(i), engine=name, ns=int(ns), **metrics(pmu))
    assert count == calls and rounds >= 20 and text.keys() == keys
    # When all three presets run, require the tiered handle to expose
    # exactly the same active code size as the corresponding explicit mode.
    if engines and {'Trjitt', 'Quick', 'Tiered'} <= set(engines):
        for p in programs:
            k = p['program']
            assert compiled[k, 'Tiered']['code_bytes'] == compiled[k, 'Quick']['code_bytes']
            for i in range(rounds+1):
                mode = 'Trjitt' if (i+1)*int(p['calls']) >= 8 else 'Quick'
                assert active[i, 'Tiered', k] == compiled[k, mode]['code_bytes'], (k, i, mode)
    if engines is None:  # Original four-engine logs
        engines = ['Trjitt', 'Agave', 'Rust', 'Lean']
    compilers = [e for e in engines if e not in ('Rust', 'Lean', 'Llvm')]
    dynamic = [e for e in engines if e in ('Tiered', 'Lazy', 'Compact', 'LeanLazy')]
    assert compiled.keys() == {(key, e) for key in keys for e in compilers}
    assert all(c['instructions'] and c['cycles'] for c in compiled.values())
    assert blocks.keys() == {(i, e) for e in engines for i in range(1 if e == 'Lean' else rounds+1)}
    assert len(times) == len(blocks) * len(keys)
    assert active.keys() == {(i, e, k) for i in range(rounds+1) for e in dynamic for k in keys}
    assert all(b['instructions'] and b['cycles'] for b in blocks.values())
    dominant = max(programs, key=lambda p: int(p['cu']))['program']
    mix = []
    for (i, name), b in blocks.items():
        top = times[i, name, dominant]
        other = sum(times[i, name, k] for k in keys if k != dominant)
        assert top + other <= b['ns']
        mix.append(dict(round=i, engine=name, dominant_program=dominant, dominant_ns=top,
                        other_programs_ns=other, unattributed_ns=b['ns'] - top - other))
    for p in programs:
        k = p['program']
        slots, n = text[k]
        assert slots == int(p['slots'])
        p.update(insns=n, cu_pct=round(100 * int(p['cu']) / cu, 6))
        for name in compilers:
            c = compiled[k, name]
            p.update({name.lower() + '_' + a: v for a, v in c.items()})
            p[name.lower() + '_minsns_s'] = round(n * 1000 / c['compile_ns'], 6)
        for name in dynamic:
            p[name.lower() + '_first_bytes'] = active[0, name, k]
            p[name.lower() + '_last_bytes'] = active[rounds, name, k]
        for name in engines:
            p[name.lower() + '_first_ns'] = times[0, name, k]
            if name != 'Lean':
                xs = [times[i, name, k] for i in range(1, rounds + 1)]
                p[name.lower() + '_median_ns'] = st.median(xs)
                p[name.lower() + '_mean_ns'] = round(st.mean(xs), 2)
    out.mkdir(exist_ok=True)
    write(out / 'programs.csv', programs)
    write(out / 'replays.csv', list(blocks.values()))
    write(out / 'mix.csv', mix)
    n = sum(p['insns'] for p in programs)
    print('calls', calls, 'programs', len(keys), 'instructions', n, 'cu', cu)
    for name in compilers:
        cs = [compiled[k, name] for k in keys]
        totals = {a: sum(c[a] for c in cs) for a in cs[0]}
        print(name, totals, 'M/s', n * 1000 / totals['compile_ns'])
    if active:
        rows = []
        for i in range(rounds+1):
            for e in dynamic:
                sizes = [active[i, e, k] for k in keys]
                changed = sum(active[i, e, k] != (active[i-1, e, k] if i else
                              compiled[k, e]['code_bytes']) for k in keys)
                rows.append(dict(round=i, engine=e, active_bytes=sum(sizes), changed=changed))
        write(out / 'active.csv', rows)
    for name in engines:
        cold = blocks[0, name]
        bs = [blocks[i, name] for i in range(1, rounds + 1)] if name != 'Lean' else [cold]
        med = {a: st.median(b[a] for b in bs) for a in cold if a not in ('engine', 'round')}
        print(name, 'cold', cold['ns'], 'mean', st.mean(b['ns'] for b in bs),
              'median', med, 'ns/CU', med['ns']/cu, 'cycles/CU', med['cycles']/cu,
              'insns/CU', med['instructions']/cu, 'IPC', med['instructions']/med['cycles'])


if __name__ == '__main__':
    main(*map(Path, sys.argv[1:]))
