"""Collect separate perf stat runs. Pass the output directory and one or more log directories."""
import csv
import re
import sys
from pathlib import Path


def read(directory, phase):
    text = (directory / (phase + '.log')).read_text()
    if '# bench.rc=' in text:
        assert '# bench.rc=0' in text
    assert 'Performance counter stats' in text
    count, programs = map(int, re.search(r'^loaded,(\d+),(\d+)$', text, re.M).groups())
    assert count > 0 and programs > 0
    engine = phase.removeprefix("compile-")
    if re.search(r'^engines,', text, re.M):
        assert re.search(fr'^engines,{engine}$', text, re.M)
        assert re.search(fr'^verified,{count},\d+$', text, re.M)
    intervals = text.count('Events enabled')
    assert intervals > 0
    if phase.startswith('compile-'):
        assert intervals == programs
        blocks = 1
    elif phase == 'Lean':
        assert intervals == 1 and f'verified,{count},0' in text
        blocks = 1
    else:
        blocks = intervals
        assert len(re.findall(fr'^block,\d+,{phase},', text, re.M)) == blocks + 1
    events = ['instructions', 'cycles', 'branches', 'branch-misses',
              'ls_dmnd_fills_from_sys.dram_io_all', 'LLC-load-misses']
    counts = []
    for ev in events:
        m = re.search(r'^\s*(\d+|<not supported>)\s+' + re.escape(ev) + r':u\s*$', text, re.M)
        if not m:
            raise ValueError(f'missing or scaled counter for {phase} {ev}')
        if m[1] == '<not supported>':
            assert ev == 'LLC-load-misses'
            counts.append('unsupported')
        else:
            counts.append(int(m[1]))
    return [phase, blocks, *counts]


def collect(out, directories):
    rows = []
    for i, directory in enumerate(directories, 1):
        manifest = directory / 'phases.txt'
        if manifest.exists():
            phases = manifest.read_text().splitlines()
            assert phases and len(set(phases)) == len(phases)
        else:
            phases = ['Trjitt', 'Agave', 'Rust', 'compile-Trjitt', 'compile-Agave']
            if (directory / 'Lean.log').exists():
                phases.append('Lean')
        for name in phases:
            rows.append([i, *read(directory, name)])
    assert rows
    with (out / 'perf.csv').open('w') as f:
        w = csv.writer(f, lineterminator='\n')
        w.writerow(['process_set', 'phase', 'blocks', 'instructions', 'cycles', 'branches',
                    'branch_misses', 'dram_io_fills', 'llc_load_misses'])
        w.writerows(rows)


if __name__ == '__main__':
    collect(Path(sys.argv[1]), map(Path, sys.argv[2:]))
