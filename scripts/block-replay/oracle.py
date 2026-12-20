"""Translate reached sBPF functions to C and compile a replay-only LLVM image."""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import os
import re
import subprocess
import sys
import tempfile


def signed(n, bits):
    high = 1 << (bits - 1)
    return (n ^ high) - high


def jump(pc, sites):
    if pc in sites:
        return f'goto L{pc};'
    # A terminal syscall may fail, or the next instruction may run out of CU.
    return '{ REQUIRE(cu == 0); STOP(1); }'


class Site:
    def __init__(self, encoded, call, count, mask, terminal, *targets):
        word = int(encoded, 16)
        self.op = word & 255
        self.dst = (word >> 8) & 15
        self.src = (word >> 12) & 15
        self.off = signed((word >> 16) & 65535, 16)
        self.key = (word >> 32) & 0xffffffff
        self.imm = signed(self.key, 32)
        self.lddw = ((word >> 96) << 32) | self.key
        self.call = int(call)
        self.mask = int(mask)
        self.terminal = bool(int(terminal))
        self.targets = list(map(int, targets))

    def emit(self, base, version, pc, sites):
        op = self.op
        cls, hi = op & 7, op >> 4
        d, s = f'r{self.dst}', f'r{self.src}'
        x = s if op & 8 else f'({self.imm}LL)'
        if op == 0x18:
            return f'{d} = {self.lddw}ULL;'
        if cls in (1, 2, 3):
            width = (32, 16, 8, 64)[(op >> 3) & 3]
            reg = s if cls == 1 else d
            value = d if cls == 1 else s if cls == 3 else f'({self.imm}LL)'
            kind = 'LOAD' if cls == 1 else 'STORE'
            if reg == 'r10' and -4096 <= self.off <= -width // 8:
                # The entry guard and call-depth bound cover every frame.
                ptr = f'c->regions[0].data + (r10 - 0x200000000ULL + ({self.off}))'
            else:
                ptr = f'map(c,{reg}+({self.off}),{width//8},{int(cls!=1)},{self.mask})'
            return f'{kind}({width},{value},{ptr});'
        if cls in (4, 7):
            bits = 32 if cls == 4 else 64
            a, b = f'(u{bits}){d}', f'(u{bits}){x}'
            if hi == 13:
                assert self.imm in (16, 32, 64)
                expr = f'(uint{self.imm}_t){d}'
                if op & 8:
                    expr = f'__builtin_bswap{self.imm}({expr})'
            elif hi == 11:
                expr = b
            elif hi == 8:
                expr = f'-{a}'
            else:
                sign = ('+', '-', '*', '/', '|', '&', '<<', '>>', '', '%', '^', '', '>>')[hi]
                if hi == 12:
                    a = f'(i{bits}){d}'
                if hi in (6, 7, 12):
                    b = f'({b}&{bits-1})'
                expr = f'{a} {sign} {b}'
                if hi in (3, 9):
                    expr = f'(REQUIRE_NONZERO({b}), {expr})'
                if cls == 4:
                    ext = 'i32' if hi <= 2 else 'u32'
                    expr = f'({ext})({expr})'
            return f'{d} = {expr};'
        if op == 0x95:
            return 'RETURN();'
        if op == 0x85:
            dest = (pc+1+self.imm if self.src else -1) if version == 3 else self.call
            if dest < 0:
                return f'SYSCALL({self.key}U);'
            assert self.targets == [dest]
            return f'CALL(F{dest});'
        if op == 0x8d:
            reg = self.dst if version == 3 else self.imm
            cases = ' '.join(f'case {t}: CALL(F{t}); break;' for t in self.targets)
            return f'switch ((r{reg}-{base}ULL)/8) {{ {cases} default: REQUIRE(0); }}'
        if cls in (5, 6):
            taken = jump(pc + 1 + self.off, sites)
            if op == 5:
                return taken
            cmp = ('', '==', '>', '>=', '&', '!=', '>', '>=', '', '', '<', '<=', '<', '<=')[hi]
            assert cmp
            ty = ('i' if hi in (6, 7, 12, 13) else 'u') + ('32' if cls == 6 else '64')
            return f'if (({ty}){d} {cmp} ({ty}){x}) {taken}'
        raise ValueError(hex(op))


def function(base, version, entry, sites):
    # Split blocks at calls, jumps, destinations and exhaustion points. Each
    # metered interval must execute in full or have zero CU on entry.
    starts = {entry}
    for pc, s in sites.items():
        if s.op & 7 in (5, 6) or s.terminal:
            starts.add(pc + (2 if s.op == 0x18 else 1))
            if s.op not in (0x85, 0x8d, 0x95):
                starts.add(pc+1+s.off)
    blocks = []
    for pc, site in sites.items():
        if pc in starts:
            blocks.append([])
        blocks[-1].append((pc, site))
    yield f'static __attribute__((noinline)) int F{entry}(PARAMS) {{'
    yield f'u64 r0,r1,r2,r3,r4,r5; i64 cu; RESTORE(); goto L{entry};'
    for block in blocks:
        yield f'L{block[0][0]}: CHARGE({len(block)});'
        for pc, site in block:
            yield site.emit(base, version, pc, sites)
        if site.op not in (5, 0x95):
            yield jump(pc + (2 if site.op == 0x18 else 1), sites)
    yield '}'


def compile_one(profile, out):
    key = profile.stem
    assert re.fullmatch('[A-Za-z0-9]+', key)
    functions = {}
    with profile.open() as f:
        base, version, entry = map(int, next(f).split())
        assert version in (0, 3)
        for line in f:
            start, pc, *fields = line.split()
            functions.setdefault(int(start), {})[int(pc)] = Site(*fields)
    src = out / (key + '.c')
    obj = src.with_suffix('.o')
    with src.open('w') as f:
        print('#include "oracle.h"', file=f)
        for start in functions:
            print(f'static int F{start}(PARAMS);', file=f)
        for start, sites in functions.items():
            print(*function(base, version, start, sites), sep='\n', file=f)
        print(f'ENTRY(run_{key}, F{entry})', file=f)
    subprocess.run([os.environ.get('CLANG', 'clang'), '-O3', '-march=znver5', '-fPIC',
                    '-Wno-constant-conversion', '-I', str(Path(__file__).parent),
                    '-c', str(src), '-o', str(obj)], check=True)
    print(key, len(functions), sum(map(len, functions.values())), flush=True)
    return obj


def main(profiles, image):
    paths = sorted(profiles.glob('*.pcs'), key=lambda p: -p.stat().st_size)
    assert paths
    with tempfile.TemporaryDirectory(dir=image.parent) as tmp:
        with ThreadPoolExecutor(max_workers=int(os.getenv('JOBS', 8))) as pool:
            objs = list(pool.map(lambda p: compile_one(p, Path(tmp)), paths))
        subprocess.run([os.environ.get('CLANG', 'clang'), '-shared', '-o', image, *objs], check=True)


if __name__ == '__main__':
    main(*map(Path, sys.argv[1:]))
