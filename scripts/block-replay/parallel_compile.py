"""Cold ELF-to-handle timings, including verification, relocation and W^X mapping."""
import argparse
import ctypes as c
import os
from pathlib import Path
from statistics import median
from time import perf_counter_ns


class Item(c.Structure):
    _fields_ = [('elf', c.c_char_p), ('size', c.c_uint64), ('mode', c.c_uint32)]


class Result(c.Structure):
    _fields_ = [('status', c.c_int64), ('program', c.c_void_p)]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('directory', nargs='?', type=Path, default=Path('records/elf'))
    parser.add_argument('--lib', default=os.getenv('TRJITT_LIB', '.lake/build/lib/libleansvm_jit.so'))
    parser.add_argument('--only', help='select one file by name')
    parser.add_argument('--mode', choices=['quick', 'full', 'tiered', 'compact', 'lazy'], default='quick')
    parser.add_argument('--rounds', type=int, default=1)
    parser.add_argument('--singletons', action='store_true',
                        help='time independent block emission for every ELF, one at a time')
    args = parser.parse_args()
    paths = sorted(p for p in args.directory.glob('*.so') if not args.only or p.name == args.only)
    if not paths or args.rounds < 1:
        parser.error('need at least one ELF and one round')
    lib = c.CDLL(str(args.lib))
    serial = lib.lean_svm_jit_compile_program_with_mode
    serial.argtypes = [c.c_char_p, c.c_uint64, c.c_uint32, c.POINTER(c.c_void_p)]
    serial.restype = c.c_int64
    batch = lib.lean_svm_jit_compile_batch_with_mode
    batch.argtypes = [c.POINTER(Item), c.c_size_t, c.POINTER(Result)]
    batch.restype = c.c_int64
    code = lib.lean_svm_jit_program_code
    code.argtypes = [c.c_void_p, c.POINTER(c.c_uint64)]
    code.restype = c.c_void_p
    code_len = lib.lean_svm_jit_program_code_len
    code_len.argtypes = [c.c_void_p]
    code_len.restype = c.c_uint64
    free = lib.lean_svm_jit_free_program
    free.argtypes = [c.c_void_p]
    free.restype = None

    mode = {'quick': 2, 'full': 0, 'tiered': 3, 'compact': 4, 'lazy': 1}[args.mode]
    raw = [path.read_bytes() for path in paths]
    jobs = (Item * len(paths))(*(Item(b, len(b), mode) for b in raw))
    singletons = args.singletons or len(paths) == 1
    samples = [[], []]
    print('mode,images,policy,round,serial_ms,parallel_ms,speedup,identical_bytes', flush=True)
    for iteration in range(args.rounds):
        refs = [c.c_void_p() for _ in paths]
        outputs = (Result * len(paths))()
        try:
            for parallel in ([0, 1] if iteration % 2 == 0 else [1, 0]):
                start = perf_counter_ns()
                if not parallel:
                    for path, elf, handle in zip(paths, raw, refs):
                        status = serial(elf, len(elf), mode, c.byref(handle))
                        if status or not handle.value:
                            raise RuntimeError(f'{path}: serial status {status}')
                elif singletons:
                    for i, path in enumerate(paths):
                        status = batch(c.byref(jobs[i]), 1, c.byref(outputs[i]))
                        if status:
                            raise RuntimeError(f'{path}: batch status {status}')
                else:
                    status = batch(jobs, len(paths), outputs)
                    if status:
                        raise RuntimeError(f'batch status {status}')
                samples[parallel].append((perf_counter_ns() - start) / 1e6)

            total = 0
            for i, (path, ref, result) in enumerate(zip(paths, refs, outputs)):
                if result.status or not result.program:
                    raise RuntimeError(f'item {i} {path}: status {result.status}')
                if mode in (1, 4):
                    nl, ml = code_len(ref), code_len(result.program)
                    if (mode == 4 and nl == 0) or (mode == 1 and nl != 0) or nl != ml:
                        raise RuntimeError(f'item {i} {path}: active sizes {nl}, {ml}')
                    total += nl
                else:
                    n, m = c.c_uint64(), c.c_uint64()
                    a, b = code(ref, c.byref(n)), code(result.program, c.byref(m))
                    if not a or not b or not n.value or n.value != m.value:
                        raise RuntimeError(f'item {i} {path}: sizes {n.value}, {m.value}')
                    x, y = c.string_at(a, n.value), c.string_at(b, m.value)
                    if x != y:
                        first = next(k for k, pair in enumerate(zip(x, y)) if pair[0] != pair[1])
                        raise RuntimeError(f'item {i} {path}: first difference at byte {first}')
                    total += n.value
        finally:
            for ref, result in zip(refs, outputs):
                free(ref)
                free(result.program)
        policy = 'blocks' if singletons else 'images'
        a, b = (s[-1] for s in samples)
        print(f'{args.mode},{len(paths)},{policy},{iteration+1},{a:.3f},{b:.3f},{a/b:.3f},{total}',
              flush=True)
    if args.rounds > 1:
        a, b = map(median, samples)
        print(f'{args.mode},{len(paths)},{policy},median,{a:.3f},{b:.3f},{a/b:.3f},{total}')


if __name__ == '__main__':
    main()
