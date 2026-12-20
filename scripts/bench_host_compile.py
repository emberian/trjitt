"""Time one uncached native compilation and release per ELF, excluding file I/O."""
import argparse
import csv
import ctypes as c
import sys
import time
from pathlib import Path


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("library", type=Path)
    parser.add_argument("corpus", type=Path)
    args = parser.parse_args()
    files = sorted(args.corpus.glob("*.so"))
    if not files:
        parser.error("no ELF programs in the corpus directory")
    lib = c.CDLL(str(args.library.resolve()))
    build = lib.lean_svm_jit_compile_program
    build.argtypes = [c.c_char_p, c.c_uint64, c.POINTER(c.c_void_p)]
    build.restype = c.c_int64
    release = lib.lean_svm_jit_free_program
    release.argtypes = [c.c_void_p]
    release.restype = None
    writer = csv.writer(sys.stdout, lineterminator="\n")
    writer.writerow(["file", "compileNs", "freeNs"])
    for path in files:
        elf = path.read_bytes()
        handle = c.c_void_p()
        start = time.perf_counter_ns()
        status = build(elf, len(elf), c.byref(handle))
        compiled = time.perf_counter_ns()
        if status or not handle.value:
            raise RuntimeError(f"{path} failed to compile (status {status})")
        release(handle)
        end = time.perf_counter_ns()
        writer.writerow([path.name, compiled - start, end - compiled])


if __name__ == "__main__":
    main()
