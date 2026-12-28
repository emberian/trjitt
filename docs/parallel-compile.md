# Parallel ELF compilation

Use `lean_svm_jit_compile_batch_with_mode` to precompile independent programs.
Supply one `LeanSvmJitBatchItem` per ELF and storage for the same number of
`LeanSvmJitBatchResult` values. A call-level failure leaves the output untouched.
After a successful call, check each status independently. A successful item
owns a handle, including its read-only data, until `lean_svm_jit_free_program`.
Tiered items start with quick code and retain their input for promotion.

```c
LeanSvmJitBatchItem jobs[] = {
    {a, a_size, LEAN_SVM_MODE_QUICK},
    {b, b_size, LEAN_SVM_MODE_FULL}
};
LeanSvmJitBatchResult result[2];
if (lean_svm_jit_compile_batch_with_mode(jobs, 2, result) == 0) {
    for (size_t i = 0; i < 2; ++i) {
        if (result[i].status == 0) {
            /* Execute or retain result[i].program before releasing it. */
            lean_svm_jit_free_program(result[i].program);
        }
    }
}
```

## Scheduling and layout

The C bridge starts Lean's task manager once on the first nonempty batch.
Set `LEAN_NUM_THREADS` before starting the process. Tasks return ordinary
Lean results. The caller installs executable mappings after the ordered join.
The single-program API remains the serial reference.

For multiple images, `Trjitt.CAbiExports.compileBatch` runs the original ELF
compiler in each task. The kernel theorem `compileBatch_ordered` identifies
the entire result array with a serial map, for every batch and every number of
threads.

For a singleton, one thread does everything on x86-64. On ARM64 the threads build
the plan (`buildMachPlanWithWorkers_eq`) and one thread emits the hot code. x86-64
did the same until 27 December 2026. The emitter then paid an atomic operation for
every count on a block another thread had made: over the 8 pinned ELFs four threads
took as long as one and 19 to 34% more processor time. The rest of this section describes the split
emission that `Quick` and `Full` used until 23 December 2026 and `Compact`
still uses. It was about as fast as the serial order, and it is not proved
equal to it.

The compiler builds one plan and assigns contiguous hot
block ranges to tasks. The default is eight requested ranges with at least
256 blocks per nominal range. Plans below 512 blocks use serial emission.
A cut advances past a chain of shared guards. ARM64 retains island boundaries
and emits each footer after its hot ranges. On x64 the offset zero sentinel
requires one temporary leading byte per range. A short back edge can pin
earlier branch widths. The linker checks leading fixups for this dependency
before accepting independent ranges.

The join appends bytes and passes the previous byte count to the relocation
step. It shifts patch locations, preserves guest and helper IDs, and translates
private labels in fixups and deferred work. Shared x64 stubs are inserted in
first-use order. Both backends intern deferred cold entries once in program
order. The exclusive byte count scan takes linear time in the number of
ranges. Copying code, moving labels and rewriting fixups also cost time
proportional to their sizes.

`Trjitt/Backend/ParallelEmit.lean` proves partition coverage, ordered task
results, the prefix supplied to the linker, disjoint intervals, preservation
of instruction slices using the predicate behind `CodeSep.CodeSliceAt`, and
equality to the serial block stream given the worker's range specification.
Backend-specific choices of branch widths, label bindings and stub identities
are checked differentially. The generic assembly proof does not establish
those choices for all programs.

## Measured throughput and byte exactness

Timings below were collected on a 24-core Zen 5 / Zen 5c Linux workstation
with `LEAN_NUM_THREADS=16` (`x86_64`, `arch=2`), comparing every emitted byte
against the serial compiler on each round.

### Batch whole-image compilation

| Workload | Mode | Driver | Identical bytes | Serial (ms) | Parallel (ms) | Speedup | Host load |
|---|---|---|---:|---:|---:|---:|---|
| 8 pinned mainnet ELFs | `quick` | `trjitt bench-mainnet --parallel-compile` (16 threads) | 27,431,529 | 4,280.97 | 1,397.13 | 3.064× | ~29 |
| 8 pinned mainnet ELFs | `full` | `trjitt bench-mainnet --parallel-compile` (16 threads) | 33,969,660 | 5,492.22 | 2,209.42 | 2.486× | ~29 |
| 8 pinned mainnet ELFs | `quick` | `trjitt bench-mainnet --parallel-compile` (1-thread control) | 27,431,529 | 3,818.42 | 4,919.15 | 0.776× | ~29 |
| 8 pinned mainnet ELFs | `quick` | `parallel_compile.py --rounds 5` C ABI (median / best) | 27,431,529 | 4,003.70 | 1,633.38 | 2.451× / 2.842× | ~29–35 |
| 8 pinned mainnet ELFs | `full` | `parallel_compile.py --rounds 5` C ABI (median / best) | 33,969,660 | 6,372.76 | 2,743.81 | 2.323× / 2.637× | ~29–35 |
| 106 slot-482,653,434 ELFs | `quick` | `parallel_compile.py` C ABI (16-core pin / 3-round shared median) | 229,666,669 | 22,507.31 / 22,944.89 | 4,878.76 / 8,860.39 | 4.613× / 2.590× | ~24 / ~35–49 |
| 106 slot-482,653,434 ELFs | `full` | `parallel_compile.py` C ABI (16-core pin / 3-round shared median) | 287,496,919 | 44,815.22 / 84,569.17 | 9,928.10 / 22,706.02 | 4.514× / 3.725× | ~24 / ~35–49 |

On the 8-ELF corpus, makespan is bounded by the three largest DEX monoliths
(`jupiter_v6.so` at 6.40 MB `quick` / 7.22 MB `full`, `meteora_dlmm.so` at
6.23 MB / 7.54 MB, and `pump_fun.so` at 5.70 MB / 7.84 MB), giving an Amdahl
ceiling of roughly `3.8×`. Across the 106-ELF mainnet block batch, multi-image
scheduling fills all worker threads and reaches `3.73×–4.61×` while producing
identical native code bytes across all 106 handles.

### Singleton hot-block range emission

When `count = 1` and the plan has at least 512 blocks, only hot Pass-1 block
emission runs in parallel; ELF relocation, bytecode verification, IR passes,
`MachPlan` construction, cold pools, branch relaxation, and `W^X` mapping
remain serial. On a shared loaded host (`load ~30–36`, 5-round medians),
singleton hot-range emission is near break-even while remaining bit-exact:
`meteora_dlmm.so` (`quick`, 46,831 blocks, `6,228,322` identical bytes) runs
in `562.06 ms` vs `581.20 ms` serial (`1.034×` median, `1.138×` peak), and
`jupiter_v6.so` (`full`, 51,416 blocks, `7,217,532` identical bytes) runs in
`1,122.41 ms` vs `1,131.11 ms` serial (`1.008×` median; `quick` `6,400,503`
bytes: `1,129.79 ms` vs `911.18 ms`, `0.806×` under contention). Across all 8
pinned mainnet ELFs, `tests/ParallelEmit.lean` verified bit-exact unpatched
buffers, PC offset maps, packed fixup slabs, target bindings, x64 hot
boundaries, and final patched x64 and ARM64 images for both `quick` and `full`
with 3 and 8 requested workers (`16/16` configurations).

## Reproduce

From the repository root on Linux, with the pinned corpus available, run

```bash
lake build libleansvm_jit
LEAN_NUM_THREADS=16 python3 scripts/block-replay/parallel_compile.py corpus/mainnet --rounds 5
LEAN_NUM_THREADS=16 python3 scripts/block-replay/parallel_compile.py corpus/mainnet --mode full --rounds 5
LEAN_NUM_THREADS=16 python3 scripts/block-replay/parallel_compile.py corpus/mainnet --only jupiter_v6.so --rounds 5
```

In the prepared [block replay directory](mainnet-block-bench.md) with
the current library and runner, use

```bash
LEAN_NUM_THREADS=16 bash bench/run.sh --parallel-compile --mode quick --rounds 3
LEAN_NUM_THREADS=16 bash bench/run.sh --parallel-compile --mode full
```

The driver preloads sorted files, times fresh handles, alternates order across
rounds and compares every byte of each executable before freeing both sets of
handles. The timer includes ELF copying, verification, relocation, native
compilation and executable installation. File I/O, comparisons and freeing
handles are outside the intervals. With the CLI built,
`LEAN_NUM_THREADS=16 .lake/build/bin/trjitt bench-mainnet corpus/mainnet --parallel-compile --quick`
measures the Lean pipeline without C handle installation and also compares the
metadata and relocated data. Use `--only jupiter_v6.so` to measure block
parallelism.

The cross-target test compares unpatched bytes, PC maps, packed fixups,
target bindings, the x64 hot boundary and final images. It runs both
presets with three and eight requested ranges. With the shared library
built on Linux, run

```bash
out=$(mktemp -d)
prefix=$(lean --print-prefix)
lib="$PWD/.lake/build/lib"
lake env lean -c "$out/test.c" tests/ParallelEmit.lean
"$prefix/bin/leanc" -O2 "$out/test.c" -o "$out/test" \
  -L"$lib" -lleansvm_jit -Wl,-rpath,"$lib"
LD_LIBRARY_PATH="$lib:$prefix/lib/lean" "$out/test" corpus/mainnet/*.so
```
