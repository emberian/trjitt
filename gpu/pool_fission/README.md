# Pool fission, Phase 2 on the GPU

Phase 2 of `sim/pool_fission.h` evaluates the digests of a batch in order on the shared bytes of
one pool. Here it runs as a Vulkan compute pipeline: one command buffer, three dispatches, one
`vkQueueSubmit` per batch. One workgroup (one wave of 32 lanes) is one pool, so a batch of P
pools is reduced by P waves at once, and every pool's result is compared with what the engine
recorded.

| file | what |
| --- | --- |
| `fission_ref.c` | the CPU reference: the tape semantics with nothing of the engine linked in |
| `fission_gpu.c` | the Vulkan host: loads a dump, checks the shapes, uploads, submits once, reads back, compares |
| `fission_common.glsl` | the buffers and record layouts the three stages share |
| `fission_pre.comp` | stage 1, parallel over digests: checks each digest and stages the record the reducer follows |
| `fission_reduce.comp` | stage 2, one workgroup per pool: the in-order reducer |
| `fission_post.comp` | stage 3, parallel over transactions: result records and per-path counts |
| `build_and_bench.sh` | builds and runs everything below |

## The dump

`tests/pool_fission_conformance.c` writes one with `FISSION_DUMP=path` (`dump_reduce`);
`fission_ref.c` (`load`) and `fission_gpu.c` read it. With `FISSION_DUMP` set, paths are recorded however few
transactions would take them (`FISSION_MIN_MEMBERS=1`), so that as few as possible need full execution. Little-endian; every section is padded with
zero bytes to a multiple of 8.

| section | size | content |
| --- | --- | --- |
| magic | 8 | `FXDUMP01` |
| header | 6 x u64 | `n_tx`, `n_digests`, `n_shapes`, `n_params`, `arena_len`, `n_out_words` |
| digests | `n_digests` x 16 | `TrjittPoolDigest`: `shape`, `next`, `param_off`, `n_params` (u32 each); transaction `i` owns digest `i` |
| params | `n_params` x u64 | the parameter words of all digests |
| arena before | `arena_len` | the shared bytes before Phase 2 |
| arena after | `arena_len` | the shared bytes after it, as the engine left them |
| taken | `n_tx` x u32 | the digest whose path held, or `TRJITT_FISSION_FALLBACK` where the engine executed in full |
| out_off | `n_tx` x u32 | where each transaction's output words start |
| out words | `n_out_words` x u64 | the shared words each path read, as the engine recorded them |
| per shape | 12 x u32 | `n_params`, `n_consts`, `n_ops`, `n_values`, `n_loads`, `n_guards`, `n_stores`, `n_calls`, `klass`, `members`, 0, 0 |
| | `n_consts` x u64 | the shape's constants |
| | `n_ops` x 16 | `TrjittFissionOp` |

## The pipeline

Inputs go from one staging buffer to device-local buffers, outputs come back through one
readback buffer; the copies, three dispatches and six timestamps are one command buffer.

1. **pre** (`(ceil(n_digests / 64), P, 1)` workgroups). Per digest: the shape index, the
   parameter count and range, `next` in bounds, the chain from it ending within four digests
   (so no cycle), the shape's LOAD and STORE offsets inside the pool's bytes, and for a
   transaction's first digest the output words of every path of its chain inside the pool's.
   It writes a 32-byte record (kind, absolute `next`, absolute parameter offset, where the tape
   and constants are, which generated function). A digest that fails a check becomes a record
   the reducer stops at, with the reason. Nothing more of a tape can move here: in these dumps
   1.3 % of the operations do not depend on a LOAD.
2. **reduce** (`(P, 1, 1)` workgroups of 32 lanes, subgroup size 32 with full subgroups required).
   The pool's bytes are in LDS from the first transaction to the last. All lanes run the same
   control flow on the same values; lane 0 writes. For each transaction in order it follows the
   records until a path holds, writes `taken` and the output words of that path, and applies its
   stores. It stops at a transaction no recorded path holds for, at a fallback digest and at an
   invalid record, and says where.
3. **post** (`(ceil(n_tx / 64), P, 1)` workgroups). From `taken`, the records and the output
   words on the device: per transaction which path held (hop along the chain), how many words it
   read and an FNV-1a fold of them; per pool the counts by path. The host recomputes all of it
   from the dump and compares.

The host checks every tape before the upload (every operand defined earlier in the tape, widths
and counts within the format, a division followed by its three PARTs). A shape with `CALLF` or
`CALLOUT` cannot be reduced here: the reducer stops at the first transaction that reaches one and
the host prints its index.

### The reducers

`--reducer` selects how a tape is evaluated; all of them give the same bytes.

- `interp`: one operation at a time in tape order, values in LDS.
- `wave`: the host schedules each shape into steps of up to 32 operations that do not read each
  other's results; in a step lane j evaluates entry j. Divisions and the 128-bit accumulator
  operations take a step for the whole wave.
- `gen`: at start-up the host writes straight-line GLSL for the 16 shapes with the most digests
  (`--gen-max`), one function per shape with the constants as literals, and compiles it with
  `glslangValidator`. Other shapes are interpreted (`gen`) or go to the wave schedule (`gen+wave`,
  the default).

`--div` selects the 128-bit division:

- `bits`: shift and subtract in one lane, one quotient bit per round.
- `ballot`: radix 32 over the wave. Lane j holds j x divisor; each round shifts five more bits of
  the dividend into the remainder, every lane compares its multiple with it, and
  `subgroupBallot` gives the quotient digit (the number of lanes at or below, less one). The
  argument that this is exact is in the comment on `udivmod128_ballot`.
- `short` (default): `ballot`, and schoolbook division by 16-bit digits when the divisor is below 2^16.

Generated code always uses the short division where the divisor is a constant of the shape
below 2^16 (four of the six divisions of a sell divide by 10000); `--gen-no-short` turns that off
to measure it.

## Build and run

Needs a Vulkan 1.3 driver with `shaderInt64`, subgroup size control and ballot in compute,
`glslangValidator` on the path (also at run time, for `gen`), and a C compiler.

    ./build_and_bench.sh build       # into $OUT (default /tmp/fable-pool-fission/build)
    ./build_and_bench.sh check       # every reducer and division on both dumps, and the negative test
    ./build_and_bench.sh cpu         # fission_ref
    ./build_and_bench.sh steps       # the table of steps below
    ./build_and_bench.sh pools       # the table of pools below

    $OUT/fission_gpu DUMP [--pools P] [--reps R] [--reducer interp|wave|gen|gen+wave]
                          [--div bits|ballot|short] [--corrupt] [--gen-max N]

Each batch prints its `vkQueueSubmit` count (1), the GPU time of each stage and the number of
differences in paths, shared words read, final shared bytes and post records; the exit status is
non-zero when any is not 0. `--corrupt` flips one bit of one parameter word of a digest in the
middle of the batch before the upload, and the comparison has to report it:

    CORRUPT: flipped bit 0 of parameter word 54682 of digest 8192 (shape 4) in pool 1; that pool has to differ from the dump
      pool 1 differs: paths 2532, shared words read 28454, final shared bytes 48, post records 21450, status 1 (reduced 13852 of 16384, stop 2, ...)
    FAIL

(three pools; the other two still matched. The changed amount left a later transaction with no
path that holds, and the reducer stopped there.)

`--corrupt-chain` makes that digest its own `next` instead: the pre stage marks the record
invalid (chain does not end) and the reducer stops at that transaction (`stop 3, detail 0x603`).

## Results

An RX 6750 XT (AMD's open-source Vulkan driver, 2025.Q2.1), shared with other jobs while these
ran; the CPU numbers are `fission_ref` on one core (i9-12900) of the same machine, also shared.
Two recorded problems: `mixed16384` (16,384 PumpSwap buys and sells on one pool, 54 shapes,
19,551 digests, 2,168 shared bytes, 345.6 operations per transaction) and `sells2048` (2,048
sells, one shape, 378 operations each). Times are medians over the batches of one run with
[min .. max]; every row is from a run that printed 0 differences in paths, shared words read,
final shared bytes and post records for every pool and batch. 15,835 of the 162,775 output words
of `mixed16384` belong to no taken path and are not compared (as in `fission_ref`).

### One pool, step by step (GPU time of the reduce stage)

| reducer | division | sells2048, ms | per tx | mixed16384, ms | per tx |
| --- | --- | --- | --- | --- | --- |
| interp | bits | 134.58 [134.51 .. 134.62] | 65.7 us | 1179.98 [1177.94 .. 1182.56] | 72.0 us |
| interp | ballot | 129.24 [128.70 .. 129.54] | 63.1 us | 1138.06 [1137.41 .. 1138.98] | 69.5 us |
| interp | short | 127.44 [127.42 .. 127.46] | 62.2 us | 1129.37 [1127.08 .. 1139.42] | 68.9 us |
| wave | short | 68.56 [68.40 .. 69.23] | 33.5 us | 653.09 [651.15 .. 654.21] | 39.9 us |
| gen, constants not specialized | bits | 33.04 [33.03 .. 33.14] | 16.1 us | 267.68 [266.77 .. 268.02] | 16.3 us |
| gen, constants not specialized | ballot | 20.96 [20.70 .. 20.97] | 10.2 us | 85.13 [84.61 .. 85.36] | 5.20 us |
| gen | ballot | 5.00 [4.99 .. 5.02] | 2.44 us | 63.37 [62.99 .. 63.71] | 3.87 us |
| gen | short | 5.00 [5.00 .. 5.01] | 2.44 us | 59.81 [59.42 .. 59.95] | 3.65 us |
| gen+wave | short | 5.00 [4.99 .. 5.00] | 2.44 us | 55.95 [55.36 .. 56.24] | 3.42 us |
| **one CPU core** (`fission_ref`, five runs) | | 2.16 .. 4.13 | 1.05 .. 2.02 us | 18.36 .. 27.68 | 1.12 .. 1.69 us |

7 batches per row on `sells2048`, 5 on `mixed16384`.

**With one pool the GPU is slower than one CPU core**: 2.0 to 3.0 times slower on `mixed16384`
and 1.2 to 2.3 times on `sells2048` with the generated reducer, 30 to 60 times slower with the
plain interpreter. A wave is one sequential instruction stream here, and a slow one.

What each step bought:

- Generated code is the step that matters: 25 times the interpreter on `sells2048`, 20 times on
  `mixed16384` (`gen+wave`/`short` against `interp`/`short`).
- The ballot division: 4 % in the interpreter, where dispatch dominates; in generated code,
  with all six divisions of a sell going through it, 1.58 times on `sells2048` and 3.1 times on
  `mixed16384` over one bit per round.
- Constant divisors as literals (short division, which the compiler turns into multiplications):
  another 4.2 times on `sells2048`, 1.34 times on `mixed16384`.
- The wave schedule is 1.86 times the interpreter on `sells2048` and 1.73 times on `mixed16384`,
  far from the 32 lanes: a sell
  needs 70 steps for its 378 operations (its dependence depth is 30, but divisions and
  accumulator operations take whole steps), and a step in which the lanes run different
  operations costs about three times an interpreter step. It pays as the fallback for shapes
  without a generated function (59.81 to 55.95 ms).
- `barrier()` after shared writes costs nothing in a workgroup of one wave: without it
  (`--no-barrier`) the same runs took 5.12 ms and 74.47 ms.

### P pools in one submission (`gen+wave`, `short`, 7 batches each)

`mixed16384`, GPU times from timestamp queries, ms:

| P | transactions | upload | pre | reduce | post | readback | GPU total | host to host | tx/s, reduce stage | tx/s, host to host |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 1 | 16,384 | 0.30 | 0.006 | 55.85 [55.29 .. 56.35] | 0.016 | 0.10 | 56.23 | 61.88 [58.89 .. 65.95] | 293 k | 265 k |
| 8 | 131,072 | 1.55 | 0.022 | 51.97 [51.91 .. 52.39] | 0.19 | 1.68 | 55.39 | 62.95 [61.70 .. 72.29] | 2.52 M | 2.08 M |
| 32 | 524,288 | 5.31 | 0.066 | 52.20 [51.65 .. 52.93] | 0.43 | 6.44 | 64.15 | 106.18 [87.56 .. 115.13] | 10.0 M | 4.94 M |
| 64 | 1,048,576 | 9.58 | 0.22 | 53.77 [52.62 .. 55.35] | 0.83 | 14.43 | 79.51 | 149.62 [126.22 .. 177.18] | 19.5 M | 7.01 M |
| 128 | 2,097,152 | 22.24 | 1.31 | 105.86 [105.35 .. 107.70] | 1.92 | 29.03 | 160.94 | 285.92 [267.01 .. 323.02] | 19.8 M | 7.33 M |

`sells2048`:

| P | transactions | reduce | GPU total | host to host | tx/s, reduce stage | tx/s, host to host |
| --- | --- | --- | --- | --- | --- | --- |
| 1 | 2,048 | 5.00 [4.99 .. 5.00] | 5.02 | 5.36 [5.34 .. 6.12] | 410 k | 382 k |
| 8 | 16,384 | 4.99 [4.99 .. 5.01] | 5.18 | 6.16 [6.08 .. 8.61] | 3.29 M | 2.66 M |
| 32 | 65,536 | 4.99 [4.99 .. 4.99] | 5.72 | 8.40 [8.21 .. 11.24] | 13.1 M | 7.81 M |
| 64 | 131,072 | 5.19 [5.19 .. 5.50] | 6.47 | 14.12 [10.87 .. 16.84] | 25.2 M | 9.28 M |
| 128 | 262,144 | 9.92 [9.92 .. 10.21] | 12.52 | 20.29 [20.07 .. 27.13] | 26.4 M | 12.9 M |

One core in the same runs: 624 k to 884 k tx/s on `mixed16384`.

Host to host is the copy of the inputs into the staging buffer, the submission, the wait and the
copy of the results out of the readback buffer. A pool of `mixed16384` is 1.26 MB up and 1.63 MB
back, so 128 pools move 161 MB and 209 MB, and those copies are most of the gap between the two
throughput columns.

The reduce stage takes the same time for 1 to 64 pools and twice that for 128: about 64 waves run
at full speed on this card. The break-even with one core is about three pools; at 64 pools the
reduce stage does the work of 22 to 31 cores of this reference, and host to host of 8 to 11.

### Start-up

Creating the pipeline of the generated reducer took about 7 s for 16 shape functions the first
time (the driver caches it afterwards), `glslangValidator` 0.25 s. All 54 shapes did not finish
compiling in 100 s, which is why the default is 16: they cover 99.1 % of the digests of
`mixed16384`.

## What the driver taught

- A `switch` is laid out as a chain: every case costs the cases before it. The interpreter's
  dispatch and the dispatch among generated functions are decision trees; with a `switch` over
  the generated functions each call paid 60 to 80 ns per function ahead of its own.
- Generated functions have one exit: guards accumulate into a flag that is tested before each
  division and before the stores. With a `switch` and early `return`s eight shape functions took
  6.5 s to compile, 2.2 s after both changes.
- 32-bit multiplications are slow next to LDS reads: computing digit x divisor in every division
  round was 16 % slower end to end than reading the multiple lane `digit` had left in LDS.
- Keeping the interpreter's tape in LDS instead of reading it from the buffer was slower (10 to
  23 % on `sells2048`); it is not in the code.
- `shaderInt64` is native enough: the generated code is plain `uint64_t` arithmetic.
  `maxComputeSharedMemorySize` is 64 KiB; the reducer uses 16.5 KiB (8 KiB of shared bytes, 1,024
  values, the division table), which bounds a pool at 8,192 shared bytes and a shape at 1,024
  values.
