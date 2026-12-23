# Native 8-lane AVX-512 JIT

`trjitt_host_compile_simd8` compiles one sBPF program to x86-64 machine code that runs eight
independent instances of it at once, one per 64-bit lane of the `zmm` registers.
`trjitt_host_exec_simd8` runs up to eight `TrjittNativeCtx` per call and leaves each with the
result `trjitt_host_exec` gives it alone. The lockstep interpreter in `ffi/trjitt_simd_batch.c`
stays as the portable path; this is machine code, with no fetch, decode or dispatch per
instruction.

## Results

One pinned Zen 5 core at 4.0 GHz (Ryzen AI 9 HX PRO 370, bench mode), `sim/bench_simd8.c`,
4,000 rounds of eight simulations per engine with the engines interleaved; nanoseconds per
simulation (median round / 8). Every round's results are compared with the scalar Quick JIT.

| Workload | CU | 8 x scalar Quick | 8 x scalar Full | 8-lane C interpreter | 8-lane native JIT | native GCU/s | native vs interpreter | native vs scalar Quick |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | --- | --- |
| SPL Token `TransferChecked` | 105 | 62.6 | 58.9 | 434.6 | 216.6 | 0.49 | 2.0x faster | 3.5x slower |
| Token-2022 `TransferChecked` with fee | 3,540 | 1,178.5 | 1,211.0 | 7,624.4 | 2,253.0 | 1.57 | 3.4x faster | 1.9x slower |
| `mix64`: 64-bit mixing over eight stack words | 123,009 | 24,090.5 | 24,091.8 | 110,555.0 | 5,112.1 | 24.06 | 21.6x faster | 4.7x faster |
| quote loop whose lanes diverge every iteration | 10,856 | 1,247.4 | 1,247.4 | 19,400.4 | 2,052.6 | 5.29 | 9.5x faster | 1.6x slower |

Three threads pinned to the three reserved Zen 5 cores, simulations per second (execution time
only): Token 61.2 M scalar Quick, 16.1 M native; Token-2022 2.40 M and 1.25 M; `mix64` 0.120 M
and 0.548 M; quote loop 2.28 M and 1.33 M.

The native JIT is faster than the interpreter it replaces on all four workloads and faster than
the scalar JIT only on the compute-dense one. The two token programs lose to the scalar JIT for
a measured reason, and it is not the vector code:

| Per 8-lane batch | Cost |
| --- | --- |
| ALU instruction, per lane | 0.09 ns (400 instructions x 8 lanes in 274 ns) |
| access to a tile already in the arena | about 3 ns |
| first access to a tile (copy eight lanes' 64 bytes in) | 115 to 240 ns |
| entering and leaving the batch | about 460 ns (measured before the last runtime change) |

The Token transfer touches 15 tiles in 105 compute units and uses each a handful of times. The
Token-2022 transfer copies 117 tiles per batch, most of them again after one of its six
syscalls dropped the lane's columns, and takes 35 runtime steps; it runs in unified mode
throughout (10 dispatches). The quote loop spends its time in split mode (2,317 dispatches for
about 900 iterations).

Not measured: the Firedancer interpreter and the Agave JIT on these workloads (the
`scripts/block-replay` harness has both engines but no 8-lane engine yet), and eight threads
(the box has four Zen 5 cores, three reserved for benchmarks).

## Using it

```c
TrjittSimd8Program *prog;
trjitt_host_compile_simd8_elf(elf, elf_len, &prog);       /* or trjitt_host_compile_simd8(code, ...) */
TrjittNativeCtx *lanes[8] = { ... };                       /* same fields as for trjitt_host_exec */
if (trjitt_host_simd8_available())                         /* AVX-512 F, DQ, BW, VL */
    trjitt_host_exec_simd8(prog, lanes, 8, NULL);
trjitt_host_free_simd8(prog);
```

Compilation works on any host; execution needs x86-64 with AVX-512. Lanes may have different
inputs, compute budgets, region sizes and external-region tables. Syscalls and copy-on-write
callbacks arrive on each lane's own `syscall_trampoline`, with that lane's memory up to date.
`sim/trjitt_sim_engine.c` uses the native backend for quote sweeps whenever
`trjitt_host_simd8_available()`; the gear `TRJITT_SIM_GEAR_1_LOCKSTEP` keeps it on the interpreter.

## How it works

**Registers.** `r0..r10` are `zmm0..zmm10` and the compute meter is `zmm11`; nothing is spilled
while native code runs. `k7` holds the lanes still running.

**Two versions of every block.** In the *unified* version every running lane is in the block:
register writes are unmasked, a branch all lanes agree on is a direct jump (`kortestb` gives
"none taken" and "all taken" in one test), and a call or return pushes or pops six 64-byte lines.
In the *split* version the lanes of `k1` are in the block and others wait elsewhere: register
writes are merge-masked with `{k1}`, a terminator records each successor's lanes in a pending
table, and a dispatcher continues with the lowest-numbered pending block. A split block whose
lanes are all the running lanes jumps to its unified version, which is how lanes rejoin. A
unified conditional branch the lanes disagree on is where execution splits.

**Transposed arena.** The eight lanes' copies of guest word `w` of the stack, heap or input are
the eight quadwords of one 64-byte line, so an access at an address all lanes share is one
`vmovdqa64` to or from one cache line, with no gather. A 64-byte guest span (a *tile*, eight
lines) is copied in from the lanes' own buffers the first time it is used; two bytes per tile
record which lanes' columns are present and which may be stored to. Frame-relative accesses
(`[r10 + off]`) check the frame pointer once per block and then address the line directly.
Accesses through other registers first check that the base is the same in every lane
(`vpcompressq`, `vpbroadcastq`, `vpcmpq`). Before the host gets control for a lane (syscall or
copy-on-write callback) that lane's stored columns are written back, and afterwards its columns
are dropped, because the host may have changed anything.

**What the runtime does** (`ffi/trjitt_simd8.c`): division and remainder, the `v2` high
multiplies, `callx`, syscalls, calls and returns in split mode, accesses that fail the checks
above (lanes disagree on the address, the access crosses a word, the bytes are read-only data
or an external region that is not plainly writable), and lanes that cannot pay for a whole
block. It executes those per lane with the scalar semantics, including the exact fault fields.

**Compute units** are charged per block on entry; a lane without enough for the block is
finished instruction by instruction, so it halts at the same pc with the same meter as the
scalar backends.

## Encoder

`Trjitt/Emit/X64Avx512Encoder.lean` encodes the 512-bit `EVEX` instructions, the `VEX` opmask
instructions and a few `REX` forms with memory operands, including compressed `disp8*N`.
`tests/avx512_encoder_llvm_mc.py` assembles 59,130 instruction instances (81 mnemonics; operand
sweeps over `zmm0..31`, `k0..7`, zeroing, embedded broadcast, every base-register special case
and both ends of the `disp8*N` range) with `llvm-mc` and compares every byte. Proved for all
operands: prefix bytes are in range, the register-register `EVEX` fields decode back to the
operands (so that form is injective), instruction lengths, and exactness of the compressed
displacement.

## What is proved, and what is tested

`Trjitt/Backend/Simd8Select.lean` is the choice of AVX-512 instructions for each ALU
instruction, branch predicate and access to an arena line, as data; the emitter encodes exactly
those lists. Two modules prove things about it, against a per-lane model of the instructions
written from the Intel SDM:

| Theorem | Statement |
| --- | --- |
| `alu64Sel_active`, `alu64Sel_frame` | in a lane whose mask bit is set, the selected operations leave `evalAlu64` in the destination and change no other guest register |
| `alu64Sel_inactive` | in a lane whose mask bit is clear they change no guest register |
| `alu32Sel_active`, `alu32Sel_frame`, `alu32Sel_inactive` | the same for `evalAlu32`, for every operation the selection covers |
| `endianSel_active`, `endianSel_frame`, `endianSel_inactive` | the same for `evalEndian` |
| `jccSel_eval64`, `jccSel_eval32` | the selected predicate is `evalJcc64` / `evalJcc32`, for all eleven conditions |
| `loadSel_sound`, `storeSel_sound`, `loadDynSel_sound`, `storeDynSel_sound` | an access to one line reads or writes exactly the addressed bytes of the lanes in the mask |
| `LaneMem.load`, `LaneMem.store_sound` | on a present (storable) column that is the scalar `GuestMem.load` (`store`), and the arena still describes every lane's memory afterwards |
| `tileCheck_sound`, `uniformBase_sound`, `allTaken_sound`, `rejoin_sound`, `cuShort_sound` | what each opmask test in the emitted code establishes |
| `bodyStep_sound`, `debit_lane`, `terminator_sound` | a body instruction, the block debit and a branch are, in each lane, the scalar steps of that lane's machine |
| `native_block_sound`, `native_run_sound` | any sequence of native blocks, unified or split, takes each running lane along its own `Sbpf.runFuel` trace |

`Trjitt/Avx512CodecSound.lean` has a decoder for the `EVEX` and `VEX` opmask bytes, written from the
SDM's instruction format: 70 `EVEX` and 23 opmask instructions and `vzeroupper`, with every register,
mask, zeroing, broadcast, addressing form and `disp8*N` scale the encoder has.

| Theorem | Statement |
| --- | --- |
| `decode_encode`, `decode_encode_append` | an encodable instruction's bytes decode to it and its length, whatever bytes follow |
| `encode_injective`, `encode_prefix_free` | no two instructions share their bytes, and none begins with another |
| `decodeStream_encodeStream` | a sequence of instructions is recovered from its bytes |
| `emitLOps_decodes`, `emitMOps_decodes` (`Avx512EmitSound.lean`) | the bytes the emitter appends for a list of lane or arena operations decode to one instruction per operation, and it is that operation; byte swaps are not covered |
| `emitLOps_run` | the decoded instructions take each active lane where the selected list does |

Not proved: that the processor behaves as the per-lane model says; that the bytes are those
instructions where the table below does not say so (the `llvm-mc` comparison covers the encoder
as a whole); that the emitted block code performs the
steps the `NativeBlock` relation lists, which was written by reading the emitter; and the
runtime: tile fills, lanes finished instruction by instruction, calls and returns, and everything
else it executes. Those parts rest on the tests below.

`tests/simd8_conformance.c` runs every case on the 8-lane backend and on two references:

* the formal semantics (`Sbpf.runFuel`), for raw programs without syscalls: every lane must
  match in `r0..r10`, the meter, exit code, halt pc, the fault fields and every byte of its
  stack, heap and input;
* the scalar trjitt JIT, for everything: every lane must match in what that backend defines
  on a halt (exit code, halt pc, meter, fault fields, memory, and `r0` after a normal exit).

Cases: SPL Token and Token-2022 transfers (eight amounts; lanes that fail on decimals, balance
and four different compute budgets; 1, 3, 5 and 7 lanes), four AMM programs, hand-written
programs for every ALU opcode in both widths, division faults, all branch conditions, budgets
ending at every instruction of a loop, every access width at every byte offset in every region
with and without stack gaps, recursion to the depth limit with `callx` into the middle of a
block, syscalls that write cached memory, a copy-on-write external region, and random programs.

## Limits

* Programs that touch many distinct tiles once and finish quickly pay for transposition without
  reusing it.
* Lanes in different blocks run through the dispatcher on every block transition.
* A syscall drops the calling lane's columns; they are refilled on next use.
* Read-only data, external regions, word-crossing accesses and addresses that differ between
  lanes go through the runtime's scalar step.
* Blocks are laid out in program order, not reverse post-order.

## Files

| File | Contents |
| --- | --- |
| `Trjitt/Emit/X64Avx512Encoder.lean` | `EVEX` / opmask encoder and its theorems |
| `Trjitt/Avx512CodecSound.lean`, `Trjitt/Avx512EmitSound.lean` | decoder, round trip, emitted operations |
| `Trjitt/Backend/Simd8Select.lean`, `Simd8SelectSound.lean` | instruction selection, per-lane model, soundness |
| `Trjitt/Backend/Simd8MemCtrlProofs.lean` | arena accesses, metering, split and rejoin, whole runs |
| `Trjitt/Backend/X64Simd8Emit.lean` | the compiler: blocks, memory, dispatcher, image format |
| `Trjitt/Simd8Image.lean` | `lake exe trjitt-simd8-image`: ELF to image file |
| `ffi/trjitt_simd8.c`, `ffi/trjitt_simd8.h` | runtime: image loader, arena, scalar step, entry points |
| `include/trjitt_host.h` | `trjitt_host_*simd8*` API |
| `tests/simd8_conformance.c`, `tests/avx512_encoder_llvm_mc.py`, `tests/Avx512EncoderVectors.lean` | tests |
| `sim/bench_simd8.c` | benchmark |
