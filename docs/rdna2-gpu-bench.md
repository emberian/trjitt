# Minimum-PC sBPF on RDNA 2

At 262,144 invocations, minimum-PC issue improved the fee loop by **1.14×**.
The naive interpreter had lower kernel times on both market paths. The AOT
entry shader took **91.48 μs** on device and **8.80 ms** from queue submission
through readback. Keeping account data resident matters more than further
reducing AOT arithmetic here.

## What ran

AMD Radeon RX 6750 XT (RDNA 2 gfx1031, 40 CUs / 2,560 stream processors, Mesa RADV 24.2.8),
NAVI22, 12 GB GDDR6, COMPUTE profile. Vulkan 1.3, SDK 1.4.313.0, GLSL 460,
128 threads per workgroup, required subgroup size 32. The default is 64.
Every row counts **VM invocations including errors**. These are isolated sBPF
kernels with private state. Transaction loading, account locking, signatures,
bank execution and rollback are outside the measurement.

* **Market** starts at slot 0 of the pinned v3 `corpus/mainnet/lean_proof_market.so`
  (3,545 slots). Synthetic 128-byte inputs exercise the variable-length account
  walk, internal calls, invalid instruction lengths, out-of-bounds records,
  and the first external call at slot 30. The default syscall handler aborts
  there. The clean VM exits return a program error in r0.
* **Helper** starts at slot 777 of that same image. The routine calls slot 765,
  tests the next record and can write its pointer to the output at input + 112.
  This is a direct subroutine benchmark.
* **Fee** is a 14-slot v3 program with a JMP32 loop, two fee paths, 0–31
  rounds and a balance store each round. It preserves stores before a trap.

Both interpreters stage up to 4,096 64-bit slots in 32 KiB of the available
64 KiB LDS. Larger images read the text SSBO directly. The naive engine uses
each lane's PC. The masked engine reduces live PCs with `subgroupMin` and
broadcasts the fetched slot **before** masking. The first physical lane may
be waiting at a higher PC. Conditional fetch in that lane could broadcast zero.
The minimum can serialize a call target above waiting return PCs. The loop
benefited more from keeping its lanes on a common opcode.

The Python emitter reads the pinned ELF's text section and lowers the reachable
instructions under the default syscall contract. It emits direct registers,
structured branches, calls and actual guest loops, with no fetch or opcode
dispatch. It promotes the entry's fixed, disjoint stack spills to locals.
The emitter supports the opcodes and structured control flow of these programs.
The interpreters take verified v0–v3 core slots with relative internal calls,
a contiguous 4 KiB stack, input memory, and up to 63 saved frames. They omit
heap, rodata, additional memory regions and host services. Each group of 32
lanes accesses a 128-byte plane for an aligned dword.

## Timing

Medians of 11 samples after one warmup, CPU and runner pinned to logical CPU 8
on a shared Core i9-12900. The scalar comparator is the single-threaded C
interpreter in [reference.h](../gpu/reference.h). CPU × divides its thread CPU
time by kernel time. The CPU medians were 11.02 / 44.04 ms for Market, 3.39 /
12.32 ms for Helper and 16.71 / 65.37 ms for Fee, in increasing batch order.
They vary with host load.

Vulkan timestamp queries bracket host-to-device copy, dispatch and device-to-host
copy. Both staging buffers are host visible, coherent and cached. Each transfer
moves 148 bytes per invocation. Wall time spans queue submission to idle,
including PCIe copies and synchronization. It excludes program upload, pipeline
creation, input preparation and comparison. Medians need not add. M/s means
millions of invocations per second. GCU/s counts billions of guest CU debited
per second. Both rates use kernel time.

| Path | Lanes | Engine | Up ms | Kernel ms | Down ms | Wall ms | M/s | GCU/s | CPU × |
|---|---:|---|---:|---:|---:|---:|---:|---:|---:|
| Market | 65,536 | naive | 0.929 | 1.03948 | 0.666 | 2.788 | 63.05 | 3.52 | 10.60 |
| Market | 65,536 | masked | 0.991 | 1.08720 | 0.748 | 2.976 | 60.28 | 3.37 | 10.13 |
| Market | 65,536 | AOT | 1.352 | 0.02800 | 0.963 | 2.578 | 2340.57 | 130.67 | 393.43 |
| Market | 262,144 | naive | 4.432 | 3.91084 | 3.170 | 11.863 | 67.03 | 3.74 | 11.26 |
| Market | 262,144 | masked | 3.688 | 4.10380 | 2.752 | 11.016 | 63.88 | 3.57 | 10.73 |
| Market | 262,144 | AOT | 4.932 | 0.09148 | 3.422 | 8.800 | 2865.59 | 159.98 | 481.46 |
| Helper | 65,536 | naive | 1.171 | 0.10556 | 0.823 | 2.332 | 620.84 | 5.93 | 32.08 |
| Helper | 65,536 | masked | 0.897 | 0.11392 | 0.650 | 1.937 | 575.28 | 5.49 | 29.72 |
| Helper | 65,536 | AOT | 0.971 | 0.00544 | 0.691 | 1.948 | 12047.06 | 114.99 | 622.45 |
| Helper | 262,144 | naive | 5.184 | 0.38424 | 3.803 | 9.739 | 682.24 | 6.51 | 32.06 |
| Helper | 262,144 | masked | 3.990 | 0.42124 | 2.782 | 7.496 | 622.32 | 5.94 | 29.25 |
| Helper | 262,144 | AOT | 5.533 | 0.02636 | 4.047 | 9.314 | 9944.76 | 94.92 | 467.38 |
| Fee | 65,536 | naive | 1.535 | 1.38752 | 1.066 | 4.326 | 47.23 | 4.90 | 12.04 |
| Fee | 65,536 | masked | 1.081 | 1.27448 | 0.792 | 3.460 | 51.42 | 5.33 | 13.11 |
| Fee | 65,536 | AOT | 1.070 | 0.02732 | 0.762 | 2.179 | 2398.83 | 248.75 | 611.55 |
| Fee | 262,144 | naive | 4.369 | 5.29460 | 3.449 | 13.710 | 49.51 | 5.13 | 12.35 |
| Fee | 262,144 | masked | 4.861 | 4.66068 | 3.296 | 13.638 | 56.25 | 5.83 | 14.03 |
| Fee | 262,144 | AOT | 4.006 | 0.09368 | 2.915 | 7.743 | 2798.29 | 290.17 | 697.78 |

At 262,144 lanes the fastest AOT samples reached 2,873.13 M/s and 160.40 GCU/s
for Market, 11,457.34 M/s and 109.36 GCU/s for Helper, and 2,800.68 M/s and
290.42 GCU/s for Fee. The corresponding median wall rates were 29.79, 28.14
and 33.85 M/s.

## Parity and proof boundary

The runner compared every lane of every dispatch against the scalar result,
including every account byte, exit status, r0 and signed remaining CU. Zero
mismatches. [Oracle.lean](../gpu/Oracle.lean) verified the programs and replayed
the full 512-case input period of each batch through `Sbpf.runFuel`. Large
batches repeat this period. The table counts one 262,144-lane batch.

| Path | VM exit 0 | Out of CU | Access violation | Syscall abort | Changed accounts | CU |
|---|---:|---:|---:|---:|---:|---:|
| Market | 72,704 | 93,696 | 30,208 | 65,536 | 0 | 14,635,008 |
| Helper | 123,904 | 72,704 | 65,536 | 0 | 59,392 | 2,502,144 |
| Fee | 166,912 | 95,232 | 0 | 0 | 186,368 | 27,183,104 |

[IsaVectors.lean](../gpu/IsaVectors.lean) additionally generates 512 reference
cases per version. Both interpreters passed all four 4,096-lane dispatches at each subgroup width.
These sweep CU cutoffs and exercise unaligned loads and stores, ALU operations,
endian conversions, jumps and version-specific indirect calls. These tests
allocate an 8 KiB guest stack, touch a second frame and include recursion to
the depth trap. The 4,257-slot v1 image exercises global fetch. All five
shader modules also passed `spirv-val --target-env vulkan1.2`.

[SimtMasked.lean](../Trjitt/Gpu/SimtMasked.lean) proves equality of **full**
sequential results for any finite width, program and syscall handler.
Each cycle strictly decreases the sum of remaining external fuel plus one
per active lane. The extra unit accounts for `runFuel 0` producing out-of-CU
independently of the VM meter. For the diamond theorem, every intermediate
PC on both completing arms must lie below the join. Early arrivals then wait
until every lane can issue the join. Both theorems use only `propext`,
`Classical.choice` and `Quot.sound`. This is a scheduler proof. The
shader implementations have differential tests.

## Machine code

RADV reported the following for the 32-lane pipelines. The last column is
the driver's static limit. All five also reported zero spilled SGPRs and VGPRs.

| Shader | VGPRs | SGPRs | LDS bytes | Scratch bytes | Code bytes | Subgroups/SIMD |
|---|---:|---:|---:|---:|---:|---:|
| Naive | 96 | 128 | 32,768 | 0 | 9,020 | 4 |
| Masked | 256 | 128 | 32,768 | 0 | 8,832 | 4 |
| Market | 32 | 128 | 0 | 0 | 7,516 | 16 |
| Helper | 32 | 128 | 0 | 0 | 2,756 | 16 |
| Fee | 16 | 128 | 0 | 0 | 1,532 | 16 |

Selected instructions in issue order from the masked interpreter, with
intervening instructions omitted. ACO uses signed equality for the PC test.
The 64-lane Market capture below it uses the full EXEC pair.

```asm
v_min_u32_dpp v254, v254, v254 row_mirror row_mask:0xf bank_mask:0xf fi:1 ; 27fdfcfa ff0540fe
v_permlanex16_b32 v255, v254, 0, 0 ; d77800ff 020101fe
v_min_u32_e32 v254, v255, v254     ; 27fdfdff
v_readlane_b32 s16, v254, 31       ; d7600010 00013ffe
ds_read_b64 v[46:47], v33          ; d9d80000 2e000021
s_waitcnt lgkmcnt(0)               ; bf8cc07f
v_readfirstlane_b32 s18, v46       ; 7e24052e
v_readfirstlane_b32 s20, v47       ; 7e28052f
s_and_b32 s19, 7, s18              ; 87131287
v_cmp_eq_i32_e64 s47, s16, v7      ; d482002f 00020e10
s_cbranch_execz BB228              ; bf8807d3
s_and_saveexec_b32 s17, s17        ; be913c11

s_or_b64 s[12:13], s[6:7], vcc    ; 888c6a06
s_and_saveexec_b64 s[6:7], s[6:7] ; be862406
s_cbranch_execz BB504              ; bf8806fb
```

### Decode and wait checks

The extractor expanded RADV repeat records and checked byte counts against
shader statistics. LLVM 19 reproduced the bytes of all **9,977 instructions**
with `--disassemble --triple=amdgcn --mcpu=gfx1031 --show-encoding`. Across
both widths, `obend-rdna2 decode` agreed on every instruction length and base
mnemonic. Its printer assumes 64-lane predicates. After adapting just those
operands to 32 lanes, 9,961 instruction renderings matched LLVM. At each
width four DPP minima and three SDWA comparisons lack operand renderings,
and one naive `v_cmp_class_f32` prints `-1` where LLVM prints `neg(1)`.
These 16 instructions have only width and mnemonic agreement in that comparison.

All ten original streams passed `obend-rdna2 waitcnt`. All 22 in-memory
`--nop` substitutions were refused for an outstanding load. Each pipeline
lost one vector and one scalar wait in separate tests. Both masked pipelines
also lost an LDS wait. Examples for the 32-lane masked dump, zero-based
instruction indices within stage 0, are

| Removed wait | First hazard | Dword |
|---|---|---:|
| 14, lgkmcnt(0) | BUFFER_LOAD_DWORDX2 reads s12 before descriptor load completes | 16 |
| 17, vmcnt(0) | DS_WRITE_B64 reads v4 before text load completes | 21 |
| 552, lgkmcnt(0) | V_READFIRSTLANE_B32 reads v8 before LDS read completes | 793 |

The checker tracks registers across control-flow joins. It refused an earlier
version that reused a pending load destination under a complementary EXEC
mask. The final shaders choose stack or input addresses before the load,
clamp speculative fetches and consume narrow loads before merging paths.
The counter checks apply to these exact binaries and the model's load
dependencies. They do not establish full ISA equivalence.

## Reproduction

Use a Linux Vulkan 1.3 system with the RADV ICD selected, the SDK's `glslc`
on PATH, a C11 compiler, Python 3 and the pinned corpus file. Set
`VULKAN_SDK` if the headers or loader are outside the normal search path.
From the repository root with the Lean dependencies built, run

```sh
lake env lean -M 8000 Trjitt/Gpu/SimtMasked.lean
lake env lean -M 8000 --run gpu/IsaVectors.lean
REPS=11 VECTORS=1 taskset -c 8 gpu/build_and_bench.sh
lake env lean -M 8000 --run gpu/Oracle.lean
```

The Vulkan suite can run separately with `gpu/build_and_bench.sh`. The
default output directory is `.lake/gpu`. Copy the v0–v3 `.bin` and `.cases`
files there for the optional vector tests on a separate GPU host. Copy
Market, Helper and Fee binaries and cases back for the scalar oracle.
Set `SUBGROUP=64` to test the second width. CPU affinity is host specific.

To repeat the machine-code check, use an existing `obend-rdna2` executable
or build the two relevant commands in a fresh directory. The scratch build
uses Lean 4.36.0 and the reference tree at
`d71edbbb1d2e93bc012c39e9aa8102029811a798`. It copies the XML-generated
tables, Decode and Waitcnt unchanged, extracting the dump parser, program
type and CLI functions without unrelated graph certificate dependencies.

```sh
python3 gpu/prepare_checker.py "$OBEND" "$SCRATCH"
(cd "$SCRATCH" && lake build obend-rdna2)
python3 gpu/check_isa.py --tools "$SCRATCH" --checker "$SCRATCH/.lake/build/bin/obend-rdna2"
```

The script runs fresh 262,144-lane captures with
`RADV_DEBUG=shaders,shaderstats` and the Mesa disk cache disabled. It retains
the logs, extracted dwords, LLVM output and checker rendering in the output
directory. Use `--saved` to repeat the checks on those logs. For the 64-lane
variant pass `--width 64` and LLVM's corresponding `--mattr` option.

## Direct Wave64 compilation to gfx1031

The Lean emitter compiles four small, acyclic sBPF v3 programs directly to
gfx1031. A single GLSL carrier supplies the Vulkan pipeline layout and
Wave64 launch configuration. Each program gets a private copy of the RADV
cache entry with its code replaced by the Lean output. This depends on
the Mesa cache format and the carrier ABI.

For each program, the emitter checks decode, re-encoding and wait counters.
LLVM 19 independently disassembles the binary and reproduces its bytes.
`compileSbpfToRdna2_sound` relates successful compilation to `Sbpf.runFuel`
for completed schedules in the asynchronous multi-wave model, assuming a
valid layout and descriptor table. The `Rdna2Certify` dump checker covers
a separate guard fixture with a different ABI.

The hardware check cycles through 512 oracle cases per program. On the
warm-up and final dispatch it compares every lane's 64 input bytes after
execution, r0, remaining CU and exit code. The syscall case includes
successful exits, exhausted budgets, access violations and syscall aborts.

All eight runs on the RX 6750 XT (Mesa RADV 24.2.8) matched, for
**2,621,440 lane comparisons** including both checked dispatches. LLVM 19
reproduced all 985 instructions. Times are medians of 11 runs after one
warm-up (host load averages 1.59, 3.27, 2.94). Kernel times come from
Vulkan timestamps. Wall time spans queue submission through readback.
The throughput column counts guest compute units per second in billions
using the larger dispatch and kernel time alone.

| Program | sBPF slots | gfx1031 instructions | 65,536 lanes (µs) | 262,144 lanes (µs) | 262,144 wall (ms) | GCU/s |
|---|---:|---:|---:|---:|---:|---:|
| `guard_branch` | 11 | 131 | 43.32 | 157.88 | 7.266 | 7.48 |
| `escrow_settlement` | 30 | 281 | 124.88 | 293.76 | 8.512 | 15.55 |
| `amm_quote_diamond` | 23 | 404 | 67.84 | 266.24 | 10.032 | 16.23 |
| `syscall_gate` | 17 | 169 | 45.80 | 176.80 | 9.630 | 14.94 |

Reproduce from the repository root with LLVM 19, zstd, a C11 compiler,
and the Vulkan SDK (including `glslc`) available.

```sh
export VK_DRIVER_FILES=/usr/share/vulkan/icd.d/radeon_icd.x86_64.json
lake build trjitt-emit-direct-rdna2
python3 gpu/run_direct_rdna2.py --mc llvm-mc-19 --lanes 65536,262144 --reps 11
```

The runner writes its manifest, binaries, oracle cases, disassembly and
`direct_rdna2_results.json` under `.lake/gpu-direct` by default.
