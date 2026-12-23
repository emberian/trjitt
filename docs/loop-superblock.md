# Window selection and metered x86 loops

## Why full lost on slot 482,653,434

Both presets ran the same interval allocator, including runs of length one.
The first large increase came **after** allocation. Recoloring could assign
different bases different slots, which encouraged the machine planner to
combine their accesses into one slice. A write to either base then ended the
whole slice. A still-live window could be probed again on the next access.
Unifying offsets across blocks also widened probes beyond the local accesses.

I rebuilt the [original compiler](mainnet-block-bench.md) at `dc1e982` and
ran the same 106 programs and 2,960 calls through each configuration. Each
row gives the median of three warm replays on one Zen 5 core at 4 GHz.
The counts are hardware events in user mode. The runner checked exit status,
r0, CU, syscall effects and memory on every pass.

| Configuration | Instructions | Branches | Native bytes |
|---|---:|---:|---:|
| Quick | 282,800,735 | 66,152,090 | 199,180,537 |
| Local allocation, then dominator slot assignment only | 295,408,949 | 70,769,536 | 196,847,793 |
| Also unify offsets | 298,783,667 | 71,709,460 | 197,981,100 |
| Also eliminate dead definitions | 298,737,116 | 71,703,542 | 197,921,966 |
| Full, including macro and branch fusion | 297,399,180 | 71,695,335 | 197,767,314 |
| Local allocation and dead definitions only | 282,789,708 | 66,152,090 | 197,397,563 |
| Local allocation, dead definitions and fusion | 281,419,260 | 66,139,148 | 197,242,357 |

For the intermediate rows the benchmark driver applied the existing
`VerifiedPackedPass.run` functions in the stated order after
`optimizePackedQuick`, using full branch relaxation. The slot-only experiment
retained the original delta in all three arms of `applyDomWinSitesLoop`.
The two stock presets used their normal finalizers. In this order the
instruction changes were +12,608,214, +3,374,718, −46,551 and −1,337,936.
The sum is +14,598,445. The last two rows show what happens when both
reindexing changes are omitted.

An independent diagnostic inserted 128 NOPs at each cold window replay
entry. The count differences imply about 81,770 replays for quick and
89,010 for full. These count failed translations that reached replay,
excluding external lookups that returned directly to the native body.

### Machine plans from the original compiler

Singleton counts below count one fast window operation per guard. Hot
bytes include the prologue and use long branches for both presets so that
instruction selection can be compared independently of relaxation.

| ELF | Guards, quick → full | Singletons, quick → full | Hot bytes, quick → full |
|---|---:|---:|---:|
| dammHkt7jm | 14,550 → 14,638 | 6,898 → 7,044 | 1,750,638 → 1,714,326 |
| raydium_cpmm | 8,734 → 8,772 | 6,166 → 6,210 | 818,667 → 801,980 |
| jupiter_v6 | 21,832 → 21,931 | 16,974 → 17,138 | 2,432,054 → 2,375,794 |

At damm PC 179717, quick probes `rsi+16`, stores one word, probes
`rdi+8`, stores at delta 8, increments RSI and stores at delta 0.
Full probes both bases up front. The RSI increment closes the dual
slice and forces a third probe of `rdi+8`. The block grows from 72 to
84 bytes even with a fused LEA. The slot profile visits it 16,023 times.
Weighting planned probes by recorded block entries across damm gives
2,003,638 versus 2,058,574. This is a plan estimate, since a miss can
change which probes actually run.

## Current policy

Full keeps local interval coloring, then aligns one- and two-load
comparisons along short conditional fallthrough chains. Each offset must
fit the first load's 128-byte range. The downstream edge check requires
compatible windows, no clobbers and unchanged bases. The pass uses the
same `WinReindexRel` proof as the standalone dominator optimizer.
Both dead-definition sweeps and the fusion pass still share one graph.
An isolated window access followed by ordinary operations rejoins the
hot suffix immediately after the access. A miss no longer needs to replay
that suffix or spill a pointer for its benefit.

## Private loop entries

A canonical PC always enters before the probes. A successful translation
reaches a private label before CU metering. A miss first debits the scalar
cost and takes the ordinary out-of-CU path on underflow. After successful
cold replay the original latch targets the canonical PC. Only the checked
path can return directly to the private label.

Until 23 December 2026 a loop behind window checks, and one that returns
through a short second block, had private entries of their own. The planner
chose one of them once in 776 compiles of 388 mainnet programs, and no
theorem covered them, so they are gone. Such a loop keeps the code of its
blocks. What is unrolled is one plain block without window checks. The
scanner walks the actual operand strides, includes the destination of a
fused branch, and rejects calls, memory helpers and variable-cost macros.

Single-block loops up to 12 slots compare signed remaining CU with four
times the exact block cost. The first three latches branch out on the
inverse condition. The fourth can return to the batch comparison. Each
copy subtracts only the cost of the trip it executes. Below threshold a
scalar loop retains the usual debit and underflow branch on every trip.

`LoopSuperblock.four_trips` composes the per-copy simulation obligations
with `StepN.trans` and the packed fuel equations. `TargetCfgSim.checked_backedge`
transports the window invariant under the per-operation register and memory
layout frame conditions. These are composition lemmas. Instantiating every
host step with a proof about the finalized bytes remains a separate obligation.

Run `lake env lean --load-dynlib=.lake/build/lib/libleansvm_jit.{so,dylib} --run tests/LoopSuperblock.lean`
for the shape and threshold checks (or compile `tests/LoopSuperblock.lean`
with `leanc` against `libleansvm_jit` to scan full ELF corpora). Passing ELF
paths prints planned window guards, four-copy superblock groups, checked loop
headers, two-block paths, relaxed hot bytes (`full` finalized, `quick`
unrelaxed Pass-1), and total native bytes (`1,874/1,874` `cold_replay` boundary
checks and `18/18` mainnet execution scenarios pass bit-exact in both `quick`
and `full`):

| ELF | Guards (`quick` → `full`) | 4× loop batches | Hot bytes (`quick` → `full`) | Total bytes (`quick` / `full`) |
|---|---:|---:|---:|---:|
| `jupiter_v6.so` | 21,832 → 21,815 (−17) | 12 | 3,062,725 → 3,039,174 | 6,400,503 / 7,217,532 |
| `meteora_dlmm.so` | 21,626 → 21,279 (−347) | 0 | 3,037,459 → 3,029,225 | 6,228,322 / 7,537,459 |
| `pump_fun.so` | 20,123 → 19,530 (−593) | 0 | 2,754,585 → 2,718,122 | 5,696,311 / 7,840,818 |
| `orca_whirlpool.so` | 15,183 → 14,743 (−440) | 0 | 2,137,277 → 2,099,586 | 4,444,702 / 6,061,153 |
| `raydium_cpmm.so` | 8,734 → 8,569 (−165) | 0 | 1,104,866 → 1,096,333 | 2,312,379 / 2,828,239 |
| `spl_token_2022.so` | 5,400 → 5,395 (−5) | 1 | 816,968 → 825,153 | 1,784,896 / 1,909,680 |
| `spl_token.so` | 2,352 → 2,352 (0) | 0 | 220,100 → 215,649 | 472,472 / 477,434 |
| `lean_proof_market.so` | 270 → 270 (0) | 0 | 42,518 → 40,985 | 91,944 / 97,345 |

The cold replay test compares the two execution modes at all CU boundaries
through two full batches, including short exits, a fault and a moving base.
