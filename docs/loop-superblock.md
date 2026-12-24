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

## Loops are ordinary blocks

Until 24 December 2026 the x86-64 emitter wrote a loop of one short plain
block as four copies behind one check of the meter, plus a copy that paid for
itself. Eight mainnet programs held 13 such loops between them. Over the 192
raced blocks the copies made up 14 KB of 1,165 MB of images, and without them
the replay took no more cycles (two rounds of three passes: 6.99 and 6.96
against 6.94 and 6.87 billion). So they are gone, with the 3,000 lines that
proved them. A loop has the code of its blocks: its last branch goes to the
label of the first. [`spin_loop_run`](../Trjitt/Backend/X64LoopWitness.lean) proves
one such image right for every counter and every meter.

`tests/cold_replay.c` compares the two execution modes at all budget boundaries,
including short exits, a fault and a moving base.
