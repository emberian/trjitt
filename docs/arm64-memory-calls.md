# ARM64: memory system calls, call frames and kept windows

## Memory system calls answered in the image

The [memory routine](../Trjitt/Backend/Arm64MemRoutine.lean) handles `sol_memcpy_`, `sol_memmove_`, `sol_memset_` and
`sol_memcmp_` in front of the syscall helper. Its [length](../Trjitt/Backend/Arm64MemSym.lean) is 498 words plus
the version-specific lazy-load helper.

[**`Arm64MemRoutine.mem_run_served`**](../Trjitt/Backend/Arm64MemFront.lean) proves that the routine returns
the built-in handler's answer without a callback under these conditions at a mapped, gap-free entry.

* The host sets `ctx->halt_pc` to `2^64 - 2` (`TRJITT_HOST_ANSWER_MEM`) and `x13` holds the zero-extended syscall hash.
* The call handles 1 to 2,749 bytes and the meter covers the base charge of 10 units.
* Each slice fits in one flat region. The corresponding read or write row at `x29` must cover the whole slice.
  A writable guest region can have a shorter active write limit.
* For `sol_memcpy_`, both unsigned address differences must be at least the length. `sol_memmove_` permits overlap
  and copies backwards when the destination begins inside the source. The four-byte result of `sol_memcmp_`
  must fit the writable stack row at a four-byte-aligned guest address.

The returned state satisfies `Answered`, including `Served` for the new memory, and cannot satisfy
[`Refused`](../Trjitt/Backend/Arm64MemFrame.lean). An answer spends ten units. Refusal preserves the meter.

**Other paths.** When a flat lookup misses, the routine can search the account table and ask the host to open
a lazy read. The general `mem_run` theorem allows an authorized answer or refusal. On refusal the machine
reaches the host helper with all general-purpose registers except `x14` through `x18` preserved, including
the guest registers, hash, link register and stack pointer. The same guest memory may have a new mapped
layout with unchanged flat pointers. The stack preservation guarantee above the entry stack pointer excludes
the 160-byte region tables. `mem_run_host_dispatch` proves that a disabled answer flag selects the helper
at the first gate. The host contract requires agreement with the built-in memory handler when answers are enabled.

The routine also derives `x20` from `r10` again before it returns. Hot code would not need that. The cold stepper does: it
moves `r10` without `x20` and relies on the syscall helper for it.

**Timed** on an Apple M2 Max: the emitted words entered from C, the helper with a small callback in C against the routine, in
nanoseconds, the bare entry subtracted. The callback finds the slices, calls libc and reports that no region moved
(`trjitt_host_regions_unchanged`); without that report each call costs it 1 to 4 ns more. A validator's callback does more.
Best of three times 60 rounds on a machine under heavy load, operands in the first-level cache, so read differences below a
nanosecond as none.

| helper and callback → routine | 8 bytes | 32 | 165 | 1,024 |
|---|---:|---:|---:|---:|
| `sol_memcpy_`, stack | 7.4 → 4.0 | 8.0 → 5.7 | 8.4 → 7.3 | 21.2 → 24.8 |
| `sol_memset_`, stack | 6.5 → 2.3 | 7.8 → 4.0 | 8.1 → 5.2 | 21.8 → 14.2 |
| `sol_memcmp_`, stack | 6.9 → 3.6 | 7.2 → 4.8 | 11.1 → 15.1 | 37.1 → 75.2 |
| `sol_memcpy_`, sixth of eight accounts | 10.7 → 4.7 | 11.6 → 5.8 | 11.9 → 7.9 | 24.9 → 24.7 |
| `sol_memset_`, sixth of eight accounts | 10.2 → 3.1 | 11.5 → 4.3 | 11.1 → 5.5 | 21.4 → 19.3 |
| `sol_memcmp_`, sixth of eight accounts | 10.7 → 4.8 | 11.1 → 6.9 | 14.8 → 16.5 | 37.4 → 75.4 |

Short calls gain most, and so do fills of every length. Long copies come out about even. A compare loses from somewhere between
32 and 165 bytes on and takes twice as long as libc's at 1,024: the routine compares eight bytes a round, because nearly all
compares in recorded mainnet runs are of 32 bytes. All four calls share one length limit, so handing long compares alone to the
host would take a check of its own.

`tests/arm64_image_mem.c` runs the emitted words against a model in C.

## Saving fewer registers around a call: not worth it here

A direct call saves `r6` to `r9` in two `STP`s and its callee restores them in two `LDP`s. A callee whose whole call cone
leaves some of them alone would not need them saved. ARM64 could do that without a stub per callee: save and restore at
the call site, and let the shared return restore `r10` and the frame only, so that every activation keeps one frame shape.

The most this can bring was measured first, with calls laid out as the emitter lays them out (Apple M2 Max):

| instructions in the callee | today | nothing to save | all four restored at the site |
|---:|---:|---:|---:|
| 2 | 2.3 to 2.4 ns | 1.95 ns | 2.3 to 2.4 ns |
| 8 | 2.8 ns | 2.8 ns | 2.8 ns |
| 40 | 14.0 ns | 14.0 ns | 14.0 ns |

At most 0.4 ns a call, and nothing once the callee does any work: the stores and loads fit beside it. In 2,960 recorded
mainnet runs, 35% of the direct calls had a callee that needs none of the four saved. So this was not built. A core that
issues fewer loads and stores per cycle may answer differently; measure there first.

## Windows that stay: a design

A window is a guest range that was checked once; loads and stores inside it go straight to host memory. Today a block has
two, in `x16` and `x17`, and hands them to the next block at most. The same check repeated in front of a load costs 0.45 to
0.55 ns on the M2 Max (one load: 1.84 against 1.40 ns, four loads: 2.31 against 1.77 ns, the address depending on the
round before).

Hot code uses none of `x21` to `x26`. Six more windows could live there across blocks, loops and calls, as the base of a load
or store with no move in between.

* **Saving them.** The prologue does not save these registers today. Only the slow store helper uses `x21` and `x22`, and it
  saves them itself. Three `STP`s in the prologue and three `LDP`s in the epilogue are needed, once per run of a program.
* **Which windows.** Slots 2 to 7 of `WindowGuardPlan.winSlot`, chosen where a guard is dominated by the same guard (base
  register, offset, span, access) with no write to the base register between them.
* **Entering a block.** A block reached by `callx`, from the cold stepper or behind a cold replay cannot rely on them. Each
  block already has two labels, one in front of its checks and one behind them for a predecessor that made them
  (`emitSharedEdgeToBuf`). A window is live at the second label if every edge to it carries the window; every other
  arrival takes the first label and checks.
* **What ends a window.** A write to its base register; a call of the host, because a syscall may move every flat region but the
  stack (`SyscallResult`) and a copy-on-write store may move further regions (`FaultResult`). A call answered by the memory
  routine moves nothing, so windows survive it: that is what makes the two worth having together.
* **Calls.** A caller's windows outlive a callee whose cone has no syscall, no `callx` and no store that can reach the host,
  if the callee leaves the registers alone. The cone analysis of the x86-64 callee-save work computes the same closure.
* **Proof.** `WinHeld` states what a window register means and `WinPtr.layout` that a guest store keeps it. New are a set of live
  windows at each second label, and that each edge into it establishes the set.

Before building it, count in recorded runs how many executed checks repeat a check that is still valid under these
rules. That number times half a nanosecond is the most it can bring.
