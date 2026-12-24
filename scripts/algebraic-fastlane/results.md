# Results

Rung A of the realism ladder: the unmodified mainnet `jupiter_v6.so` executes `shared_accounts_route`
into the unmodified mainnet Orca Whirlpool `swap_v2`, which calls the unmodified mainnet SPL Token
program, all through trjitt (`backend: "trjitt"`, 4 programs compiled, 0 stock-JIT or interpreter
fallbacks in every run below). [README.md](README.md) describes the batch, the schedule and the limits.

**Every fast-lane run was byte-identical to the serial schedule**: 0 differing accounts out of 3,807
(1,024 transactions) or 13,023 (4,096 transactions), and 0 differing per-transaction outcomes, at every
worker count, on both backends, on both machines. Under plain account locks the batch is 1 chain. With the
two shared vaults and the fee collector exempted it is 64 chains.

**Three workers on three isolated cores now take 143 to 145 ms for 4,096 transactions, where the first version of
this harness takes 225 ms.** The serial schedule went from 551 to 361 ms, so the speed-up over it is still
2.5×. The [next section](#why-it-is-not-linear) says where the rest goes. No measurement was taken on an idle
8-core or 16-core machine.

## Why it is not linear

Machine A, CPUs 1 to 3 at a fixed 4 GHz, 4,096 transactions, medians of 5 runs, all builds one after the other with
one runtime library. The rest of the machine was busy (1-minute load 75). Every run was byte-identical.

| Build | Serial ms | 1 worker | 2 workers | 3 workers | Speedup at 3 | Exec p50 µs, serial / 3 workers |
|---|---:|---:|---:|---:|---:|---:|
| First version | 551.3 | 574.9 | 347.0 | 224.8 | 2.45× | 124.0 / 143.0 |
| with the host patch | 365.3 | 397.4 | 216.1 | 159.3 | 2.29× | 85.4 / 92.7 |
| and this harness | 361.1 | 376.5 | 204.7 | 144.8 | 2.49× | 83.3 / 94.6 |

* **The host patch** is [`agave-4.3-program-runtime.patch`](../../adapters/agave-4.3-program-runtime.patch). As published,
  Agave clears 512 KiB of stack and 256 KiB of heap after every VM run, inner calls included, and `memset` was 22%
  of the samples. With the patch it is under 2%. That makes both schedules faster. It does not improve the ratio.
* **The harness** keeps its worker threads between runs, hands out slices of chains so that workers finish together
  (3.7 ms apart at 3 workers), numbers the accounts before it plans (4.6 to 1.6 ms) and stores accounts by reference
  (commit 6.9 to 3.6 ms). It also frees the workers' private bank copies outside the timed part, which the first
  version did inside.

A second series (7 runs each, load 90) ran independent serial processes as the hardware's own limit:

| Processes or workers | Independent processes, summed TPS | against one | Fast lane TPS | Fast lane / independent |
|---:|---:|---:|---:|---:|
| 1 | 11,458 | 1.00× | | |
| 2 | 21,687 | 1.89× | | |
| 3 | 31,646 | 2.76× | 28,557 | 90% |

So 3 workers need 143.4 ms where a third of the serial 355.8 ms is 118.6:

| Cost | ms |
|---|---:|
| Three busy cores are each slower than one alone, with nothing shared in software | 10 |
| Planning, validation and commit on one core | 6 |
| Checking the vaults and the collector and keeping each transaction's accounts | 5 |
| Handing out work, and workers waiting for the last one | 3 |

Kernel time is under 1% of all cycles, and switching off the allocator's purging changes nothing. On eight shared Zen 5c cores
at load 94, three alternating rounds with 8 workers gave a median of 556 ms for the first version and 234 ms for this
one (speed-ups 1.8 to 3.2× and 3.3 to 3.5×); under that load they show a direction, not a size.

Raw logs: [logs/a-isolated-zen5-before-after](logs/a-isolated-zen5-before-after). The library was `libleansvm_jit.so`
sha256 `e971a41512f1…`: the Lean objects of `668d812` with the C files of `4f90c48`.

### Both backends, both batch sizes

A later series with `run.sh` on the same three cores (1-minute load 62 to 68, medians of 5):

| Batch | Backend | Serial ms | 1 worker | 2 workers | 3 workers | Speedup at 3 |
|---|---|---:|---:|---:|---:|---:|
| 4,096 | trjitt | 365.7 (346.0 to 437.5) | 363.7 | 196.0 | 140.7 | 2.60× |
| 4,096 | stock Agave JIT | 859.9 | 873.0 | 470.7 | 338.1 | 2.54× |
| 1,024 | trjitt | 86.4 | 87.7 | 47.3 | 34.3 | 2.52× |
| 1,024 | stock Agave JIT | 219.7 | 217.2 | 117.0 | 85.3 | 2.58× |

The trjitt serial runs of the first row scatter, so its ratio is good to about 0.15. Against independent processes, which
reached 2.77× (32,141 TPS) in this series, three workers are again at 91%. The stock JIT does not report what a program
wrote, so the host patch changes nothing for it and Agave clears everything: part of the distance between the two backends is
that, not the code they generate. All four negative controls passed with the counts given below. Raw logs:
[logs/a-isolated-zen5-matrix](logs/a-isolated-zen5-matrix).

**Everything below was measured with the first version** and an older library.

## What was measured

| | |
|---|---|
| Tree | `0b14ebd` plus this directory |
| Harness | LiteSVM 0.18.3, Agave 4.3.2 runtime, mainnet feature set, jemalloc |
| JIT | `adapters/agave-4.3-sbpf-0.23` (solana-sbpf 0.23.0) with `SBPF_JIT_BACKEND=trjitt`, `TRJITT_OPT_PRESET=full` |
| Runtime bundle | `libleansvm_jit.so` sha256 `679509299b99…26ed3df`, ABI `0x000100000000000f`, packaged from a tree at `528e23a` with uncommitted changes |
| Programs | Jupiter v6 `10f8a4d1…`, Whirlpool `c422b22f…`, SPL Token `8190d3f7…` (as in `corpus/mainnet.sha256`), SPL Memo `f520eaf0…` |
| Batch | 1,024 or 4,096 `shared_accounts_route` swaps over 64 pools; 4054 of 4,096 succeed, 42 fail slippage (error 6001); 176,413,403 CU |
| Machine A | AMD Ryzen AI 9 HX PRO 370, Linux 7.0.0-48, rustc 1.98.0-nightly |
| Machine B | Intel Core i9-12900, Linux 6.11.0-29, rustc 1.100.0-nightly |

Each configuration ran one discarded serial pass, then 5 timed serial runs and 5 timed fast-lane runs per
worker count, each from a fresh copy of the bank. Wall time is the median of the 5. The serial time covers
transaction execution only. The fast-lane time covers chain construction, worker start and join, execution,
validation, the prefix pass and the commit. Plan, Validate, Commit and the workers' summed CPU time are those
of the last run, in ms. Exec is the time of one `send_transaction` call.

Raw logs of every table are under [logs/](logs): `a-isolated-zen5`, `a-zen5c`, `b-pcores` and the two
repeats.

## Three isolated cores (machine A)

CPUs 1 to 3 are Zen 5 cores removed from the scheduler's domain, with their SMT siblings 13 to 15. Nothing
else ran on them: the serial run's CPU time equals its wall time. The rest of the machine was busy
(1-minute load 12 to 20). The 6-worker rows use both threads of each core.

**4,096 transactions, trjitt** (1-minute load 12.38 before, 14.26 after)

| Schedule | Workers | Wall ms | Range of 5 | TPS | Speedup | Exec p50 µs | Exec p95 µs | Plan | Validate | Commit | Workers' CPU ms | Accounts differing | Outcomes differing |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Serial | 1 | 634.5 | 615.4–644.3 | 6,455 | 1.00× | 152.3 | 163.4 | | | | 634.5 | | |
| Fast lane | 1 | 669.3 | 658.4–688.6 | 6,120 | 0.95× | 155.6 | 167.0 | 5.39 | 0.29 | 7.66 | 663.3 | 0 / 13023 | 0 / 4096 |
| Fast lane | 2 | 376.0 | 373.7–379.1 | 10,894 | 1.69× | 166.5 | 178.6 | 5.12 | 0.47 | 8.96 | 708.3 | 0 / 13023 | 0 / 4096 |
| Fast lane | 3 | 274.4 | 272.2–279.2 | 14,930 | 2.31× | 176.1 | 188.2 | 5.11 | 0.26 | 7.41 | 747.2 | 0 / 13023 | 0 / 4096 |
| Fast lane | 6 | 244.6 | 238.8–246.7 | 16,742 | 2.59× | 312.2 | 339.5 | 5.32 | 0.28 | 7.79 | 1,306.9 | 0 / 13023 | 0 / 4096 |

**1,024 transactions, trjitt** (1-minute load 11.54 before, 12.38 after)

| Schedule | Workers | Wall ms | Range of 5 | TPS | Speedup | Exec p50 µs | Exec p95 µs | Plan | Validate | Commit | Workers' CPU ms | Accounts differing | Outcomes differing |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Serial | 1 | 148.2 | 143.3–154.0 | 6,910 | 1.00× | 147.1 | 158.2 | | | | 148.2 | | |
| Fast lane | 1 | 165.8 | 163.8–171.8 | 6,176 | 0.89× | 151.8 | 163.2 | 1.27 | 0.08 | 1.88 | 161.7 | 0 / 3807 | 0 / 1024 |
| Fast lane | 2 | 93.9 | 92.4–95.5 | 10,904 | 1.58× | 165.2 | 177.5 | 1.29 | 0.13 | 2.73 | 177.0 | 0 / 3807 | 0 / 1024 |
| Fast lane | 3 | 68.1 | 67.1–68.7 | 15,041 | 2.18× | 170.9 | 184.5 | 1.34 | 0.08 | 2.29 | 183.5 | 0 / 3807 | 0 / 1024 |
| Fast lane | 6 | 61.3 | 61.0–61.8 | 16,692 | 2.42× | 300.5 | 322.4 | 1.38 | 0.09 | 2.32 | 317.0 | 0 / 3807 | 0 / 1024 |

**4,096 transactions, stock Agave JIT** (1-minute load 14.26 before, 16.88 after)

| Schedule | Workers | Wall ms | Range of 5 | TPS | Speedup | Exec p50 µs | Exec p95 µs | Plan | Validate | Commit | Workers' CPU ms | Accounts differing | Outcomes differing |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Serial | 1 | 964.9 | 958.2–981.3 | 4,245 | 1.00× | 236.5 | 248.2 | | | | 964.9 | | |
| Fast lane | 1 | 988.8 | 984.7–1,031.0 | 4,142 | 0.98× | 229.9 | 241.5 | 5.22 | 0.25 | 7.53 | 970.6 | 0 / 13023 | 0 / 4096 |
| Fast lane | 2 | 543.4 | 531.7–562.0 | 7,538 | 1.78× | 244.9 | 256.6 | 5.02 | 0.26 | 7.45 | 1,030.3 | 0 / 13023 | 0 / 4096 |
| Fast lane | 3 | 395.2 | 392.0–403.2 | 10,364 | 2.44× | 265.3 | 279.3 | 4.90 | 0.26 | 7.26 | 1,116.9 | 0 / 13023 | 0 / 4096 |
| Fast lane | 6 | 373.5 | 372.1–383.2 | 10,966 | 2.58× | 491.3 | 507.6 | 5.29 | 0.31 | 7.65 | 2,052.1 | 0 / 13023 | 0 / 4096 |

The stock JIT's serial schedule took 964.9 ms against trjitt's 634.5 ms for the
same 4,096 transactions.

Independent serial processes show what these cores give this workload when nothing is shared:

| Processes or workers | Independent serial processes, summed TPS | Fast lane TPS | Fast lane / independent |
|---:|---:|---:|---:|
| 1 | 6,275 | 6,120 | 98% |
| 2 | 11,724 | 10,894 | 93% |
| 3 | 16,951 | 14,930 | 88% |
| 6 | 19,528 | 16,742 | 86% |

1-minute load 16.88 before and 20.15 after the reference runs.

Three cores deliver 2.70 times one core's throughput to three unrelated copies of the serial schedule. The
fast lane's 3 workers reach 88% of that. Its fixed part (plan, validation,
commit) is about 13 ms of the 274 ms.

## Eight shared P-cores (machine B)

CPUs 0 to 15 are the eight P-cores' threads. Up to 8 workers use one thread per core and 16 workers use both.
Three unrelated build jobs ran on the same CPUs throughout, so every number here was taken under contention.

**4,096 transactions, trjitt** (1-minute load 20.25 before, 28.46 after)

| Schedule | Workers | Wall ms | Range of 5 | TPS | Speedup | Exec p50 µs | Exec p95 µs | Plan | Validate | Commit | Workers' CPU ms | Accounts differing | Outcomes differing |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Serial | 1 | 1,438.6 | 1,385.5–1,485.4 | 2,847 | 1.00× | 355.2 | 405.3 | | | | 1,421.5 | | |
| Fast lane | 1 | 1,623.8 | 1,468.4–1,646.2 | 2,522 | 0.89× | 372.4 | 427.4 | 9.33 | 0.48 | 15.56 | 1,599.1 | 0 / 13023 | 0 / 4096 |
| Fast lane | 2 | 865.7 | 856.1–867.8 | 4,732 | 1.66× | 384.7 | 422.6 | 11.00 | 0.52 | 16.91 | 1,640.3 | 0 / 13023 | 0 / 4096 |
| Fast lane | 4 | 563.4 | 468.9–651.5 | 7,270 | 2.55× | 413.3 | 578.4 | 10.03 | 1.00 | 27.64 | 1,834.9 | 0 / 13023 | 0 / 4096 |
| Fast lane | 8 | 357.1 | 329.1–448.4 | 11,469 | 4.03× | 517.2 | 663.0 | 9.41 | 0.60 | 17.54 | 2,210.4 | 0 / 13023 | 0 / 4096 |
| Fast lane | 16 | 426.7 | 416.6–449.1 | 9,600 | 3.37× | 1011.5 | 4189.2 | 9.97 | 0.60 | 17.07 | 4,086.4 | 0 / 13023 | 0 / 4096 |

**1,024 transactions, trjitt** (1-minute load 15.89 before, 17.00 after)

| Schedule | Workers | Wall ms | Range of 5 | TPS | Speedup | Exec p50 µs | Exec p95 µs | Plan | Validate | Commit | Workers' CPU ms | Accounts differing | Outcomes differing |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Serial | 1 | 338.9 | 297.3–349.1 | 3,022 | 1.00× | 349.2 | 379.1 | | | | 337.7 | | |
| Fast lane | 1 | 375.6 | 358.0–405.3 | 2,726 | 0.90× | 354.4 | 394.5 | 2.01 | 0.09 | 3.10 | 367.4 | 0 / 3807 | 0 / 1024 |
| Fast lane | 2 | 229.0 | 200.0–230.4 | 4,472 | 1.48× | 377.9 | 426.1 | 2.15 | 0.18 | 5.50 | 406.3 | 0 / 3807 | 0 / 1024 |
| Fast lane | 4 | 130.1 | 121.0–134.5 | 7,871 | 2.60× | 397.4 | 520.8 | 1.96 | 0.14 | 4.17 | 427.7 | 0 / 3807 | 0 / 1024 |
| Fast lane | 8 | 106.9 | 98.0–119.7 | 9,578 | 3.17× | 455.4 | 679.1 | 2.01 | 0.14 | 4.43 | 513.5 | 0 / 3807 | 0 / 1024 |
| Fast lane | 16 | 115.8 | 111.7–123.5 | 8,839 | 2.93× | 845.1 | 4068.9 | 2.20 | 0.18 | 4.76 | 957.0 | 0 / 3807 | 0 / 1024 |

**4,096 transactions, stock Agave JIT** (1-minute load 28.46 before, 36.62 after)

| Schedule | Workers | Wall ms | Range of 5 | TPS | Speedup | Exec p50 µs | Exec p95 µs | Plan | Validate | Commit | Workers' CPU ms | Accounts differing | Outcomes differing |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Serial | 1 | 2,380.0 | 2,279.1–2,683.5 | 1,721 | 1.00× | 582.1 | 667.6 | | | | 2,379.4 | | |
| Fast lane | 1 | 2,639.8 | 2,547.3–2,780.0 | 1,552 | 0.90× | 597.1 | 728.9 | 9.72 | 0.44 | 15.85 | 2,537.1 | 0 / 13023 | 0 / 4096 |
| Fast lane | 2 | 1,429.2 | 1,397.7–1,491.9 | 2,866 | 1.67× | 631.3 | 748.8 | 9.73 | 0.58 | 16.90 | 2,684.5 | 0 / 13023 | 0 / 4096 |
| Fast lane | 4 | 763.1 | 736.7–857.6 | 5,367 | 3.12× | 611.6 | 763.8 | 8.92 | 1.20 | 15.51 | 2,596.6 | 0 / 13023 | 0 / 4096 |
| Fast lane | 8 | 482.4 | 419.9–576.1 | 8,492 | 4.93× | 617.5 | 898.1 | 9.77 | 0.83 | 12.55 | 2,656.0 | 0 / 13023 | 0 / 4096 |
| Fast lane | 16 | 509.9 | 466.0–541.6 | 8,033 | 4.67× | 1017.5 | 4465.6 | 8.54 | 0.81 | 20.86 | 4,305.3 | 0 / 13023 | 0 / 4096 |

| Processes or workers | Independent serial processes, summed TPS | Fast lane TPS | Fast lane / independent |
|---:|---:|---:|---:|
| 1 | 2,619 | 2,522 | 96% |
| 2 | 6,517 | 4,732 | 73% |
| 4 | 13,214 | 7,270 | 55% |
| 8 | 18,095 | 11,469 | 63% |
| 16 | 11,864 | 9,600 | 81% |

1-minute load 36.62 before and 33.84 after the reference runs.

A repeat of the 4,096-transaction trjitt run under heavier load ([logs/b-pcores-repeat](logs/b-pcores-repeat)):
serial 1,626.0 ms, 8 workers 342.4 ms (4.75×), 0 accounts and 0 outcomes differing, at 1-minute load 39.78 to 48.68. An earlier development build, before the rollback journal existed and outside the kept logs,
ran the same batch at 1-minute load 9.6 with the serial schedule at 675 ms and 8 workers at 135 ms (5.00×).
The serial schedule itself was 2.1 to 2.4 times slower in the two kept runs than in that one, which is the
size of the interference here.

## Eight shared Zen 5c cores (machine A)

CPUs 4 to 11 with SMT siblings 16 to 23, shared with other jobs.

**4,096 transactions, trjitt** (1-minute load 14.81 before, 13.95 after)

| Schedule | Workers | Wall ms | Range of 5 | TPS | Speedup | Exec p50 µs | Exec p95 µs | Plan | Validate | Commit | Workers' CPU ms | Accounts differing | Outcomes differing |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Serial | 1 | 868.5 | 830.7–1,054.4 | 4,716 | 1.00× | 186.4 | 270.0 | | | | 822.2 | | |
| Fast lane | 1 | 868.2 | 809.1–1,294.8 | 4,718 | 1.00× | 280.2 | 379.2 | 12.22 | 0.55 | 13.18 | 1,203.7 | 0 / 13023 | 0 / 4096 |
| Fast lane | 2 | 688.7 | 532.7–735.5 | 5,948 | 1.26× | 295.0 | 369.3 | 6.88 | 0.55 | 15.13 | 1,233.3 | 0 / 13023 | 0 / 4096 |
| Fast lane | 4 | 403.0 | 390.3–409.2 | 10,163 | 2.15× | 290.9 | 362.5 | 6.09 | 0.48 | 14.29 | 1,185.7 | 0 / 13023 | 0 / 4096 |
| Fast lane | 8 | 307.9 | 283.7–382.0 | 13,304 | 2.82× | 375.8 | 485.5 | 12.61 | 0.52 | 11.92 | 1,569.4 | 0 / 13023 | 0 / 4096 |
| Fast lane | 16 | 330.8 | 311.8–358.0 | 12,383 | 2.63× | 641.2 | 1894.6 | 11.64 | 0.52 | 10.15 | 2,729.8 | 0 / 13023 | 0 / 4096 |

| Processes or workers | Independent serial processes, summed TPS | Fast lane TPS | Fast lane / independent |
|---:|---:|---:|---:|
| 1 | 4,419 | 4,718 | 107% |
| 2 | 9,392 | 5,948 | 63% |
| 4 | 13,592 | 10,163 | 75% |
| 8 | 20,596 | 13,304 | 65% |
| 16 | 14,958 | 12,383 | 83% |

1-minute load 13.20 before and 19.52 after the reference runs.

A repeat ([logs/a-zen5c-repeat](logs/a-zen5c-repeat)): serial 1,017.0 ms, 8 workers 301.8 ms (3.37×), 0 accounts and 0 outcomes differing, at 1-minute load 20.84 to 19.92.

## Negative controls

1,024 transactions, 8 workers, trjitt, machine B. Identical verdicts and counts on machine A.

**Splitting one pool's chain across two workers is caught.** Both halves start from the same pool snapshot.
The comparison reports 19 differing accounts and 15 differing outcomes.

```
collector|before=(123456789, 125496069)|after_serial=(284079402, 286118682)
serial_error|InstructionError(0, Custom(6001))|first=96|count=10
serial|txs=1024|ok=1014|failed=10|first_failed=Some(96)|cu=44323599
fastlane|workers=8|rounds=1|serial_fallback_txs=0|discarded_speculations=0|first_unjustified=None|cu=44324112|account_mismatches=19/3807|outcome_mismatches=15/1024
verdict|PASS: the comparison caught the unsound split
```

**A direct deposit into the shared source vault is refused and routed to the serial path.** Transaction 512
is an SPL Token transfer of 777 units into Jupiter's shared USDC account. The worker sees the vault differ
from its snapshot, the round is rolled back to 512, that transaction runs on the real bank, and a second
round covers the rest against the new vault balance. 512 speculative executions were discarded. The banks
are identical.

```
collector|before=(123456789, 125496069)|after_serial=(283920998, 285960278)
serial_error|InstructionError(0, Custom(6001))|first=96|count=10
serial|txs=1024|ok=1014|failed=10|first_failed=Some(96)|cu=44277102
fastlane|workers=8|rounds=2|serial_fallback_txs=1|discarded_speculations=512|first_unjustified=Some(512)|cu=44277102|account_mismatches=0/3807|outcome_mismatches=0/1024
verdict|PASS: byte-identical bank and outcomes
```

**A collector amount just below 2^64 wraps in the serial schedule.** The collector starts at
`u64::MAX - 120,466,959` and the batch pays 160,622,613 in fees. No transaction fails: the mainnet SPL Token
program adds to the destination amount without an overflow check, and the serial collector ends at
40,155,653. The fast lane's prefix check refuses transaction 780, runs it on the real bank and continues. The
banks are identical.

```
control|fee-overflow|batch_fees=160622613|headroom=120466959
collector|before=(18446744073589084656, 125496069)|after_serial=(40155653, 286118682)
serial_error|InstructionError(0, Custom(6001))|first=96|count=10
serial|txs=1024|ok=1014|failed=10|first_failed=Some(96)|cu=44323599
fastlane|workers=8|rounds=2|serial_fallback_txs=1|discarded_speculations=244|first_unjustified=Some(780)|cu=44323599|account_mismatches=0/3807|outcome_mismatches=0/1024
verdict|PASS: byte-identical bank and outcomes
```

**A collector lamport balance just below 2^64 fails, and both schedules agree on which transactions.**
The collector is a wrapped-SOL account, so each fee also moves lamports. From transaction 780 on, 244
transactions fail with `UnbalancedInstruction` in the serial schedule. The fast lane refuses 780, runs it on
the real bank, and its second round reproduces the remaining 243 failures. Outcomes
and banks are identical.

```
control|lamport-overflow|batch_fees=160622613|headroom=120466959
collector|before=(123456789, 18446744073589084656)|after_serial=(243834173, 18446744073709462040)
serial_error|InstructionError(0, Custom(6001))|first=96|count=8
serial_error|InstructionError(0, UnbalancedInstruction)|first=780|count=244
serial|txs=1024|ok=772|failed=252|first_failed=Some(96)|cu=43544481
fastlane|workers=8|rounds=2|serial_fallback_txs=1|discarded_speculations=244|first_unjustified=Some(780)|cu=43544481|account_mismatches=0/3807|outcome_mismatches=0/1024
verdict|PASS: byte-identical bank and outcomes
```

## Reading the numbers

* **The clean result is small.** Only the 3-core run was free of interference, and 3 cores cannot show
  8-core scaling. On the shared cores other jobs slowed the serial baselines and the workers to different
  degrees, by preempting them or by running on the same core's second thread.
* **On the isolated cores most of the shortfall is the hardware's.** Three independent serial processes,
  which share nothing, reach 2.70 times one, and the fast lane reaches 88% of them.
* **The 8-worker shortfall is unresolved.** On the shared cores the fast lane reached 63% and 65% of the
  independent processes' summed throughput at 8 workers. The two were measured minutes apart under changing
  load, so this may be interference or a cost inside one process that only eight workers expose. An idle
  8-core run would settle it.
* **These are harness transactions per second.** There is no signature verification, no blockhash check,
  no block packing, no bank hash, and each worker has a private copy of the bank.
* **One route shape.** Every swap is single-leg USDC to wrapped SOL through copies of one Whirlpool pool
  with an 85 bps output-side fee. Other venues, multi-hop routes, Token-2022 legs and partial fills are
  untested.
* **Zero-net vaults are an observation here.** After every transaction the harness compares both shared
  vaults with their snapshot. Apart from the deposit control they were always byte-identical.
* **The collector hypothesis is not checked at run time.** The fast lane assumes a transaction behaves the
  same whatever the collector holds, up to the range check. The byte-identical banks are evidence for that
  on this batch, and the proof obligation is the delta-collector theorem's.
* **The fallback discards work.** A refused transaction costs every speculative execution behind it in that
  round.
