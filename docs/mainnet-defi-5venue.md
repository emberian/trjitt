# Five DeFi venues from mainnet slot 482,653,434

Across the five venues trjitt quick replays 2,407 recorded invocations in **39.30 ms**, **2.03×** the throughput of the Agave x86-64 JIT (79.70 ms) and 2.47× Firedancer's interpreter (97.11 ms). Every pass of every engine reproduced exit kind, r0, remaining compute units and all writable memory of every invocation. The baskets hold 269 transactions and **83.07%** of the slot's VM compute units.

Profiling the largest venue led to one general change in the x86-64 backend: a fast path in front of the out-of-line account-region lookup. Quick and full now retire **15% fewer instructions on every venue**. Time moved far less, 2% to 6% depending on the control, because the removed instructions were cheap. The profile after the change puts emitted code at the same cycle count as the path-specialized LLVM build on the Prop AMM. [What the profile showed](#what-the-profile-showed) has the measurements and what is left.

The simulation engine reproduces **all 262 venue transactions that succeeded on chain**, compute units and every account, Pump.fun included. On one thread it runs them **2.7× to 6.9×** faster than stock LiteSVM, which itself reproduces 258 of them. A program-address memo accounts for 6% to 15% of that on the venues that derive addresses.

On a GPU, the engine's Gear 3 answers batches of counterfactual quotes on these same transactions. For 250 of the 260 distinct transactions a whole batch stays on the device, and all 115,456 quotes compared with the CPU agree. Compiled for the transaction, the RX 6750 XT answered batches of 16,384 repeated quotes at 171 to 1,312 thousand per second depending on the venue, and batches of distinct amounts at 120 to 221 thousand. Those rates are a floor: they were taken before a fix that made Gear 3 faster ([Throughput](#quotes-on-a-gpu)).

## The venues

A transaction belongs to a venue when any of its invocations, top level or through CPI, runs one of the venue's anchor programs. A basket keeps every invocation of its transactions, so the token, fee and router programs a venue calls are measured with it. Two transactions touch both Meteora and a CLMM and sit in both baskets.

| Venue | Anchor programs | Transactions | Invocations | VM CU | Programs | Syscalls | Regions per call |
|---|---|---:|---:|---:|---:|---:|---:|
| Pump.fun bonding curve | `6EF8rrecthR5…` | 6 | 37 | 240,852 | 8 | 1,230 | 17.4 |
| PumpSwap AMM | `pAMMBay6oceH…` | 41 | 569 | 2,562,673 | 17 | 13,618 | 10.3 |
| Prop AMM | `dammHkt7jmyt…` | 191 | 1,526 | 17,160,647 | 1 | 119,791 | 18.0 |
| Meteora DAMM v2 and DLMM | `cpamdpZCGKUy…`, `LBUZKhRxPF3X…` | 12 | 141 | 485,274 | 10 | 1,261 | 9.4 |
| Raydium CLMM and Orca Whirlpool | `CAMMCzo5YL8w…`, `whirLbMiicVd…` | 19 | 134 | 1,011,071 | 21 | 4,083 | 16.1 |

The Pump.fun basket is small: the curve is reached only through routers in this slot, 12 calls in 6 transactions. In the PumpSwap basket the AMM itself is 61% of compute units, the Associated Token Account program 13%, Token-2022 8% and the fee program 5%. Three PumpSwap invocations fail on chain and are replayed as failures. Every Prop AMM transaction is eight top-level calls of the one program, each about 11,200 CU with 78 memory syscalls. [programs.csv](mainnet-defi-5venue/programs.csv) lists every program of every basket.

A venue here is whatever one slot contained. The Pump.fun, Meteora and CLMM rows rest on 37, 141 and 134 invocations.

## Execution on one core

One isolated Zen 5 core at 4.000 GHz (AMD Ryzen AI 9 HX PRO 370, Linux 7.0). Other cores of the machine were busy throughout, with one-minute load between 23 and 89 over the runs on this page, so compare rows within a table and read differences of a few percent across tables as noise. One process per venue ran a first pass with each engine and then 24 warm passes in rotating order. Counters are user-mode medians per pass.

| Engine | Five venues, ms | ns/CU | Instructions | Cycles | Branch misses | vs Agave JIT |
|---|---:|---:|---:|---:|---:|---:|
| trjitt full | 39.318 | 1.832 | 191,446,317 | 157,642,982 | 107,824 | 2.03× |
| trjitt quick | 39.299 | 1.831 | 193,653,690 | 157,695,849 | 107,862 | 2.03× |
| trjitt tiered | 38.971 | 1.816 | 191,624,279 | 156,364,715 | 104,076 | 2.05× |
| trjitt compact | 44.221 | 2.061 | 256,300,242 | 177,303,640 | 135,971 | 1.80× |
| trjitt on the fly | 49.003 | 2.283 | 261,656,454 | 196,494,041 | 160,344 | 1.63× |
| Agave x86-64 JIT | 79.698 | 3.714 | 783,287,843 | 318,999,682 | 728,733 | 1.00× |
| Firedancer C | 97.112 | 4.525 | 585,254,246 | 388,866,478 | 4,671,847 | 0.82× |
| LLVM, profiled | 38.050 | 1.773 | 184,720,891 | 152,748,373 | 123,825 | 2.09× |

Per venue, warm median in ms and throughput against the Agave JIT in the same process:

| Engine | Pump.fun | PumpSwap | Prop AMM | Meteora | CLMM |
|---|---:|---:|---:|---:|---:|
| trjitt full | 0.476 (2.74×) | 3.787 (2.93×) | 32.095 (1.87×) | 0.940 (2.27×) | 2.019 (2.48×) |
| trjitt quick | 0.470 (2.78×) | 3.811 (2.91×) | 32.075 (1.88×) | 0.940 (2.27×) | 2.003 (2.50×) |
| trjitt tiered | 0.465 (2.81×) | 3.778 (2.93×) | 31.794 (1.89×) | 0.955 (2.23×) | 1.979 (2.53×) |
| trjitt compact | 0.528 (2.47×) | 4.570 (2.43×) | 35.911 (1.68×) | 0.992 (2.15×) | 2.219 (2.25×) |
| trjitt on the fly | 0.704 (1.85×) | 5.527 (2.01×) | 38.240 (1.57×) | 1.415 (1.51×) | 3.118 (1.60×) |
| Agave x86-64 JIT | 1.305 | 11.083 | 60.178 | 2.132 | 4.999 |
| Firedancer C | 1.113 (1.17×) | 11.278 (0.98×) | 77.657 (0.77×) | 2.434 (0.88×) | 4.630 (1.08×) |
| LLVM, profiled | 0.519 (2.51×) | 3.771 (2.94×) | 30.793 (1.95×) | 0.939 (2.27×) | 2.027 (2.47×) |

Mean time per invocation under quick is 12.7 µs for Pump.fun, 6.7 µs for PumpSwap, 21.0 µs for the Prop AMM, 6.7 µs for Meteora and 15.0 µs for the CLMMs. [execution.csv](mainnet-defi-5venue/execution.csv) has instructions, cycles, branches, branch misses and DRAM fills for every venue and engine.

The Prop AMM is where trjitt's lead over the Agave JIT is smallest. Half of that venue's cycles are spent outside any VM, in the host applying the recorded effect of 119,791 memory syscalls, and that half is the same for every engine.

Tiered starts each program on the fly and promotes it to quick and then full on a background thread that runs at idle priority. Confined to the one measured core that thread never gets to run: in a first measurement tiered stayed at its on-the-fly speed for all 24 passes. The runner now waits for queued promotions between passes, outside the timed interval (`BLOCK_TIER_FLUSH`), and the tiered row is the median of the passes after its last promotion. A host that pins a thread to a core and leaves no other core to the compiler will see the on-the-fly row.

### Compilation

Sum over the programs of each basket, one thread per engine as the batch compiler schedules it.

| Venue | Programs | full ms / bytes | quick ms / bytes | compact ms / bytes | on the fly ms / active bytes | Agave ms / bytes | Firedancer load ms |
|---|---:|---:|---:|---:|---:|---:|---:|
| Pump.fun | 8 | 955 / 24.8 M | 514 / 16.1 M | 150 / 8.1 M | 12 / 0.55 M | 38 / 20.6 M | 4.6 |
| PumpSwap | 17 | 1,825 / 44.5 M | 992 / 30.6 M | 292 / 15.3 M | 17 / 1.59 M | 63 / 39.1 M | 8.2 |
| Prop AMM | 1 | 254 / 5.08 M | 123 / 4.01 M | 37 / 1.93 M | 3.1 / 0.14 M | 8.0 / 4.73 M | 1.4 |
| Meteora | 10 | 1,364 / 32.4 M | 731 / 22.6 M | 207 / 11.3 M | 15 / 1.03 M | 46 / 29.0 M | 5.7 |
| CLMM | 21 | 2,649 / 58.8 M | 1,413 / 43.2 M | 404 / 21.4 M | 23 / 1.97 M | 87 / 54.2 M | 11.0 |

Quick emits less code than the Agave JIT on every venue and takes 13 to 16 times as long to do it. On-the-fly compiles 3% to 5% of the code and is the mode to start in; its row above is the price of staying there. Tiered ends at the full sizes after promotion. [compile.csv](mainnet-defi-5venue/compile.csv) has the exact figures.

#### Compiler speed

The table above is from the first measurement of these venues. The compiler has since become faster. It emits the same bytes: the code of 44 programs under full, quick and compact hashes the same before and after, and so does on-the-fly code at every 37th slot. One thread, median of three compilations per program, all in the process that also times the Agave JIT. Each cell is before / after / after with link-time optimization, in milliseconds.

| Venue | compact | quick | full | Agave |
|---|---:|---:|---:|---:|
| Pump.fun | 148 / 98 / 92 | 489 / 480 / 443 | 920 / 900 / 811 | 32 |
| PumpSwap | 279 / 182 / 170 | 958 / 936 / 861 | 1,772 / 1,728 / 1,564 | 63 |
| Prop AMM | 38 / 25 / 23 | 122 / 120 / 108 | 254 / 250 / 224 | 8 |
| Meteora | 212 / 141 / 130 | 719 / 700 / 637 | 1,350 / 1,306 / 1,173 | 46 |
| CLMM | 406 / 263 / 247 | 1,383 / 1,352 / 1,248 | 2,587 / 2,541 / 2,419 | 87 |

Compact is 1.50 to 1.54 times as fast as before, and 1.61 to 1.65 times with link-time optimization (`lake -R -Klto build libleansvm_jit`, Linux). It still takes 2.7 to 2.9 times as long as the Agave JIT. Quick gained 1% to 3%, and 10% to 13% with link-time optimization, and takes about 14 times as long as Agave.

No single step dominates quick. On the Prop AMM about a third of its instructions are the Lean runtime allocating, counting references and freeing, 27% are the optimization pipeline and 18% the emission of blocks. Only that last part runs on several workers: with four, the calling thread executes 17% fewer instructions. [compile-latency.csv](mainnet-defi-5venue/compile-latency.csv) has times and instruction counts.

## What the profile showed

The slot's [comparison with an LLVM build specialized to the paths taken](mainnet-block-bench.md#how-the-engines-ran) left quick 5.5 ms behind, 4.2 ms of it in the Prop AMM. `xray.py` samples retired instructions inside the timed passes only and attributes them to modules and to addresses of emitted code.

**Entry and exit are not the gap.** The C entry (`trjitt_host_exec`) is 0.3% of the Prop AMM's instructions and 1.5% of its cycles; it walks the 18-entry region table of each call once to check its host pointers.

**The gap was one helper.** Emitted code was 69% of retired instructions, and **46% of those sat in 2 KiB at the end of the image**: the out-of-line lookups that translate a guest address through the region table (`TrjittNativeCtx.ext_regions_ptr`). With account data mapped directly, each account is its own region, so almost every read of account data that the inline window check cannot serve lands there. A lookup cost about 170 instructions: tag tests for stack, input and heap, the rodata range, then a branch-free binary search, 13 instructions a step, over 18 entries.

**The change.** `emitX64ExtLoadFast` (`Trjitt/Backend/X64EmitOps.lean`) is a prefix the eager emitter places in front of both load lookups. It answers a load that lies inside one region entry and falls through into the unchanged helper for anything else.

* An address below the first entry belongs to a flat region and leaves after one comparison.
* Otherwise the entry the previous lookup resolved is tried first, then the same binary search. An entry is taken only when the whole access lies inside it.
* (Since then the one remembered index has become a table of 512, behind the context, one per 8 KiB page: `region_guess` in `include/trjitt_host.h`.) The remembered index lived in `exit_code`, which emitted code clears before every host call, reads only directly after one returns and writes on every halt. Whatever is found there is a hint: an index past the table or pointing at the wrong entry fails the range test and the search runs.
* Region entries are sorted, pairwise disjoint and disjoint from the flat regions, which is the contract the backend proofs already state for the host (`GuestMapped.ext_sorted`, `ext_flat_disj`). Under it an access inside one entry is in no other region, so the helper would return the same pointer.

Neither lookup helper changed by a byte, for loads or stores, and no frame or context layout moved. The next section extends the prefix to stores, compact, on the fly and ARM64.

[tests/ext_load_fast.c](../tests/ext_load_fast.c) checks loads through a region table against a model: 4,000 random scripts, 109,199 loads at entry edges, across entry ends, in gaps, below and above the table and wrapping past 2⁶⁴, with 21,859 swaps of the whole table mid-run so that the remembered index goes stale. Full, quick, compact and on the fly agree with the model and with each other on exit code, r0, compute units and fault fields. It passes on the library before the change as well, as it should.

### Before and after

Instruction counts repeat to within a few hundred between runs. Both libraries were built from the same commit by the same toolchain.

| | Instructions before | after | change | Profiled LLVM |
|---|---:|---:|---:|---:|
| Prop AMM, quick | 186,536,673 | 158,660,468 | −14.9% | 154,737,088 |
| Prop AMM, full | 183,562,452 | 157,241,241 | −14.3% | |
| Whole slot (2,960 invocations), quick | 267,352,450 | 223,970,298 | −16.2% | 208,324,372 |
| Five venues, quick | 229,616,005 | 193,739,982 | −15.6% | |
| Five venues, full | 224,951,201 | 191,403,418 | −14.9% | |

Quick's instruction count on the Prop AMM went from 20.5% above the LLVM build to 2.5% above it. Per venue the reduction is 18.7% for Pump.fun, 19.5% for PumpSwap, 15.0% for the Prop AMM, 16.6% for Meteora and 16.5% for the CLMMs. Compact, on the fly, Agave and Firedancer moved by less than 0.05%, as they should.

Time is a weaker result. The search the prefix skips was straight-line code over entries already in the first-level cache, and these workloads wait on memory: each pass takes 400,000 fills from DRAM.

* Against the Agave JIT in the same process, two alternations of before and after ([ab.csv](mainnet-defi-5venue/ab.csv)): quick's five-venue time fell 0.2% while Agave's rose 2.3%, a relative gain of about 2.5%. Per venue quick moved between −3.6% and +0.4%, with the Prop AMM's own cycle count varying by 14% between the two baseline runs.
* Against the LLVM build in the same process: quick took 1.13× its time on the Prop AMM before (two runs: 1.129, 1.139) and 1.065× after (1.063, 1.068); on the whole slot 1.116× before and 1.052× after.

A cycle profile after the change gives emitted code 49.5% of the Prop AMM's cycles and the LLVM build's generated code 52.3% of its own. Taken with the run totals that is about 58 million cycles per pass for each. The remainder of the difference is at the host boundary: the C entry (1.5% of cycles), the benchmark's callback shim (1.0%) and its argument marshalling for 119,791 syscalls per pass (7.8% against the LLVM build's 5.3% for the same events). That boundary is where the next gain on this venue is, and part of it belongs to the benchmark harness and not to trjitt.

### Stores, compact, on the fly and ARM64

The prefix (now `emitX64ExtFast`) also stands in front of both store lookups and in the compact and on-the-fly runtimes; `emitArm64ExtFast` is the ARM64 version. A store takes it only when the entry is writable and not pending copy-on-write, `(flags & 3) == 1`, which is the helper's own test. Five venues, three before-and-after pairs, every pass checked against the recording. Instruction counts are from the last pair, built from the revision this landed on; its predecessors agree to 0.2%.

| Engine | Instructions before | after | change | Warm ms before | after |
|---|---:|---:|---:|---:|---:|
| trjitt full | 191,879 K | 191,446 K | −0.2% | 40.71, 39.65, 40.41 | 39.35, 38.20, 39.56 |
| trjitt quick | 194,215 K | 193,654 K | −0.3% | 40.52, 39.40, 40.41 | 39.33, 38.04, 39.63 |
| trjitt compact | 329,985 K | 256,271 K | −22.3% | 47.04, 47.29, 48.65 | 43.40, 42.61, 45.71 |
| trjitt on the fly | 335,341 K | 261,628 K | −22.0% | 51.24, 50.47, 52.81 | 46.30, 46.03, 49.62 |
| Agave JIT (control) | 785,499 K | 782,545 K | −0.4% | 80.24, 80.85, 79.52 | 79.34, 78.77, 79.54 |

Compact and on the fly retire 32% and 35% more instructions than quick, down from 70% and 73%, and run 6% to 10% faster. **Eager stores gain nothing measurable on these venues**: the instruction count of full and quick moves less than the control's, and so, within a percent or two, does their time. ARM64 has no venue timing; its prefix was tested, not benchmarked.

[tests/ext_load_fast.c](../tests/ext_load_fast.c) now covers stores, shared window checks, copy-on-write, growth and table swaps against an interpreter: 16,000 scripts on x86-64 across four generators, and 12,000 on Apple silicon with full and quick images from the same emitter.

### Memory syscalls on direct-mapped accounts

`trjitt_host_enable_region_mem` (`ffi/region_mem.h`) puts a library callback in front of the host's. It executes `sol_memcpy_`, `sol_memmove_`, `sol_memset_` and `sol_memcmp_` when each slice lies in one region it may use and the budget covers `max(10, len / 250)`; faults, slices across entries, pending copy-on-write and every other syscall reach the host unchanged. No emitted code changes. A 32-byte copy between two accounts of an 18-entry table takes 26 ns including the call out of guest code and back.

With `BLOCK_MEM=library` the replay lets the library execute these calls instead of applying their recorded effects. All 2,960 invocations of the slot still reproduce exactly on full, quick, compact and on the fly.

| Engine | Recorded effects, ms | Executed, ms | Instructions | Cycles |
|---|---:|---:|---:|---:|
| trjitt full | 39.318 | 25.534 | 159,442,344 (-16.7%) | 102,069,652 (-35.3%) |
| trjitt quick | 39.299 | 25.745 | 161,649,712 (-16.5%) | 103,102,505 (-34.6%) |
| trjitt tiered | 38.971 | 25.474 | 159,620,274 (-16.7%) | 102,116,095 (-34.7%) |
| trjitt compact | 44.221 | 31.395 | 224,296,262 (-12.5%) | 125,821,193 (-29.0%) |
| trjitt on the fly | 49.003 | 34.254 | 229,652,477 (-12.2%) | 137,128,655 (-30.2%) |

**This is not a speedup over the Agave row.** In the ordinary tables every engine pays the harness for matching and applying 119,791 recorded memory calls on the Prop AMM; here trjitt's rows do the copies themselves and skip that work, and no other engine was given the same treatment. It says what the recorded-effects tables overstate for trjitt, and that the calls themselves are cheap.

The Agave adapters use the same path ([adapters/README.md](../adapters/README.md)). There every engine executes its own memory calls, so the difference is only the way out of the library, through the adapter and Agave's builtin and back. On one isolated Zen 5 core at 4.000 GHz, with full images and `solana-sbpf 0.23.0`, medians of 7 interleaved runs of the [producer streams](validator-prod-bench.md#producer-execution), every run with the same final state:

| Stream, one worker | Stock JIT, ms | Adapter before, ms | Adapter now, `TRJITT_REGION_MEM=0` | Adapter now | Paired change |
|---|---:|---:|---:|---:|---:|
| W1, payments and routed transfers | 336.90 | 298.47 | 294.36 | 291.80 | −2.5% |
| W2, swaps | 1,265.57 | 614.80 | 609.95 | 608.64 | −1.1% |

Runs of one configuration spread by 3% to 7%, so these gains are small against the noise. A 32-byte copy between two accounts in a loop falls from 22.5 to 9.6 ns against a minimal builtin (`verify-agave-4-5 --mem-bench`, `solana-sbpf 0.27.0`).

## Simulation throughput

`fixtures.py` cuts one fixture per venue transaction: the accounts it read, the slot's sysvars, its instructions, and beside it the accounts as the chain left them. The capture tool executes the System and ComputeBudget instructions around the recorded VM entries itself and requires every entry to find exactly the accounts and units that predicts, so a fixture that converts is consistent from first to last instruction. `sim_venues.c` runs the fixtures on the simulation engine (`sim/`) and `litesvm_venues.rs` on stock LiteSVM 0.18.3. Each checks one simulation of each fixture against the capture before timing anything: success, compute units, and owner, lamports and data of every account. Both return logs, inner instructions, return data and every account's postimage.

One isolated Zen 5 core at 4.000 GHz, both engines alternating on it in batches of 16 fixtures, 60 simulations per fixture. Times are means over the fixtures both engines reproduce.

| Venue | Fixtures | Equal to chain: trjitt sim | LiteSVM | Mean CU | trjitt sim µs | sims/s | LiteSVM µs | sims/s | Ratio |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Pump.fun | 6 of 6 | 6 | 6 | 70,181 | 39.8 | 25,148 | 273.9 | 3,651 | 6.9× |
| PumpSwap | 38 of 41 | 38 | 37 | 110,082 | 66.2 | 15,111 | 421.3 | 2,373 | 6.4× |
| Prop AMM | 191 of 191 | 191 | 191 | 98,026 | 119.5 | 8,370 | 317.0 | 3,154 | 2.7× |
| Meteora | 11 of 12 | 11 | 10 | 57,697 | 35.4 | 28,236 | 202.2 | 4,945 | 5.7× |
| CLMM | 16 of 19 | 16 | 14 | 75,917 | 58.7 | 17,023 | 250.7 | 3,989 | 4.3× |

LiteSVM misses three distinct transactions. Two call `sol_sha512`, which it rejects as an unknown instruction; one reads the table of account addresses that validators now place after the instruction data. In this engine those same transactions are its slowest per unit: it checks the aggregator's curve sum one bit at a time.

[simulation.csv](mainnet-defi-5venue/simulation.csv) has each fixture. Two transactions sit in two baskets, so the 262 fixtures are 260 distinct transactions.

The Prop AMM ratio is the lowest for the reason given above: a simulated transaction there makes about 630 syscalls, nearly all of them memory copies, and both engines spend their time copying.

The 29 transactions the earlier tool could not cut needed more than the tool. The engine gained nonce advancement and the `WithSeed` System instructions, instructions of up to 255 accounts (these use up to 78), `sol_get_last_restart_slot`, `sol_sha512` and the Edwards curve syscalls that the DFlow aggregator checks a signature with.

### The program-address memo

`sol_try_find_program_address` and `sol_create_program_address` compute a function of the seed count, seed lengths, seed bytes and program id and of nothing else. Each simulation worker now remembers the answers it has computed, keyed by exactly those bytes (up to 8 seeds and 128 seed bytes; anything larger runs the search as before). An answer taken from the memo performs the reads and writes of the search and charges what the search charges: 1,500 units for the call and 1,500 for each bump tried before the one that succeeds. When the remaining units do not cover that, the search itself runs and stops where it always did.

The engine test compares 13 cases with an independent implementation that reproduces the address in the Solana documentation's example (seed `helloWorld` under the System program, bump 254), requires a search's units to equal one `sol_create_program_address` call plus 1,500 per skipped bump, and sweeps 230 compute limits across the search with and without a remembered answer.

Measured on the first 16 fixtures of each venue, same engine with the memo disabled and enabled, two alternations:

| Venue | Memo answers per simulation | Without µs | With µs | Change | Saved per answer |
|---|---:|---:|---:|---:|---:|
| PumpSwap | 11.5 | 74.6 | 63.1 | −15.4% | 1.0 µs |
| Meteora | 2.3 | 37.0 | 33.8 | −8.7% | 1.4 µs |
| CLMM | 2.6 | 27.1 | 25.5 | −5.7% | 0.6 µs |

A PumpSwap transaction derives eleven addresses, mostly associated token accounts with bump 255, which is the cheapest case for the search: one SHA-256 and a curve test whose result the engine already cached. A transaction that only derives one such address goes from 2.05 µs to 0.77 µs.

## Quotes on a GPU

Gear 3 of the engine ([how it works](provider-simulation-engine.md#gear-3-the-gpu)) takes one transaction and a batch of variations of its main instruction. For each fixture `gpu_venues.c` runs two batches: "same" repeats the captured instruction, "sweep" gives every quote its own amount, from the captured one down to half of it. Whatever Gear 3 answers is compared, whole result by whole result, with the CPU gear.

| Venue | Fixtures | Whole batch on the GPU | "same" quotes answered on the GPU | "sweep" quotes answered on the GPU |
|---|---:|---:|---:|---:|
| Pump.fun | 6 | 6 | 1,536 of 1,536 | 1,288 of 1,536 |
| PumpSwap | 38 | 32 | 8,192 of 9,728 | 8,192 of 9,728 |
| Prop AMM | 191 | 191 | 48,896 of 48,896 | no amount to vary |
| Meteora | 11 | 10 | 2,560 of 2,816 | 2,560 of 2,816 |
| CLMM | 16 | 12 | 3,072 of 4,096 | 1,797 of 3,584 |

Batches of 256, interpreted. "Whole batch" is about the captured instruction. The two transactions that sit in two baskets are counted in both, so the rows add up to 262 fixtures and 251 whole batches for 260 and 250 distinct transactions. The device declines a quote it cannot prove, and the CPU pool answers it.

**Correctness.** 115,456 quotes over all 262 fixtures, interpreted: no difference in error, units, balances or return data. 28,459 of them fail as transactions, and there the error had to agree too. 25,567 were finished on the CPU. The run includes 64-quote batches on snapshots whose payer holds less and less, so that the tip at the end comes to fail. The 24 fixtures timed below add 753,664 compiled quotes, again without a difference. An NVIDIA GeForce RTX 3080 returned the receipts of the AMD GPU for every one of the 108,224 calls it was given from the first run.

**Throughput.** 24 of the fixtures, 16,384 quotes per batch, with pipelines compiled for each transaction. Rates are quotes per second over all batches of a venue, host to host, median of five runs per batch; the range is over single fixtures. The CPU column is Gear 2 on 8 threads of the same host (Core i9-12900), which was shared with other work.

| Venue | Fixtures | Batch | Mean CU | On the GPU | Succeed | RX 6750 XT | Range | CPU, 8 threads |
|---|---:|---|---:|---:|---:|---:|---:|---:|
| Pump.fun | 6 | same | 70,181 | 100% | 100% | 245 k/s | 152 to 319 | 61 k/s |
| | 6 | sweep | 56,502 | 83.8% | 67.2% | 171 k/s | 89 to 658 | 85 k/s |
| PumpSwap | 6 | same | 100,283 | 100% | 100% | 171 k/s | 155 to 193 | 46 k/s |
| | 6 | sweep | 84,277 | 100% | 48.3% | 185 k/s | 152 to 240 | 65 k/s |
| Prop AMM | 2 | same | 98,154 | 100% | 100% | 1,312 k/s | 1,299 to 1,324 | 39 k/s |
| Meteora | 3 | same | 37,231 | 100% | 100% | 929 k/s | 898 to 957 | 98 k/s |
| | 3 | sweep | 34,766 | 100% | 70.1% | 221 k/s | 181 to 381 | 110 k/s |
| CLMM | 7 | same | 69,999 | 100% | 100% | 174 k/s | 46 to 597 | 47 k/s |
| | 7 | sweep | 31,511 | 42.9% | 34.3% | 120 k/s | 51 to 579 | 123 k/s |

* **A sweep is not the same work as a repeat.** Many smaller amounts fail the trader's own limit early, and lanes with different amounts take different paths.
* **On the CLMM sweeps the GPU gains nothing.** Four of the seven come back to the CPU almost entirely, after the device has tried them.
* **These rates are a floor.** They were taken before commit `10c882f`. Until then a new slot switched off the library's memo of program addresses, and Gear 3 ran about 5 times slower than the library alone. This table has not been repeated since. Newer figures for single calls and for three whole transactions, on later builds, are in [gpu-quote-library.md](gpu-quote-library.md).
* **The RTX 3080 was not timed on these fixtures**, so its columns in [gpu.csv](mainnet-defi-5venue/gpu.csv) are empty. Its receipts were compared, as said above.

What stays on the CPU: ten transactions. Four use a syscall the GPU has no version of (`sol_get_last_restart_slot`, `sol_sha512`, the curve calls). Three create an account inside a CPI. Three more are declined for reasons I did not isolate (`tx51`, `tx401`, `tx554`).

## Coverage

* **Seven venue transactions failed on chain** and have no fixture; [fixtures.csv](mainnet-defi-5venue/fixtures.csv) lists them. The execution tables cover them.
* **Accounts no program reads** (tip receivers, nonce accounts) have no recorded image. Their fixtures take them from the start of the block and predict the end by the System program's rules. LiteSVM cannot be given the captured blockhash, so a nonce there is compared with the value its own blockhash gives.
* **The older GPU block megakernel was not run** on these baskets; it takes at most 40 accounts per instruction.
* **One slot.** A 27-slot capture of the same day exists in a different record format; the baskets here come from slot 482,653,434 alone.
* **ARM64 was not timed** on these baskets.
* **Timing was taken on a shared machine.** Instruction counts are exact; times carry the noise described above.

## Reproduce

Prepare and build the block replay as in [mainnet-block-bench.md](mainnet-block-bench.md#reproduce-phase-2), with `FIREDANCER_DIR` set. `$OUT` is that prepared directory, `$OUT/records` its record dump and `$CONTEXT` the block context it was dumped from; both are only read.

```bash
python3 scripts/defi-5venue-bench/venues.py "$OUT/records" venues
RUN_WRAPPER="taskset -c 2" bash scripts/defi-5venue-bench/run.sh "$OUT" venues results
python3 scripts/defi-5venue-bench/report.py results

# where one program's time goes inside emitted code
taskset -c 2 python3 scripts/defi-5venue-bench/xray.py "$OUT" "$OUT/records" dammHkt7 Quick xray

# simulation throughput
python3 scripts/defi-5venue-bench/fixtures.py "$OUT/records" "$CONTEXT" venues fixtures 8
cc -std=c17 -O3 -pthread -Iinclude ffi/trjitt_simd_batch.c sim/trjitt_sim_engine.c \
   scripts/defi-5venue-bench/sim_venues.c -L.lake/build/lib -lleansvm_jit -o sim_venues
SIM_VENUES=$PWD/sim_venues LITESVM_VENUES=/path/to/litesvm-venues RUN_WRAPPER="taskset -c 2" \
  bash scripts/defi-5venue-bench/sim.sh fixtures "$OUT/records" sim-results
```

GPU quotes, after `BUILD_ONLY=1 gpu/aco_jit/build_and_bench.sh`:

```bash
cc -std=c17 -O3 -pthread -Iinclude ffi/trjitt_simd_batch.c sim/trjitt_sim_engine.c \
   scripts/defi-5venue-bench/gpu_venues.c -L.lake/build/lib -lleansvm_jit -ldl -o gpu_venues
export TRJITT_GPU_QUOTE_LIB=$PWD/gpu/aco_jit/build/libtrjitt_gpu_quote.so GPU_SHADERS=$PWD/gpu/aco_jit GPU_LEVELS=4
./gpu_venues "$OUT/records" 8 256 1 0 fixtures/*/*.bin                                  # check, interpreted
GPU_CACHE=$PWD/tx186.cache ./gpu_venues "$OUT/records" 8 16384 5 1 fixtures/pump/tx186.bin  # timed, compiled
```

`gpu/aco_jit/quote_record.c` records what a run submits and receives; `quote_replay.c` repeats that on another device, where the engine itself need not run, and compares every receipt.

`litesvm_venues.rs` builds as the single binary of a crate with the dependencies of the LiteSVM bench in [provider-simulation-engine.md](provider-simulation-engine.md). `run.sh` takes `ENGINES` (add `Llvm` with `BLOCK_LLVM` set for the profiled build, and `RUN_TIMEOUT=100s` for the longer Prop AMM run), `BLOCK_MEM=library` and `TRJITT_LIBDIR` to compare two libraries; `report.py results baseline` prints the change between two runs.
