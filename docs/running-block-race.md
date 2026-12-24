# Running trjitt and emberdancer in your own block race

For people who measure `trjitt` or [`emberdancer`](https://github.com/emberian/emberdancer) from the outside. It is written around Bastian Milan's [block race](https://github.com/BastianMIllan/rattlesnake/tree/main/research/block-race), which replays consecutive mainnet blocks on one core and checks every receipt and every bank hash, and it covers each place where that race had to guess. Most of it applies to any other harness on Agave `4.5.x`.

- [What to compare](#what-to-compare)
- [1. The library](#1-the-library)
- [2. Agave 4.5.1](#2-agave-451)
- [3. emberdancer](#3-emberdancer)
- [Before you publish a number](#before-you-publish-a-number)
- [Results on the blocks of the race](#results-on-the-blocks-of-the-race)

## What to compare

`trjitt` is a compiler. `emberdancer` is a replay engine that uses it. So there are three different things to run:

| Row | What is trjitt's | What is the host's |
| :--- | :--- | :--- |
| Agave + adapter | code for the programs, the four memory syscalls | everything else, also calls between programs |
| Agave + adapter + [host patch](#the-host-patch) | the same, and Agave clears only the stack and heap that a program wrote | everything else |
| `emberdancer` | code for the programs | its own runtime in C: accounts, calls between programs, syscalls, token programs, signatures |

The clock "inside programs" of the block race starts when the outermost program starts and stops when it ends. System calls and calls between programs are inside. In Agave that includes serializing accounts for every inner call, building a VM and clearing its memory. Two rows with the same compiler can therefore differ a lot on that clock, and the difference is the host, not the generated code.

## 1. The library

Everything needs `libleansvm_jit.so`. Linux x86-64 has the complete feature set. Use the library and the adapter **from the same commit**.

### With Lean

[`elan`](https://github.com/leanprover/elan) reads `lean-toolchain` and fetches `leanprover/lean4:v4.37.0-rc2` by itself. Do not build with another release: the proofs are checked during the build, and some of them fail elsewhere. With the right toolchain no patch is needed.

```bash
git clone https://github.com/emberian/trjitt && cd trjitt
lake build libleansvm_jit
./scripts/package_runtime.sh ./trjitt-runtime
```

The build checks proofs. The block race counted about an hour for it; plan for 48 GB of memory. For a library that compiles programs faster, `lake -R -Klto build libleansvm_jit`. The machine code it makes for a program is the same.

### Without Lean

`trjitt-runtime/` is self-contained. Copy the directory to the machine that runs the race; nothing has to be installed there.

```text
trjitt-runtime/lib/libleansvm_jit.so
trjitt-runtime/lib/runtime/libleanshared.so ...
trjitt-runtime/include/*.h
trjitt-runtime/manifest.json          glibc baseline, checksums
```

**Move the directory, not the one file.** `libleansvm_jit.so` finds the Lean runtime in `runtime/` beside it. If you copy only the `.so`, as `TRJITT_LIB=FILE ./setup.sh` of the block race does, it does not load. Older adapters then ran every program on Agave's own JIT and said so only in the log. Today's prints a line that begins `SBPF_JIT_BACKEND=trjitt, but programs run on the stock engine`.

## 2. Agave 4.5.1

Agave `4.5.0` and `4.5.1` pin `solana-sbpf = 0.27.0`. [`adapters/agave-4.5-sbpf-0.27`](../adapters/agave-4.5-sbpf-0.27) is that crate with a backend switch. There is no need to port `trjitt_023.rs`, which was for `0.23.0` and is gone; Agave `4.3.2` has [`adapters/agave-4.3-sbpf-0.23`](../adapters/agave-4.3-sbpf-0.23).

In the `Cargo.toml` of the workspace:

```toml
[patch.crates-io]
solana-sbpf = { path = "/path/to/trjitt/adapters/agave-4.5-sbpf-0.27" }
```

Check with `cargo tree -i solana-sbpf` that the path is used. Cargo ignores a patch whose version does not match, with no more than a warning.

```bash
export SBPF_JIT_BACKEND=trjitt
export TRJITT_LIB=/path/to/trjitt-runtime/lib/libleansvm_jit.so
export TRJITT_OPT_PRESET=full     # or quick
```

| Setting | Meaning |
| :--- | :--- |
| `SBPF_JIT_BACKEND` | `agave` (default): the stock JIT of the same crate. `trjitt`. `interpreter`. `trjitt-sem`: the Lean semantics, very slow, for checking. |
| `TRJITT_OPT_PRESET` | `full` (default) or `quick` for replay with everything compiled before the clock. `quick` compiles almost twice as fast. `lazy`, `compact` and `tiered` are for compiling inside the clock. |
| `TRJITT_THREADS` | Threads per compilation. Set it to the cores you allow. |
| `TRJITT_REGION_MEM=0` | Sends every memory syscall to Agave. On by default: the compiled program or the library answers `sol_memcpy_`, `sol_memmove_`, `sol_memset_` and `sol_memcmp_` as soon as Agave has charged a program its usual price once. |
| `TRJITT_PROFILE_DIR=DIR` | Lays programs out by the [block profiles](block-order.md) in `DIR`. `TRJITT_PROFILE_RUNS=n` makes them from the first `n` runs of each program, which are interpreted. |
| `TRJITT_TRACK_MEMORY=0` | Switches off what the host patch uses. |
| `TRJITT_STATS=1` | Counts VM runs. A locked instruction per run, so not while you measure. |

`TRJITT_INLINE_MEM` and `TRJITT_ABI` no longer exist. The first is on wherever it is allowed, and there is only one interface left, the faster one.

### The host patch

After every VM run Agave clears all 256 KiB of the program's stack and its whole heap, although most programs write a few kilobytes. The adapter knows how far a program got. [`adapters/agave-4.5-program-runtime.patch`](../adapters/agave-4.5-program-runtime.patch) makes Agave ask, and clear only that:

```bash
# in an Agave v4.5.1 checkout
git apply --directory=program-runtime /path/to/trjitt/adapters/agave-4.5-program-runtime.patch
# or in an unpacked solana-program-runtime-4.5.1 crate
patch -p1 < /path/to/trjitt/adapters/agave-4.5-program-runtime.patch
```

It changes the host, so report it as a row of its own. For the comparison with a compiler that clears lazily, that is the row to use; against one that changes nothing around it, use the adapter alone. Fang's "compiler only" row in the block race has two such changes, and the race also measured it without them.

A debug build of the patched crate asserts after every run that what is not cleared is zero.

### In the block race

[`scripts/block-race/contestant.sh`](../scripts/block-race/contestant.sh) builds the adapter into the replay program, with the clock that the other contestants have:

```bash
RACE=/path/to/rattlesnake/research/block-race
(cd "$RACE" && BUILD=0 ./setup.sh agave trjitt)         # sources only
scripts/block-race/contestant.sh "$RACE" trjitt-now
scripts/block-race/contestant.sh "$RACE" trjitt-now-host host
cat >> "$RACE/race/contestants.txt" <<EOF
trjitt-now trjitt-now RS_TIGHT=1 RS_CHUNK=16 SBPF_JIT_BACKEND=trjitt TRJITT_LIB=$PWD/trjitt-runtime/lib/libleansvm_jit.so TRJITT_OPT_PRESET=full
trjitt-now-quick trjitt-now RS_TIGHT=1 RS_CHUNK=16 SBPF_JIT_BACKEND=trjitt TRJITT_LIB=$PWD/trjitt-runtime/lib/libleansvm_jit.so TRJITT_OPT_PRESET=quick
trjitt-now-host trjitt-now-host RS_TIGHT=1 RS_CHUNK=16 SBPF_JIT_BACKEND=trjitt TRJITT_LIB=$PWD/trjitt-runtime/lib/libleansvm_jit.so TRJITT_OPT_PRESET=full
EOF
cd "$RACE" && race/race.py blocks/SLOT agave trjitt-now trjitt-now-quick trjitt-now-host
```

`race.py` starts every program with an empty environment. What you `export` in the shell does not arrive; the settings in `contestants.txt` do.

What we measured with these settings is [below](#results-on-the-blocks-of-the-race).

## 3. emberdancer

### One core, in the block race

Clone it next to the race, build the library of its own harness, and drive it with the race's `drive.py`:

```bash
RACE=/path/to/rattlesnake/research/block-race; SRC=/path/to/trjitt
git clone https://github.com/emberian/emberdancer && cd emberdancer && EMBER=$PWD
git apply "$SRC/scripts/block-race/emberdancer-measure.patch"
make -j"$(nproc)" MACHINE=linux_clang_zen4 libfd_exec_sol_compat.so     # config/machine has others
cp build/linux/clang/zen4/*/lib/libfd_exec_sol_compat.so "$RACE/emberdancer/"
cd "$RACE/emberdancer" && ./convert.py ../blocks/SLOT data "$EMBER"
```

`emberdancer-measure.patch` is the race's `measure.patch` without the parts that are no longer needed. It adds time stamps, counts of instructions and cycles, and a restart, and changes no result.

`run.sh` has the settings of the first race built in. What you add at the end overrides them, so the script needs no change:

```bash
S="EMBERDANCER_TOKEN_FASTPATH=proved EMBERDANCER_CONVEYOR=1"               # =1 adds token code that is only tested, see below
export TRJITT=/path/to/trjitt-runtime/lib/libleansvm_jit.so                # the script's variable, not the engine's
./run.sh data off $S EMBERDANCER_POOL_FISSION=0 judge=1                     # fills the store, checks every transaction
./run.sh data off $S EMBERDANCER_POOL_FISSION=0 from=FIRST_SLOT             # times, without synthesized traces
./run.sh data off $S EMBERDANCER_POOL_FISSION=1 from=FIRST_SLOT             # and with them
```

`drive.py` removes every `EMBERDANCER*`, `TRJITT*` and `FD_*` variable from its environment. Settings have to be arguments, `KEY=VALUE`, or they are silently ignored.

| Setting | Meaning |
| :--- | :--- |
| `EMBERDANCER_TOKEN_FASTPATH=proved` | Runs SPL Token transfers by the account's owner without the virtual machine, by a kernel whose effect and compute units are proved in Lean against the program's bytecode. The validator's `token_cpi_fastpath = true`. Off by default. |
| `EMBERDANCER_TOKEN_FASTPATH=1` | Also runs the usual other instructions of the two token programs, in C written by hand and compared with the programs by testing. The validator's `token_cpi_fastpath_unproved = true`. Name the value beside a number: **all our series below but the last used `1`**, and emberdancer before `3289ff3` (23 December 2026, 20:24) charged wrong units in 13 of 25 cases built to break it, most of them instructions whose public keys agree in one 8-byte word. None occurs in the raced blocks: every receipt was compared, units included. |
| `EMBERDANCER_CONVEYOR=1` | The default. With one worker it is not asked, so it makes no difference here. |
| `EMBERDANCER_TOKEN_MEMO_BY_KIND` | Gone. It repaired a table in which the two token programs could evict each other. Since commit `32deaa0` they cannot. |
| `EMBERDANCER_POOL_FISSION=1` | Dynamic trace synthesis: records how a kind of transaction on a long chain runs, has the trace proved, and runs later ones on it. Each new trace is also checked against the runtime. Measure with `0` and `1` and publish both. `run.sh` replays the window once before the clock starts (`warm=window`), so traces may be known already; say so beside the number. |
| `EMBERDANCER_JIT_POLICY=full` | Or `quick`. |
| `EMBERDANCER_JIT_SAMPLE=N` | Interprets one call in `N` to learn which blocks run, and lays code out by that. Fill the store first, then replay earlier blocks with `1` a few times, then time with `0`. The default, 64, learns inside the clock. |
| `EMBERDANCER_JIT_STORE=FILE` | Keeps compiled programs between runs. The first run fills it. Use a new file after changing the library. |
| `EMBERDANCER_SIGVERIFY=1` | Puts the signature checks inside the clock. The harness checks eight at a time on processors with AVX-512 IFMA (`8381a79`). |

`judge=1` compares the error and the compute units of every transaction as well as every bank hash.

The harness's own block clock also covers ordering the transactions, hashing changed accounts and closing the block. Agave's side of the race leaves those out. `raw_ticks` prints the parts, so you can add up either set, but say which.

### Several cores, as the validator does it

`test_replay_multitile` runs the validator's own `replay`, `execrp`, `accdb` and `jit` tiles in their sandboxes, from block bytes to the checked bank hash:

```bash
./deps.sh && make -j test_replay_multitile
sudo "$(make --silent objdir)/unit-test/test_replay_multitile" \
    --pack /path/to/pack --shmem-path /path/to/tmpfs --work-dir /path/to/scratch \
    --slots 128 --execrp 8 --jit-tiles 3 --cached 1 --cpus 1,2,3,4,5,6,7,8,9,10,11,12,13,14 \
    --vm-mode tiered --jit-lib /path/to/trjitt-runtime/lib/libleansvm_jit.so \
    --jit-store /path/to/jit.store --token-fastpath 2 --paths 0
```

- `--token-fastpath 2` is `token_cpi_fastpath = true` in the validator's configuration, the transfers proved in Lean. `1` adds `token_cpi_fastpath_unproved = true`.
- `--paths 1` is `kept_paths = true` in the validator's configuration and turns synthesized traces on; `--paths 0` is `false`.
- The first run fills the store; time the second.
- `/path/to/tmpfs` must be mounted with `huge=always` and contain an empty directory `.normal`. On 4 KiB pages the page faults alone cost several microseconds per transaction.
- It needs root for the sandbox and up to 12 GiB of memory.
- `contrib/emberdancer-bench/pack_capture.py` writes the pack from captured blocks and their shreds. The capture of the block race has no shreds, so it cannot be used here without fetching those too.
- `contrib/emberdancer-bench/upstream_baseline.sh` prepares the same test in upstream Firedancer.

## Before you publish a number

- **Is it running?** `solana_sbpf::trjitt_jit::runtime_stats()` after the clock: `stock_jit_fallbacks`, `interp_fallbacks` and `compile_errors` should be 0 and `trjitt_compiles` the number of programs. `trjitt_runtime_status()` names the library that was loaded. The replay program of the race prints neither, so look at its standard error for the line above.
- **Is it warm?** `trjitt` compiles more slowly than the other engines; for the 192 blocks of the race it took 17 s (`quick`) and 30 s (`full`) on three cores. If your question includes deployments, use `tiered` or `lazy` and leave compiling inside the clock.
- **Is the core quiet?** Interleave the contestants round by round and publish the spread. Two builds that differ by 3 % cannot be told apart by single runs on a desktop.
- **Which commits?** Name the commit of `trjitt`, of the adapter and of `emberdancer`, and the preset. The library changes from week to week.

If something here does not work, or a better setting is missing, open an issue.

## Results on the blocks of the race

On 23 December 2026 we repeated the [block race](https://github.com/BastianMIllan/rattlesnake/tree/main/research/block-race) with its own blocks, replay program, judge, order of runs and statistics (`rattlesnake` at `b5971af`), and with today's `trjitt` (`d3955df`) and emberdancer (`1513406`). The window is the raced one, 192 blocks from the snapshot of slot 484,198,446, and all files have the published checksums. The clock counts the 128 closed blocks, 484,198,511 to 484,198,638, with 28,868 transactions. One isolated Zen 5 core of an AMD Ryzen AI 9 HX PRO 370, pinned at 4.0 GHz. Medians of 10 rounds in turn; in brackets the race's 95% interval over the rounds.

| Contestant | Transactions | Min | Quartiles | vs. Agave | Without signatures | Inside programs | Instructions | Cycles |
| :--- | ---: | ---: | ---: | :---: | ---: | ---: | ---: | ---: |
| Agave `4.5.1` | 7,456 ms | 7,306 | 7,388–7,531 | 1.00× [1.00, 1.00] | 6,330 ms | 5,210 ms | 62.9 G | 29.9 G |
| Agave + `trjitt quick` | 4,751 ms | 4,628 | 4,648–4,833 | 1.57× [1.56, 1.59] | 3,644 ms | 2,633 ms | 39.4 G | 19.0 G |
| Agave + Fang's compiler, host unchanged | 4,285 ms | 4,188 | 4,237–4,360 | 1.74× [1.73, 1.76] | 3,180 ms | 2,190 ms | 38.1 G | 17.1 G |
| Agave + `trjitt quick` + host patch | 4,547 ms | 4,394 | 4,432–4,592 | 1.65× [1.63, 1.67] | 3,415 ms | 2,502 ms | 38.9 G | 18.2 G |
| Agave + `trjitt full` + host patch | 4,507 ms | 4,403 | 4,449–4,590 | 1.65× [1.65, 1.67] | 3,402 ms | 2,514 ms | 38.7 G | 18.1 G |
| Agave + Fang's compiler, as raced | 4,043 ms | 3,958 | 3,983–4,100 | 1.85× [1.83, 1.87] | 2,936 ms | 2,046 ms | 37.2 G | 16.2 G |
| emberdancer, no synthesized traces | 1,813 ms | 1,757 | 1,784–1,820 | 4.16× [4.11, 4.19] | 1,633 ms | 1,382 ms | 11.4 G | 7.2 G |
| emberdancer, synthesized traces | 1,815 ms | 1,729 | 1,782–1,825 | 4.15× [4.09, 4.25] | 1,631 ms | 1,377 ms | 11.4 G | 7.3 G |
| emberdancer, only traces proved in Lean | 1,816 ms | 1,736 | 1,779–1,826 | 4.15× [4.09, 4.23] | 1,629 ms | 1,372 ms | 11.4 G | 7.3 G |
| **Fang, as raced** | **1,626 ms** | 1,557 | 1,590–1,651 | 4.61× [4.57, 4.66] | 1,364 ms | 978 ms | 10.7 G | 6.5 G |

All 170 timed runs of the three series were right: 192 bank hashes in each. In a run of its own before the clock, every contestant also matched the recorded status and compute units of all 47,120 transactions. Every run is in [`block-race-runs.csv`](block-race-runs.csv).

- **Fang is the fastest.** It runs the transactions 1.10 times as fast as emberdancer [1.10, 1.14]. In the first race that was 1.29 [1.21, 1.42], on another processor. Without signature checks it is 1.19, inside programs 1.41. emberdancer is ahead in 6 of the 128 blocks.
- **Fang's compiler alone is faster than `trjitt`** by 11% with the host changes that each brings and by 11% with none.
- **`trjitt quick` and `full` are level** here, and the host patch is worth 5%.
- **Synthesized traces do nothing on these blocks.** 6 to 11 of the 28,868 transactions ran on one. 10 to 16 traces were recorded per run and 1 to 3 of them proved. Nearly all of their gain elsewhere comes from one market maker, and no transaction of these blocks names its program. In the row with only proved traces, 0 to 5 transactions did. Since commit `f5e8d1e` the library stores no others, so that row is what it did from then on, and the setting that chose it (`TRJITT_FISSION_STRICT_LEAN_CERT`) is gone. These rows are from before `a3b3b99`, since when a trace holds for other users too. In a run of the same 192 blocks after that, whole-transaction traces carried 423 of 47,120 transactions, so the reason is these blocks and not the users. In [`block-race-runs.csv`](block-race-runs.csv) the rows are called `kept-paths`, the earlier name.

**With Fang's proof.** Since 22 December Fang has a [checker](https://github.com/BastianMIllan/rattlesnake/tree/main/fang), proved in [Rattle](https://github.com/anthropics/rattle), that reads the machine code of each program before it may run. It belongs to a newer engine than the raced one. 10 rounds, a series of its own:

| Contestant | Transactions | Min | Quartiles | vs. Agave | Without signatures | Inside programs | Instructions | Cycles |
| :--- | ---: | ---: | ---: | :---: | ---: | ---: | ---: | ---: |
| Agave `4.5.1` | 7,812 ms | 7,558 | 7,636–7,978 | 1.00× [1.00, 1.00] | 6,677 ms | 5,482 ms | 62.8 G | 30.4 G |
| Fang, as raced | 1,726 ms | 1,647 | 1,696–1,794 | 4.57× [4.39, 4.61] | 1,454 ms | 1,043 ms | 10.7 G | 6.7 G |
| Fang, newer, checker off | 1,721 ms | 1,609 | 1,678–1,746 | 4.58× [4.47, 4.65] | 1,445 ms | 1,038 ms | 10.7 G | 6.6 G |
| Fang, newer, every program checked | 1,742 ms | 1,673 | 1,724–1,761 | 4.47× [4.38, 4.57] | 1,461 ms | 1,048 ms | 10.7 G | 6.7 G |
| emberdancer, no synthesized traces | 1,914 ms | 1,778 | 1,888–2,000 | 4.09× [3.87, 4.17] | 1,739 ms | 1,478 ms | 11.4 G | 7.5 G |

The checker costs nothing that these rounds can show: with it the engine is 0.99 times as fast as without [0.97, 1.00]. It runs before the clock, as all compiling does. It was asked about 573 pieces of code and accepted every one; 7 programs of a version that Fang does not compile ran on Agave's compiler. The rest of the machine was busier during this series and every contestant about 5% slower than above, so compare within a table and not between them.

**Without a warm-up.** The race lets emberdancer replay the window once before the clock starts, which fills its table of derived addresses and its caches. Agave and Fang do not get that. 5 rounds with and without:

| Contestant | Transactions | Min | Quartiles | vs. Agave | Without signatures | Inside programs | Instructions | Cycles |
| :--- | ---: | ---: | ---: | :---: | ---: | ---: | ---: | ---: |
| Agave `4.5.1` | 7,421 ms | 7,378 | 7,387–7,486 | 1.00× [1.00, 1.00] | 6,294 ms | 5,194 ms | 62.8 G | 29.7 G |
| Fang, as raced | 1,628 ms | 1,552 | 1,581–1,633 | 4.59× [4.56, 4.75] | 1,366 ms | 979 ms | 10.7 G | 6.5 G |
| emberdancer, window replayed once before | 1,797 ms | 1,718 | 1,731–1,804 | 4.16× [4.13, 4.30] | 1,631 ms | 1,382 ms | 11.4 G | 7.2 G |
| emberdancer, first replay of the window | 1,841 ms | 1,819 | 1,824–1,908 | 4.02× [3.92, 4.06] | 1,683 ms | 1,393 ms | 11.9 G | 7.3 G |

On the first replay Fang is 1.17 times as fast as emberdancer [1.12, 1.17].

**With the code laid out by what ran.** Later the same day: `trjitt` `9978fbf`, emberdancer `96eff5e`. Memory checks try the right account region first, a call no longer starts a block, and programs are compiled in an [order learned from the blocks that ran](block-order.md), here on the 64 blocks before the clocked ones. 10 rounds, a series of its own:

| Contestant | Transactions | Min | Quartiles | vs. Fang | Without signatures | Inside programs | Instructions | Cycles |
| :--- | ---: | ---: | ---: | :---: | ---: | ---: | ---: | ---: |
| Fang, as raced | 1,706 ms | 1,658 | 1,691–1,713 | 1.00× | 1,435 ms | 1,030 ms | 10.7 G | 6.6 G |
| emberdancer, window replayed once before | 1,651 ms | 1,643 | 1,645–1,686 | 1.02× [1.00, 1.04] | 1,477 ms | 1,223 ms | 10.7 G | 6.5 G |
| emberdancer, first replay of the window | 1,760 ms | 1,727 | 1,745–1,796 | 0.96× [0.81, 0.98] | 1,595 ms | 1,290 ms | 11.2 G | 6.8 G |

- **As raced, the two are level.** emberdancer was faster in 8 of 10 rounds, by 2%. On the first replay, which is what Fang gets, Fang is 1.04 times as fast and won every round.
- **Inside programs Fang is still ahead**, 1.19 times as fast. emberdancer makes it up at the signatures (174 ms against 271) and in the work around programs (254 against 405).
- Two first replays took 2.5 and 2.7 s, most of it outside programs. They are in the table. The machine was short of memory; we did not look further.
- Agave was not in this series. In Agave the later compiler has not been raced with an order of its own.
- Learning is work before the clock, as Fang's two learned files are.

**With only the token code that is proved.** On 24 December 2026: `trjitt` `a79c341`, emberdancer `483c194`, no synthesized traces, the order learned on the same 64 blocks. Half of the runs have `EMBERDANCER_TOKEN_FASTPATH=proved`, what a validator gets with `token_cpi_fastpath = true`, and half have `1`, as in every series before. 10 rounds:

| Contestant | Transactions | Min | Quartiles | vs. Fang | Without signatures | Inside programs | Instructions | Cycles |
| :--- | ---: | ---: | ---: | :---: | ---: | ---: | ---: | ---: |
| Fang, as raced | 1,707 ms | 1,660 | 1,678–1,728 | 1.00× | 1,440 ms | 1,026 ms | 10.7 G | 6.65 G |
| emberdancer, window replayed once before | 1,751 ms | 1,587 | 1,631–1,796 | 0.99× [0.95, 1.04] | 1,578 ms | 1,281 ms | 10.2 G | 6.44 G |
| the same, only proved token code | 1,796 ms | 1,665 | 1,683–1,866 | 0.96× [0.91, 1.00] | 1,623 ms | 1,341 ms | 10.8 G | 6.61 G |
| emberdancer, first replay of the window | 2,162 ms | 1,678 | 1,709–2,456 | 0.81× [0.68, 0.98] | 1,990 ms | 1,361 ms | 10.8 G | 6.68 G |
| the same, only proved token code | 1,786 ms | 1,742 | 1,782–1,957 | 0.94× [0.84, 0.96] | 1,619 ms | 1,312 ms | 11.3 G | 6.92 G |

- **With the warm-up the two are still level**, and emberdancer is not ahead: it won 4 of 10 rounds with all token code and 3 with the proved code. On the first replay Fang won 9 and 10. Inside programs Fang won every round, 1.24 times as fast.
- **The proved token code alone costs** 5.2% more instructions and 3.2% more cycles than with the rest in C, in every round. In time that is 3%, and 2 of 10 rounds went the other way.
- **This was a noisy series**, taken while the processor's other cores were busy (load 60). emberdancer's times spread far more than its cycles do. Seven of the 20 first replays took 2.1 to 2.6 s and one 3.6 s, with about the same user cycles as the others: the time went into the kernel or into waiting, and we have not found out for what. So the 2,162 ms are no measure of the C token code.
- In cycles emberdancer needs 4% fewer than Fang with all token code and 1% fewer with the proved code. The changes to the compiler since the series before save 4% of the instructions and 1% of the cycles, and no time that these rounds can show.

What to keep in mind:

- "Inside programs" includes system calls and calls between programs. In the Agave rows that is Agave's work, in Fang's and emberdancer's their own.
- emberdancer runs in its own harness. Its clock here covers signature checks, loading, execution, commit and saving old account states for the block hash. It leaves out ordering the transactions, hashing the changed accounts and closing the block. With all of that it needs 2,293 ms. The Agave harness leaves the same work out.
- `trjitt` compiles before the clock. For the programs of this window, on three cores, that took 17 s with `quick` and 30 s with `full`, against 1.2 s for Agave and 3.5 s for Fang.
- Instructions and cycles are user space only, read at the start and the end of each block's clock ([`pmu.c`](../scripts/block-race/pmu.c) for the Agave harness, the measurement patch for emberdancer). Instructions repeat to within 0.2%.
- It is one stretch of 128 blocks on one laptop processor. The first race ran on a desktop Zen 4, so its milliseconds do not compare with these; the ratios do, roughly.
