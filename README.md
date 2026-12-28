# trjitt — trustless jit for toly *(pronounced "tragedy")*

merry christmas to toly! `٩(◕‿◕)۶`

`trjitt` is an optimizing compiler and runtime for sBPF, the bytecode of Solana programs, versions 0 to 3. It is written in Lean 4 and generates code for x86-64 and ARMv8-A. Give it any bytes: it refuses them, or it returns machine code, and a theorem says that running this code gives what the bytecode interpreter gives: exit code, compute units, halt position, result and final memory. The theorems are about the bytes the compiler writes, run on published models of the two processors (for ARMv8-A with [a dozen instructions](#what-the-theorems-compare-with) that we had to add).

It ships as one shared library (`libleansvm_jit.{so,dylib}`) with a C interface, for Agave (`solana-sbpf`, `LiteSVM`), Firedancer (`flamenco`) and other C or Rust hosts. Around the compiler there are a transaction simulator, an engine for transactions that contend on one account, a proof-producing decompiler, and code for AMD and NVIDIA GPUs.

What stands behind each part:

| Proved in Lean, about the functions that ship | Compared with a reference by testing | Trusted |
| :--- | :--- | :--- |
| Loader, verifier and lifting of sBPF v0 to v3 | The C runtime: pages, threads, system calls, region tables | Lean's kernel, its compiler to C, and 14 C functions on byte arrays that replace Lean ones ([modelled](Trjitt/FfiSlabModelSound.lean) and [tested against them](tests/ByteFfi.lean)) |
| Both optimizer pipelines, `Quick` and `Full`, for every program | `Lazy` and `Compact` as wholes; the C of `Tiered`, whose protocol is proved for a model | The two machine models, with what we added to the one for ARMv8-A, and the hardware |
| x86-64 and ARMv8-A code of whole programs | The simulation engine and the fission engine in C | The interpreter in Lean as the meaning of sBPF: it is compared with Agave and Firedancer by fuzzing and by replaying blocks |
| The checker that every synthesized trace has to pass | GPU quotes, the Rust adapters | GPU drivers and shader compilers |

The proofs use Lean's three standard axioms and nothing else. There is no `sorry`, no axiom of ours, and no `native_decide` or `bv_decide`. [Proofs and their limits](#proofs-and-their-limits) has the audit and the list of what is open.

`trjitt` is research software. It has replayed mainnet blocks to their signed bank hashes, and it has not voted on mainnet.

**Where to go from here**

- To integrate it: [EXTERNAL_COLLABORATORS.md](EXTERNAL_COLLABORATORS.md) (C interface, adapters, proof map) and [docs/drop-in-performance-multiplier.md](docs/drop-in-performance-multiplier.md) (which preset for which host).
- To measure it: [docs/running-block-race.md](docs/running-block-race.md).
- The paper: [PDF](docs/paper/main.pdf), [sources and the check of its claims](docs/paper/).
- DeFi, simulation and analysis: [five venues of slot 482,653,434](docs/mainnet-defi-5venue.md), [simulation engine](docs/provider-simulation-engine.md), [running transactions before their turn](docs/running-before-the-turn.md), [contention on one pool, and synthesized traces](docs/symbolic-pool-fission.md), [per-slot partial evaluation](docs/per-slot-partial-evaluation.md), [static analysis](docs/static-contract-analysis.md), [decompiler](docs/decompile.md), [GPU quotes](docs/gpu-quote-library.md).
- The compiler: [speed of the compiler](docs/compiler-performance.md), [order of the blocks](docs/block-order.md), [code size](docs/native-memory.md), [tiering](docs/zero-stall-tiering.md), [what is still slow, ranked](docs/perf-ledger-ranked.md), [8-lane AVX-512](docs/avx512-native-simd8-jit.md).
- Benchmark reports: [whole blocks in Agave and Firedancer](docs/mainnet-full-validator-bench.md), [block production and 27 slots in a row](docs/validator-prod-bench.md), [one slot, VM only](docs/mainnet-block-bench.md), [GPU block megakernel](docs/rdna2-block-megakernel.md), [GPU batches and direct `gfx1031` code](docs/rdna2-gpu-bench.md).

---

## Whole programs, proved on models of x86-64 and ARMv8-A

These theorems are about the bytes the production emitters write, run from the C call to the return on Zellic's x86-64 model and on LNSym's ARMv8-A model, the latter extended as [listed below](#what-the-theorems-compare-with). If the interpreter halts, the native image returns with exactly the remaining compute units. The exit code agrees except that a syscall abort may report any nonzero status. The halt position agrees except on x86-64 when the guest runs out of compute units. Success also guarantees the same result in `r0`.

- **What a compile call answers, for any bytes.** [`registries_answer_x64` and `registries_answer_arm64`](Trjitt/ExportAnswers.lean) are about the function behind `trjitt_host_compile_with_registries`, with `Quick` or `Full`, any number of threads and any [layout hint](docs/block-order.md). Either the status is not 0 and there are no bytes, or the status is 0 and every return of the image is right: exit code, units, position and result, and after `ok` the final memory and the return data. The interface has these preconditions: a text under 64 MiB (2^23 slots), a call depth of at least 1, a call depth and a frame size below 2^31, no gaps between stack frames, and a host that lays out memory and answers system calls as the header says, in the same way each time. [`elf_x64` and `elf_arm64`](Trjitt/UnifiedCapstone.lean) say it of an ELF file, for one return. The theorems speak of runs that end; an sBPF program ends at the latest when its units are used up. `image_x64_policy_ends` and `image_arm64_policy_ends` are the statements about the image underneath, for hosts that may choose as well.
- **Transactions, with Solana's system calls.** [`Text.tx_runs` and `Text.tx_runs_arm64`](Trjitt/ExportsTransaction.lean) run the same images, of every version, on read-only data, stack, heap and an input buffer with contents, plus up to 2,048 mapped accounts, each read-only, writable or copy-on-write. They cover the built-in memory, log, SHA-256, return-data, sysvar and derived-address calls. Calls into other programs have theorems of their own, below. The host is constructed and not assumed, and it may keep image, context, native stack, regions and accounts anywhere in user space where they do not overlap (`TxPlacement.Wf`). `txPlacement` is such a placement for every transaction. The image may answer memory system calls itself, as both of our hosts let it, if the handler goes on as Solana's does wherever that one does not stop (`AnswersMem`); on x86-64, [`X64MemCall`](Trjitt/Backend/X64MemCall.lean) also specializes direct calls to the standard 4-, 5-, and 8-slot `memcpy`, `memmove`, `memset`, and `memcmp` wrappers to shared per-image routines that enforce the host gate, call-depth limit, and exact pre-syscall compute-unit accounting. The memory tables that emberdancer and the Agave adapters build are among those the theorems allow ([`HostRuns`](Trjitt/HostRuns.lean)); of accounts that a run makes longer, [see below](#what-is-open).
- **Final memory.** After `ok`, the theorems about transactions also say what the C caller finds in memory: the guest's final bytes in every region and every mapped account. An account that a store made private is read through the pointer the table holds after the run.
- **Programs that call programs.** [`cpi_image_x64` and `cpi_image_arm64`](Trjitt/CpiNative.lean) follow a program into the programs it calls, to any depth. The machine is the processor's with one more transition: a call is a run of the called program's image, and what the runtime reads at its end decides how the caller goes on. The result is what the reference interpreter computes when it runs the callees too ([`cpi`](Trjitt/CpiSem.lean)): exit code, units, halt position, result, and after `ok` every account and the return data. [`solana_x64` and `solana_arm64`](Trjitt/CpiSolana.lean) are the instances for `sol_invoke_signed` with Solana's rights, seeds, reentrancy rule, charges and account layout. [`call_x64` and `call_arm64`](Trjitt/CpiWitness.lean) are a caller and a callee with nothing left to assume. What the runtime does between two programs is specified in Lean. Each program has an address space of its own in these theorems. [`SharedSpaceCpi`](Trjitt/SharedSpaceCpi.lean) puts caller and callee into one, given the addresses that the callee's code writes to.
- **Accounts that open when they are read.** A host can show an account as empty until the program first reads it, and so learn what was read. [`image_x64_skew_lazy_ends` and `image_arm64_skew_lazy_ends`](Trjitt/ExportsProved.lean) say that a whole image still gives the interpreter's answer. For a host constructed in Lean, `image_x64_skew_lazy_touched` and its ARM64 twin add that every account that a successful run read was opened, and `…_unused_independent` that the bytes of an account it did not use have no influence.
- **Every unoptimized program.** [`lifted_universal_tx_run_mem`](Trjitt/Backend/X64LiftedRun.lean) evaluates no check at all, for every version and every entry the verifier accepts. v1 and v2 programs may move `r10` out of the stack and make system calls there. A program that loops is worked out in [`spin_loop_run`](Trjitt/Backend/X64LoopWitness.lean).
- **Nothing left to assume, for a small program.** [`windowed_run`](Trjitt/Backend/X64WindowWitness.lean) takes a seven-slot program and proves its image right for every meter and every register value; the kernel evaluates the compiler. [`pair_run`](Trjitt/Backend/X64PairWitness.lean) follows an optimized program that stores two words into a copy-on-write account, up to the caller who finds them there.

### No block is checked at compile time

The planner makes only what the simulation proofs cover. `covered_of_planned` ([x86-64](Trjitt/Backend/X64PlannedCover.lean), [ARM64](Trjitt/Backend/Arm64PlannedCover.lean)) says so of the programs in the contract, with their blocks laid out in any order, so the compilers look at no block to decide whether the proof applies.

ARM64 leaves out one case, and [`compileArm64Target`](Trjitt/Backend/Arm64Cover.lean) tests for it: a branch that does not reach its target. Then the compiler gives no image, the call returns `-7`, and the host has to interpret the program. In 388 mainnet programs, `Quick` or `Full`, every branch reaches, in images of up to 23 MB; texts of 10 MiB made for the purpose are refused. A comparison of two public keys that `Full` fused into one operation was a second case until December 2026. It is now proved like every other operation, on its fast path and on its cold ones, and [`tests/arm64_pubkey.c`](tests/arm64_pubkey.c) runs it natively against the interpreter.

The theorems about images and transactions hold for every image the compiler gives, the one of the fallback included. Programs with `callx` are included on both targets.

### What the proofs caught

Each of these was a real defect in shipped code generation. The proofs found the first eight and the last two; the comparison of public keys on ARM64 was found in review of the same code. Each was fixed with a regression test or theorem. The [paper](docs/paper/main.pdf) lists four more, found in the code and models beside the compiler.

| Defect | Target | Fix |
| :--- | :--- | :---: |
| `or64 r1, 0; jeq r1, 0` skipped its compare and branched on stale flags | x86-64 | `c0e65db` |
| A copy-on-write store inside a guarded slice moved the account while a window register still held the old address | both, in the shared planner | `8c83ca2` |
| Two equal public keys could compare unequal when one crossed a region boundary (`Full`) | x86-64 | `a1f6210` |
| A trap in a block charging more than 65,535 units refunded only 16 bits of it | x86-64 | `ba3f6b9` |
| Macro fusion could swallow a branch target in a program without `callx` | both | `ba3f6b9` |
| An underfunded block that took the cheaper `csel` path reported out-of-compute with units left | ARM64 | `2091496` |
| Faults in the native cold replay skipped `halt_pc` and could jump to an unrelated address in images over 1 MiB | ARM64 | `2091496` |
| A block longer than a branch reaches was compiled with its branches cut short: it ignored its meter and its faults. Found when the premise about branches was tried out | ARM64 | `e0fee5c` |
| The replay of a fused comparison of two public keys lost the branch behind it and overwrote temporaries. No program ran this code: one with such a comparison was compiled without the optimizer | ARM64 | `c37bfea` |
| A call into the second slot of an `lddw` cut its block in half: `executionOverrun` for a program that returns `ok` | both | `9600b15`, `9222cee` |
| Unchecked `r10` accesses could leave the guest stack in v1/v2 programs that move `r10` themselves | both | `e2fef64` |

---

## How fast it is

Every ratio names its baseline. Where another engine is faster, it is in the table. The compiler changes every day and these measurements do not, so each says when it was taken. On ARM64 only the two presets were timed, [against each other](docs/block-order.md); no other engine was.

### Inside Agave and Firedancer

Measured on 20 December 2026. The x86-64 fixes of 22 December [above](#what-the-proofs-caught) are not in these figures, and some of them add checks to running code.

- **Consensus.** 17 mainnet blocks (slot `482,653,434` and slots `482,658,242..482,658,257`) replay to their bank hashes in Firedancer with all four x86-64 presets. The serialized block effects equal those of Firedancer's interpreter byte for byte, and `9,791 / 9,791` transactions agree with Agave on status and compute units. [Report](docs/mainnet-full-validator-bench.md).
- **One warm block** (slot `482,653,434`, 557 transactions, one Zen 5 core at `4.000 GHz`). In Agave execution goes from `124.66 ms` to `67.91 ms` with `full` (`1.84×`), or to `82.09 ms` with `lazy`, which holds `9.38 MB` of code where Agave holds `236.49 MB`. In Firedancer `quick` takes the time in the VM from `100.00 ms` to `38.36 ms` (`2.61×`) and the block from `155.85 ms` to `93.79 ms` (`1.66×`).
- **Block production** (20 synthetic blocks of 48 M compute units, 1,000 transactions each that do not conflict). On 8 workers Firedancer goes from `69,279` to `177,493` transactions per second with `quick` (`2.56×`), Agave from `79,148` to `153,937` with `full` (`1.94×`). These transactions compute a lot. On a stream of token payments the best preset gains 6% in Agave and 4% in Firedancer on 8 workers, and `quick` in Firedancer is slower than the interpreter (`268,005` against `294,614` per second). [Report, both streams](docs/validator-prod-bench.md).
- **27 mainnet slots in a row, compiling on arrival**, one core. With `lazy` no slot takes 400 ms, and the process holds `617.7 MiB` against Agave's `1,323.0 MiB`. The lowest total in that run belongs to `lean-svm-jit`'s lazy mode (`1,339 ms`, against `2,219 ms` for `trjitt lazy` and `2,664 ms` for Agave). The eager presets compile too slowly to be used cold on one core.
- **What the compiler costs.** Since these runs compiling has become cheaper. On the program of Raydium CPMM (84,997 slots), one thread, second compile in the process, `quick` retired 7,321 instructions per slot before `f304c3b` and 3,309 at `642c77a`, both of 28 December 2026. The first call in a process takes 6 ms instead of 46 (`7e6e01e`). These are counts and one start-up time. The compile times in the tables below have not been measured again.
- **Cold catch-up.** Over 16 slots with an empty cache the stock engines were faster than every preset: compiling cost more than it saved. [Report](docs/mainnet-full-validator-bench.md).
- **Deploying a program and running it once** (`jupiter_v6.so`, 2.89 MB, LiteSVM `0.18.3`): `6.50 ms` with `lazy`, `9.99 ms` in stock Agave.

### The virtual machine alone

All 2,960 calls of slot `482,653,434`, 106 programs, warm, one Zen 5 core, `trjitt` at `dc1e982` (20 December 2026). `quick` retires `282.8 M` instructions, against `894.3 M` for Agave's compiler, `682.6 M` for Firedancer's interpreter and `329.1 M` for `lean-svm-jit`. In time it is `2.04×` as fast as Agave's compiler, `2.37×` as fast as Firedancer's interpreter and `1.17×` as fast as `lean-svm-jit`. At `453871c`, two days later, it was `2.03×` as fast as Agave's compiler on five venues of the same slot ([below](#five-defi-venues-simulation-and-gpu-quotes)). [Report](docs/mainnet-block-bench.md), [table](#4-one-slot-vm-only-with-hardware-counters).

### In emberdancer

[emberdancer](https://github.com/emberian/emberdancer) is a fork of Firedancer's validator with `trjitt` inside its sandbox. On 22 December 2026 (`2838408`) it replayed 200 consecutive mainnet slots in `3.38 s` on 8 execution tiles with `trjitt`'s code, against `10.94 s` for upstream Firedancer on as many (`3.2×`) and `28.41 s` for upstream on one tile. With synthesized traces it took `2.35 s` (`4.7×`, and `12.1×` against the one tile), but those traces had only been compared with executions and not proved. Proof became the condition for using one a day later (`f5e8d1e`), and the replay has not been timed since. In both rows the programs had been compiled in an earlier replay of the same slots, three more cores served the compiler's tiles, and the token programs ran in hand-written C. With nothing compiled beforehand it took `4.31 s`. Every run reproduces all 200 signed bank hashes. On one contested PumpSwap pool its split execution makes `282,000` swaps per second on 8 cores and native code `23,400` on one core in order, in a benchmark harness and not in the validator, which has no split execution; upstream executes `4,870` and does not gain from more cores.

### In the block race

Bastian Milan's [block race](https://github.com/BastianMIllan/rattlesnake/tree/main/research/block-race) replays 128 consecutive mainnet blocks on one core and checks every bank hash. His own engine, Fang, won it. We repeated it on a Zen 5 core on 23 and 24 December 2026, in series with different versions. The machine is not equally fast in all of them (Fang, the same binary, took `1,626 ms` in the first and `1,707 ms` in the last), so compare milliseconds within a series only.

| | Transactions | Inside programs |
| :--- | ---: | ---: |
| *First series: compilers inside Agave, `trjitt` `d3955df`* | | |
| Agave `4.5.1` | `7,456 ms` | `5,210 ms` |
| Agave with `trjitt quick` | `4,751 ms` | `2,633 ms` |
| Agave with `trjitt quick` and our host patch | `4,547 ms` | `2,502 ms` |
| Agave with Fang's compiler, as raced | `4,043 ms` | `2,046 ms` |
| Fang, the whole engine, as raced | `1,626 ms` | `978 ms` |
| *Last series: whole engines with the learned block order, `trjitt` `a79c341`, emberdancer `483c194`* | | |
| Fang, as raced | `1,707 ms` | `1,026 ms` |
| emberdancer, window replayed once before the clock | `1,751 ms` | `1,281 ms` |
| the same, with only the token code proved in Lean | `1,796 ms` | `1,341 ms` |
| the same, first replay of the window | `1,786 ms` | `1,312 ms` |

The race lets emberdancer replay the window once before the clock starts. Agave and Fang do not get that. With this warm-up the two are about level: Fang was ahead in 6 of 10 rounds, and in a series the day before emberdancer was ahead in 8. On a first replay Fang is faster, `1.06×` here, in every round. Inside programs Fang is `1.24×` as fast. As a compiler inside Agave, Fang's was 11% faster than `trjitt`'s at `d3955df`; `trjitt` with its later changes has not been raced there.

Compiling is before the clock for everybody, and it is where `trjitt` pays: for the programs of this window, on three cores, it took 17 s with `quick` and 30 s with `full`, Fang 3.5 s and Agave 1.2 s. The window is 51 s of chain time. The block order is learned before the clock too, from the 64 blocks before the window, as Fang's two learned files are. Where the table does not say otherwise, emberdancer ran the usual token instructions in C written by hand (`EMBERDANCER_TOKEN_FASTPATH=1`), not only the transfers proved in Lean that its validator runs with `token_cpi_fastpath = true`. [All rows, intervals and limits](docs/running-block-race.md#results-on-the-blocks-of-the-race), and [the first race](EXTERNAL_COLLABORATORS.md#5-contributors-external-benchmarks--acknowledgments).

<!-- RACE-2026-12-28: a repeat over a whole hour of mainnet (16,367 blocks), 2,048 warm blocks and one contested block has been run as practice. Its figures go here if ember agrees to publish them. -->

### Five DeFi venues, simulation and GPU quotes

- **Execution.** Pump.fun, PumpSwap, a proprietary AMM, Meteora, and Raydium CLMM with Orca Whirlpool make up `83.1%` of the compute units of slot `482,653,434`. At `453871c` (22 December 2026) `quick` runs their `2,407` calls in `39.30 ms` on one core, `2.03×` as fast as Agave's compiler (`79.70 ms`) and `2.47×` as fast as Firedancer's interpreter (`97.11 ms`). [Report](docs/mainnet-defi-5venue.md).
- **Simulation.** The [engine](docs/provider-simulation-engine.md) reproduces `262 / 262` transactions of five venues in one slot, all of which had succeeded on chain, compute units and every account included. It lacks a dozen system calls (`sol_secp256k1_recover`, Poseidon and `alt_bn128` among them), most builtin programs, and four of the nonce instructions; a transaction that needs one ends in `TRJITT_SIM_ERR_ENGINE`, which is not an outcome, and [the list](docs/provider-simulation-engine.md#where-it-loses-and-limits) is in its page. On one thread it is `2.7×` to `6.9×` as fast as stock LiteSVM `0.18.3`, which reproduces `258`. With 100 programs and 100,000 accounts the first quote on a new slot is ready after `0.56 ms`.
- **GPU quotes.** [`libtrjitt_gpu_quote`](docs/gpu-quote-library.md) runs 16,384 variations of a call per batch, calls between programs included. Host to host on a Radeon RX 6750 XT, every receipt checked:

  | Call | Quotes per second |
  | :--- | ---: |
  | PumpSwap swap, 7 inner calls | `1.78 M` |
  | Whirlpool swap with a Token-2022 fee, 3 inner calls | `2.01 M` |
  | Whirlpool swap, 2 inner calls | `2.29 M` |
  | Pump.fun buy, 2 inner calls | `3.26 M` |
  | Raydium CPMM, search for a derived address | `3.84 M` |

  An NVIDIA GeForce RTX 3080 returned bit-identical receipts for all `108,224` calls replayed on it.

---

## Specializing DeFi: four methods, and how they fit together

Compiling a program well still executes all of it. Most of what a swap executes is the same from one transaction to the next: parsing accounts, checking owners, deriving addresses. Four parts of this repository exploit that. They differ in what they specialize to, how long the result stays good, and how much of them is proved.

| Method | What it makes | How long it is good | What Lean proves | What is not proved |
| :--- | :--- | :--- | :--- | :--- |
| Split execution (`sim/pool_fission*`) | One batch of transactions on a contended account, in three phases | That batch | The three-phase method, as a model: same outcomes as in order (`split_fission_batch_sound`); that a program's function it divides natively for does divide (`intrinsicAt_sound`) | The C engine, which is tested against execution in order |
| Synthesized traces (`TrjittPathStore`) | Straight code for one way through a whole transaction | Any later block, any user, any accounts of the same form, while its guards hold | Every single trace, before it may run (`certifyFissionTape_sound`), and its machine code (`x64_paths_run`, `arm64_paths_run`) | The store's comparison of forms, the runtime's checks around programs, the C that sets up a run and stores its results |
| Merged trace graphs (`Trjitt/Decompile/Kind*`) | One graph for all seen ways through a kind of call, with loops, joins, shared functions, calls into other programs and mid-execution handover leaves | As above; an unseen branch either misses (with rollback) or hands over monotonically to the base image at a clean cut-point | Graph and code are right by construction with zero second-pass checker (`KindSynth.synthesize`, `build_answers`, `synthesized_sound`, `script_lies`); a miss can be taken back (`undo_sound`), what it clears is enough (`kept_kind_clean`), and a clean cut-point hands over without rollback (`KindHandover`, `SkewSpan.stitchSkew`) | The C that sets up a run, copies accounts and puts them back (`ffi/kind_run.h`). Off unless a host asks for it, and neither Agave's adapters nor emberdancer do |
| Partial evaluation (`SlotSpecialize`) | A program without the parts that this slot's data rule out, over flat input or direct-mapped `extRegions` | One slot, one form of call | The residual program and snapshot resumption replace the original (`specializeProg_sound`, `specializeProg_ext_sound`, `snapshotResume_sound`) | That a call matches the template, which the host has to check |

**Split execution** is for many transactions that write one account in one batch. Phase 1 runs in parallel and works out, for each kind of transaction, how its outcome depends on the contended bytes. Phase 2 replays only that dependence, in order. Phase 3 writes the results, in parallel. On a batch of `65,536` PumpSwap swaps on one pool, made from two captured transactions with a user of its own and another amount for each, the serial part takes about 60 ns per swap instead of 85 µs. The second such batch on one engine runs at `859,616` swaps per second on 16 virtual CPUs, `74×` execution in order on one of them. Nothing in the engine names a program.

**Dynamic trace synthesis** is for transactions that come back block after block, a few at a time. One of them is executed and recorded, and what was recorded becomes straight code for that way through the transaction: a *synthesized trace*. The C interface stores them in a `TrjittPathStore`, and its names (`trjitt_path_*`) still say path. The recorder is C and is not trusted. What it records goes to a checker written and proved in Lean, which follows the whole transaction on the trace's own values, through calls between programs, return data, derived addresses, `sol_sha256`, sysvars and logs. A trace that is not proved is not used. A market maker's quote update of `98,102` compute units then takes `1.6 µs`.

A trace recorded from one user's swap holds for another's. It derives program addresses itself when it runs, holds for every compute unit limit it fits in, and is looked up in a normal form that does not depend on the order of accounts, ComputeBudget instructions, lookup tables, or host-applied durable nonces (`TRJITT_SIM_HOST_NONCE`). Hosts that keep accounts read-only until a hit can run a zero-copy pre-guard prologue through `trjitt_path_run_write` and materialize writable copies only after every guard holds. Of `510` runs of captured mainnet transactions by other wallets `478` were on a trace, without a difference from execution in full; before these changes none was. Not covered are transactions that create, resize or close accounts. The traces of one structure are joined into a tree, so that what they have in common runs once. In the block race 0 to 5 of `28,868` transactions ran on a proved trace, so there they gained nothing ([why, as far as we know](docs/running-block-race.md#results-on-the-blocks-of-the-race)). That was before a trace held for other users.

**Merged trace graphs** answer the weakness of single traces: programs with loops scatter over too many of them. A graph follows values through registers, stack, heap and accounts, and joins where traces meet. A function that several places call is in it once, and indirect calls and system calls are covered; `builtin_obeys` proves that the built-in system calls read and write no more than the check assumes. A graph runs as an sBPF program of its own. [`KindSynth.synthesize`](Trjitt/Decompile/KindSynth.lean) constructs `Synth P L S` with its proof (`Synth.sound` / `synthesized_sound`) directly from untrusted advice, with no second-pass checker. If the code gives up on a miss, every account is put back from a journal (`undo_sound`) or, where the graph crosses calls into other programs, from a copy. At a clean cut-point (empty call stack, no stale stores), [`KindHandover`](Trjitt/Decompile/KindHandover.lean) and [`SkewSpan.stitchSkew`](Trjitt/SkewSpan.lean) extend merged trace graphs with verified mid-execution handover leaves (`HTree.handover`, `FollowsH.sound`, `handover_packed_resume_sound`, `handover_journal_commit_sound`): instead of rolling back and restarting from `pc = 0`, an unvisited cold branch commits the verified prefix in place and resumes monotonically in the compiled base image.

A host turns them on with `trjitt_host_enable_kinds`. `trjitt_host_exec` then records runs, builds the graphs beside them, and uses those that beat the program's own code by 3%. Do not expect much yet. Over 37 recorded mainnet programs, 54 of 60 runs that the graphs had not seen were hits, none wrong, and those that hit took 9% fewer machine instructions than the programs' own code. Small Anchor programs gain most, the largest least. No validator has been timed with them.

`trjitt_keep_run` does the same for one run of one program that calls no other: it returns a proved synthesized trace as sBPF for the proved compiler, and `kept_sound` covers that code. No host of ours uses it.

**Partial evaluation** works on the program instead of its runs. Given a slot's data and a mark on every byte that varies per call, it removes what cannot be reached: `98.8%` of SPL Token's reachable slots for a transfer, `96.8%` of Token-2022's for a transfer with a fee. Fewer reachable instructions are not less time: the pruned program runs as fast as the original, and what helps is starting behind the common prefix. Through `trjitt_host_specialize_slot` it sees the slot's sysvars and computes derived addresses, and the prefix may hold system calls; `trjitt_host_specialize_slot_ext` (`SlotEnv.matches_ofExtRegions`, `specializeProg_ext_sound`, `snapshotResume_sound`) generalizes specialization and snapshot resumption directly over non-contiguous direct-mapped `extRegions`, preserving 10 KiB growth-gap faults and per-subregion permissions without flattening accounts into the input buffer. On recorded calls a Raydium CPMM swap goes from `18.6` to `7.2 µs`, a Pump buy from `28.6` to `17.9 µs`, a Meteora DLMM swap from `29.9` to `26.0 µs`. Whirlpool gains 4%, Raydium CLMM and Meteora DAMM v2 nothing. These times are for the same wallet making the same trade again, inside the program only, on a busy machine. Specializing one swap takes seconds.

Details: [split execution and synthesized traces](docs/symbolic-pool-fission.md), [partial evaluation](docs/per-slot-partial-evaluation.md).

---

## How the compiler works

```text
  sBPF v0..v3 (ELF or text)
        │  load and relocate (ElfReloc, LegacyRegistry), verify (Sbpf.verifyProgramWithConfig)
        ▼
  PackedIr: 16 bytes per instruction, no boxed objects
        │  Quick: single-pass linear frame and dual-window lowering (runQuickFrameWinAcc)
        │  Full:  4-way forward RPO (copies, origins, spills, redundant stores), frame/window
        │         lowering, dominator window hoisting, dead code, 19 fused idioms
        │  (also standalone proved passes: RodataFold compile-time .rodata load folding)
        ▼
  MachPlan: which registers and window checks each block uses, and the order of the blocks
        │
        ├──► x86-64   windows and spills kept in vector registers; shared memory-wrapper routines (X64MemCall)
        ├──► ARMv8-A  paired loads and stores, compare-and-branch, W^X pages with cache maintenance
        └──► other generators: Lazy and Compact (x86-64), RDNA 2, and an experiment: 8-lane AVX-512
```

**Written in Lean, run as C.** Lean compiles the compiler to C, and the theorems are about that same Lean program. Lean code can be fast if it updates flat arrays in place, and slow when it allocates. Every hot pass works on unboxed 64-bit words, and [scripts/check_lean_perf.py](scripts/check_lean_perf.py) looks through the generated C for allocations that crept back.

**Memory checks.** Most of the cost of sBPF is checking addresses. The planner checks a range once at the start of a slice of accesses and keeps the translated pointer. On x86-64 up to six more pointers wait in `xmm7` to `xmm12`, and `xmm13` to `xmm15` mirror stack slots that are read again soon. An access to an account outside the current window tries the entry last seen for its 8 KiB page before it searches the region table.

**Compute units** are charged once per block. A block that may not be affordable, or that faults, is replayed one instruction at a time, so the remaining units are exact.

**Threads.** The library sizes itself by the CPUs it may use (`TRJITT_THREADS` overrides). Large programs are planned in parallel, and batches of programs are compiled in parallel. For `Quick` and `Full` the bytes are proved to be those of one thread (`imageFor_eq`, `compileBatch_ordered`).

### Five presets on x86-64

Choose per program (`lean_svm_jit_compile_program_with_mode`, `TrjittHostConfig.flags`) or for the process (`TRJITT_OPT_PRESET`). Code sizes are for the 106 programs of slot `482,653,434`.

| Preset | What it does up front | Native code | When to use it |
| :--- | :--- | :---: | :--- |
| `full` (default) | All passes | `248.34 MB` | Few hot programs, compiled long before use |
| `quick` | One optimizer pass | `187.02 MB` | Warm caches; about as fast as `full` on mixed mainnet blocks |
| `compact` | Linear emission with shared helpers | `92.99 MB` | Eager compilation with less memory |
| `lazy` | One scan of the text; compiles regions of up to 24 blocks when they first run | `0 B`, then `8.30–9.36 MB` | Programs that arrive during a slot |
| `tiered` | Starts as `lazy`; `quick` after `TRJITT_TIER1_CALLS` (2) calls and `full` after `TRJITT_TIER2_CALLS` (64), in the background | grows with use | Long-lived hosts |

The theorems above are about `quick` and `full`. ARM64 has these two; `lazy` and `compact` fall back to `full` there.

### GPU code

Three generators for RDNA 2 (`gfx1031`), measured on a Radeon RX 6750 XT:

1. **Batches of one program** ([docs/rdna2-gpu-bench.md](docs/rdna2-gpu-bench.md)). All lanes of a wave run the smallest program counter among them, and a proof shows that each lane follows its own execution (`Trjitt/Gpu/SimtMasked.lean`).
2. **sBPF straight to machine code** ([`Rdna2Emit.lean`](Trjitt/Gpu/Rdna2Emit.lean)), for programs of sBPF v3 without loops. No shader compiler is involved. `compileSbpfToRdna2_sound` is about a model of the chip with its asynchronous memory counters. All `985` instructions it emits for the test programs decode in `llvm-mc-19` as intended, and `2,621,440` lanes ran without a mismatch.
3. **Whole blocks** ([docs/rdna2-block-megakernel.md](docs/rdna2-block-megakernel.md)). One submission runs a block of dependent transactions, with ordering by account, inner calls, rollback and the search for derived addresses in the shader. It runs GLSL kernels and an interpreter specialized to the benchmark's programs, not arbitrary ELF files. A block of 1,000 swaps with 48 M compute units takes `8.05 ms`.

### Decompiler and program proofs

[`Trjitt/Decompile`](docs/decompile.md) lifts whole ELF files (`16,338` blocks of the deployed Token-2022) and proves statements about deployed bytecode. For mainnet's SPL Token there is a theorem for every path of `Transfer` and `TransferChecked`, success and each error. For Token-2022, `Token2022FullSpec.lean` proves a transfer with a fee from the entry of the program on, for every amount and every rate up to 10,000 basis points, on one layout of the accounts. For other layouts there is a theorem about the scan over account extensions, for any number of them.

---

## Benchmark tables

### 1. One warm mainnet block in Agave and Firedancer

Slot `482,653,434`: `557` signed transactions (`456` succeed, `101` fail), `30,752,086` charged compute units, `2,960` VM calls, on an isolated Zen 5 core at `4.000 GHz` (`Ryzen AI 9 HX PRO 370`, Linux `7.0.0-48`). Method and scripts: [docs/mainnet-full-validator-bench.md](docs/mainnet-full-validator-bench.md) (`scripts/solcap-block-bench/`).

| Validator Runtime | Engine | Full-Block Warm Median (ms) | In-Block Runtime / VM Time (ms) | Speedup vs. Stock | Active Native Code (MB) | Parity Check |
| :--- | :--- | :---: | :---: | :---: | :---: | :--- |
| Agave `4.3.2` (`LiteSVM 0.18.3`) | Stock Agave JIT | `124.66` | `124.66` (block exec) | `1.00×` | `236.49` | Baseline |
| Agave `4.3.2` (`LiteSVM 0.18.3`) | `trjitt full` | `67.91` | `67.91` | `1.84×` | `248.35` | Exact tx + account digest |
| Agave `4.3.2` (`LiteSVM 0.18.3`) | `trjitt quick` | `69.50` | `69.50` | `1.79×` | `187.03` | Exact tx + account digest |
| Agave `4.3.2` (`LiteSVM 0.18.3`) | `trjitt compact` | `76.73` | `76.73` | `1.62×` | `93.01` | Exact tx + account digest |
| Agave `4.3.2` (`LiteSVM 0.18.3`) | `trjitt lazy` | `82.09` | `82.09` | `1.52×` | `9.38` (`25.2×` smaller) | Exact tx + account digest |
| Firedancer `c1c84d9` (`sol_compat`) | Stock `fd_vm` C | `226.25` (API) | `155.85` (block) / `100.00` (VM) | `1.00×` | `0.00` (interp) | 17/17 Alpenglow bank hashes |
| Firedancer `c1c84d9` (`sol_compat`) | `trjitt quick` | `164.34` (API) | `93.79` (`1.66×`) / `38.36` (`2.61×` VM) | `1.38×` API / `2.61×` VM | `187.02` | Byte-identical `BlockEffects` |
| Firedancer `c1c84d9` (`sol_compat`) | `trjitt full` | `166.31` (API) | `95.91` (`1.62×`) / `39.94` (`2.50×` VM) | `1.36×` API / `2.50×` VM | `248.34` | Byte-identical `BlockEffects` |
| Firedancer `c1c84d9` (`sol_compat`) | `trjitt compact` | `174.24` (API) | `104.26` (`1.49×`) / `48.70` (`2.05×` VM) | `1.30×` API / `2.05×` VM | `93.00` | Byte-identical `BlockEffects` |
| Firedancer `c1c84d9` (`sol_compat`) | `trjitt lazy` | `177.21` (API) | `106.89` (`1.46×`) / `51.29` (`1.95×` VM) | `1.28×` API / `1.95×` VM | `9.37` | Byte-identical `BlockEffects` |

### 2. Block production: 20 blocks of 48 M compute units

`20 × 1,000` transactions, `959.2 M` compute units, each a swap with a derived address and a Token-2022 fee transfer; no two transactions of a block conflict. All rows end in the same state of 576 accounts (SHA-256 `c0744ae486257ec06f0cbe6e3abf42091d43d9b971564a01420052ba2a2f2097`). Method, and a payment workload: [docs/validator-prod-bench.md](docs/validator-prod-bench.md), [docs/rdna2-block-megakernel.md](docs/rdna2-block-megakernel.md).

| Execution Engine & Hardware | Workers | 20-Block Wall (ms) | Block `p50` (ms) | Block `p95` (ms) | Sustained TPS | vs. Stock Runtime |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: |
| Agave `TransactionBatchProcessor` (Stock JIT) | `1T` (`4.0 GHz` Zen 5) | `1,260.06` | `62.98` | `63.19` | `15,872` | `1.00×` |
| Agave `TransactionBatchProcessor` + `trjitt full` (`quick`) | `1T` (`4.0 GHz` Zen 5) | `612.09` (`617.25`) | `30.58` | `30.77` | `32,675` (`32,402`) | `2.06×` |
| Firedancer `fd_runtime` (Stock `fd_vm` C) | `1T` (`4.0 GHz` Zen 5) | `1,373.86` | `68.84` | `69.36` | `14,558` | `1.00×` |
| Firedancer `fd_runtime` + `trjitt quick` (`compact`) | `1T` (`4.0 GHz` Zen 5) | `408.58` (`539.51`) | `20.38` | `21.57` | `48,950` (`37,071`) | `3.36×` (`2.55×`) |
| Agave `TransactionBatchProcessor` (Stock JIT) | `8T` (`CPUs 4–11`) | `252.69` | `11.32` | `18.55` | `79,148` | `1.00×` |
| Agave `TransactionBatchProcessor` + `trjitt full` (`quick`) | `8T` (`CPUs 4–11`) | `129.92` (`134.26`) | `6.29` | `7.70` | `153,937` (`148,964`) | `1.94×` (`1.88×`) |
| Firedancer `fd_runtime` (Stock `fd_vm` C) | `8T` (`CPUs 4–11`) | `288.69` | `14.53` | `17.61` | `69,279` | `1.00×` |
| Firedancer `fd_runtime` + `trjitt quick` (`compact`) | `8T` (`CPUs 4–11`) | `112.68` (`133.01`) | `6.07` | `6.54` | `177,493` (`150,360`) | `2.56×` (`2.17×`) |
| RDNA 2 RX 6750 XT GPU Megakernel (DMA / BAR)¹ | `40 CUs` (`120 × Wave32`) | `179.70` / `182.86` | `8.60` / `8.41` | `11.08` / `11.48` | `111,299` / `109,376` (`5.34 GCU/s`) | `1.61×` vs. C ref (`8.05 ms` 1-blk) |

¹ The GPU row is not the same work. It runs GLSL kernels written for this workload, and an interpreter for the router, on decoded records (`1.36 MiB` of video memory). The CPU rows run the unmodified ELF files inside the runtimes' own transaction processing.

### 3. 27 mainnet slots in a row, compiling on arrival

Slots `482,658,242..482,658,268`: `16,539` transactions, `55,841` VM calls, `474.93 M` compute units, `369` programs. A persistent cache compiles each program when it first appears. Times add compiling and executing. [Report](docs/validator-prod-bench.md).

| Engine | Config | Cold Slot 1 (ms) | Slots 2..27 `p50` (ms) | Slots `≥ 400 ms` | Σ Compile (ms) | Σ Pure Exec (ms) | Σ Total (ms) | Active Code (MB) | Retained RSS (MiB) |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| `TrjittLazy` | `1T` (`4.0 GHz`) | `348.68` | `62.55` | `0 / 27` | `377.35` | `1,841.79` | `2,219.14` | `40.51` | `617.68` |
| Stock Agave JIT | `1T` (`4.0 GHz`) | `434.58` | `77.31` | `1 / 27` | `1,187.38` | `1,476.30` | `2,663.68` | `749.95` | `1,323.00` |
| `LeanJit` (eager) | `1T` (`4.0 GHz`) | `437.08` | `49.71` | `1 / 27` | `1,248.66` | `740.02` | `1,988.68` | `356.13` | `1,043.68` |
| `LeanLazy` (lazy) | `1T` (`4.0 GHz`) | `190.74` | `40.05` | `0 / 27` | `369.56` | `969.66` | `1,339.21` | `46.71` | `720.36` |
| Firedancer `fd_vm` C | `1T` (`4.0 GHz`) | `88.92` | `49.96` | `0 / 27` | `172.93` | `1,454.57` | `1,627.50` | `0.00` | `301.28` |
| `TrjittQuick` | `1T` (`4.0 GHz`) | `6,473.94` | `360.09` | `12 / 27` | `19,382.39` | `604.48` (`2.44×` Agave) | `19,986.87` | `601.12` | `843.91` |
| `TrjittFull` | `1T` (`4.0 GHz`) | `12,168.71` | `693.53` | `19 / 27` | `36,275.40` | `617.58` (`2.39×` Agave) | `36,892.98` | `796.58` | `1,049.23` |
| `TrjittLazy` (auto-MT) | `16T` (`CPUs 4–11,16–23`) | `335.71` | `78.63` | `0 / 27` | `189.33` | `2,484.14` | `2,673.47` | `40.51` | `684.11` |
| `TrjittCompact` (auto-MT) | `16T` (`CPUs 4–11,16–23`) | `332.68` | `100.77` | `0 / 27` | `2,078.72` | `1,032.08` | `3,110.80` | `297.19` | `1,105.34` |
| Stock Agave JIT | `16T` (`CPUs 4–11,16–23`) | `530.00` | `103.96` | `1 / 27` | `1,449.01` | `1,996.14` | `3,445.15` | `748.12` | `1,321.16` |

### 4. One slot, VM only, with hardware counters

Slot `482,653,434`, 106 programs, warm, one Zen 5 core at `4.000 GHz` ([docs/mainnet-block-bench.md](docs/mainnet-block-bench.md)). Code size and compile time are from a later version, on 16 cores unless a cell says `1T` ([docs/native-memory.md](docs/native-memory.md)).

| Engine | Zen 5 `4.0 GHz` Warm Median | Retired Instructions / Block | Cycles / CU | Branch Misses | Active Native Code | 16-Core Batch Compile (`106` ELFs) |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: |
| `trjitt quick` | `49.22 ms` (`28.90 ms` i9-12900) | `282,765,230` (`9.22 / CU`) | `6.44` | `285,584` | `187.02 MB` | `1,259.6 ms` (`5.19×` vs. `1T`) |
| `trjitt full` | `51.61 ms` (`29.40 ms` i9-12900) | `297,363,663` (`9.70 / CU`) | `6.76` | `321,939` | `248.34 MB` | `1,961.8 ms` (`5.57×` vs. `1T`) |
| `trjitt compact` | — (`39.08 ms` i9-12900) | — | — | — | `92.99 MB` | `274.6–336.1 ms` (`6.18×` vs. `1T`) |
| `trjitt lazy` | — (`38.59 ms` i9-12900) | — | — | — | `9.36 MB` | `28.5–65.7 ms` (`0 B` upfront) |
| `lean-svm-jit` (lazy / eager) | `57.52 ms` / `59.01 ms` | `329.09M` / `330.12M` | `7.53` / `7.73` | `777.9k` / `799.2k` | `10.77 MB` / `110.99 MB` | `114.6 ms` / `388.7 ms` (`1T`) |
| Stock Agave x86-64 JIT | `100.60 ms` | `894,281,854` (`29.16 / CU`) | `13.18` | `1,675,819` | `235.81 MB` | `373.6 ms` (`1T`) |
| Firedancer `fd_vm` C | `116.53 ms` | `682,596,187` (`22.26 / CU`) | `15.27` | `5,942,101` | `0 MB` (interp) | `51.4 ms` (`1T` verify) |
| Agave Rust Interpreter | `191.25 ms` | `2,329,413,671` (`75.97 / CU`) | `25.07` | `7,408,248` | `0 MB` (interp) | — |
| *Same-slot profiled `Clang -O3` oracle* | *`43.76 ms`* | *`208,327,334` (`6.79 / CU`)* | *`5.72`* | *`350,442`* | *`16.33 MB` (profiled paths)* | *(offline)* |

---

## Proofs and their limits

### The audit

[`Trjitt/EnvAudit.lean`](Trjitt/EnvAudit.lean) loads the compiled library and looks at every declaration in it, private helpers and generated lemmas included, so nothing depends on somebody remembering a tag. The audit of the complete build at `642c77a` (28 December 2026) covered `1,229` modules and `218,944` declarations, among them `144,679` theorems, with `0` P0 findings and `0` warnings. The audit checks that

1. every declaration depends on `propext`, `Classical.choice` and `Quot.sound` at most (`axiom.illegal`);
2. no theorem speaks of a `partial` function or an opaque loop, about which nothing could be proved (`proof.opaque_loop_in_spec`);
3. no result has a premise that is the constant `False`, repeats the conclusion, or is not used (`spec.vacuous_trivial`, `spec.unused`). Results are the public theorems called `*_sound`, `*_spec` or `*_e2e`, every theorem behind an axiom gate, and every theorem that this README or [the paper](docs/paper/main.pdf) names: `10,384` of the `144,679` theorems, with no findings;
4. it lists type classes that nobody has instantiated (`spec.uninhabited_class`).

It does not show that the premises of a theorem hold together somewhere. For that there are witnesses: `txPlacement` for the placement, model hosts for the host contracts, and [whole programs](#whole-programs-proved-on-models-of-x86-64-and-armv8-a) with nothing left to assume.

`scripts/check_no_sins.py` checks the source text for the forbidden shortcuts and for modules that no build compiles, and runs in seconds.

### Proof tools

`bv_decide` and `native_decide` are not allowed, because they would add Lean's compiler to what has to be trusted. So the machine proofs have tactics of their own in `Trjitt/Tactics/`: `BvArith` and `BvFlags` turn fixed-width arithmetic and processor flags into linear arithmetic for `omega`; `FrameSpec`, `LnsymSim` and `ZellicX86Sim` step through instructions of the two models and keep track of what memory they leave alone; `StepWp` has the weakest-precondition rules.

### What is proved

1. **Loader and verifier.** `Sbpf.verifyProgramWithConfig` (`v0..v3`, `LegacyRegistry`) and the relocating ELF loader, with a theorem for each kind of file it refuses ([`ElfRelocLoaderProofs`](Trjitt/ElfRelocLoaderProofs.lean)). Agreement with the runtime itself is tested: of `18,000` mutated files, `solana-sbpf` refused `4,086` under the rules in question, and the loader accepted none of them. The parity is not complete: of the same files the loader accepts `1,680` that `solana-sbpf` refuses by other rules (sizes in headers, order and overlap of sections, lengths of symbol names, the entry point), refuses `55` that it accepts, and loads `245` with other bytes. Both adapters and emberdancer load files with the runtime's own loader.
2. **Optimizers.** Lifting, `optimizePackedQuick` and `optimizePackedFusedFull` with all 19 idioms, for every program; the in-place loops that replace the plain definitions; [`FrameBounds`](Trjitt/Ir/FrameBounds.lean), by which every unchecked frame access of a fixed-frame program stays in its stack; and [`RodataFold`](Trjitt/Ir/RodataFold.lean) (`foldRodata_sound`), compile-time `.rodata` constant-address load folding under `RodataPinned`.
3. **Order and threads.** `BlockOrder.arrange_spec`: whatever layout hint a host gives, every block is in the image exactly once. `buildMachPlanWithWorkers_eq`, `imageFor_eq` and `compileBatch_ordered` give the bytes of sequential compilation. Hot code emitted by several threads (`Compact` only) is tested against the serial order.
4. **x86-64 images.** Whole programs with internal calls, `callx`, system calls, faults, blocks that cannot be paid for, failed window checks, shared window checks, shared wrapper-call memory routines ([`X64MemCall`](Trjitt/Backend/X64MemCall.lean)), and windows and spills kept in vector registers (`image_x64_ends`, `image_x64_every`). The export tests the size of the image itself (`registries_export_x64_size`). [`X64Safe.target`](Trjitt/Backend/X64Inst.lean) is an instance of `VerifiedTarget`: for every program in the contract, `compileIn` gives an image that simulates it. The C library calls that function.
5. **ARM64 images.** The same kinds of programs, with constant division, paired loads and stores, and the search through the account table (`image_arm64_ends`, `image_arm64_every`). [`Arm64Safe.target`](Trjitt/Backend/Arm64Inst.lean) is an instance of `VerifiedTarget` too: for every program in the contract, `compileArm64` gives an image that simulates it, if the image's branches reach. The C library returns that image or none (`target_image`). [`image_on`](Trjitt/ExportsProved.lean) is one statement for both backends.
6. **Parts of `Lazy`.** The scan, the lowering of blocks, the linking of branches, the offsets of the helpers, the contract of the linked image (`runtime_run_contract`), the way to a block that is compiled and to one that is not yet (`warm_dispatch`, `cold_dispatch`), and that the preparation hands the emitters exactly the verified program (`lazy_prepare_export`).
7. **8-lane AVX-512**, an experiment: on token transfers it takes `1.9×` to `3.5×` the time of eight runs of the scalar code, and only a synthetic mixing loop is faster ([measurements](docs/avx512-native-simd8-jit.md#results)). `native_run_sound`: any sequence of native blocks takes each lane along its own `Sbpf.runFuel` trace. It is about the selected operations. [`Avx512CodecSound`](Trjitt/Avx512CodecSound.lean) and [`Avx512EmitSound`](Trjitt/Avx512EmitSound.lean) show that the emitted bytes for arithmetic and arena operations (byte swaps excepted) decode to them. [`Avx512WholeRunSound`](Trjitt/Avx512WholeRunSound.lean) runs the vector parts of the final image through that decoder, block after block, for a given path. The scalar code between them, the slow path and the processor are not covered.
8. **Partial evaluation and static analysis.** Residual programs and snapshot resumption over flat input and direct-mapped `extRegions` (`specializeProg_sound`, `specializeProg_ext_sound`, `snapshotResume_sound`), and contract summaries, with paths merged where they meet (`joinState_sound`).
9. **Split execution, as a model.** The three-phase executor returns the accounts and outcomes of sequential execution for any batch, and two counterexamples show which checks it needs. [`PoolFissionClmm`](Trjitt/PoolFissionClmm.lean) extends it to concentrated-liquidity pools; its arithmetic is transcribed from the venue's source, not lifted from an image.
10. **Synthesized traces, merged trace graphs, and monotonic handover.** `certifyFissionTape_sound`, `certifyFissionTape_budget`, `certified_agree`, `path_does_what_programs_do`, `x64_paths_run`, `arm64_paths_run`, `kept_sound`, `certifyKind_sound`, `KindSynth.synthesize`, `synthesized_sound`, `undo_sound`, `builtin_obeys`, [`KindHandover`](Trjitt/Decompile/KindHandover.lean) (`FollowsH.sound`, `handover_packed_resume_sound`, `handover_journal_commit_sound`, `knitH_follows`), and [`SkewSpan`](Trjitt/SkewSpan.lean) (`Skew.stitchSkew`, `KindHandoverStitch.kindHandover_stitch_sound`), described [above](#specializing-defi-four-methods-and-how-they-fit-together).
11. **Standalone C99 decision kernels.** [`CKernel`](Trjitt/Decompile/CKernel.lean) defines a typed first-order C99 AST (`CFn`, `CHeader`) proved equal to [`TokenKernel`](Trjitt/Decompile/TokenKernel.lean) and the 4-tier [`EarlyKernel`](Trjitt/Decompile/EarlyKernel.lean) (`transferFn_sound`, `transferCheckedFn_sound`, `changedOvFn_sound`, `accountTier_take_sound`), and emits [`include/trjitt_token_kernel.h`](include/trjitt_token_kernel.h) and [`include/trjitt_early.h`](include/trjitt_early.h) deterministically for hosts without a Lean runtime ([docs/running-before-the-turn.md](docs/running-before-the-turn.md)).
12. **GPU and decompiler.** `SimtMasked`, `BlockMegakernel`, `Rdna2AsyncModel` with `compileSbpfToRdna2_sound`, and the SPL Token and Token-2022 theorems.
13. **Replacing code between calls**, for a model of the C: a thread runs only mapped code, a version is unmapped once, and every call that runs `quick` or `full` returns what the interpreter computes, whatever the schedule (`Trjitt/TieredProtocol.lean`, `tiered_schedule_sound_x64`, `_arm64`, `_tx`).
14. **Programs that call programs** in native code, to any depth: `cpi_image_x64`, `cpi_image_arm64`, `solana_x64`, `solana_arm64`, `call_x64` and `call_arm64`, described [above](#whole-programs-proved-on-models-of-x86-64-and-armv8-a).
15. **128-bit multiplication and division** where a program calls the compiler's routine for it: a checker recognizes the routine, and the image runs a short stub that leaves the same result and charges the same units ([`X64FundedWideCore`](Trjitt/Backend/X64FundedWideCore.lean), [`Arm64Funded`](Trjitt/Backend/Arm64Funded.lean)).
16. **Other sources and targets.** [`UnifiedCapstone.ends`](Trjitt/UnifiedCapstone.lean) is one statement for any frontend, middle end and target. Beside sBPF there is a small structured language, and beside the two processors RV64IM: `image_rv64_ends` is about our own model of that processor and a runtime that no program implements yet, so it shows that the method carries over and is no product.

### What is open

What limits the compiler, most important first.

1. **A good program may be refused.** Nothing proves that the compiler accepts every program that Solana does. On ARM64 an image with a branch that does not reach its target is refused with `-7`, and the host has to interpret that program. It happens to texts of 10 MiB made for the purpose, for example of `callx` alone, and to none of 388 mainnet programs. On x86-64 an image of 716 MB or more is refused; the largest found for a text of 10 MiB has 60 bytes per slot, where 546 are allowed.
2. **`Lazy` and `Compact`, end to end.** Their parts are proved. [`lazy_whole_run_x64` and `compact_whole_run_x64`](Trjitt/Backend/X64LazyWholeRun.lean) put blocks together to whole runs and ask for a proof that every block is simulated (`BlockSimulation`). That proof exists for one program of three instructions, on a shortened runtime (`branch_witness`). The two presets are tested against the interpreter and recordings of mainnet.
3. **Images that can be entered in the middle** (`trjitt_host_compile_resumable_with_registries`). A host that specializes programs while it runs compiles them through this function. The ordinary entry runs the same stream as an ordinary image, but no theorem is about the image as a whole. emberdancer uses it with `online_specialize = true`, which is off by default.
4. **Accounts that a run makes longer.** In the interpreter a store or a memory system call past the end of an account faults; a host may make the account longer there. For a system call the theorems about one image allow it, and the theorems about whole transactions take handlers that keep every size. For a store none does. What is proved is that the memory table stays right when an account grows ([`RegionTableGrow`](Trjitt/Backend/RegionTableGrow.lean)), and that a run on the short account agrees with one on an account that is long from the start ([`SkewGrowthView`](Trjitt/Backend/SkewGrowthView.lean)). In 16 mainnet blocks accounts were made longer 34 times, always in a `sol_memset_`.
5. **The address of a fault.** Exit code and halt position after a fault are proved. The address, width and kind that the image writes for the host are proved for the shared exit code alone ([`FaultReturn`](Trjitt/FaultReturn.lean)) and do not reach the theorems on whole images.
6. **The 8-lane compiler** beyond its vector instructions.
7. **The edges of the contract.** [`X64ContractGaps`](Trjitt/Backend/X64ContractGaps.lean) has a witness for each clause that a precondition needs: handlers that change `r10` while halting, programs whose `callx` returns to no block start, and a call depth of zero are outside. The verifier and both pipelines establish the clauses on programs.

Proved, and not used by anything yet: the meter that charges fewer blocks, on ARM64 (`Arm64Meter`; x86-64 has it), the linear check of memory tables (`RegionTableLinear`), value numbering and the folding of base offsets (`Pipeline.house`).

### What the theorems compare with

1. **The interpreter.** The meaning of sBPF is `Sbpf.runFuel` in [`SbpfSem.lean`](Trjitt/SbpfSem.lean). That it is Solana's is tested, by fuzzing and by replaying blocks to their bank hashes.
2. **Our part of the ARMv8-A model.** LNSym has no semantics for some instructions that the compiler emits, so we wrote them, in some 130 lines of Lean over LNSym's own state: `UDIV`, `SDIV`, `MSUB`, `UMULH`, `SMULH`, `CSINC`, 16-bit `LDRH` and `STRH`, `LDUR` and `STUR`, `CMP` with `UXTW`, `TBZ` and `TBNZ` on bit 0 (`stepi_arm64_ext`), and the register branches `BLR` and `BR` (`RegBranch`). Everything else is LNSym's, unchanged (`stepi_arm64_ext_eq_lnsym`). An error here could hide the same error in the emitter. `trjitt test-semantics` runs all of them on the processor of an ARM64 machine and compares registers and memory. LNSym also knows no page permissions. The x86-64 model is Zellic's alone.
3. **The host.** The interface asks a host to keep a contract, and Lean constructs hosts that do. For the tables of memory that our hosts build, [`Text.emberdancer_runs` and `Text.agave_runs`](Trjitt/HostRuns.lean) say that they are of the right kind, as a Lean function writes them down. A host can also have its tables checked while it runs: `EMBERDANCER_LAYOUT_LOG` writes them down, and a proved check (`tableB_sound`, `Text.checked_runs`) reads them. In a replay of 16 mainnet blocks all 87,814 tables passed, and the check noticed each of 283,572 errors put into them ([tests/HostLayout.lean](tests/HostLayout.lean)). The C runtime (`ffi/*.c`), the engines in `sim/`, the Rust adapters, the GLSL in `gpu/`, Mesa and the GPU drivers are tested.

---

## Build and check

Requires Lean **`v4.37.0-rc2`** (`elan` selects `leanprover/lean4:v4.37.0-rc2` automatically via `lean-toolchain`):

```bash
# 1. The Lean library with its proofs, the C library, the command line tool, the audit, the RDNA 2 compiler:
lake build Trjitt libleansvm_jit trjitt trjitt-check-env trjitt-emit-direct-rdna2

# 2. Forbidden shortcuts, allocations in the generated C, and the audit of every compiled declaration:
python3 scripts/check_no_sins.py
python3 scripts/check_lean_perf.py
lake env .lake/build/bin/trjitt-check-env

# 3. The machine models against this processor, the C functions on byte arrays against Lean, and random programs against the interpreter:
.lake/build/bin/trjitt test-semantics
tests/run_lean.sh tests/ByteFfi.lean
.lake/build/bin/trjitt fuzz 5000

# 4. Mainnet programs: fetch, compile, run against the interpreter:
python3 scripts/fetch_mainnet_corpus.py          # tests/run_all.sh uses them too
.lake/build/bin/trjitt bench-mainnet corpus/mainnet --exec --quick
.lake/build/bin/trjitt bench-mainnet corpus/mainnet --exec --full

# 5. Every test in tests/: the C interface, the C runtime against references, the engines, the packaged library. What it skips it names, with
#    the reason; replays of captured transactions need recordings that are not in this repository:
tests/run_all.sh

# 6. The tests of solana-sbpf with trjitt as its compiler, then with the Lean interpreter. In the second run 47 of the 149 tests of 0.27.0 fail:
#    they want a v0 stack with gaps between the frames, which the interpreter behind the C interface declines:
SBPF_JIT_BACKEND=trjitt TRJITT_OPT_PRESET=lazy TRJITT_LIB="$PWD/.lake/build/lib/libleansvm_jit.so" \
  cargo test --release --features "jit trjitt-jit" --lib --test execution
SBPF_JIT_BACKEND=trjitt-sem TRJITT_LIB="$PWD/.lake/build/lib/libleansvm_jit.so" \
  cargo test --release --features "jit trjitt-jit" --test execution

# 7. RDNA 2 (Linux, Mesa RADV, gfx1031):
REPS=11 gpu/build_and_bench.sh
python3 gpu/run_direct_rdna2.py
gpu/megakernel/build_and_bench.sh --prod-suite
```

## License

Apache-2.0 (`LICENSE`, `NOTICE`). Vendored `leanprover/LNSym` (`Arm/`, `Specs/`, `Tactics/`) and `Zellic/x86-formal-verification-research` (`ZellicX86/`) retain their upstream Apache-2.0 notices.
