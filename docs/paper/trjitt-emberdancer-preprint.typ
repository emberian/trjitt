// Trjitt and emberdancer. Build: typst compile --ignore-system-fonts trjitt-emberdancer-preprint.typ
// verify_paper_claims.py checks this file against claims.toml and the repositories.
#set document(title: "Trjitt and Emberdancer: An sBPF Compiler Proved against x86-64 and ARMv8-A Machine Models, and Symbolic-Digest Fission for Solana Replay", author: "Ember Arlynx", date: datetime(year: 2026, month: 12, day: 22))
#set page(paper: "us-letter", margin: (x: 0.75in, y: 0.9in), columns: 2, numbering: "1")
#set columns(gutter: 0.28in)
#set text(font: "Libertinus Serif", size: 9.6pt, lang: "en")
#set par(justify: true, leading: 0.55em, spacing: 0.75em, first-line-indent: 1em)
#set heading(numbering: "1.1")
#show heading.where(level: 1): it => block(above: 1.3em, below: 0.7em, text(size: 11.5pt, it))
#show heading.where(level: 2): it => block(above: 1em, below: 0.55em, text(size: 10pt, it))
#show raw: set text(font: "DejaVu Sans Mono", size: 7.4pt)
#show raw.where(block: true): it => block(width: 100%, inset: (x: 5pt, y: 5pt), stroke: (left: 1.2pt + luma(150)), fill: luma(248), it)
#show figure.caption: set text(size: 8.6pt)
#show figure.where(kind: table): set figure.caption(position: top)
#set table(stroke: none, inset: (x: 4pt, y: 2.6pt))
#show table: set text(size: 8.2pt)
#show table: set par(justify: false)
#show link: set text(fill: rgb("#1a4b8c"))
#let decl(name) = raw(name.replace("_", "_\u{200B}"))
#place(top + center, scope: "parent", float: true, clearance: 1.6em)[
  #text(size: 17pt, weight: "bold")[Trjitt and Emberdancer: An sBPF Compiler Proved against\ x86-64 and ARMv8-A Machine Models, and\ Symbolic-Digest Fission for Solana Replay]
  #v(0.5em)
  #text(size: 11pt)[Ember Arlynx]
  #v(0.1em)
  #text(size: 9pt)[Preprint, December 2026 · #link("https://github.com/emberian/trjitt") · #link("https://github.com/emberian/emberdancer")]
]
// BODY

#text(weight: "bold")[Abstract.]
Validators of the Solana blockchain spend most of their execution time in sBPF programs, and much of the rest waiting, because transactions that lock the same account run one after the other. We address both. `trjitt` is an optimizing sBPF compiler written in Lean 4 for x86-64 and ARMv8-A. Theorems about the bytes its production emitters write, run on published machine models that we did not write or change, say that a compiled program returns what the reference interpreter returns: exit code, compute units, result and final memory. On x86-64 they hold for every verified program compiled without the optimizer and under a size bound, and for every optimized program of bytecode versions 0 and 3 that a proved checker accepts, among them mainnet's SPL Token. On ARMv8-A the same holds, but the checker does not yet accept SPL Token through the stronger of our two optimizing pipelines. The proofs exposed nine defects in code generation that testing had missed. The second part, _fission_, records from bytecode how a transaction's outcome depends on contested state and keeps only that dependence in order. `emberdancer` puts both into Firedancer's sandboxed validator. A census of 200 consecutive mainnet slots shows why this helps: one market maker's quote updates take 76% of the time on the critical path and pass only a few words from one to the next. The same slots replay in 2.75~s on eight execution tiles, against 10.88~s for upstream Firedancer on as many tiles, and every signed bank hash is reproduced. We list what is proved, what is tested, and what is neither.

= Introduction

Every Solana validator has to execute every transaction and arrive at the same bits. A compiler bug in the virtual machine is therefore a consensus failure or, since the compiled code shares an address space with the validator, worse. At the same time the machine has to be fast, because a slot lasts 400~ms and catching up requires a multiple of that rate. Existing just-in-time compilers for sBPF, the eBPF dialect of Solana, are tested and not proved.

This paper reports on two systems. `trjitt` is a compiler whose code generator is the subject of machine-checked proofs, and which is fast enough to compete with the unverified ones. `emberdancer` is a fork of the Firedancer validator that runs `trjitt` in its sandbox and removes most of the waiting between dependent transactions. Our contributions are:

+ *A census of mainnet execution* (@census): 136,961 transactions, with the critical path of each slot and, for each dependence on it, the words the later transaction really read.
+ *Whole-program theorems about emitted machine code* (@proofs), for a production compiler, on external models of x86-64 and ARMv8-A, down to the final bytes of every account.
+ *Defects found by proof* (@defects): nine miscompilations or metering errors in code that passed a large test suite.
+ *Fission* (@fission): a contract-agnostic method that turns a chain of dependent transactions into a parallel phase, a very short serial phase, and another parallel phase, with a soundness theorem for the model and an extension to concentrated-liquidity pools.
+ *An integration that leaves the sandbox alone* (@validator) and a measured ablation against upstream on the same hardware (@evaluation).

Figures refer to `trjitt` at `df06395` and `emberdancer` at `6b2dbb3` unless we say otherwise. Both are research software. Neither has voted on mainnet.

= What mainnet executes <census>

We instrumented the replay of slots 482,658,242 to 482,658,441, which hold 136,961 transactions that call 740 programs. The virtual machine executed 6.05 billion compute units, and Solana's cost model charges 6.83 billion. A first run timed programs and system calls. A second ran in an interpreter that tracks which 8-byte words each transaction reads and writes. Both reproduced the signed bank hash of every slot.

Two transactions are ordered if one locks an account for writing that the other names. We take the longest chain of each slot in two ways, by number of transactions and by time.

#figure(caption: [What orders consecutive transactions on the longest chains of 200 slots. Time is that of the later transaction.], table(
  columns: (1fr, auto, auto, auto, auto), align: (left, right, right, right, right),
  table.hline(), [], table.cell(colspan: 2, align: center)[*Longest by count*], table.cell(colspan: 2, align: center)[*Longest by time*],
  [*Shared state*], [*edges*], [*time*], [*edges*], [*time*], table.hline(stroke: 0.5pt),
  [one proprietary AMM], [70.3%], [86.4%], [83.9%], [75.8%],
  [other pools], [23.0%], [7.0%], [10.4%], [7.2%],
  [token accounts], [2.8%], [1.9%], [1.3%], [1.6%],
  [fee payer's own chain], [1.7%], [1.6%], [1.9%], [1.4%],
  table.hline())) <chains>

*One market maker sets the pace.* As @chains shows, most of the critical path is the state of one proprietary AMM, whose program executes 43.3% of all units. The chains hold 34,433 transactions when counted, some 170 per slot. A validator that respects account locks finds a parallelism of only 2.5 to 3, however many cores it has.

*The dependence is tiny.* Consecutive updates of that program share four accounts. The first is never changed. The second is a ring of at least 516~KB, in which each update fills its own slot of about 500 words. What an update reads from its predecessor is the ring's cursor, two words, a sequence number, and the balance of the fee payer. Account locks cannot express this.

*Pools are locked far more often than they are changed.* Of 7,862 edges that are due to other pools, 274 carry pool data that the later transaction reads. For 3,707 more, only lamports, size or owner changed, and for 3,881 nothing visible did. Most of these transactions are arbitrage attempts that find nothing to do, or fail.

*Signers repeat.* The slots carry 196,021 signatures by 13,804 keys, and the three busiest keys made a quarter of them.

*The limits of this census.* It covers 80 seconds of one day. The market maker hardly trades in the first 47 slots, and a change to its program would change the picture. Its source is not public, and our reading of the words as cursor and sequence number is a guess.

= The compiler <compiler>

`trjitt` decodes and verifies sBPF versions 0 to 3 and lifts them to an intermediate form of 16 bytes per instruction, held in unboxed arrays. Its two optimizing pipelines, `Quick` and `Full`, propagate copies and spills, remove redundant frame accesses, share address checks between neighbouring accesses, eliminate dead stores and fuse idioms into macros. Three further modes trade speed for footprint: `Compact`, `Lazy`, which compiles regions on first use, and `Tiered`, which promotes in the background. Machine code is written by a streamed planner and emitter that can run on several threads with the same output.

The production library is this Lean code, compiled to C by Lean. There is no second implementation that the proofs would have to be related to.

== Theorems <proofs>

*Machine models.* For ARMv8-A we use LNSym @lnsym, a Lean model that its authors tested against hardware. For x86-64 we use the decoder and semantics of Zellic's verification project @zellic. The copies in our tree are parts of the upstream repositories, and we compared them byte by byte with the pinned upstream commits: no file differs. We consider this important. An author who writes both the encoder and the model it is checked against can make the same mistake twice.

*Statement.* The main theorems speak about the machine from the call by the C host to the return. In simplified form, #decl("full_solana_run_mem") says:

```lean
theorem full_solana_run_mem
  (verified : verifyProgramWithConfig ver text entry
     (.forVersion ver) = .ok prog)
  (hsz : text.size / 8 < 2 ^ 23)
  (hv : ver.manualStackFrameBump = false)
  -- ir: the lifted program after `Full`
  (checked : coverB ir plan true = true)
  (hcode : 3 * (compileX64 ir plan).code.size
     < 2 ^ 31)
  (hids : …)
  (S : TxBegins … vm)
  (hrun : Sbpf.runFuel prog
     (solanaBuiltinSyscallHandler c) fuel vm
     = .halt code vmF) :
  TxRunsMem arch ir plan … cow vm code vmF pos
```

If the reference interpreter halts, then the image, started in the state of a C call, returns after some number of machine steps with the same exit code, remaining units, halt position and result. After a successful exit the caller also finds the guest's final bytes in every memory region and every mapped account, including accounts that a store has made private. The conclusion has one alternative: the interpreter's own step bound ran out while units were left.

*Assumptions, one by one.* The program passes the verifier and has fewer than 2#super[23] slots. On x86-64 its version is 0 or 3 if it was optimized, and its image is under 2~GiB/3; on ARMv8-A the checks cover the image. `TxBegins` describes a transaction's memory: the four standard regions, and up to 2,048 accounts that are sorted, disjoint and do not wrap around. System calls are answered by a model host that implements Solana's built-in memory, log, SHA-256, return-data, sysvar and derived-address calls. Calls into other programs are not among them. `coverB` is a Boolean check on the program and its plan.

#figure(caption: [Whole-program results, and blocks of mainnet's SPL Token that the coverage check accepts. The check is all or nothing for a program.], placement: auto, scope: "parent", table(
  columns: (auto, 1fr, auto, 1fr, auto), align: (left, left, right, left, right),
  table.hline(), [*Mode*], [*x86-64*], [*SPL Token*], [*ARMv8-A*], [*SPL Token*], table.hline(stroke: 0.5pt),
  [no optimizer], [every verified program, all versions; image under 2~GiB/3], [3,546 / 3,546], [every verified program, all versions; computed check that branches reach, implied by an image under 1~MiB], [3,546 / 3,546],
  [`Quick`], [every program of versions 0 and 3 that `coverB` accepts], [3,546 / 3,546], [every program that the two checks accept], [3,546 / 3,546],
  [`Full`], [every program of versions 0 and 3 that `coverB` accepts], [3,644 / 3,644], [every program that the two checks accept; not yet this one], [3,474 / 3,644],
  [`Lazy`, `Compact`], [parts of the runtime; no whole-program theorem], [], [not generated for this target], [],
  table.hline())) <coverage>

*Coverage.* @coverage summarizes the state. Without the optimizer, #decl("lifted_universal_tx_run_mem") needs no check of the program's blocks on either target. For optimized code the check is proved sound (#decl("covered_of_check")). On ARMv8-A two checks, `arm64CoverB` and `stepperB`, play this part, and the theorems have the same names. We have no theorem that these checks accept whatever the optimizers write. On ARMv8-A they do not: 170 blocks of SPL Token under `Full` are refused, most of them because they hand a checked address range on to the next block. The counts in the table come from running the check natively. For SPL Token the theorem thus depends on one evaluation outside the kernel. For small programs the kernel evaluates everything, as in #decl("windowed_run"), or all but bounds on the image size, as in #decl("pair_run"), a fully optimized program that stores into a copy-on-write account.

*Optimizers.* Both pipelines are proved to preserve what the caller observes, for every program, independently of the target. The proof is part of their type: #decl("optimizePackedFusedFull") is a `VerifiedPackedPass`.

*What is missing.* We planned a single interface, #decl("VerifiedTarget"), that a backend implements once for all intermediate programs. There is still no instance. In its first form the obligation was false: it admitted intermediate programs that no pass produces and that the backend compiles wrongly. We found this by running random intermediate programs natively, and have since narrowed the contract.

*Audit.* A tool walks every compiled constant and rejects any dependence on axioms beyond Lean's three standard ones, as well as theorems with an unused premise, a premise that is `False`, or one that repeats the conclusion. Its last complete run, at commit `f8577ce`, covered 64,369 theorems in 458 modules, most of them small lemmas about machine steps.

== Defects found by the proofs <defects>

#figure(caption: [Defects in shipped code generation, found while proving it, each fixed with a regression test or theorem.], placement: auto, scope: "parent", table(
  columns: (1fr, auto, auto), align: (left, left, left),
  table.hline(), [*Defect*], [*Target*], [*Fix*], table.hline(stroke: 0.5pt),
  [`or64 r1, 0; jeq r1, 0` left out its compare and branched on stale flags], [x86-64], [`c0e65db`],
  [A copy-on-write store inside a guarded run of accesses moved the account while a register still held its old address], [both], [`8c83ca2`],
  [Two equal public keys could compare unequal when one crossed a region boundary (`Full`)], [x86-64], [`a1f6210`],
  [A trap in a block that charges more than 65,535 units refunded only 16 bits of the unspent charge], [x86-64], [`ba3f6b9`],
  [Macro fusion could swallow a branch target in a program without indirect calls], [both], [`ba3f6b9`],
  [An underfunded block on the cheaper side of a conditional move reported that units had run out when some were left], [ARMv8-A], [`2091496`],
  [Faults in one cold path left out the halt position, and could jump to an unrelated address in images over 1~MiB], [ARMv8-A], [`2091496`],
  [A call into the second slot of a wide load cut its block in half, and a successful program reported an overrun], [both], [`9600b15`, `9222cee`],
  [Unchecked accesses through `r10` could leave the guest stack in programs that move `r10` themselves (versions 1 and 2)], [both], [`e2fef64`],
  table.hline())) <defecttable>

@defecttable lists what the proofs found. Before them the compiler had been fuzzed against the interpreter and had replayed mainnet blocks with correct bank hashes. The last entry is a memory-safety hole: a loop around `add r10, -4096` read and wrote host memory. It is now excluded by #decl("optimized_manualFrames_checked") and, for programs with fixed frames, by #decl("frameAccess_in_stack").

The defects have a common shape. They sit where two features meet: a peephole and a flag register, a window and an account that moves, a narrow field and an unusually large block. Tests seldom reach such combinations. A proof has to pass through all of them, because the induction does not go through otherwise.

The proofs do not find everything. The narrowed contract above came from fuzzing, and four mistakes in the fission engine were found by its first use in a validator.

== Other backends

*AVX-512.* A further backend runs eight instances of a program in the lanes of 512-bit registers. #decl("native_run_sound") proves that the selected operations take each lane along its own run of the interpreter, and #decl("decode_encode") that the instruction encoding can be decoded without loss. There is no processor model for AVX-512 here, so nothing is proved about execution of the bytes. On a compute-dense loop this backend is 4.7 times as fast as scalar code; on a plain token transfer it is 3.5 times slower, because transposing memory costs more than the arithmetic saves.

*GPU.* A direct compiler from a subset of sBPF to AMD RDNA~2 machine code has a theorem, #decl("compileSbpfToRdna2_sound"), about the decoded words under every interleaving of a model of the asynchronous memory pipeline. A separate library for bulk price quotes (@gpu) generates Vulkan shaders. It is tested only.

= Fission <fission>

Suppose thousands of swaps hit one pool. Each reads the reserves its predecessor wrote, so they form a chain, and yet nearly all of a swap's work, such as account checks, address derivations and token transfers, does not depend on the reserves. Fission finds that split automatically.

== Method

*Recording.* One transaction is executed by an interpreter that shadows every byte with an expression over unknowns: the bytes and balances of shared accounts, and whatever differs between transactions of the same structure. A branch on an unknown adds a guard. A use that cannot be followed pins the value. The result is a _path_: guards, stores and a compute-unit formula. No program is named anywhere, and the arithmetic of a swap is recovered from the deployed code.

*Three phases.* A path is cut in three. The _pre_ part reads only the transaction's own words and runs in parallel. It decides whether the transaction may take the path and computes a small digest. The _reduce_ part runs in order. It checks the remaining guards against the shared bytes and updates them. The _post_ part runs in parallel again and writes the transaction's own accounts. A transaction that no path fits is executed in full, at its place in the order.

*Theorem.* #decl("split_fission_batch_sound") proves for the model that this executor returns the same bank state and outcomes as sequential execution, for any batch in which a transaction reads what an earlier one wrote only within the shared state, provided that each path is right for its own transaction. #decl("concolic_split_execution_sound") discharges that proviso for paths obtained by symbolic execution in Lean. The C engine follows this design and is not itself verified. It is tested against in-order execution, including batches in which half of the users are attackers, without a difference.

== Concentrated liquidity

In a constant-product pool the state after a swap is a simple function of the state before. In a concentrated-liquidity pool the price moves between ticks, and liquidity changes at each. While the price stays strictly between two ticks, one step suffices. We prove that a reducer which moves the price once, looks where it landed and falls back at a tick computes exactly what the full walk computes (#decl("kernel_sound")), and that the split batch equals the sequential one (#decl("clmm_split_batch_sound")).

Two counterexamples show that short cuts fail. Without the guard at the tick the output is wrong (#decl("tick_guard_needed")). Adding up amounts and swapping once is also wrong, because of rounding (#decl("rounding_drift")). This excludes the obvious idea of netting a batch.

The C reducer takes about 30~ns per swap on a busy desktop processor. It is a library function and not yet part of the engine. Its arithmetic is transcribed from the venues' source and not recovered from deployed code. Exact-output swaps, rewards and transfer fees are not modelled.

== Kept paths

Real blocks do not have thousands of swaps on one pool. What repeats on mainnet repeats from block to block. A _kept_ path therefore treats everything that can differ between two transactions as an input, and is compiled once and reused in later blocks. The ring buffer of @census needs one more idea: an address may stay an expression, with guards that keep the bytes it reaches inside the account and apart from all others. On the 200 slots, 80 to 120 kept paths carry about 24,000 transactions.

A path is used only after it has reproduced, byte for byte, what the runtime did with the transaction it was recorded from, and one run in 1,024 is repeated by the runtime afterwards. One agreement does not prove a path right. In five verification runs the runtime executed every transaction on a path as well: 138,404 comparisons of bytes, units, fees and tips, without a difference.

= In a validator <validator>

Firedancer runs as a set of _tiles_, processes pinned to cores that share memory and are locked down by seccomp. Its execution tiles may not open files, map memory, start threads or make memory executable. A compiler needs all of these.

*Separate compile tiles.* We did not relax the policy. Compilation happens in `jit` tiles. They write machine code into a shared region that execution tiles map as readable and executable before they enter the sandbox. No process has it writable and executable at once. The state of a program's code is one 32-bit word. An execution tile that finds no code files a request in shared memory and goes on with the interpreter, so it never waits. Code is reclaimed once every tile that might run it has moved on. A store on disk, keyed by program, compiler and processor features, makes restarts warm. It holds executable code, so whoever can write it controls the validator.

*Chains.* The dispatcher sends up to 128 transactions that wait only for each other to one execution tile as a unit. Those on kept paths run on one copy of the accounts and commit once. Paths are recorded in a compile tile, never in an execution tile.

*Copying what changed.* A commit used to copy the whole ring to change one slot of it. Accounts of 32~KiB and more now carry marks for each chunk of 4~KiB that is written. An update of the ring copies 12~KB at commit in place of 516. Over the 200 slots, commits of large accounts copy 386~MB by chunks and 304~MB whole. Before, the accounts between 256~KiB and 1~MiB that changed came to 13,329~MB alone. The first writer in a slot still makes a full copy, which adds up to 1,784~MB. To track stores, the region table presents an account in overlapping pieces. Our lookup theorems assume disjoint entries and do not cover these tables, which are only tested.

*Signatures and hashes.* For keys that sign often the tiles share precomputed tables. A group of eight signatures then takes 60 point doublings instead of 252. On one core all signatures of the 200 slots take 1.02~s instead of 1.67. The hash that a block subtracts for an account is one that an earlier block added, so it is remembered.

*Token programs in C.* SPL Token and Token-2022 instructions are executed directly, with their exact compute units, for 96.6% of 169,870 calls. This is a hand-written second implementation, and so a risk of its own. It was compared with the bytecode in 204,000 randomized runs.

= Evaluation <evaluation>

== Replay

The workload is the 200 slots of @census, replayed through the real `replay`, `execrp`, `accdb` and `jit` tiles, each in its sandbox. Transaction signatures, proof of history, certificates, hashing and the check of each bank hash are inside the measured time. Network input is not, and neither is loading a snapshot. Accounts start in the cache. The machine is a 16-vCPU AMD EPYC Genoa server. Rows are medians of 5 runs, and of 15 for eight tiles with everything on. We kept only runs in which all other processes together used less than a tenth of one CPU. The baseline is the unmodified commit `dc59571` on which the fork is based. Every run of both systems reproduced all 200 signed bank hashes.

#figure(caption: [Seconds to replay 200 mainnet slots (80.0 s of chain time), median and range. The three right columns also use three `jit` tiles on cores of their own.], placement: auto, scope: "parent", table(
  columns: (auto, 1fr, 1fr, 1fr, 1fr, auto), align: (right, right, right, right, right, right),
  table.hline(), [*Execution tiles*], [*Upstream*], [*First boot*], [*Warm store*], [*+ kept paths*], [*Speedup*], table.hline(stroke: 0.5pt),
  [1], [28.31 (28.02 – 28.40)], [15.33 (14.87 – 15.43)], [13.96 (13.73 – 14.73)], [*11.98* (11.89 – 12.09)], [2.4×],
  [4], [11.22 (11.14 – 11.23)], [5.52 (5.49 – 5.60)], [4.37 (4.35 – 4.45)], [*3.81* (3.70 – 3.88)], [2.9×],
  [8], [10.88 (10.75 – 10.97)], [5.10 (4.81 – 5.33)], [3.88 (3.83 – 3.99)], [*2.75* (2.68 – 3.01)], [4.0×],
  table.hline())) <replay>

@replay gives the result. Upstream gains 3% from going from four tiles to eight, since its tiles wait for the chains of @census. Faster code shortens the chains, and kept paths shorten them again. At eight tiles the waiting falls from 287.9 to 43.1~ms of tile time per slot, and the time in programs and their system calls from 97.2 to 21.8.

The comparison is with the same number of execution tiles, not of cores: our columns have three more tiles. On a warm start these compile nothing, and one records paths. Nearly all of the gain from kept paths comes from the one market maker. A workload without such a participant would be close to the "warm store" column.

Shared signer tables and remembered hashes came after this series. Measured on their own, in three runs each taken in turn, they moved the median from 2.60~s (2.50 – 3.00) to 2.43~s (2.39 – 2.66). The ranges overlap.

== Programs alone

We replay 2,407 recorded invocations of five trading venues from one slot, 83.07% of its compute units, on one isolated Zen~5 core at 4.0~GHz. Every pass is checked against the recording.

#figure(caption: [Five venues, one core, warm. Medians of 24 passes.], table(
  columns: (1fr, auto, auto, auto), align: (left, right, right, right),
  table.hline(), [*Engine*], [*ms*], [*Instructions*], [*vs. Agave*], table.hline(stroke: 0.5pt),
  [`trjitt` Quick], [39.30], [193.7 M], [2.03×],
  [`trjitt` Full], [39.32], [191.4 M], [2.03×],
  [`trjitt` Compact], [44.22], [256.3 M], [1.80×],
  [`trjitt` Lazy], [49.00], [261.7 M], [1.63×],
  [Agave JIT], [79.70], [783.3 M], [1.00×],
  [Firedancer interpreter], [97.11], [585.3 M], [0.82×],
  [LLVM with profile], [38.05], [184.7 M], [2.09×],
  table.hline())) <vm>

`Full` does not beat `Quick` on this mix (@vm). Half of the largest venue's time is spent applying recorded system calls, which costs every engine the same.

*An outside measurement.* In a benchmark by Bastian Millan @blockrace, 128 mainnet blocks inside Agave on one Zen~4 core, an older version of `trjitt` ran transactions 1.39 times as fast as Agave. The benchmark's own engine, Fang, was faster than ours: 4.38 times as fast as Agave. Its author calls it experimental and not yet proved. We have not reproduced these numbers.

== One contested pool

16,384 swaps on one PumpSwap pool, each with seven calls into other programs, leave upstream at 4,870 swaps per second on any number of cores. Native code in order reaches 23,400. Fission reaches 143,000 on one core and 282,000 on eight. Only 0.13~µs per swap has to stay in order. This is execution alone, in the block harness and not in the validator's tiles, and the block is synthetic. The bottleneck moves to the serial recording of new paths, and to transactions that no path fits. If half the users are attackers, the gain over in-order execution on eight threads of the library falls to 2.5 times.

== Quotes on a GPU <gpu>

A related question is what a given swap would return for thousands of different amounts. These are independent, so a GPU suits them. Host to host on an AMD Radeon RX 6750 XT, in batches of 16,384 with every receipt checked, the library answers 1.78 million PumpSwap swaps per second, 2.29 million on Orca Whirlpool, 3.26 million Pump.fun purchases, and 3.84 million Raydium CPMM calls. Quotes do not follow each other, and these rates must not be compared with those of the previous section.

= Limitations <limits>

*Trusted and not proved.* The Lean kernel and the two machine models are the base of the theorems. Around the generated code we trust the C runtime that maps pages, handles threads and forwards system calls; Lean's compiler, which produced the library from the verified functions; the fission engine; the token fast path; and all of Firedancer. The host assumed in the theorems is a model. It is shown to exist, but not to be our C code.

*Scope of the theorems.* They cover one program's execution, without calls into other programs. They say nothing about timing, and nothing about what the hardware does beyond its model, such as speculation. The interpreter that serves as the specification is adapted from another project @leansvm. Agreement with Solana's own runtime is tested, not proved.

*Measurements.* The replay covers one span of 200 slots. All of our timings come from machines and harnesses of our own, on workloads we chose. The captured slots are not in the repository, so others need a capture of their own to repeat the replay.

*Not covered.* Forks beyond one rejected block, epoch boundaries, voting and block production.

= Related work

*Verified JIT compilers.* Jitterbug specifies and verifies the BPF compilers of the Linux kernel with automated proofs per instruction, and found 16 bugs in deployed ones @jitterbug. Yuan et al. prove an eBPF virtual machine with a JIT for small devices end to end in Coq @yuancav. For Solana, the same group gave a complete formal semantics of the instruction set in Isabelle/HOL, validated against the original interpreter @yuansolana, and an x86-64 semantics as a basis for JIT correctness @lux86. Yakovenko's `lean-svm-jit` is a Lean compiler for sBPF with proofs, from which our interpreter semantics derives @leansvm. Our work differs in proving optimized whole programs on external machine models, and in the size of the optimizer. Barrière et al. verify a speculating JIT on top of CompCert @barriere, and SafeJIT proves a speculating engine for a dynamic language down to machine code @safejit. We do not verify tiering.

*Verified compilers.* CompCert @compcert and CakeML @cakeml set the standard we measure against. Both prove their compilers for all source programs. We reach that only without the optimizer. With it we rely on a proved check for each program, in the tradition of translation validation @pnueli98.

*Parallel execution of blocks.* Block-STM executes optimistically and repeats what conflicts @blockstm. On our workload that approach has little to gain: in an estimate over the 200 slots, even free and perfect speculation past a single conflict shortened the critical path by 1.09 times, because 84% of the conflicts on it are real reads. Fission does not try to avoid the conflict. It makes the conflicting part small.

= Conclusion

Proving the code generator of a fast compiler was worth its cost for the defects alone, and the theorems now reach the optimized code of mainnet's token program. Measuring what transactions really share showed that the critical path of these mainnet slots was largely an effect of coarse locks. The gaps we consider most important are the rest of `Full` on ARMv8-A, a proof that the coverage check always succeeds, and a verified link between the fission engine and its model.

*Artifact.* Code, proofs and reports are at #link("https://github.com/emberian/trjitt") and #link("https://github.com/emberian/emberdancer"), under the Apache 2.0 licence. `docs/paper/verify_paper_claims.py` checks the declarations and figures named here against the pinned commits.

*Use of AI.* Most of the code, proofs and reports, and the text of this paper, were written with AI models under the author's direction: Anthropic's Claude Opus 5.5, Claude Opus 5.6 and Claude Fable 5.2, OpenAI's GPT-6.3 Astra, Google's Gemini 4 Carbon and Gemini 4 Neon, and Moonshot AI's Kimi. The commits name them. The Lean kernel checks the proofs whoever wrote them. Statements, definitions and measurements have no such check, and errors in them are ours.

*Acknowledgments.* This work stands on LNSym, Zellic's x86-64 semantics, `lean-svm-jit`, Agave, Firedancer, LiteSVM and Mesa.

#bibliography("refs.yml", style: "association-for-computing-machinery", title: "References")
