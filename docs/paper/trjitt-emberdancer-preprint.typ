// Trjitt and emberdancer. Build: typst compile --ignore-system-fonts trjitt-emberdancer-preprint.typ
// verify_paper_claims.py checks this file against claims.toml and the repositories.
#set document(title: "Trjitt and Emberdancer: An sBPF Compiler Proved against x86-64 and ARMv8-A Machine Models, and Symbolic-Digest Fission for Solana Replay", author: "Ember Arlynx", date: datetime(year: 2026, month: 12, day: 23))
#set page(paper: "us-letter", margin: (x: 0.75in, y: 0.9in), columns: 2, numbering: "1")
#set columns(gutter: 0.28in)
#set text(font: "Libertinus Serif", size: 9.6pt, lang: "en")
#set par(justify: true, leading: 0.55em, spacing: 0.75em, first-line-indent: 1em)
#set heading(numbering: "1.1")
#show heading.where(level: 1): it => block(above: 1.3em, below: 0.7em, text(size: 11.5pt, it))
#show heading.where(level: 2): it => block(above: 1em, below: 0.55em, text(size: 10pt, it))
#show raw: set text(font: "DejaVu Sans Mono", size: 7.4pt)
#show raw.where(block: true): it => block(width: 100%, breakable: false, inset: (x: 5pt, y: 5pt), stroke: (left: 1.2pt + luma(150)), fill: luma(248), text(size: 6.9pt, it))
#show figure.caption: set text(size: 8.6pt)
#show figure.where(kind: table): set figure.caption(position: top)
#set table(stroke: none, inset: (x: 4pt, y: 2.6pt))
#show table: set text(size: 8.2pt)
#show table: set par(justify: false)
#show link: set text(fill: rgb("#1a4b8c"))
#let decl(name) = raw(name.replace("_", "_\u{200B}"))
// Diagrams. Numbers that are findings are passed in from the body, where they are checked.
#let ink = rgb("#191919")
#let soft = rgb("#666666")
#let proved = rgb("#cce3fd")
#let tested = rgb("#fde4d3")
#let trusted = luma(232)
#let plain = luma(248)
#let box3(fill, body, ..a) = rect(width: 100%, fill: fill, stroke: 0.5pt + luma(140), radius: 2pt, inset: (x: 5pt, y: 4pt), ..a, align(center + horizon, body))
#let small(body) = { set text(size: 7.8pt); set par(justify: false, first-line-indent: 0em, leading: 0.45em); body }
#let arrow = align(center, text(size: 9pt, fill: soft)[↓])
#let swatch(c, t) = box(baseline: 1pt, rect(width: 8pt, height: 8pt, fill: c, stroke: 0.5pt + luma(140))) + h(3pt) + t
#let hues = (rgb("#257de0"), rgb("#f47230"), rgb("#00b894"), rgb("#f2a600"), rgb("#c4c4c4"))
// Stacked horizontal bars: rows are (name, (values...)), all on one scale.
#let stacked(names, rows) = {
  set par(first-line-indent: 0em, justify: false)
  set text(size: 7.8pt)
  let top = calc.max(..rows.map(r => r.at(1).sum()))
  grid(columns: (auto, 1fr), column-gutter: 6pt, row-gutter: 5pt, align: (right + horizon, left + horizon),
    ..rows.map(r => (r.at(0), layout(size => {
      let w = size.width * 0.9
      stack(dir: ltr, spacing: 1.2pt, ..r.at(1).enumerate().map(((i, v)) => rect(width: w * v / top, height: 13pt, radius: 1.5pt, fill: hues.at(i), stroke: none, inset: 0pt, if w * v / top > 26pt { align(center + horizon, text(size: 7pt, fill: if i == 0 { white } else { rgb("#0b0b0b") }, str(v))) })), h(4pt), align(horizon, box(height: 13pt, align(horizon, text(fill: ink, str(calc.round(r.at(1).sum(), digits: 1)))))))
    }))).flatten())
  v(3pt)
  align(center, names.enumerate().map(((i, n)) => box(swatch(hues.at(i), text(fill: ink, n)))).join(h(9pt)))
}
#place(top + center, scope: "parent", float: true, clearance: 1.6em)[
  #text(size: 17pt, weight: "bold")[Trjitt and Emberdancer: An sBPF Compiler Proved against\ x86-64 and ARMv8-A Machine Models, and\ Symbolic-Digest Fission for Solana Replay]
  #v(0.5em)
  #text(size: 11pt)[Ember Arlynx]
  #v(0.1em)
  #text(size: 9pt)[Preprint, December 2026 · #link("https://github.com/emberian/trjitt") · #link("https://github.com/emberian/emberdancer")]
]
// BODY

#text(weight: "bold")[Abstract.]
Validators of the Solana blockchain spend most of their execution time in sBPF programs, and much of the rest waiting, because transactions that lock the same account run one after the other. We address both. `trjitt` is an optimizing sBPF compiler written in Lean 4 for x86-64 and ARMv8-A. Theorems about the bytes its production emitters write, run on published machine models that we did not write or change, say that a compiled program returns what the reference interpreter returns: exit code, compute units, result and final memory. On x86-64 they hold for every verified program compiled without the optimizer and under a size bound, and for every optimized program of bytecode versions 0 and 3 that a proved checker accepts, among them mainnet's SPL Token. On ARMv8-A a second compiler entry point, not yet the one we ship, needs no such checker: what it cannot cover it compiles without the optimizer. The proofs exposed nine defects in code generation that testing had missed. The second part, _fission_, records from bytecode how a transaction's outcome depends on contested state and keeps only that dependence in order. `emberdancer` puts both into Firedancer's sandboxed validator. A census of 200 consecutive mainnet slots shows why this helps: one market maker's quote updates take 76% of the time on the critical path and pass only a few words from one to the next. The same slots replay in 2.35~s on eight execution tiles, against 10.94~s for upstream Firedancer on as many tiles, and every signed bank hash is reproduced. We list what is proved, what is tested, and what is neither.

= Introduction <intro>

Every Solana validator has to execute every transaction and arrive at the same bits. After each slot the validators compare a hash of the bank, and one whose hash differs has left the chain. A bug in the compiler that translates on-chain programs to machine code is therefore a consensus failure, and possibly worse, since compiled code shares an address space with the validator. The programs are supplied by strangers, and so are their inputs.

At the same time the virtual machine has to be fast. A slot lasts 400~ms, and a validator that has fallen behind needs a multiple of the chain's rate to catch up. The existing just-in-time compilers for sBPF, Solana's dialect of eBPF, are tested and not proved. They are also simple: the one in Agave retires 783 million instructions on a set of mainnet calls for which ours needs 191 million (@vm). A faster compiler has to do more, and has more to get wrong.

Speeding up programs alone does not suffice either. Solana transactions declare the accounts they touch, and two that touch the same account, one of them for writing, must run in order. On mainnet these orders form chains, on average some 170 transactions long in a slot. Upstream Firedancer finishes our benchmark in 11.23~s on four execution tiles and in 10.94~s on eight. The added cores wait.

This paper reports on two systems that take up these two problems. `trjitt` is a compiler whose code generator is the subject of machine-checked proofs, and which is fast enough to compete with the unverified ones. `emberdancer` is a fork of the Firedancer validator that runs `trjitt` in its sandbox and removes most of the waiting between dependent transactions.

== Principles

Five decisions shaped the work. We state them here because most of the later sections are consequences of one or another.

*Prove the function that ships.* The compiler is a Lean program. Lean compiles it to C, and the theorems are about that same Lean program. There is no model of the compiler next to the compiler, and so no question whether the two agree. The price is that every optimization of the compiler's own speed, such as unboxed arrays or streamed emission, has to be proved equal to what it replaces.

*Let others write the machine.* An author who writes both the encoder of an instruction and the model it is checked against can make the same mistake twice, and the proof will go through. We use two models from outside, LNSym @lnsym for ARMv8-A and Zellic's @zellic for x86-64, and do not edit them.

*Leave the sandbox closed.* A validator's execution process may not open files, start threads or create executable memory. We treat this as given and move the compiler elsewhere (@validator).

*Give the runtime the last word.* The fission engine is an unverified C program. Nothing it proposes takes effect until the ordinary runtime has confirmed it at least once, and a share of its work is repeated for as long as it runs (@fission). What it records for later blocks also goes through a proved check, which accepts part of it (@kept).

*Measure before cutting.* The census of @census came before the optimizations, and it contradicted several of our expectations. We also report what we tried and dropped (@dropped).

== Contributions

+ *A census of mainnet execution* (@census): 136,961 transactions, with the critical path of each slot and, for each dependence on it, the words the later transaction really read.
+ *Whole-program theorems about emitted machine code* (@proofs), for a production compiler (@compiler) and against a formal semantics of sBPF in versions 0 to 3 (@semantics), on external models of x86-64 and ARMv8-A, down to the final bytes of every account.
+ *An anatomy of the defects found by proof* (@defects): nine miscompilations or metering errors in code that passed a large test suite, what each of them broke, and why testing did not find it.
+ *Vector and GPU code generators* (@vector) with theorems that stop at different distances from the hardware, and an account of where they stop.
+ *Fission* (@fission): a contract-agnostic method that turns a chain of dependent transactions into a parallel phase, a very short serial phase, and another parallel phase, with a soundness theorem for the model and an extension to concentrated-liquidity pools.
+ *An integration that leaves the sandbox alone* (@validator) and a measured ablation against upstream on the same hardware (@evaluation).

== What is verified

#figure(caption: [Parts of the two systems by the kind of assurance they have. Shading: Lean theorem about the shipped function, comparison with a reference by testing, or trust.], kind: image, small[
  #grid(columns: (1fr, 1fr), gutter: 4pt,
    grid.cell(colspan: 2, box3(proved)[*Loader, verifier, lifting* of sBPF versions 0 to 3]),
    grid.cell(colspan: 2, box3(proved)[*Optimizer pipelines* `Quick` and `Full`, for every program]),
    box3(proved)[*x86-64 code*, whole programs on Zellic's model], box3(proved)[*ARMv8-A code*, whole programs on LNSym],
    box3(proved)[*Fission executor*: model of the three phases; single *kept paths* that pass a check], box3(proved)[*AVX-512 selection and encoding*; *RDNA~2* for a subset],
    box3(tested)[C runtime: pages, threads, system calls, region tables], box3(tested)[`Lazy`, `Compact`, `Tiered` as wholes],
    box3(tested)[Fission engine in C, its code generator, the other kept paths], box3(tested)[Token programs in C, caches of hashes, keys and addresses],
    box3(trusted)[Lean kernel; Lean's compiler to C], box3(trusted)[The two machine models; the hardware],
    grid.cell(colspan: 2, box3(trusted)[Firedancer; reference semantics of sBPF, which agrees with Solana's runtime by test]))
  #v(2pt)
  #align(center)[#swatch(proved)[theorem] #h(10pt) #swatch(tested)[differential test] #h(10pt) #swatch(trusted)[trusted]]
]) <boundary>

@boundary gives the picture that the rest of the paper fills in. Two points in it deserve emphasis now. The theorems speak about one program's execution: calls into other programs are not in them. And the C code around the generated code is not verified. @limits returns to both.

Figures refer to `trjitt` at `6132725` and `emberdancer` at `1513406` unless we say otherwise. Both are research software. Neither has voted on mainnet.

= What mainnet executes <census>

== Method

We instrumented the replay of slots 482,658,242 to 482,658,441, which hold 136,961 transactions that call 740 programs. The virtual machine executed 6.05 billion compute units, and Solana's cost model charges 6.83 billion, because it adds units for signatures, locks and data. Votes do not appear: these blocks carry none as transactions.

Two runs supply the data. The first timed programs and system calls on one core with everything compiled in advance. The second ran in an interpreter that tracks which 8-byte words each transaction reads and writes, where a word counts as read only if the transaction had not fully written it before. Both reproduced the signed bank hash of every slot. Counts are exact. Times are good to a few percent, since the machine was shared, and include about 10~ns for reading the clock around each system call.

== Programs

#figure(caption: [The programs that take the most time in 200 slots. Calls are top-level and nested; token instructions that the runtime executes itself are counted for the token programs. The census identifies some programs only by address.], placement: auto, scope: "parent", table(
  columns: (1fr, auto, auto, auto, auto, auto, auto, auto, auto), align: (left, right, right, right, right, right, right, right, right),
  table.hline(), [*Program*], [*Top level*], [*Nested*], [*M units*], [*% units*], [*ms*], [*% time*], [*µs per call*], [*ns per unit*], table.hline(stroke: 0.5pt),
  [`dammHkt7`, proprietary AMM], [213,602], [0], [2,620.7], [43.3], [2,342], [31.0], [11.0], [0.89],
  [PumpSwap], [8,039], [9,581], [565.6], [9.3], [502], [6.7], [28.5], [0.89],
  [Associated Token Account], [22,727], [1,263], [291.0], [4.8], [327], [4.3], [13.6], [1.12],
  [Pump.fun], [2,956], [6,585], [271.8], [4.5], [275], [3.6], [28.8], [1.01],
  [`EtrnLzgb`], [7,559], [3,892], [201.8], [3.3], [185], [2.5], [16.2], [0.92],
  [Jupiter v6], [3,843], [5,840], [54.9], [0.9], [175], [2.3], [18.1], [3.20],
  [Raydium CLMM], [1,070], [1,666], [114.7], [1.9], [142], [1.9], [52.0], [1.24],
  [Orca Whirlpool], [565], [2,055], [93.1], [1.5], [120], [1.6], [45.6], [1.28],
  [BisonFi], [2,493], [2,873], [175.8], [2.9], [116], [1.5], [21.5], [0.66],
  [Meteora DLMM], [410], [4,170], [83.2], [1.4], [112], [1.5], [24.5], [1.35],
  [Raydium CPMM], [514], [2,596], [72.5], [1.2], [89], [1.2], [28.8], [1.23],
  [SPL Token], [20,763], [96,911], [15.0], [0.2], [67], [0.9], [0.6], [4.48],
  [Token-2022], [5,790], [46,406], [129.4], [2.1], [63], [0.8], [1.2], [0.49],
  [Meteora DAMM v2], [1,662], [2,048], [27.3], [0.5], [60], [0.8], [16.3], [2.21],
  [`BevFQ2LK`], [5,464], [0], [7.4], [0.1], [40], [0.5], [7.2], [5.32],
  table.hline())) <programs>

@programs shows a skewed distribution. One proprietary AMM, `dammHkt7`, executes 43.3% of all units in 213,602 calls. The next program, PumpSwap, has 9.3%. The tail is long and slow: the 710 programs outside the thirty largest account for 12.0% of units but 27.8% of time, since they run cold and call the runtime more often per unit.

Time per unit varies by more than a factor of ten, from below half a nanosecond for programs that compute to several for programs that mostly call others. Compute units are a poor predictor of time, which matters to anyone who schedules by them.

== System calls

#figure(caption: [The system calls that take the most time.], table(
  columns: (1fr, auto, auto, auto), align: (left, right, right, right),
  table.hline(), [*System call*], [*Calls*], [*ms*], [*ns each*], table.hline(stroke: 0.5pt),
  [`sol_memcpy_`], [19,795,438], [476.8], [24],
  [`sol_invoke_signed_rust`], [192,498], [227.0], [1,194],
  [`sol_try_find_program_address`], [180,685], [170.7], [954],
  [`sol_invoke_signed_c`], [49,533], [97.6], [2,017],
  [`sol_memcmp_`], [2,148,104], [78.1], [37],
  [`sol_secp256k1_recover`], [766], [62.5], [88,140],
  [`sol_log_`], [352,308], [35.7], [102],
  [`sol_memset_`], [1,050,447], [33.9], [32],
  [`sol_sha256`], [226,320], [19.1], [86],
  [`sol_get_clock_sysvar`], [290,645], [11.7], [41],
  table.hline())) <syscalls>

Programs copy memory 19.8 million times in these 200 slots (@syscalls), and more than three quarters of those copies are the market maker's. The glue answers 19.6 million of them from the region table without general address translation. All four memory calls together take about 0.6 of 7.6~seconds, timer included. Derived addresses cost more per call: 180,685 searches at 954~ns, most of it a test whether a hash is a point on the Edwards curve. Calls into other programs, 242,031 in the two calling conventions, cost one to two microseconds each, not counting the callee.

== The critical path

Two transactions are ordered if one locks an account for writing that the other names. For every slot we take the longest chain in two ways, by number of transactions and by time.

#figure(caption: [What orders consecutive transactions on the longest chains of 200 slots. Time is that of the later transaction.], placement: auto, scope: "parent", table(
  columns: (1fr, auto, auto, auto, auto, auto, auto, auto, auto), align: (left, right, right, right, right, right, right, right, right),
  table.hline(), [], table.cell(colspan: 4, align: center)[*Longest by number of transactions*], table.cell(colspan: 4, align: center)[*Longest by time*],
  [*Shared state*], [*edges*], [*%*], [*ms*], [*%*], [*edges*], [*%*], [*ms*], [*%*], table.hline(stroke: 0.5pt),
  [one proprietary AMM], [24,053], [70.3], [2,622], [86.4], [24,237], [83.9], [2,699], [75.8],
  [other pools], [7,862], [23.0], [214], [7.0], [3,006], [10.4], [258], [7.2],
  [other program state], [457], [1.3], [46], [1.5], [460], [1.6], [96], [2.7],
  [token accounts], [969], [2.8], [57], [1.9], [383], [1.3], [56], [1.6],
  [tip accounts], [64], [0.2], [5], [0.2], [88], [0.3], [16], [0.4],
  [fee payer's own chain], [569], [1.7], [47], [1.6], [556], [1.9], [51], [1.4],
  [other System accounts], [201], [0.6], [8], [0.3], [107], [0.4], [9], [0.3],
  [barriers], [58], [0.2], [5], [0.2], [58], [0.2], [37], [1.0],
  table.hline())) <chains>

*One market maker sets the pace.* As @chains shows, most of the critical path is the state of one proprietary AMM. One fee payer sends 86% of its quote updates, 119 in a slot, and those alone are 66% of the critical path. The chains hold 34,433 transactions when counted, some 170 per slot, joined by 34,233 edges. A validator that respects account locks finds a parallelism of only 2.5 to 3, however many cores it has.

#figure(caption: [Accounts on the longest chains by number. "Alone" counts edges that no other account explains.], table(
  columns: (auto, 1fr, auto, auto, auto), align: (left, left, right, right, right),
  table.hline(), [*Account*], [*Owner*], [*Edges*], [*Alone*], [*ms*], table.hline(stroke: 0.5pt),
  [`895iPhzw`], [prop AMM dammHkt7], [23,729], [92], [2,571],
  [`DZ7XfUqy`], [prop AMM dammHkt7], [23,617], [0], [2,562],
  [`9ZmkAjch`], [System], [21,303], [511], [2,302],
  [`3xcF5HdR`], [prop AMM dammHkt7], [8,063], [0], [874],
  [`FNrcQDHN`], [prop AMM dammHkt7], [6,132], [0], [664],
  [`H2jHE8Dp`], [Token-2022], [2,838], [720], [61],
  [`5YxQFdt3`], [Pump fees], [2,386], [888], [66],
  [`5csnFLkQ`], [Pump.fun], [1,044], [0], [25],
  table.hline())) <accounts>

*Few accounts, always together.* The three busiest accounts (@accounts) are named by the same transactions, so hardly any edge is due to one of them alone. The third is a System account: the maker's fee payer. A scheduler that found a way around one account would still be held by the other two.

#figure(caption: [Stretches of the longest chains, by number, that one account explains.], table(
  columns: (1fr, auto, auto), align: (left, right, right),
  table.hline(), [*Transactions in the stretch*], [*Stretches*], [*Transactions*], table.hline(stroke: 0.5pt),
  [2 – 3], [2,091], [4,930],
  [4 – 7], [828], [4,098],
  [8 – 15], [237], [2,411],
  [16 – 31], [47], [982],
  [32 – 63], [16], [725],
  [64 or more], [145], [24,451],
  table.hline())) <stretch>

*The long stretches hold nearly everything.* 145 stretches of 64 or more transactions contain 24,451 of the transactions on the chains (@stretch). There is less than one such stretch per slot. An engine that handles one long chain at a time therefore misses little. Beyond the longest chain, each slot has on average 8.9 accounts with a chain of 64 or more of their own, so once the maker is out of the way others follow close behind.

== What the later transaction needs <needs>

A lock says that a transaction may depend on another. The tracking run says whether it does.

#figure(caption: [For each edge of the longest chains by number: what the earlier transaction changed in the accounts the two share.], placement: auto, scope: "parent", table(
  columns: (1.5fr, auto, 1fr, 1fr, 1fr, 1fr), align: (left, right, right, right, right, right),
  table.hline(), [*Edge*], [*Edges*], [*Later one reads changed data*], [*of these, 1 to 8 words*], [*Only lamports, size or owner changed*], [*Nothing visible changed*], table.hline(stroke: 0.5pt),
  [one proprietary AMM], [24,053], [23,662], [23,652], [107], [284],
  [other pools], [7,862], [274], [192], [3,707], [3,881],
  [other program state], [457], [56], [48], [96], [305],
  [token accounts], [969], [16], [16], [73], [880],
  [tip accounts], [64], [0], [0], [39], [25],
  [fee payer's own chain], [569], [0], [0], [569], [0],
  [other System accounts], [201], [0], [0], [16], [185],
  [barriers], [58], [0], [0], [0], [58],
  table.hline())) <edges>

*The market maker's dependence is real but tiny.* On 23,662 of its 24,053 edges the later transaction reads data the earlier one changed, and on nearly all of those it reads no more than eight words (@edges). @maker shows which. Consecutive updates share four accounts. The first is never changed: each update stores to it what it already holds. The second is a ring of at least 516~KB, in which each update fills its own slot of about 500 words. What an update reads from its predecessor is the ring's cursor, two words, a sequence number, and the balance of the fee payer. Account locks cannot express this. Whole-account speculation does not help either, because the counters do change.

#figure(caption: [The four accounts that consecutive quote updates of the market maker share.], table(
  columns: (auto, 1fr, 1fr, 1.2fr), align: (left, left, left, left),
  table.hline(), [*Account*], [*Reads*], [*Writes*], [*Changes*], table.hline(stroke: 0.5pt),
  [`895iPhzw`], [the word at 0], [the word at 0], [nothing, in 26,616 transactions],
  [`DZ7XfUqy`], [the header of a ring, at 0 to 24], [the header and a slot], [the cursor at 8 and 16, and the slot],
  [one of several], [29 words], [the same 29], [the word at 40],
  [fee payer], [], [], [its lamports],
  table.hline())) <maker>

*Pools are locked far more often than they are changed.* Of 7,862 edges that are due to other pools, 274 carry pool data that the later transaction reads. For 3,707 more, only lamports, size or owner changed, and for 3,881 nothing visible did. The other 96.5% are mostly arbitrage attempts: a program locks a pool for writing, looks at its reserves, and finds nothing to do or fails.

This contrast explains why optimistic execution has little to offer here. Block-STM @blockstm and its relatives run transactions ahead of their turn and repeat those that read stale data. On these chains 84% of the conflicts are data the later transaction really reads. We estimated the best case, in which speculation past a single conflict is free and always right: it shortens the critical path by 1.09 times. With native code and validation of whole accounts the ceiling is 1.21 times.

== What locks make the host do <hostcost>

#figure(caption: [Accounts acquired for writing in 200 slots, by size, counted when they were released.], table(
  columns: (1fr, auto, auto, auto, auto), align: (left, right, right, right, right),
  table.hline(), [*Size*], [*Changed*], [*MB*], [*Not changed*], [*MB*], table.hline(stroke: 0.5pt),
  [up to 256 bytes], [184,744], [29], [465,162], [73],
  [to 1 KiB], [16,294], [8], [60,991], [36],
  [to 4 KiB], [150,842], [498], [85,153], [161],
  [to 16 KiB], [10,052], [76], [99,890], [836],
  [to 64 KiB], [848], [23], [669], [16],
  [to 256 KiB], [588], [60], [26,867], [4,804],
  [to 1 MiB], [26,905], [13,329], [207], [132],
  [larger], [1,142], [1,757], [204], [283],
  table.hline())) <sizes>

An account locked for writing has to be made private before it is written, copied back if it changed, and hashed. @sizes shows where the bytes are. The 13,329~MB in the class up to 1~MiB are the market maker's ring, which does change every time, by about 4~KB. The 4,804~MB in the class below are its first account, which never changes. Most accounts locked for writing are not written.

== Signatures

The slots carry 196,021 signatures by 13,804 keys, and the three busiest keys made a quarter of them. Nine out of ten signatures are by a key that signed another transaction shortly before.

== Consequences

The census set the agenda for the rest of this work.

+ Faster programs help twice, because the longest chain consists of program time. This is the case for a better compiler (@compiler).
+ The chain itself can be cut only by an executor that knows which words matter. This is the case for fission (@fission).
+ Copying and hashing whole accounts to change one slot of a ring is waste that no compiler removes (@validator).
+ Signers repeat, and so do derived addresses. Both can be remembered across processes.
+ Memory system calls, which we had expected to matter, do not.

*Limits of this census.* It covers 80 seconds of one day. The market maker hardly trades in the first 47 slots, and a change to its program would change the picture. Its source is not public, and our reading of the words as cursor and sequence number is a guess.

= sBPF and transaction memory in Lean <semantics>

The theorems compare machine code with a reference interpreter. This section describes that interpreter, which is adapted from `lean-svm-jit` @leansvm, and the memory it runs on.

== The instruction set

sBPF is a register machine with eleven 64-bit registers. `r0` holds results, `r1` to `r5` arguments, `r6` to `r9` survive calls, and `r10` is the frame pointer. Instructions take eight bytes, except that `lddw`, which loads a 64-bit constant, takes two such slots. Control flow is by relative branches, direct calls, indirect calls (`callx`) and `exit`. A program counts _compute units_, one per executed instruction and more for system calls, and stops when its budget is spent.

#figure(caption: [Differences between the four bytecode versions, as the reference semantics defines them. A dot marks a version that has the feature.], table(
  columns: (1fr, auto, auto, auto, auto), align: (left, center, center, center, center),
  table.hline(), [*Feature*], [*v0*], [*v1*], [*v2*], [*v3*], table.hline(stroke: 0.5pt),
  [Program moves `r10` itself], [], [•], [•], [],
  [Product, quotient and remainder class], [], [], [•], [],
  [Explicit sign extension of 32-bit results], [], [], [•], [],
  [`sub` with an immediate has operands swapped], [], [], [•], [],
  [No `neg`, `le` or `lddw`], [], [], [•], [],
  [Memory opcodes moved], [], [], [•], [],
  [`callx` register in the source field], [], [], [•], [],
  [`callx` register in the destination field], [], [], [], [•],
  [System calls resolved statically], [], [], [], [•],
  [Compare and branch on 32 bits], [], [], [], [•],
  [Read-only data at address 0], [], [], [], [•],
  table.hline())) <versions>

There are four versions (@versions), and they differ in more than new opcodes. The same bytes mean different things: `sub r1, 5` computes `r1 - 5` in versions 0, 1 and 3 and `5 - r1` in version 2. The difference that turned out to matter most for proofs is the first line. In versions 0 and 3 a call moves `r10` by one frame and nothing else writes it. In versions 1 and 2 the program moves it, by any amount and in a loop.

== Steps, faults and the meter

A machine state holds the registers, the program counter, the meter, the stack of call frames, memory, and a description of the last fault. The function `stepInsn` maps it to a next state or to a halt with one of eight exit codes. `runFuel` iterates it, with a bound on the number of steps that Lean needs for termination.

The order in which a step checks things is observable, because validators must agree on it. The meter is compared first: with no units left the program halts at the instruction it could not pay for. Then the program counter is checked, and an instruction is charged before it is executed, so a load that faults has been paid for. An unresolved direct call is reported before exceeded call depth, and for an indirect call the order is the reverse:

```lean
def stepInsn (prog) (sys) (st) : StepOutcome :=
  if st.cu ≤ 0 then .halt .outOfCompute st
  else if st.pc ≥ prog.numSlots then
    .halt .executionOverrun { st with cu := st.cu - 1 }
  else match prog.insns[st.pc]! with
    | none =>  -- second slot of an lddw
      .halt .invalidCallTarget …
    | some insn => …
```

A compiler wants to charge a whole block at once and to check several accesses together. Every case in which that would report another halt, another program counter or another number of units has to be found and handled. Most of the defects in @defects are such cases.

The second slot of an `lddw` is not an instruction, but control can reach it: through an indirect call, through a direct call that the verifier of version 3 accepts, or because a program names it as its entry point. The semantics halts there after charging one unit.

== Memory

Guest memory consists of read-only data, stack, heap and input, each at a fixed address, plus a table of further regions. The runtime maps each account of a transaction as a region of its own, up to 2,048 of them in our theorems, sorted, disjoint, and at most 4~GiB each. An access must lie inside one region. A store needs a writable one.

Accounts are copy-on-write. A transaction that locks an account for writing gets the shared version, and the first store makes a private copy, which moves the account in host memory. Native code reaches guest memory through host pointers, so a pointer that was valid before a store can be stale after it. The reference semantics knows nothing of this. It sees addresses and bytes. The machine-level theorems have to bridge the difference, and their conclusion therefore speaks about the pointer the region table holds _after_ the run (@statement).

== Overlapping region tables <overlap>

The host that @validator describes avoids copying a large account to change a few bytes. It marks the 4~KiB chunks that a transaction has made its own and shows native code the account in pieces: a run of marked chunks is a piece that can be stored to directly, and the rest calls the host on a store. Loads never call the host.

This is harder than it looks, because an access must lie inside one entry of the table. If the pieces were disjoint, an 8-byte load at offset 4,095 would cross from one into the next and be reported as an access violation in the middle of an account. So the pieces overlap. An entry that calls the host on a store goes on to the end of the account, over whatever follows, and the last seven bytes of a marked run belong to the entry after it (@pieces). All entries map an address to the same place.

#figure(caption: [An account of three chunks whose middle chunk is marked, as native code sees it. Its three table entries overlap.], kind: image, small[
  #grid(columns: (auto, 1fr, 1fr, 1fr), gutter: 3pt, align: horizon,
    [chunks], box3(trusted)[not marked], box3(proved)[marked], box3(trusted)[not marked],
    [entry 1], grid.cell(colspan: 3, box3(tested)[from 0 to the end: a store calls the host]),
    [entry 2], [], box3(proved)[direct store], [],
    [entry 3], [], [], box3(tested)[from 7 bytes before: a store calls the host])
]) <pieces>

Until recently our lookup theorems assumed disjoint entries and did not cover such tables. They now do. `CoherentOverlappingTable` states what a table must satisfy: entries sorted by address, each a part of one account, all entries of an account translating alike, and each entry that stops short of its account's end overlapped by a later one for at least seven bytes. #decl("glue_coherent") proves that the table a model of the host's code builds satisfies it, for any accounts and any marks:

```lean
theorem glue_coherent
  (hok : ∀ A ∈ accts, A.Ok)
  (hap : accts.Pairwise fun A B =>
     A.stop ≤ B.base.toNat) :
  CoherentOverlappingTable accts (glue accts)
```

Given a coherent table, a load through any entry that holds it reads the right host address (#decl("overlap_lookup_load_sound")), a store that does not ask the host touches marked chunks only (#decl("overlap_lookup_store_marks_all_chunks")), and the x86-64 search always finds an entry (#decl("last_holds")).

Which entry serves an access depends on the lookup, and here the two targets part. The x86-64 helper searches for the last entry that starts at or below the address. For a store to a marked chunk that is the direct one (#decl("last_direct")). The ARMv8-A helper walks the table from the front and takes the first entry that holds the access. In @pieces that is entry~1, which calls the host although the chunk is marked. The host marks it again, the walk finds the same entry again, and the store is reported as a violation. #decl("first_match_refuses_marked") is a proved counterexample of three chunks. The host therefore splits accounts on x86-64 only. On ARMv8-A the first store opens all of an account.

Three more proved examples show that nothing in the construction is optional: letting a marked run extend past its end loses writes (#decl("tooth_run_past_its_end")), and trimming either kind of piece refuses legal loads (#decl("tooth_run_not_trimmed"), #decl("tooth_trapping_piece_stops")). The construction in Lean was written by reading the C code. That the C code builds this table is tested, not proved.

== System calls

A system call is a function from a machine state to a next state or a halt. #decl("solanaBuiltinSyscallHandler") implements the built-in ones: memory, logging, SHA-256, return data, sysvars and derived addresses, with the runtime's charges and the order of its checks. It is a pure function, so it can stand in theorems and be run against Agave.

Compiled code relies on a few properties of these handlers, which `TargetSyscallWf` lists: a call that returns keeps `r10`, the address of the read-only data and the place, size and rights of the stack. #decl("solanaBuiltin_targetWf") proves them for the built-in handler. Calls into other programs are missing. They would need a statement about nested runs, which we have not written.

= The compiler <compiler>

`trjitt` takes an ELF file, checks and relocates it, verifies the bytecode, lifts it to an intermediate form, optimizes, plans machine code for a target and emits it. @pipeline shows the stages.

#figure(caption: [The compiler. All stages shown are Lean functions; the planner is shared by both CPU targets.], kind: image, small[
  #box3(plain)[ELF file → relocation → verifier (versions 0 to 3)]
  #arrow
  #box3(plain)[*Lifting* to slots of 16 bytes, with the original text kept beside]
  #arrow
  #grid(columns: (1fr, 1fr), gutter: 4pt,
    box3(proved)[*`Quick`*\ one forward walk over four facts, then frame accesses and windows],
    box3(proved)[*`Full`*\ `Quick`, window chains, two sweeps of dead-code removal, macro fusion])
  #arrow
  #box3(plain)[*Machine plan*: blocks, slices, guards, cold paths, entry table]
  #arrow
  #grid(columns: (1fr, 1fr), gutter: 4pt, box3(plain)[x86-64 emitter\ (one or several threads)], box3(plain)[ARMv8-A emitter\ (one or several threads)])
]) <pipeline>

== Intermediate form

The intermediate program is an array of slots, one per slot of bytecode, 16 bytes each, held as unboxed bytes:

```lean
structure PackedIrProg where
  version  : Version
  cfg      : AgaveConfig
  entryPc  : Nat
  numSlots : Nat
  slots    : ByteArray   -- 16 * numSlots
  leaders  : BitSet      -- block starts
  rawText  : ByteArray   -- 8 * numSlots
```

Three choices in it do much of the work.

_One slot per bytecode slot._ An optimized operation stands where the first of the instructions it replaces stood, and the slots behind it stay. Program counters in the intermediate form are therefore program counters of the guest, which is what a halt must report, and no pass has to maintain a map.

_The original text stays._ An indirect call may land in the middle of a block, where optimized slots make no sense. From there the program runs its original text on a slow path until it reaches the next block start.

_No boxes._ A slot is two machine words with a tag, not a Lean object. Pattern matching goes through a view, #decl("IrOpView"), that is decoded on demand. Loops over slots compile to loops over memory, and an audit of the generated C checks that they do.

A pass is a value of a structure that carries its own proof:

```lean
structure VerifiedPackedPass (runFuelFn) where
  run        : PackedIrProg → PackedIrProg
  entryPc_eq : ∀ p, (run p).entryPc = p.entryPc
  wf         : ∀ p, PackedIrWf p → PackedIrWf (run p)
  sound      : ∀ p sys, SyscallPcWf sys →
    ∀ fuel st, EntryState p st →
      OutcomeObsEq (runFuelFn (run p) sys fuel st)
                   (runFuelFn p sys fuel st)
```

`OutcomeObsEq` compares exit code, program counter, units, frames and memory, and after a successful exit also `r0`. Because `sound` holds for every number of steps, a pass cannot trade a run that ends for one that does not. Passes compose, and so do their proofs. Nothing is validated when the compiler runs.

== `Quick`

#decl("optimizePackedQuick") visits the blocks once, in reverse postorder, and tracks four kinds of facts at the same time: which registers are copies of which, which are another register plus a constant, which stack slots hold the value of a register, and which hold what is about to be stored. From these it replaces operands, turns reloads of spilled values into moves, and drops stores that change nothing. The four analyses share one walk, which keeps `Quick` cheap. The proof is modular: each analysis comes with its own invariant, and one theorem covers their product.

*Frame accesses.* In versions 0 and 3 the address `r10` plus a constant between minus one frame and zero needs no check at all. `Quick` turns such loads and stores into operations that compile to one instruction. Their safety rests on two theorems. #decl("frameAccess_in_stack") says that at every state a program can reach, `r10` is a function of the call depth, so the access falls inside the stack:

```lean
theorem frameAccess_in_stack (hp : FrameSafe p)
  … (hcov : StackCovers p.version p.cfg base len
       (st0.vm.getReg 10))
  (hr : PackedReach p sys st0 st)
  (hlo : -(p.cfg.stackFrameSize : Int) ≤ off.toInt)
  (hhi : off.toInt + (w.bytes.toNat : Int) ≤ 0) :
  base ≤ (st.vm.getReg 10 + …).toNat ∧
  (st.vm.getReg 10 + …).toNat + w.bytes.toNat
    ≤ base + len
```

`StackCovers` is what the caller has to provide, and the C entry point evaluates the same inequalities. The second theorem, #decl("optimized_manualFrames_checked"), says that for programs that move `r10` themselves neither pipeline leaves an unchecked access in its output. It exists because once one did (@defects).

*Windows.* Other accesses need a lookup of the region. Neighbouring ones usually go to the same region, for example to the fields of one structure. A _window_ is a register that holds the host address for a guest base after one check that covers a whole span. `Quick` groups accesses with an unchanged base register into runs and gives each run one of two windows.

== `Full`

`Full` is `Quick` followed by four more stages:

```lean
theorem optimizePackedFusedFull_run_eq p :
  optimizePackedFusedFull.run p =
   macroAndBranchFusionPass.run
    (deadDefElimPass.run (deadDefElimPass.run
     (chainWindowPass.run (optimizePackedQuick.run
      (DirectEntries.specialize.run p)))))
```

`DirectEntries` (#decl("optimizePackedFusedFull_run_eq")) separates blocks that only indirect calls can reach from those that direct control flow reaches, so that the former do not cut the latter. `chainWindowPass` aligns windows along fall-through edges, so that a chain of comparisons shares one check. Two sweeps remove definitions that nothing reads. The last pass fuses idioms.

*Macros.* @macros lists the idioms, nineteen in all, most of which become one to four machine instructions. They are how compiled Rust looks after LLVM has lowered it to sBPF, which lacks rotates, conditional moves, wide arithmetic and vector registers.

#figure(caption: [Idioms that the last pass of `Full` fuses.], table(
  columns: (auto, 1fr), align: (left, left),
  table.hline(), [*Group*], [*What is recognized*], table.hline(stroke: 0.5pt),
  [Rotates], [two shifts and an `or`, in 64 and 32 bits],
  [Selection], [a branch around one or two moves: conditional move, Boolean result, saturating subtraction, minimum, maximum],
  [Extension], [pairs of shifts that extend from 8, 16 or 32 bits, with sign or zero],
  [Fields], [shift and mask],
  [Address arithmetic], [shift and add; copy and add a constant],
  [Wide arithmetic], [128-bit addition and subtraction with carry],
  [Division], [64- and 32-bit division by a constant],
  [Key comparison], [four 8-byte loads from each of two addresses, compared, and a branch],
  [Pairs], [two adjacent 8-byte loads or stores through one window],
  table.hline())) <macros>

The idioms cover several slots, and a branch into the middle of one would find instructions that are no longer there. Each candidate is accepted only with a proof that no edge of the control-flow graph enters it from outside, and the rule that accepts it is itself certified. One consequence for metering: an idiom with a branch in it costs different amounts on its two sides, and the compiled code has to charge each side what the guest would have paid.

*Division by constants.* Compilers replace division by a constant with a multiplication by a rounded reciprocal @granlund. Finding the multiplier involves a search with corner cases. `trjitt` computes a multiplier, checks it, and falls back to a division instruction if the check fails, so correctness does not depend on the search. Since the ARMv8-A proof needs to know that a multiplier is always found, #decl("chooseUdiv64Magic_isSome") proves that the check never fails for a divisor other than zero.

== From slots to machine code

*Blocks and the meter.* The planner turns slots into blocks. A block charges its highest cost once, at its head. If the units do not suffice, control goes to a _cold_ path, which gives the charge back and runs the block one instruction at a time until the units are spent, or until it turns out that a cheaper side of a branch fits after all. An operation that faults in the middle of a block jumps to a stub that refunds what the rest of the block would have cost.

*Slices.* Within a block, a slice is a run of operations behind one or two window checks. If a check misses, because the span crosses a region or falls outside, the slice is executed by a small interpreter for single operations that is part of the image and shared by all slices. This keeps the hot path free of tests and avoids emitting each block twice.

*Registers.* On x86-64 the ten general registers of the guest are pinned to host registers (@regs), so blocks agree on where everything is. With every general register taken, vector registers that would otherwise lie idle hold what has to survive: window addresses during instructions that need `rdx` or `rcx`, windows of up to six earlier slices, and copies of stack slots that were written recently.

#figure(caption: [Register use on x86-64.], table(
  columns: (auto, 1fr), align: (left, left),
  table.hline(), [*Host*], [*Holds*], table.hline(stroke: 0.5pt),
  [`rbx`, `rdi`, `rsi`, `r8` – `r14`], [guest `r0` to `r9`],
  [`rbp`], [host address of the current frame's top],
  [`r15`], [compute units left],
  [`rdx`, `rcx`], [the two windows],
  [`rax`], [scratch],
  [`xmm5`, `xmm6`], [windows across multiplications, divisions and shifts],
  [`xmm7` – `xmm12`], [windows of earlier slices],
  [`xmm13` – `xmm15`], [copies of stack slots],
  table.hline())) <regs>

*Loops.* A hot loop of a single block is emitted as four copies behind one check that the meter covers all four, plus a copy that pays for itself. #decl("spin_loop_run") proves one such loop right for every counter and every meter, as machine code.

*Branch ranges.* x86-64 branches have a short and a long form, and choosing them is a fixpoint computation, since shortening one branch can bring another into range. ARMv8-A conditional branches reach 1~MiB, less than the size of some mainnet programs, so its code is laid out in islands of at most 640~KiB, each with its own cold code.

== Speed of the compiler

A verified compiler written in a functional language is usually slow, for reasons that have little to do with the proofs: boxed values, short-lived tuples, and lists of blocks that do not fit in the cache. We rewrote every hot loop to work on flat arrays and proved each rewrite equal to the simple version, which Lean then replaces at compile time. The x86-64 emitter does not build the plan of a program in memory. It streams blocks from the planner to emission, which cut cache misses over 106 programs by 39.5%.

Emission runs on several threads. Workers emit ranges of blocks, and a linking step joins them. #decl("buildMachPlanWithWorkers_eq") says that the plan does not depend on their number, and #decl("parallel_blocks") that the joined bytes are those of the serial compiler, given ranges that each worker emits correctly. Validators must be able to compare compiled code across machines, so the absence of any dependence on timing is a requirement and not a nicety.

#figure(caption: [Modes, with the size of native code for the 106 programs of one mainnet slot and the time to compile them all on 16 cores.], table(
  columns: (auto, 1fr, auto, auto), align: (left, left, right, right),
  table.hline(), [*Mode*], [*What it does*], [*MB*], [*ms*], table.hline(stroke: 0.5pt),
  [`Lazy`], [one scan ahead; compiles regions of up to 24 blocks when first reached], [9.36], [28.5 – 65.7],
  [`Compact`], [every block, no optimizer, compact tables], [92.99], [274.6 – 336.1],
  [`Quick`], [one optimizing walk], [187.02], [1,259.6],
  [`Full`], [all passes], [248.34], [1,961.8],
  [`Tiered`], [`Lazy` first, then `Quick` and `Full` in the background], [], [],
  table.hline())) <modes>

@modes compares the modes. For comparison, Agave's compiler takes 373.6~ms on one thread for the same programs and produces 235.81~MB. `trjitt` is much slower at compiling: on the five venues of @evaluation `Quick` takes 13 to 16 times as long as Agave. That is the reason for tiering, for the store of compiled code, and for compiling in processes of its own.

= Proofs about machine code <proofs>

== The machine models

For ARMv8-A we use LNSym @lnsym, a Lean model of the instruction set that its authors tested against hardware. For x86-64 we use the decoder and semantics of Zellic's verification project @zellic, which also models a Linux process around the processor: page tables, files, signals. The copies in our tree are parts of the upstream repositories, and we compared them byte by byte with the pinned upstream commits: no file differs.

Both models take bytes. A step fetches at the program counter, decodes, and executes. Our theorems therefore cover the instruction encoder, branch displacements and the layout of the image, not just the choice of instructions. The x86-64 model leaves flags that the manual calls undefined to an oracle, and the theorems hold for all its answers, so no proof can rely on what a particular processor does with them.

The models do not include everything. Instruction timing and speculation are absent, and our theorems concern a single thread. On ARMv8-A the instruction cache does not see data writes by itself. The C runtime has to flush it, and the theorems start from an image that is in place.

== Statement <statement>

The main theorems speak about the machine from the call by the C host to the return. #decl("full_solana_run_mem") on x86-64 says, slightly shortened:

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

*Premises.* The program passes the verifier and has fewer than 2#super[23] slots, that is 64~MiB of text. On x86-64 its version is 0 or 3 if it was optimized, and its image is under 2~GiB/3; on ARMv8-A the checks cover the image. #decl("coverB") is a Boolean check on the program and its plan (@coverage-check). `TxBegins` describes a transaction at its start: the four standard regions at their addresses, the writable stack at its configured size, and the accounts. Contents are arbitrary, and so are the registers other than `r10`. The parameter `cow` says which writable accounts are still shared.

*Conclusion.* #decl("TxRunsMem") unfolds to: there is a number of machine steps after which the image, started in the state of a C call, has returned to its caller. The stack pointer and the registers that the calling convention protects are as before. The context structure, which the caller reads, holds the guest's exit code, remaining units and halt position, and after a successful exit the result. After a successful exit the caller also finds the guest's final bytes in every memory region and every mapped account. An account that a store made private is read through the pointer that the region table holds at the end.

The conclusion has one alternative: the interpreter's own step bound ran out while units were left. This is an artefact of `runFuel`, not a behaviour of programs. Every instruction costs at least one unit, so with more steps than units it cannot occur.

*The host.* Compiled code leaves the image at system calls and when a store meets a shared or growing account. What happens there is not the image's doing. A contract, #decl("HostCallContract"), says what one such call may do: follow the calling convention, answer a store fault by making the account private or by reporting an error, and answer a system call as the handler in the reference semantics does. The simulation holds for every host that meets it. The transaction theorems instantiate it with a model host and one fixed placement of image, context, stack, heap and tables in host memory. The model host is constructed in Lean, so the contract can be met. That our C code meets it is tested, not proved.

== What holds for which programs

#figure(caption: [Whole-program results, and blocks of mainnet's SPL Token that the coverage check accepts. The check is all or nothing for a program.], placement: auto, scope: "parent", table(
  columns: (0.8fr, 1.3fr, auto, 1.6fr, auto), align: (left, left, right, left, right),
  table.hline(), [*Mode*], [*x86-64*], [*SPL Token*], [*ARMv8-A*], [*SPL Token*], table.hline(stroke: 0.5pt),
  [no optimizer], [every verified program, all versions, any entry; image under 2~GiB/3], [3,546 / 3,546], [every verified program, all versions, that is not entered in the second slot of an `lddw`; computed check that branches reach, implied by an image under 1~MiB], [3,546 / 3,546],
  [`Quick`], [every program of versions 0 and 3 that `coverB` accepts], [3,546 / 3,546], [every program that the two checks accept], [3,546 / 3,546],
  [`Full`], [every program of versions 0 and 3 that `coverB` accepts], [3,644 / 3,644], [every program that the two checks accept; not yet this one], [3,474 / 3,644],
  [any, through a second entry point (@adequate)], [—], [], [every verified program, all versions, any entry; branches reach], [all, see text],
  [`Lazy`, `Compact`], [parts of the runtime; no whole-program theorem], [], [not generated for this target], [],
  table.hline())) <coverage>

@coverage summarizes the state. There are three levels.

*Without the optimizer* nothing about the program needs to be checked. On x86-64, #decl("lifted_universal_tx_run_mem") covers every verified program, including those of versions 1 and 2 that move `r10` out of the stack and make system calls there, and those entered in the middle of a wide load, which halt right behind the prologue. On ARMv8-A, #decl("lifted_checks") derives the two checks for every verified program that starts at an instruction, from one computation on the layout.

*With the optimizer* the theorems apply to programs that a checker accepts.

*Through a second compiler on ARMv8-A* the optimizer is allowed and nothing is checked by the user of the theorem. We describe both in turn.

== The coverage check <coverage-check>

The planner and emitter have many cases: kinds of slices, window hand-overs, spills, macros behind checks. The simulation theorem covers most of them and not yet all. `coverB` computes whether a given program and plan stay within the covered cases, and #decl("covered_of_check") proves that acceptance implies the premises of the simulation. This is translation validation in the sense of Pnueli et al. @pnueli98, with a proved validator, and it is used by the theorem and not by the compiler: no program is rejected or slowed down at run time.

The check runs over all blocks and must accept each. For SPL Token on x86-64 it does, under both pipelines. On ARMv8-A two checks, #decl("arm64CoverB") for the hot code and #decl("stepperB") for blocks that the guest cannot pay for, play this part, and the theorems have the same names. Under `Full` 170 blocks of SPL Token are refused there: 115 hand a checked window on to the next block, 43 hold a paired load behind a window check, and 12 replay a slice in native code instead of on the shared interpreter for single operations.

Two caveats belong here. We have no theorem that these checks accept whatever the optimizers write, so the optimized results hold program by program. And the counts come from running the check natively. For SPL Token the theorem thus depends on one evaluation outside the kernel. For small programs the kernel evaluates everything. #decl("windowed_run") is a fully optimized program of seven instructions whose blocks share a window check, proved right for every meter and every register value with no premise left over. #decl("pair_run") stores two words into a copy-on-write account, and the caller finds them there. It keeps two bounds on the image size as premises.

== An adequate compiler for every program <adequate>

What a check refuses need not be left unproved. On ARMv8-A the function #decl("compileArm64Target") compiles a program that passes both checks exactly as `compileArm64` does. For any other it goes back to the text the program came from and compiles that without the optimizer, for which the general theorem holds. #decl("pipeline_adequate") states the result. For every verified text, compiled without the optimizer or through `Quick` or `Full`, of every version and with every entry point, if the image fits the branch ranges, then the image is adequate: it simulates the program under every host that meets the contract, starts from every C call, and shows the caller exit code, units, halt position and result. No coverage check is left as a premise.

The proof needs a small lemma of general use. The image is a compilation of the unoptimized program `b`, but the claim is about the optimized one, `p`. #decl("transfer") turns a simulation of `b` into one of `p` whenever the two programs end every run alike, for every number of steps. It refers to no property of the target:

```lean
def transfer
  (S : PackedSegmentSimSpec M packedSemantics b sys)
  (F : Flat b sys) (E : RunsAs p b sys) :
  PackedSegmentSimSpec M packedSemantics p sys
```

That the program came from its text is computed too: the compiler verifies the text again and compares.

Three limits apply. For SPL Token under `Full` this means unoptimized code on ARMv8-A, so the theorem is bought with speed. The conclusion does not speak of the final bytes of accounts, unlike that of `TxRunsMem`. And the C library still calls `compileArm64`, so the shipped compiler is the one with the checks.

== How the simulation is built

The proof relates three machines: the bytecode interpreter, the interpreter of the intermediate form, and the processor. The first two are connected by the theorems of @compiler. Between the second and the third stands a simulation whose unit is not an instruction but a _segment_.

*Why not step by step.* The guest pays for each instruction, the image for each block. In the middle of a block the meter in `r15` is not the guest's meter. The relation between the machines therefore holds at the heads of blocks. Within a block a weaker one holds, in which the host's meter is the guest's minus what is prepaid. A fused idiom takes the guest several steps at once, and here the semantics of the intermediate form says for each intermediate step what the guest's state would have been, so that a run whose step bound ends in the middle of an idiom is accounted for.

*Slots.* At the bottom is one theorem per kind of slot: from a state that satisfies the relation before the slot, the bytes the emitter writes for it take the processor to a state that satisfies it after the slot, or to the fault stub. These theorems hold in a buffer to which the emitter will still add. A separate argument about patches shows that filling in branch targets later changes only the bytes it should.

*Blocks and programs.* Slots are chained into slices, slices into blocks, and blocks along the control-flow graph. The last step is an induction over the step bound of the interpreter that knows nothing about either processor. Faults, exhausted budgets, missed window checks, system calls, calls and returns, and indirect calls into the middle of a block each have a path of their own through this structure.

*Memory.* The invariant that ties guest regions to host memory is the hardest to state. It must say that the regions, the image, the context and the native stack do not overlap, that the table in memory describes the accounts, that a window register, if it is not zero, is the host address of its guest base for the span that was checked, and that a store through any of these keeps all of it true. A store to a shared account calls the host, which moves the account, and every window into that account dies. The second defect of @defects is what happens when the planner does not know this.

== A single contract, and why it has no instance <contract>

We planned a single interface, #decl("VerifiedTarget"), that a backend implements once for all intermediate programs. The end-to-end theorems take it as a parameter. There is still no instance on either target.

The reason is instructive. In its first form the obligation was false. It quantified over all intermediate programs that satisfied a simple well-formedness condition, and there are such programs that no pass produces and that the backend compiles wrongly. We found this out not by a failed proof but by running random intermediate programs natively, and have since narrowed the contract, #decl("TargetIrWf"), step by step.

#figure(caption: [What a backend may assume of an intermediate program. Each clause is proved for the output of both pipelines on verified programs.], table(
  columns: (auto, 1fr), align: (left, left),
  table.hline(), [*Clause*], [*Meaning*], table.hline(stroke: 0.5pt),
  [`operands`], [operand shapes are ones the decoder or optimizer writes],
  [`tails`], [a paired access or key comparison stands before the accesses it was fused from],
  [`fits`], [no operation caches a window for later ones or costs more than a unit per slot],
  [`frames`], [unchecked frame accesses stay in the current frame],
  [`rawOps`, `text`], [with indirect calls, the original text is well formed where control may land],
  [`heads`], [blocks start at operations],
  [`slots_lt`], [at most 64 MiB of text],
  [`noGaps`], [no gaps between stack frames],
  [`callDepth_pos`], [room for at least one frame],
  table.hline())) <irwf>

Most clauses of @irwf were added because something went wrong without them, and for several there is a proved example. `scribble` is a system call that aborts and changes `r10` on the way, which the handler contract excludes (#decl("scribble_excluded")). `gapped` is a program whose indirect call returns to a slot that starts no block (#decl("gapped_excluded")). With a call depth of zero the first frame has no stack (#decl("depth_gap")).

What remains is, on x86-64, the optimized blocks that `coverB` refuses in some programs, and on ARMv8-A also programs that no pipeline makes. The whole-program theorems above do not go through this interface and are not affected.

== Proof engineering

The development at the pinned commit has 749 Lean files and 500 of them belong to the backends. The rules below kept it manageable.

*No large decision procedures.* Lean can discharge bit-vector goals by a verified SAT checker, but only by trusting compiled code. We do not use it, and a script rejects its use anywhere. Instead a set of tactics turns fixed-width arithmetic into linear arithmetic over natural numbers, which Lean's `omega` decides with a proof the kernel checks. This costs time when the proof is written and none in what has to be trusted.

*The kernel as evaluator.* Where a concrete program is involved, the kernel runs the compiler. This works for small programs and needs care: the emitter keeps shared stubs in a hash map, whose index is a machine word of unknown width, and the kernel cannot compute with that. The proof looks the stub up by the laws of the map instead.

*Audit.* A tool walks every compiled constant and rejects any dependence on axioms beyond Lean's three standard ones, as well as theorems with an unused premise, a premise that is `False`, or one that repeats the conclusion. Such theorems are easy to produce by accident and check without complaint. Its last complete run, at commit `f8577ce`, covered 64,369 theorems in 458 modules, most of them small lemmas about machine steps. Newer files have passed the textual checks and the axiom gate that each main theorem carries, but not a complete audit.

*Witnesses.* A theorem whose premises cannot be met is true and useless. For the main ones we prove that some program, host and state satisfy them. This is not a formality. A host contract for ARMv8-A store faults turned out to be unsatisfiable, and only the attempt to build a host showed it.

= Defects found by the proofs <defects>

#figure(caption: [Defects in shipped code generation, found while proving it, each fixed with a regression test or theorem.], placement: auto, scope: "parent", table(
  columns: (auto, 1fr, auto, auto), align: (left, left, left, left),
  table.hline(), [], [*Defect*], [*Target*], [*Fix*], table.hline(stroke: 0.5pt),
  [1], [`or64 r1, 0; jeq r1, 0` left out its compare and branched on stale flags], [x86-64], [`c0e65db`],
  [2], [A copy-on-write store inside a guarded run of accesses moved the account while a register still held its old address], [both], [`8c83ca2`],
  [3], [Two equal public keys could compare unequal when one crossed a region boundary (`Full`)], [x86-64], [`a1f6210`],
  [4], [A trap in a block that charges more than 65,535 units refunded only 16 bits of the unspent charge], [x86-64], [`ba3f6b9`],
  [5], [Macro fusion could swallow a branch target in a program without indirect calls], [both], [`ba3f6b9`],
  [6], [An underfunded block on the cheaper side of a conditional move reported that units had run out when some were left], [ARMv8-A], [`2091496`],
  [7], [Faults in one cold path left out the halt position, and could jump to an unrelated address in images over 1~MiB], [ARMv8-A], [`2091496`],
  [8], [A call into the second slot of a wide load cut its block in half, and a successful program reported an overrun], [both], [`9600b15`, `9222cee`],
  [9], [Unchecked accesses through `r10` could leave the guest stack in programs that move `r10` themselves (versions 1 and 2)], [both], [`e2fef64`],
  table.hline())) <defecttable>

@defecttable lists what the proofs found. Before them the compiler had been fuzzed against the interpreter and had replayed mainnet blocks with correct bank hashes. This section goes through the defects one by one: the code, the invariant that failed, and what a test would have needed. The reasons why testing missed them are our reading, after the fact.

== Stale flags <d1>

The guest computes a value and branches on whether it is zero. x86-64 arithmetic sets the zero flag, so the emitter fuses the pair and leaves out the compare:

```
guest                     emitted
  sub64 r1, 1               sub rdi, 1
  jeq   r1, 0, target       je  target

  or64  r1, 0               (nothing)
  jeq   r1, 0, target       je  target     ; wrong
```

A second rule says that adding, subtracting, or-ing or xor-ing the constant zero needs no instruction. Each rule is right. Together they leave a branch that reads the flags of whatever came before, often the subtraction that charged the block.

*What failed.* The proof of the fused slot needs, after its first half, that the zero flag equals "the result is zero". For the empty instruction sequence the only thing known about the flags is what held before, and nothing does. #decl("fusedFlagsExact") now names the condition under which the compare may go, and it asks for an instruction that sets flags.

*Why tests missed it.* An `or` with zero is a no-op that no compiler writes, and a random generator has to produce it directly before a branch on the same register against zero, with flags that happen to say the opposite. The regression test, `tests/fused_identity_latch.c`, does so for all four operations.

== A window outlives its account

```
r6 = [r1]       ; window A over the account
r7 = [r3]       ; window B over another account
[r4] = r2       ; plain store, and r4 == r1
r0 = [r1]       ; through window A: must be r2
r8 = [r3 + 8]
```

The planner puts these accesses into one slice with two windows. The store goes through `r4`, about which nothing is known, so it takes the general path. If the account is still shared, that path calls the host, which copies the account and changes the region table. Window~A still points into the shared copy. The load returns the old value.

*What failed.* The memory invariant says that a nonzero window register is the host address of its base. The specification of the store helper says that the host may move the account. The two do not compose. Since the planner is shared, both targets were affected. A slice now ends before any store that is not made through a window.

*Why tests missed it.* Two registers must hold the same address without the compiler's knowledge, the account must still be shared at the store, and the loads on both sides of it must share a slice with a second base. The reference interpreter knows no copy-on-write, so a comparison with it finds the error only if the harness supplies a shared account and models its move.

== Equal keys that compare unequal

Comparing two 32-byte public keys takes the guest sixteen instructions: eight loads, four exclusive ors, three ors and a branch. `Full` fuses them into one vector comparison behind two window checks. If a check misses, for example because a key lies across two adjacent regions, the slice is replayed instruction by instruction. The fused operation stands in the place of the first load, so the replay has to reconstruct that load, and it took the destination register from the first exclusive or.

An exclusive or has two operand orders. The matcher accepted both, and the replay assumed one. In the other order the reconstructed load wrote the register of the second key, the next load overwrote it, and the comparison worked with a register that had never been loaded. Two equal keys came out as different. In a program that checks an owner or a signer, that means a wrong failure; with the sense of the branch reversed, a wrong success is conceivable.

*What failed.* The replay must take the guest through its own states. After the reconstructed slot the two machines disagreed on a register. The same commit fixed a second mistake in the native replay, which left the loop at the first differing word, although the guest loads all eight words before it branches and so must fault on a later word that lies outside its region.

*Why tests missed it.* The operand order is chosen by the compiler that produced the program, and keys that cross a region boundary are rare. The regression test tries every order for each of the four words, with keys that run into another region or past the end of theirs.

== Sixteen bits of refund

A block is charged at its head. If an instruction in the middle faults, a stub gives back what the rest would have cost. The stub finds the amount in a table whose field has 16 bits. A block can be longer than 65,535 instructions, and then the refund was cut off, and the reported remainder too small.

*What failed.* The theorem on the stub, #decl("allocFaultStub_refund"), states that the parts of the refund add up to its value. For a field of 16 bits this needs a bound that nothing supplies. The stub now adds the high part itself.

*Why tests missed it.* It takes a block of that length that faults early. Such a block is legal, if odd, and the remaining units feed into the transaction's charge, on which validators must agree.

== A branch into a fused idiom

```
0: jeq   r2, 0, → 2
1: and64 r1, 7      ┐ fused into
2: jeq   r1, 0, → 4 ┘ one operation
3: mov64 r0, 1
4: exit
```

Slot~2 is a branch target and must survive as a slot of its own. The fusion pass looked at the set of block starts to exclude such spans, and checked the branches themselves only in programs with indirect calls. An earlier stage may take a target out of the set of block starts. Then a span with a branch into it was fused, and the branch arrived at a slot whose operation no longer existed.

*What failed.* The simulation of a fused span assumes that control enters at its first slot. The proof asked for this fact in every program, and only programs with indirect calls provided it. The check now counts the edges of the control-flow graph for every program, and #decl("interiorTarget_not_fused") keeps the example above.

== Units left, but not reported

This and the next defect lie in the cold paths of the ARMv8-A backend. A block is charged for its most expensive way through. When the units do not cover that, a cold path takes the charge back and replays the block one instruction at a time. A conditional move stands for a branch around a move, whose two sides cost different amounts. If the guest took the cheap side, the replay reached the end of the block with units left, and stopped there with "out of units".

*What failed.* At the end of the replay the proof has to show that the guest has halted. It has not, and it goes on. The replay now jumps to the next block, whose own head decides.

*Why tests missed it.* The budget has to fall in a window of one unit. The test that covers it now, `tests/cold_replay.c`, runs small programs with every budget from zero up and compares each with the interpreter.

== Faults that go nowhere

In the same cold path, slots that divide, call a function or call the system jumped straight to the shared exits of the program when they failed. The program counter of the fault and its kind were not written, so the caller saw those of an earlier event. In addition the jump was a conditional branch with a reach of 1~MiB. In a larger image its displacement was truncated and it went to an unrelated address. Two sites in the compiled `jupiter_v6.so` were affected.

*What failed.* The reach of a branch is a premise of its encoding theorem. For exits that lie at the end of the image there is no such bound. All faults now come from one table for hot and cold code, and each faulting slot has a stub nearby.

*Why tests missed it.* The path runs only if a block cannot be paid for, does not qualify for the shared interpreter, and then faults, in a large program. Our replays of mainnet blocks, moreover, run on x86-64.

== Half of a wide load

```
0: lddw r0, 5      ; two slots, 0 and 1
2: exit
3: call → 1        ; accepted by the verifier, traps
4: exit
```

Execution starts at slot~0 and never reaches slot~3. The planner did not look at what runs. It started a block at the target of every call, slot~1. The block of the `lddw` then ended in the middle of it and continued at the stub for running off the end. A program that returns successfully reported an overrun.

*What failed.* The simulation wants every block to start at an instruction. That condition was not among those a program was known to satisfy, and it does not follow from them (#decl("headsWf_not_free")). The program above is one that violated it. #decl("wide_not_cut") keeps it as a regression. The fix covered the planner's own scan. A later proof found the same fault in the pass that prepares entries for indirect calls, hence two commits.

*Why tests missed it.* No compiler emits such a call. An attacker can, and on x86-64 and ARMv8-A alike a validator with `trjitt` would have disagreed with one without.

== Escape from the guest stack <d9>

```
     mov64 r1, 3
L:   add64 r10, -4096
     stxdw [r10], r0
     add64 r1, -1
     jne   r1, 0, L
     exit
```

This is a memory-safety hole, and the most serious defect of the nine. In versions 1 and 2 a program moves `r10` itself. The optimizer bounded the displacement of a frame access from the frame pointer, but restarted the count at zero in every block. A loop that moves `r10` by one frame each time looks harmless in every single block. After enough rounds the access, which carries no check, read and wrote host memory below the stack. A loop upwards did the same above it. Both optimizing pipelines on both targets were affected.

*What failed.* #decl("frameAccess_in_stack") needs `r10` as a function of the call depth. For fixed frames this is an invariant. For the other versions the induction step fails at the first instruction that writes `r10`. Frame accesses are now lowered for versions 0 and 3 only.

The same proof exposed an assumption about the caller. For fixed frames the code relies on the host for the initial `r10` and for a stack of full size, and nothing checked either. The entry points now refuse to run unless the stack holds every frame the program can reach.

*Why tests missed it.* The mainnet programs whose code we compare from version to version are of versions 0 and 3. The suite now runs programs of all four versions between guard pages, and on ARMv8-A `tests/FrameEscape.lean` executes the loop above in the LNSym model and looks at the host memory on both sides of the stack.

== One that is still open <open>

A tenth defect was found in review while this paper was written, and it is still in the pinned commit. It concerns the key comparison of sixteen instructions on ARMv8-A, where a block is replayed in native code because the shared interpreter for single operations does not take it. The guest alternates between paying for a load and performing it. If units run short, the replay first checks the meter for the whole idiom and only then performs the loads. A program that can pay for the first load, and faults on it, should report an access violation. The compiled one reports that units ran out.

Reading the emitter for this section, we saw that the replay also performs the comparison as the hot path does, through the window registers. After a missed check these hold no valid address, so the replay would have to look the addresses up instead. We have not run a program that reaches this path.

The theorems are not affected. `stepperB` refuses programs that need such a replay, and this is one more obstacle to covering SPL Token under `Full` on ARMv8-A. A fix that looks up each address and interleaves the meter with the loads is being written.

== What the proofs did not find

The narrowed contract of @contract came from fuzzing. Four mistakes in the fission engine were found by its first use in a validator: a fee that was not taken, two errors in metering faults, and a read of freed memory. Two more were in the validator's part of that engine. None of these parts has machine-level proofs. An error in the reference semantics would not be found by proofs at all, only by comparison with other implementations.

== Lessons

The defects have a common shape. They sit where two features meet: a peephole and a flag register, a window and an account that moves, a narrow field and an unusually large block, a planner's scan and an instruction that occupies two slots. The number of combinations grows much faster than anyone writes tests, and random generation finds few of them, because most need several coincidences at once.

A proof has to pass through all of them, because the induction does not go through otherwise. It is also a poor judge of importance. It presents an escape from the stack and 16 missing bits in the same way, as a goal that does not close. Such a goal can always be closed by adding a premise. What turns it into a bug report is the question whether a program can violate that premise.

Four of the nine lie in code that runs rarely: replays after a missed check or an exhausted budget, and refunds. Ordinary workloads do not exercise it, so it deserves tests of its own, such as running small programs with every budget. This holds for compilers without proofs as well.

= Vector and GPU backends <vector>

Two further code generators run many instances of one program at once. They serve simulation and price quotes, not block execution. We include them because their theorems stop at other points than those of @proofs, and because their performance is instructive.

== Eight lanes of AVX-512

The eight-lane backend keeps each guest register of eight instances in one 512-bit register. Lanes that take different branches are separated by an opmask, wait for each other at block heads, and run together again when they meet. Each block exists in two versions. In the _unified_ one all running lanes are in the block and register writes are not masked. In the _split_ one they are.

Memory is transposed. The eight copies of a guest word lie next to each other in one 64-byte line, so an access at an address that all lanes share is a single aligned load or store, without a gather. A span of 64 guest bytes is copied in and transposed on first use and written back before the host may look at it.

#figure(caption: [Eight simultaneous runs: nanoseconds per run on one Zen~5 core at 4.0~GHz, medians of 4,000 rounds.], table(
  columns: (1fr, auto, auto, auto, auto), align: (left, right, right, right, right),
  table.hline(), [*Program*], [*Units*], [*8 × scalar*], [*8 lanes*], [*Ratio*], table.hline(stroke: 0.5pt),
  [SPL Token transfer], [105], [62.6], [216.6], [0.29],
  [Token-2022 transfer with fee], [3,540], [1,178.5], [2,253.0], [0.52],
  [Loop whose lanes diverge], [10,856], [1,247.4], [2,052.6], [0.61],
  [64-bit mixing], [123,009], [24,090.5], [5,112.1], [4.71],
  table.hline())) <simd>

@simd shows when this pays. On a compute-dense loop the backend is 4.7 times as fast as scalar code. On a plain token transfer it is 3.5 times slower. An arithmetic instruction costs 0.09~ns per lane, but the first access to a span costs 115 to 240~ns, and entering and leaving a batch about 460. The token transfer touches 15 spans in 105 units and never gets that back. On-chain programs are mostly of this kind, so this backend is not used for blocks.

*What is proved.* Three theorems cover adjacent layers. #decl("native_run_sound") is about the operations the compiler selects. For any sequence of blocks, unified or split, each running lane has followed its own run of the reference interpreter, with its own memory, meter and branch decisions:

```lean
theorem native_run_sound …
  (hrun : NativeRun p A c c') :
  ∀ vm : Fin 8 → VmState, BatchRel A c vm →
  ∃ vm', BatchRel A c' vm' ∧
    ∀ i, c.live.getLsbD i = true →
      ∃ n, ∀ m, runFuel p sys (n + m) (vm i)
              = runFuel p sys m (vm' i)
```

#decl("decode_encode") is about bytes. A decoder written from the manual recovers every encodable instruction from what the encoder writes, with all registers, masks, broadcasts, scaled displacements and immediates, and #decl("encode_prefix_free") says that no instruction's bytes begin with another's. A third module connects the two for arithmetic and arena accesses: what the emitter appends decodes to the selected operations.

*What is not.* There is no external model of AVX-512 here, so nothing is proved about the execution of the bytes. The meaning of each operation is a definition of ours, written from the manual. This is just the situation that we avoided on the scalar path. In its place, 59,130 encodings are compared with an independent assembler, and each lane of each test is compared with the scalar compiler and the reference interpreter. The runtime that transposes, splits and handles system calls is C.

== Direct code for AMD RDNA~2

GPU compilers are large, closed or fast-moving, and a proof about shader source says little about what runs. For a small subset of sBPF, straight-line programs with forward branches in version 3, `trjitt` writes the machine code of an RDNA~2 GPU itself.

The difficulty of this target is that memory is asynchronous. A load returns at once, and its result arrives later. Counters track the loads in flight, and a wait instruction blocks until a counter falls to a given value. Reading a register before its load has arrived is not an error that hardware reports. Scalar loads may even arrive out of order, so that waiting for a counter to fall to one says nothing about which load is still missing.

Our model gives each wave of 64 lanes its queues. A schedule interleaves instruction issues of many waves with the retirement of pending loads and stores, in any order the manual allows. Each wave sees its own writes and not those of others, and two waves that touch the same word, one of them writing, raise a race.

#decl("asyncWave_eq_syncWave_of_waitcnt") proves that code which passes a syntactic check of its waits behaves on every schedule as if memory were synchronous. #decl("concurrentDispatch_confluent_of_disjoint_lanes") proves that waves whose lanes write to disjoint words end in the same memory on every schedule. #decl("compileSbpfToRdna2_sound") puts these together for the compiler: its output decodes, passes the check, never races, and when all waves have ended, the output row of every lane holds what the reference interpreter computes for that lane's input: exit code, units, `r0` and the 64 bytes of input memory. Overlapping writes do race in the model (#decl("concurrentDispatch_races_on_overlap")), which shows that the premise is needed.

The instruction decoder and semantics are derived from AMD's machine-readable description, but the model of the memory pipeline is ours. The theorem covers small programs. It is a demonstration that this kind of hardware can be reasoned about at the level of its machine code.

== Bulk quotes on a GPU <gpu>

A related question is what a given swap would return for thousands of different amounts. These runs are independent, so a GPU suits them. A separate library generates Vulkan shaders for whole programs, including their calls into others, and answers batches of such questions. It is tested and not proved.

#figure(caption: [Quotes per second on an AMD Radeon RX 6750 XT in batches of 16,384, host to host.], table(
  columns: (1fr, auto, auto, auto), align: (left, right, right, right),
  table.hline(), [*Call*], [*ms*], [*of these on the device*], [*Rate*], table.hline(stroke: 0.5pt),
  [PumpSwap swap, 7 nested calls], [9.23], [8.67], [1.78 M/s],
  [Whirlpool swap with a transfer fee, 3 nested calls], [8.15], [7.61], [2.01 M/s],
  [Whirlpool swap, 2 nested calls], [7.17], [6.67], [2.29 M/s],
  [Pump.fun purchase, 2 nested calls], [5.02], [4.64], [3.26 M/s],
  [Raydium CPMM with address search], [4.27], [3.72], [3.84 M/s],
  [Token-2022 transfer with fee], [0.81], [0.42], [20.3 M/s],
  table.hline())) <quotes>

@quotes gives the rates, with every receipt of every batch checked against a processor's result. Three things made the difference between a slow interpreter and these figures. Lanes are grouped so that they follow the same path. Recorded executions are cut into compiled stages, and a scheduler dispatches in each round only the stages that some lane waits for. And derived addresses are kept in a table, because each trial of a derivation took 2.95~ms for a batch, 71 of the 94~ms that a PumpSwap batch needed at first.

These are quotes against one starting state, not swaps that follow each other. They must not be compared with the rates of @fission.

= Fission <fission>

Suppose thousands of swaps hit one pool. Each reads the reserves its predecessor wrote, so they form a chain, and yet nearly all of a swap's work, such as account checks, address derivations and token transfers, does not depend on the reserves. Fission finds that split automatically.

== Recording a path

One transaction is executed by an interpreter that shadows every byte with its origin. Unknown are the bytes and balances of _shared_ accounts, those that some transaction may write and at least two name, and whatever differs between transactions of the same structure: addresses, amounts, and words of their own accounts. Everything else is concrete. Of the instructions of a PumpSwap swap, 90% have no unknown operand and run as they would anywhere. The rest are recorded:

- An operation on an unknown adds a node to an expression.
- A branch on an unknown adds a _guard_: the record holds only while the comparison comes out the same way.
- A use that cannot be followed, such as an unknown address or the length of a copy, _pins_ the value: a guard says that it is what it was, and execution goes on with a constant.
- The derivation of an address from unknown seeds is recorded as a query, to be answered for each transaction.
- A forward branch over a few register instructions becomes a choice between two values, with a term for the units. Compiled 128-bit arithmetic branches on every carry, and without this rule each carry would be a path of its own.
- A function that branches on unknown values several times, makes no system call and touches only its own memory is one operation, run again on the actual arguments. 128-bit division is such a function.

The result is a _path_: guards, stores and a formula for the units. No program is named anywhere. The arithmetic of the swap, the fee tiers and the token transfers are recovered from the deployed code by running it.

== Three phases

#figure(caption: [Split execution of a batch. The middle phase runs in block order on one thread; what no path fits is executed in full at its place there.], kind: image, small[
  #grid(columns: (1fr, 1fr, 1fr), gutter: 5pt,
    align(center)[*pre*, parallel], align(center)[*reduce*, in order], align(center)[*post*, parallel],
    box3(plain)[reads the transaction's own words; decides whether it may take the path; computes a digest],
    box3(trusted)[checks guards against the shared bytes; updates them; or executes the transaction in full],
    box3(plain)[writes the transaction's own accounts; computes its units])
]) <phases>

A path is cut in three (@phases). Shared bytes that no path of the batch writes have one value for all of it, so reads of them become constants and guards on them are decided once. For a PumpSwap swap about 240 operations with four divisions are left that must run in order. Compiled to machine code they take 50 to 60~ns, against some 85~µs for the whole transaction.

A transaction whose guards fail is not lost. Those that fail at the same guards are recorded as a new path if enough of them are still to come. In this way a swap that misses its minimum output, or lands in the next fee tier, gets a path of its own. Everything else is executed in full by the ordinary runtime, on the shared accounts as they are at that point of the batch.

== Soundness <fission-proof>

The model abstracts from programs. A _fission_ consists of three functions and has to meet a specification relative to the ordinary execution of one transaction:

```lean
structure Fission (τ O A D Out Δ : Type) where
  pre    : τ → BankState → D
  reduce : A → D → GuardResult A Out
  post   : τ → BankState → Out → Post O Δ
```

`reduce` may accept and return a new shared value, reject the transaction without a change, or answer that the digest does not cover this shared value. `TxFissionSpec` requires that an accepted or rejected transaction leaves what `step` would have left. It requires nothing in the third case. #decl("split_fission_batch_sound") then says, for any batch:

```lean
theorem split_fission_batch_sound (txs : List τ) …
  (hdisj : txs.Pairwise fun a b =>
    ∀ k, S.writes a k = true → S.reads b k = true →
      hot L C k = true)
  (hspec : ∀ t ∈ txs, TxFissionSpec … bank0 t) :
  seqExec S bank0 txs
    = fissionBatchExec S L C alg F … bank0 txs
```

The result is the bank and the outcomes of sequential execution. The premise `hdisj` says that a transaction reads what an earlier one wrote only within the shared state. The specification compares with the bank at the start of the batch, because that is all the first phase sees. The proof shows that a transaction's own accounts still have that content at its turn.

*From bytecode to a digest.* The theorem leaves open where digests come from. #decl("extractDigest") is a symbolic executor in Lean for sBPF: it runs a program with some input bytes unknown and returns guards, writes, result and units. #decl("concolic_fission_extract_sound") proves that whenever the guards hold for some values of these bytes, the reference interpreter on those values halts successfully with the result, units and memory that the digest computes. #decl("concolic_split_execution_sound") plugs this into the batch theorem. For any deployed programs, a batch executed by extraction, ordered reduction and parallel completion equals the sequential one.

This last theorem is restricted. It treats transactions of one instruction, without calls into other programs. The C engine follows the design but goes further: it records calls, summarizes functions, looks up tables, and answers address queries in bulk with a probabilistic test. That the C engine is an instance of the model is not proved. For single recorded paths there is a check with a theorem (@kept).

*Tests.* The engine was compared with in-order execution on batches of up to 65,536 swaps, in outcome, units, fee and every account byte. In some batches half of the users are attackers, who name wrong accounts, frozen ones, an address with a lower bump, the pool's own vault, or flip a random bit. 8,267 transactions of one batch do such things. 4,902 of them still run on a recorded path, most often that of their own failure, and no result differs. To see whether the tests can fail, ten builds with one thing broken each were tried, and all were noticed.

== Concentrated liquidity <clmm>

In a constant-product pool the state after a swap is a simple function of the state before. In a concentrated-liquidity pool, such as Orca Whirlpool or Raydium CLMM, liquidity is constant only between _ticks_, prices at which providers' ranges begin or end. A swap walks from tick to tick and changes the liquidity at each.

While the price stays strictly between two ticks, one step suffices. The reducer moves the price once and looks where it landed. If it is still inside the interval, the swap is done. If the price limit of the swap comes first, the swap is partially filled. Otherwise it answers that it does not cover the case, and the full walk takes over.

The walk decides differently. It first computes how much would be needed to reach the next tick, which takes another division, and compares the amount with that. That both ways decide the same needs proof, because everything is rounded, and #decl("boundaryA") and #decl("boundaryB") give it, for either direction. With them, #decl("kernel_sound") says that where the reducer answers, it answers what the full walk computes:

```lean
theorem kernel_sound (c : Cfg) (p : Pool) (a : Args)
  (h : kernel c p a ≠ .fallback_full_vm) :
  kernel c p a = answer (swap c p a)
```

#decl("clmm_split_batch_sound") carries this to a batch, down to the bytes of the pool, its vaults and the users' accounts, in any mix of fills, failures, partial fills and crossings. #decl("step_conserves") says that no tokens appear or vanish in a transaction.

*Two short cuts that fail.* Both come to mind when one looks at the reducer, and we proved counterexamples to both by evaluation in the kernel, on a pool with price one and liquidity 10#super[12].

Leaving out the comparison with the tick is wrong (#decl("tick_guard_needed")). A sale of 20,000,000,000 that crosses the next tick yields 19,556,052,233 in the full walk. Without the guard the reducer goes on at the old liquidity and pays 19,550,169,617.

Adding up amounts and swapping once is wrong as well (#decl("rounding_drift")). Two sales of 1,001 and one of 2,002 end at different prices, pay different amounts and record different fees, because every swap rounds for itself. This excludes the obvious idea of netting a batch: the order must be kept, swap by swap. What can be made short is the work done in that order.

The C version of this reducer takes about 30~ns per swap on a busy desktop processor. It is a library function and not yet part of the engine. Its arithmetic is transcribed from the venues' source and not recovered from deployed code. Exact-output swaps, rewards and transfer fees are not modelled.

== Kept paths <kept>

Real blocks do not have thousands of swaps on one pool. All 200 blocks of the census are declined by the engine just described. What repeats on mainnet repeats from block to block: the market maker sends some 190 transactions per slot, and in 200 slots they take 11 ways through its program.

A _kept_ path is recorded for later blocks. It takes nothing for granted that can differ between two transactions of one structure: account data and balances, addresses, instruction data and the clock are all read when it runs. It names the programs it goes through by content, so that none fits after an upgrade. It costs more to run than a path folded against one batch, and serves every market and wallet of its form for as long as the program stays the same.

*Windows into the ring.* The maker writes each quote into the next of 1,024 entries of its ring. A path with fixed addresses would hold once in 1,024 times. So an address read from account data may stay an expression. The bytes reached through one such expression are a window, which lies where it was recorded plus the amount by which the expression differs. Three kinds of guards make this sound. The window stays inside the account and off every byte that the path reaches at a fixed address. Two windows of one account do not overlap if one of them is written. Windows that shared a byte when they were recorded move together. An unknown address of any other kind is pinned.

On 191 captured transactions of the maker, run eight times each, two paths served 1,526 of 1,528 runs. The instructions of such a transaction number 89,964, its tape 3,656 operations, and a run takes 1.6~µs with everything in the cache.

*Checks in operation.* A path is used only after it has reproduced, byte for byte, what the runtime did with the transaction it was recorded from, and one run in 1,024 is repeated by the runtime afterwards. One agreement does not prove a path right. It catches a rule of the runtime that the recorder does not know. An error that shows only on other operands would get through, and against those stand the argument above, the tests, and a mode in which the runtime executes every transaction as well. In five runs of that mode over the 200 slots, with one, four and eight tiles, it made 138,404 comparisons of bytes, units, fees and tips, without a difference.

*Proved paths.* The recorder is a C program, but what it records can be checked. It hands the tape of a new path, the files of the programs and a certificate to a function of the Lean library. This function executes the programs symbolically on the values of the tape. It accepts only if the tape's guards decide every branch, address and division, and if stores, result and units come out the same. #decl("certifyFissionTape_sound") says what acceptance means:

```lean
theorem certifyFissionTape_sound …
  (hc : certifyFissionTape Ps c = true)
  (hS : ∀ P ∈ Ps, Honest P M (sys P))
  (ht : evalTape Ps c.tape M = some (M', u))
  (hfuel : c.start ≤ fuel) :
  u.toNat ≤ c.limit ∧ Promise sys Ps fuel c M M' u
```

On every memory of the accounts for which the tape's guards hold, the reference interpreter runs the programs to their ends and leaves the memory and the units that the tape gives, or the last program returns the recorded error and nothing is stored. `Honest` asks that system calls keep their contract. #decl("certifyWords_sound") states the same for the bytes that the C code passes. The recorder's hints are part of the certificate and are not trusted.

Of the maker's captured transactions, 41 of 41 recorded paths are proved, and over the 200 slots 59 of 72. A proof takes about 80~ms on the thread that records. The check does not follow calls into other programs, address derivation or logs of varying bytes, so no swap through a router is proved. It takes the entry state from the recorder, and it says nothing about what the runtime does around the programs or about the native code made from the tape. A path without a proof is still used, under the tests above, unless the operator asks for proved paths only.

*What it covers.* On the 200 slots, 80 to 120 kept paths carry about 24,000 transactions, 18% of all. Nearly all of the gain comes from one program. A router's transactions hardly ever take the same way twice. A path that derives an address holds only for the seeds it was recorded with, which suits a bot that returns to the same pools and nobody else. Transactions that create, resize or close an account are not recorded.

= In a validator <validator>

Firedancer runs as a set of _tiles_, processes pinned to cores that share memory and are locked down by seccomp. `replay` receives blocks, orders transactions and checks bank hashes. `execrp` tiles execute. `accdb` keeps accounts. `emberdancer` adds `jit` tiles and shared memory between them (@tiles).

#figure(caption: [Tiles and the memory they share. No process maps code both writable and executable.], kind: image, placement: auto, scope: "parent", small[
  #grid(columns: (1fr, 1.1fr, 1fr), column-gutter: 14pt, row-gutter: 5pt, align: center + horizon,
    box3(plain)[*`replay`*\ orders transactions, contracts chains, checks each bank hash],
    box3(plain)[*`execrp`* × N\ sandbox: no files, no threads, no new mappings, no executable memory],
    box3(plain)[*`jit`* × M\ sandbox: heap and one store file; compiles, records paths, never runs either],
    text(fill: soft)[tasks and chains →], text(fill: soft)[← requests in shared memory →], text(fill: soft)[↓ code of earlier runs],
    box3(trusted)[*chain buffers, kept paths*\ replay writes chains; one `jit` tile writes paths],
    box3(trusted)[*`jitcode`*: machine code\ `execrp` maps it read and execute only],
    box3(trusted)[*`jitctl`*: requests, reader epochs, usage\ written by all],
    box3(trusted)[*accounts* with marks of written chunks], box3(trusted)[*derived addresses*, *signer tables*], box3(trusted)[*hashes* of account versions, *hash trees*])
]) <tiles>

== A compiler outside the sandbox

An `execrp` tile may not open files, map memory, start threads or make memory executable. A compiler needs all of these. We did not relax the policy. Compilation happens in `jit` tiles, which write machine code into a shared region, `jitcode`, that the execution tiles map as readable and executable before they enter the sandbox. No process has it writable and executable at once.

The `jit` tile has a sandbox too. This took some care, because the runtime of a Lean library starts a thread and opens files on first use. The tile lets it do so, forks, and continues in the child, which inherits the initialized runtime but not the thread, closes the descriptors, and then enters a policy that allows heap management, one store file and nothing else.

*One word per program.* The state of a program's code is one 32-bit word in its record in the program cache (@word). An execution tile loads it with the record that it holds anyway. If there is code, the word gives an index into a directory and a generation number. If there is none, the tile files a request in shared memory and goes on with the interpreter. It never waits, and it makes no system call. The compiler publishes by a compare-and-swap of exactly the request it was asked to serve. If the record has been reused for another program in the meantime, the swap fails.

#figure(caption: [States of a program's native word.], table(
  columns: (auto, 1fr, 1fr), align: (left, left, left),
  table.hline(), [*State*], [*Meaning*], [*Left by*], table.hline(stroke: 0.5pt),
  [0], [nothing requested], [first use, which queues a request],
  [pending], [request queued or running], [compiler: ready or rejected],
  [ready], [directory index and generation], [eviction, which changes the generation],
  [rejected], [the compiler does not take this program], [—],
  table.hline())) <word>

*Reclaiming code.* Code can be replaced or evicted while a tile runs it. Each execution tile has a counter that is odd while it is between looking up code and returning from it. A compiler tile first makes the old code unreachable, then waits until every tile that was inside such a bracket has left it, and only then reuses the memory. This is the read-copy-update scheme of operating systems @rcu, across processes.

*Tiers.* A program is compiled by `Quick` at first sight and by `Full` after 64 calls or 2,000,000 compute units. A store on disk keeps machine code across restarts, keyed by the program, the compiler library's hash and the processor's features. Every `jit` tile loads its part before the first block, so a restarted validator begins with native code. The store holds executable code. Whoever can write it controls the validator.

== Calling native code

The glue between Firedancer's virtual machine and the generated code builds the region table, switches stacks and cleans up.

*A stack of its own.* Native code runs on a separate stack, and calls back into C on the original one, so nothing but generated code writes the native stack. When a program returns, the depth to which that stack was used tells how deep the guest's calls went, without any counting while it runs.

*Clearing only what was used.* The stack and heap of a program, 256~KiB each, must be zero for the next one. Clearing or scanning all of it after every call adds up. The glue opens to stores only as much as the program used in earlier runs. A store beyond that calls the glue, which opens more. Afterwards the open part of the heap, and as much of the stack as the call depth says, are cleared. This leaves 59~KB per call where the first version cleared 298.

*Memory calls.* `sol_memcpy_` and its relatives are answered from the region table if each operand lies in one region and every byte written could be stored to directly. Everything else, errors included, goes the general way. With a switch, both ways are run and compared. Over the 200 slots that was 22,787,840 calls, without a difference.

== Copying what changed <chunks>

A commit used to copy the whole ring to change one slot of it. Accounts of 32~KiB and more now carry marks for each chunk of 4~KiB that a transaction writes. The marks come for free after the first store to a chunk, because the region table then lets stores through (@overlap). A commit copies the marked chunks, and a failed transaction restores them. An update of the ring copies 12~KB at commit in place of 516.

Over the 200 slots, commits of large accounts copy 386~MB by chunks and 304~MB whole. Before, the accounts between 256~KiB and 1~MiB that changed came to 13,329~MB alone. The first writer in a slot still makes a full copy, which adds up to 1,784~MB. A check build compares every byte of each tracked account at every commit. The 200 slots pass it, also with chunks of 32 bytes, which puts the end of a chunk nearly everywhere.

== Hashes <hashes>

After a block, the validator updates a lattice hash of all accounts: for each account that changed, it subtracts the hash of the old version and adds that of the new one. Large accounts dominate the bytes. Two caches remove most of the work.

*Versions.* The hash that a block subtracts for an account is one that an earlier block added. The tiles share a table of the hashes of recent versions. An entry is found by the identity of the memory that holds the version and a sequence number that changes before any byte does, so a hash is never returned for other bytes than those it was computed from.

*Trees.* The hash is built on BLAKE3, which is itself a tree over pieces of 1~KiB. The tiles share trees of recent versions of large accounts, 120~MiB in all. A new version is compared with the one the tree was built from, and only pieces that differ are hashed again. It does not matter which version or fork the tree last saw. One tile at a time uses a tree, and another that wants the same one hashes the account as a whole and does not wait. An account of 516~KiB with one changed piece takes 14~µs instead of 91 to 105.

With the trees, 0.5~GiB are hashed in 200 slots instead of 1.8. The tile time for hashes fell from 9.2~ms per slot to 6.2 with the first cache and to 4.6 with the second.

== Signatures

Verifying an Ed25519 signature is a double scalar multiplication. The implementation takes eight signatures at once with AVX-512. For keys that sign often the tiles share tables of the multiples $2^(64 g)$ of the negated key, for $g$ from 0 to 3. With these and the same tables for the base point, a 256-bit scalar is processed as four of 64 bits, and a group of eight takes 60 point doublings instead of 252. The key need not be decoded either.

A key enters the table after two signatures by it have verified, so an endless stream of new keys costs little. A single unknown key in a group costs most of what is gained, so `replay` puts transactions by known signers into tasks of their own. On one core all signatures of the 200 slots take 1.02~s instead of 1.67, and 1.25 without the separate tasks. In the tiles they fall from 8.4 to 6.1~ms per slot. Results are those of the plain verifier for every input.

== Derived addresses and polling

The tiles also share a table of 32,768 derived addresses. An entry holds the whole derivation, and a sequence number keeps a reader from using one that is being written. It answers half of the derivations that a tile's own table does not have: 48,428 instead of 96,992 are computed. Where one has to be, two candidate hashes are computed at a time.

A smaller change concerns the loop in which a tile polls its inputs. By default it looks at one input per iteration, whether it has a message or not. `replay` has many inputs that are mostly empty and an expensive loop body. Skipping empty inputs took the way from `replay` to an execution tile and back from 5.2 to 3.9~µs per transaction.

== Chains <chains-tile>

The dispatcher in `replay` finds transactions that wait only for each other and sends up to 128 of them to one execution tile as a unit. Those on kept paths run on one copy of the accounts and commit once. A transaction without a path joins the chain if it waits for the member before it and for nothing outside. It could not start earlier elsewhere, and here it starts without a trip back to `replay`. Paths are recorded in a `jit` tile, never in an execution tile, and the memory for paths lies at the same address in all tiles, so their code can be shared.

Which kinds of transactions go into chains is learned. A kind of which a block has eight is tried, once per block, and less and less often if nothing comes of it. This rule had an instructive flaw. In 5 of 15 runs with eight tiles the kept paths brought next to nothing. The dispatcher counted a try when it sent it, but the recorder could be busy with another program, or the market maker's program could still be loading. Eight blocks, a tenth of a second at this speed, sufficed to make it give up. Now only an answer counts as a try. With the recorder held up for 600~ms on purpose, the old code missed in 5 of 5 runs, and the new one engaged in 4 of 4.

== Token programs in C <token>

SPL Token and Token-2022 instructions are executed directly, with their exact compute units, for 96.6% of 169,870 calls. What makes this possible is that the cost of a Token-2022 instruction follows one rule. The program finds an extension by walking a list from its start, at 54 units per entry passed. The cost is then a constant, plus 54 per step of each lookup, plus a constant for each extension it was looking for and found (@tokencost). The rule covers any order of the known extensions, not a list of layouts seen so far.

#figure(caption: [Units that Token-2022 charges for an extension it finds, on top of 54 per entry passed.], table(
  columns: (1fr, auto), align: (left, right),
  table.hline(), [*Lookup*], [*Units*], table.hline(stroke: 0.5pt),
  [Transfer: fee, pause switch, permanent delegate, hook], [260, 68, 80, 73],
  [Transfer: CPI guard of the source, memo switch of the destination], [86, 68],
  [Burn: pause switch, permanent delegate, CPI guard], [68, 80, 86],
  table.hline())) <tokencost>

Instructions that would fail go to the bytecode, and so do extensions that are switched on, such as a transfer hook with a program or a paused mint. This is a hand-written second implementation, and so a risk of its own: if it differs from the bytecode in any case it accepts, validators that use it leave the chain. It was compared with the bytecode in 204,000 randomized runs, of which it took 133,089 itself, half of them with made-up lists of extensions, and on every token call of the 200 slots.

== What we dropped <dropped>

Some ideas did not survive measurement.

- *Speculating past conflicts* gains at most 1.09 times (@needs).
- *Comparing before copying.* Reading both copies of a large account takes as long as writing one: 19.0~µs either way. Knowing what was written is what helps.
- *Tracking both ends of the heap.* The usual allocator starts at the far end, so the middle stays untouched. Clearing only the ends saved a tenth of the clearing and cost 1.3% more cycles in total.
- *Placing a transaction on the tile that holds its accounts in cache* changed nothing measurable.
- *Paying into one account side by side.* Transactions that only add to an account commute, and an engine that exploits this ran 256 unrelated pools with shared fee accounts at full width. On the 200 slots it would shorten the sum of the longest chains from 34,433 transactions to 34,426.

= Evaluation <evaluation>

== Replay: method

The workload is the 200 slots of @census, replayed through the real `replay`, `execrp`, `accdb` and `jit` tiles, each in its sandbox. A test process stands in for the network: it builds the state that a snapshot would leave behind and publishes the blocks as the repair service would. The clock stops when `replay` has checked the last bank hash.

#figure(caption: [What the replay time contains.], table(
  columns: (1fr, 1fr), align: (left, left),
  table.hline(), [*Included*], [*Not included*], table.hline(stroke: 0.5pt),
  [assembling and parsing blocks], [network, gossip, block propagation],
  [proof of history], [leader signature per set of shreds],
  [all transaction signatures], [loading a snapshot],
  [signature precompiles], [loading stored code, before the first slot],
  [aggregate certificates of 200 footers], [voting, producing blocks],
  [duplicate detection, scheduling], [],
  [execution, commit], [],
  [account hashes, vote rewards, fees], [],
  [comparison with the signed bank hash], [],
  table.hline())) <clock>

@clock lists what is on the clock. Accounts start in the cache. The machine is a 16-vCPU AMD EPYC Genoa server with tiles pinned to cores and workspaces on pages of 2~MiB. Rows are medians of 5 runs per configuration, taken in turn in one series. We kept only runs in which all other processes together used less than a tenth of one CPU. The baseline is the unmodified commit `dc59571` of Firedancer on which the fork is based, built and run beside it with the same test program. Every run of both systems reproduced all 200 signed bank hashes.

== Replay: results

#figure(caption: [Seconds to replay 200 mainnet slots (80.0 s of chain time), median and range of 5 runs, and speedup against upstream with as many execution tiles. The three right columns also use three `jit` tiles on cores of their own.], placement: auto, scope: "parent", table(
  columns: (auto, 1fr, 1fr, 1fr, 1fr), align: (right, right, right, right, right),
  table.hline(), [*Execution tiles*], [*Upstream*], [*First boot*], [*Warm store*], [*+ kept paths*], table.hline(stroke: 0.5pt),
  [1], [28.41 (28.20 – 28.63)], [13.28 (13.15 – 13.66), 2.1×], [11.92 (11.80 – 12.20), 2.4×], [*10.42* (10.08 – 10.45), 2.7×],
  [4], [11.23 (11.19 – 11.28)], [5.04 (4.72 – 5.12), 2.2×], [3.70 (3.65 – 3.79), 3.0×], [*3.14* (3.03 – 3.24), 3.6×],
  [8], [10.94 (10.87 – 10.98)], [4.31 (4.26 – 4.67), 2.5×], [3.38 (3.35 – 3.43), 3.2×], [*2.35* (2.32 – 2.43), 4.7×],
  table.hline())) <replay>

@replay gives the result. With everything on, eight tiles replay the 200 slots in 2.35~s, 4.66 times as fast as upstream on eight and 12.1 times as fast as upstream on one. That is 58,300 transactions per second and 34 times the speed at which the chain produced them. The median slot takes 9.3~ms, against 67 for upstream.

Upstream gains 3% from going from four tiles to eight, since its tiles wait for the chains of @census. Faster code shortens the chains, and kept paths shorten them again, so that the fork still gains from the fifth to the eighth tile.

The comparison is with the same number of execution tiles, not of cores: our columns have three more tiles. On a warm start these compile nothing, and one records paths.

#figure(caption: [Step by step. Steps 3 to 7 each add one thing to the step before, at eight execution tiles.], placement: auto, scope: "parent", table(
  columns: (auto, 1fr, auto, auto, auto, auto, 1.6fr), align: (right, left, right, right, right, right, left),
  table.hline(), [], [*Configuration*], [*Total, s*], [*Median slot, ms*], [*Transactions/s*], [*Against one upstream tile*], [*Remark*], table.hline(stroke: 0.5pt),
  [0], [upstream, 1 tile], [28.41], [142], [4,820], [1.00×], [150 µs to execute a transaction],
  [1], [upstream, 4 tiles], [11.23], [67], [12,200], [2.53×], [near the parallelism that locks admit],
  [2], [upstream, 8 tiles], [10.94], [67], [12,500], [2.60×], [tiles wait for chains],
  [3], [\+ changes always on], [9.96], [61], [13,800], [2.85×], [polling, shared addresses, chunk copies, signer tables, hash trees],
  [4], [\+ token programs in C], [9.85], [60], [13,900], [2.88×], [ranges overlap: nothing measurable while programs are interpreted],
  [5], [\+ `trjitt`, first boot], [4.31], [18], [31,800], [6.59×], [compiles some 130 programs while they are being replayed],
  [6], [\+ stored code], [3.38], [17], [40,600], [8.41×], [loads 1.01 GiB of code before the first slot],
  [7], [\+ kept paths], [2.35], [9.3], [58,300], [12.1×], [chains run as units],
  table.hline())) <ablation>

*Which change brings what.* @ablation adds the parts one at a time. The compiler brings the largest step. The changes that are always on are worth 9% while programs are interpreted, and more in relation once they are not. Kept paths cut the time by another 30%, and nearly all of that comes from the one market maker. A workload without such a participant would be close to step~6.

#figure(caption: [Where the time of eight execution tiles goes, in ms of tile time per slot. Totals at the right.], kind: image, placement: auto, scope: "parent", [
  #stacked(([programs and system calls], [runtime around programs], [accounts and pre-checks], [signatures, hashes, rewards], [waiting]), (
    ([upstream], (97.6, 8.2, 20.1, 21.8, 288.4)),
    ([warm store], (32.9, 5.9, 10.8, 15.5, 69.6)),
    ([\+ kept paths], (23.7, 7.2, 9.2, 15.2, 38.4)),
  ))
]) <time>

*Where the time goes.* Upstream's eight tiles spend two thirds of their time waiting (@time). The waiting falls from 288.4 to 38.4~ms of tile time per slot, and the time in programs and their system calls from 97.6 to 23.7. This is why programs that are 3.0 times faster make replay 3.2 times faster: what counts is how fast the longest chain runs, and most of it is the market maker's transactions, whose accounts also load and commit faster.

#figure(caption: [Mean time per transaction in µs, upstream and `emberdancer` (warm store, no kept paths).], table(
  columns: (1fr, auto, auto, auto), align: (left, right, right, right),
  table.hline(), [*Stage*], [*1 tile*], [*4 tiles*], [*8 tiles*], table.hline(stroke: 0.5pt),
  [Execute], [150 → 52], [152 → 55], [154 → 58],
  [Load accounts], [13.7 → 5.3], [15.5 → 5.8], [18.2 → 8.0],
  [Pre-checks], [2.2 → 2.2], [2.3 → 2.3], [2.5 → 2.5],
  [Commit], [5.1 → 1.9], [5.8 → 2.5], [6.1 → 2.8],
  [`replay` to tile and back], [1.9 → 2.1], [3.6 → 4.7], [7.6 → 11.6],
  table.hline())) <stages>

One stage has become slower (@stages). The way from `replay` to a tile and back takes 11.6~µs with eight tiles, against 7.6 for upstream. `replay` is a single core, and the faster the tiles are, the more often they ask it for work. It is the next bottleneck.

#figure(caption: [Signatures and hashes, in ms of tile time per slot, before and after the signer tables with remembered hashes, and after the hash trees. The first column is from an earlier series.], table(
  columns: (1fr, auto, auto, auto), align: (left, right, right, right),
  table.hline(), [], [*Before*], [*+ tables*], [*+ trees*], table.hline(stroke: 0.5pt),
  [Transaction signatures], [8.4], [6.2], [6.1],
  [Account hashes], [9.2], [6.2], [4.6],
  [Vote rewards], [3.6], [3.6], [3.5],
  [Certificates], [0.9], [1.0], [0.9],
  [Together], [22.1], [17.0], [15.2],
  table.hline())) <sigs>

*Recent steps.* The last column of @replay was 2.75~s when we first compared with upstream. Four changes since were each measured in runs taken in turn with the build before (@steps). The series are from different hours, so they do not line up exactly. The ranges of the last two overlap. What these save is certain in tile time (@sigs) and small in wall time, since with eight tiles the longest chain sets the pace.

#figure(caption: [Four changes, each against the build before it: seconds for the 200 slots with eight tiles.], table(
  columns: (1fr, auto, auto, auto), align: (left, right, right, right),
  table.hline(), [*Change*], [*Commit*], [*Before*], [*After*], table.hline(stroke: 0.5pt),
  [Paths for version 1 transactions, tips, derived addresses], [`0491e0d`], [2.77], [2.56],
  [Copy only written chunks], [`57e74a5`], [2.76], [2.46],
  [Signer tables, remembered hashes], [`e6687d9`], [2.60], [2.43],
  [Hash trees], [`2838408`], [2.45], [2.35],
  table.hline())) <steps>

== Programs alone <alone>

We replay 2,407 recorded invocations of five trading venues from one slot, 83.07% of its compute units, on one isolated Zen~5 core at 4.0~GHz. Every pass is checked against the recording: exit, result, units and all writable memory.

#figure(caption: [Five venues, one core, warm. Medians of 24 passes.], table(
  columns: (1fr, auto, auto, auto, auto), align: (left, right, right, right, right),
  table.hline(), [*Engine*], [*ms*], [*Instr.*], [*Branch misses*], [*vs. Agave*], table.hline(stroke: 0.5pt),
  [`trjitt` Quick], [39.30], [193.7 M], [0.11 M], [2.03×],
  [`trjitt` Full], [39.32], [191.4 M], [0.11 M], [2.03×],
  [`trjitt` Compact], [44.22], [256.3 M], [0.14 M], [1.80×],
  [`trjitt` Lazy], [49.00], [261.7 M], [0.16 M], [1.63×],
  [Agave JIT], [79.70], [783.3 M], [0.73 M], [1.00×],
  [Firedancer interpreter], [97.11], [585.3 M], [4.67 M], [0.82×],
  [LLVM with profile], [38.05], [184.7 M], [0.12 M], [2.09×],
  table.hline())) <vm>

@vm compares the engines. The last row is an offline build that translates the recorded paths to C and lets Clang optimize them, which bounds what a compiler can reach here. `Quick` comes within 4% of it. The instruction count fell by 15.6% when a profile showed that nearly half of the emitted instructions executed were in the lookup of account regions. A fast path that tries the region of the previous lookup first now stands before it. Time fell by much less, because these workloads wait for memory.

`Full` does not beat `Quick` on this mix. Its idioms make code smaller and save about 1% of instructions, which is within the noise of the time. On the whole slot, in an earlier measurement, `Quick` was ahead. This is a disappointing return on a complicated pass, and three of the nine defects of @defects were in it or in what it requires.

#figure(caption: [Milliseconds per pass and ratio to the Agave JIT, by venue.], placement: auto, scope: "parent", table(
  columns: (1fr, auto, auto, auto, auto, auto), align: (left, right, right, right, right, right),
  table.hline(), [*Engine*], [*Pump.fun*], [*PumpSwap*], [*Proprietary AMM*], [*Meteora*], [*Raydium, Orca CLMM*], table.hline(stroke: 0.5pt),
  [`trjitt` Quick], [0.470 (2.78×)], [3.811 (2.91×)], [32.075 (1.88×)], [0.940 (2.27×)], [2.003 (2.50×)],
  [`trjitt` Full], [0.476 (2.74×)], [3.787 (2.93×)], [32.095 (1.87×)], [0.940 (2.27×)], [2.019 (2.48×)],
  [`trjitt` Compact], [0.528 (2.47×)], [4.570 (2.43×)], [35.911 (1.68×)], [0.992 (2.15×)], [2.219 (2.25×)],
  [`trjitt` Lazy], [0.704 (1.85×)], [5.527 (2.01×)], [38.240 (1.57×)], [1.415 (1.51×)], [3.118 (1.60×)],
  [Agave JIT], [1.305], [11.083], [60.178], [2.132], [4.999],
  [Firedancer interpreter], [1.113 (1.17×)], [11.278 (0.98×)], [77.657 (0.77×)], [2.434 (0.88×)], [4.630 (1.08×)],
  [LLVM with profile], [0.519 (2.51×)], [3.771 (2.94×)], [30.793 (1.95×)], [0.939 (2.27×)], [2.027 (2.47×)],
  table.hline())) <venues>

By venue (@venues) the advantage over Agave ranges from 1.88 to 2.91 times for `Quick`. It is smallest where most of the time is spent. Half of the proprietary AMM's cycles go into applying recorded system calls, which costs every engine the same.

*A race of somebody else.* Bastian Milan replays 128 mainnet blocks on one core, with rules fixed beforehand, and compares every receipt and bank hash with the chain @blockrace. On a Zen~4 desktop, `trjitt` at the older commit `07b430f` ran transactions inside Agave 1.39 times as fast as Agave and programs alone 1.65 times. His own engine, Fang, reached 4.38 times on transactions, and 1.69 times with its compiler alone. In a separate series `emberdancer` took 2,147~ms against 6,975 for Agave and 1,664 for Fang.

We repeated the race with his blocks, replay program and judge and with current versions, on an isolated Zen~5 core at 4.0~GHz (@race). All 170 runs were right. *Fang is still ahead of us.* On transactions it is 1.10 times as fast as `emberdancer`, where the first race had 1.29, and 1.17 times if `emberdancer` does not replay the window once before the clock starts. Fang's compiler alone beats `trjitt` by 11% with small changes to the host on both sides and by 11% without. Kept paths do nothing here: at most 11 of the 28,868 transactions ran on one, because no transaction names the program of the market maker they were made for. The time inside programs includes system calls and calls between programs. It therefore compares hosts as well as compilers.

#figure(caption: [The block race on one Zen~5 core: 128 blocks, medians of 10 rounds in ms. Instructions are in units of 10#super[9], in user space.], placement: auto, scope: "parent", table(
  columns: (1fr, auto, auto, auto, auto, auto), align: (left, right, right, right, right, right),
  table.hline(), [*Engine*], [*Transactions*], [*Factor*], [*Without signatures*], [*Inside programs*], [*Instr.*], table.hline(stroke: 0.5pt),
  [Agave 4.5.1], [7,456], [1.00×], [6,330], [5,210], [62.9],
  [`trjitt` in Agave], [4,751], [1.57×], [3,644], [2,633], [39.4],
  [Fang's compiler in Agave], [4,285], [1.74×], [3,180], [2,190], [38.1],
  [`trjitt`, host patched], [4,547], [1.65×], [3,415], [2,502], [38.9],
  [Fang's compiler, host patched], [4,043], [1.85×], [2,936], [2,046], [37.2],
  [`emberdancer`], [1,813], [4.16×], [1,633], [1,382], [11.4],
  [`emberdancer`, kept paths], [1,815], [4.15×], [1,631], [1,377], [11.4],
  [Fang], [1,626], [4.61×], [1,364], [978], [10.7],
  table.hline())) <race>

Since the first race Fang also has a proof. A checker written and proved in Rattle @rattle compares the machine code of each program with its bytecode before the code may run, against a model of x86-64 at the level of bytes. Its author reports that it accepted all 622 programs in 208 blocks for which Fang writes code. In a third series we ran the newer engine with the checker and without: 1,742 and 1,721~ms, no difference that 10 rounds can show. Checking is done before the clock starts.

== One contested pool

16,384 swaps on one PumpSwap pool, each with seven calls into other programs, leave upstream at 4,870 swaps per second on any number of cores (@pool). Native code in order reaches 23,400. Fission reaches 143,000 on one core and 282,000 on eight. Only 0.13~µs per swap has to stay in order.

#figure(caption: [16,384 swaps on one pool, execution only: medians of 5 runs.], table(
  columns: (1fr, auto, auto, auto), align: (left, right, right, right),
  table.hline(), [*Executor*], [*Cores*], [*Swaps/s*], [*Factor*], table.hline(stroke: 0.5pt),
  [Upstream, in order], [1], [4,870], [1.0×],
  [Native code, in order], [1], [23,400], [4.8×],
  [Fission], [1], [143,000], [29×],
  [Fission], [8], [282,000], [58×],
  table.hline())) <pool>

This is execution alone, in the block harness and not in the validator's tiles, and the block is synthetic. One core with fission outruns eight without because the work is gone, not because it is spread. Beyond eight cores there is little to gain. The bottleneck moves to the serial recording of new paths, 10 to 15~ms per block, and to memory.

@threads shows the library alone, where a batch takes three phases, on a similar server. The serial phase stays at 5~ms for 65,536 swaps. The first phase, which reads accounts and answers address queries, is bound by memory and stops scaling early.

#figure(caption: [The fission library on 65,536 swaps by as many users: milliseconds per phase, and swaps per second.], table(
  columns: (auto, auto, auto, auto, auto, auto), align: (right, right, right, right, right, right),
  table.hline(), [*Threads*], [*Pre*], [*Reduce*], [*Post*], [*All*], [*Swaps/s*], table.hline(stroke: 0.5pt),
  [1], [174.9], [4.85], [21.2], [200.9], [326,243],
  [3], [82.9], [4.79], [10.5], [98.2], [667,515],
  [8], [76.9], [4.88], [7.6], [89.3], [733,611],
  [16], [65.1], [5.95], [5.2], [76.2], [859,616],
  table.hline())) <threads>

*Under attack.* A transaction that no path fits costs what it costs in order, and it does so in the serial phase. If half the users are attackers, the gain over in-order execution on eight threads falls to 2.5 times, and with one attacker in ten it is 6.9 times. An attacker pays fees for this, and the block stays correct, but the numbers above are for cooperative traffic.

== Cryptography on a GPU

#figure(caption: [Co-processor kernels on a Radeon RX 6750 XT, against eight threads of an i9-12900 without AVX-512.], table(
  columns: (1fr, auto, auto, auto), align: (left, right, right, right),
  table.hline(), [*Primitive*], [*On device*], [*With copy*], [*Factor*], table.hline(stroke: 0.5pt),
  [Account hashes, 165 bytes], [44.4 M/s], [12.2 M/s], [16.2×],
  [Ed25519 verification], [1.17 M/s], [1.13 M/s], [3.0×],
  [Reed–Solomon coding, 32:32], [463 Gbit/s], [17 Gbit/s], [3.9×],
  table.hline())) <gpucrypto>

`emberdancer` also contains Vulkan kernels for the cryptography of a validator (@gpucrypto). They agree bit for bit with the CPU code on their tests, among them 1,443 published edge cases for Ed25519. They are not part of the replay measurements. On a full block the signatures gain on a CPU without AVX-512, while one core with it verifies about 130,000 per second, so that eight come close to the GPU. Hashes gain with up to four workers. With eight, collecting the accounts for the GPU takes longer than hashing them. The coding kernel is limited by the bus.

= Trust and limitations <limits>

#figure(caption: [What a user of the system relies on, and why one might.], placement: auto, scope: "parent", table(
  columns: (1.2fr, 1.6fr, 1.6fr), align: (left, left, left),
  table.hline(), [*Component*], [*Basis*], [*If it is wrong*], table.hline(stroke: 0.5pt),
  [Lean's kernel, three standard axioms], [trusted; small and widely used], [all theorems are void],
  [LNSym, Zellic's x86-64 model], [trusted; written by others, unchanged here], [machine-code theorems may not describe hardware],
  [Lean's compiler to C, the C compiler], [trusted], [the library may differ from the proved functions],
  [Reference semantics of sBPF], [compared with Agave and Firedancer by replay and fuzzing], [proved code is faithfully different from the chain],
  [Verifier, optimizers, `Quick` and `Full` emitters], [theorems of @proofs, within the coverage of @coverage], [—],
  [`Lazy`, `Compact`, `Tiered`, the eight-lane runtime], [compared with the interpreter and recordings], [wrong result or memory corruption],
  [C runtime and glue: pages, stacks, region tables, code cache], [tests, a check build, a race test; model of the region table proved], [wrong result or memory corruption],
  [Fission engine and kept paths], [model proved; part of the kept paths proved one by one; the C engine is tested; the runtime confirms each path and repeats one run in 1,024], [wrong bank hash],
  [Token programs in C], [randomized runs, replay], [wrong bank hash],
  [Caches of hashes, signer tables, addresses], [tests; a wrong account hash shows at the next bank hash], [wrong bank hash, or a bad signature accepted],
  [The store of compiled code], [file permissions], [control of the validator],
  [Firedancer], [trusted], [—],
  table.hline())) <trust>

@trust sets out the base on which the system stands. We add some remarks.

*A wrong bank hash is a stop, not a theft.* If any of these components makes a validator compute another hash than the rest of the network, that validator stops following the chain. If many validators ran the same faulty component, they would fork together. The value of a proof is highest where many run the same code. In our system it covers the compiler but not the token programs in C, and of the fission engine only single paths.

*Attackers.* Programs and transactions are chosen by strangers. The verifier and compiler must be right for every program, which is what the unoptimized theorems say and the optimized ones say for programs that pass the check. The cost of compilation is exposed as well: `Full` takes a quarter of a second for the market maker's program. It runs in tiles of its own, so a slow compilation delays native code for others but not execution. In the block-wide engine a fraction of hostile transactions removes most of the speedup, as measured above. Kept paths limit the exposure by recording only what repeats.

*Side channels and speculation.* The theorems say nothing about timing, and nothing about what the hardware does beyond its model. An on-chain program has no secrets to protect and no fine clock to read, but compiled code shares an address space with a process that holds account data of others. All of that data is public.

*Scope of the theorems.* They cover one program's execution, without calls into other programs. They fix the runtime's configuration to frames without gaps. The optimized results hold for programs that a check accepts, and for mainnet programs that check is run natively.

*Measurements.* The replay covers one span of 200 slots. Apart from the block race, whose harness and blocks are its author's, all of our timings come from machines and harnesses of our own, on workloads we chose. Accounts start in memory. The captured slots are not in the repository, so others need a capture of their own to repeat the replay.

*Not covered by any test.* Forks beyond one rejected block, epoch boundaries, voting and block production.

= Related work

*Verified JIT compilers for BPF.* Jitterbug specifies and verifies the BPF compilers of the Linux kernel with automated proofs per instruction, and found 16 bugs in deployed ones @jitterbug. Its compilers translate one instruction at a time. This suits automation, and it is also where such compilers leave speed behind. Yuan et al. prove an eBPF virtual machine with a JIT for small devices end to end in Coq @yuancav. For Solana, the same group gave a complete formal semantics of the instruction set in Isabelle/HOL, validated against the original interpreter @yuansolana, and Lu et al. an x86-64 semantics as a basis for JIT correctness @lux86. Yakovenko's `lean-svm-jit` is a Lean compiler for sBPF with proofs, from which our interpreter semantics derives @leansvm. Our work differs in proving optimized whole programs on machine models from outside, and in the size of the optimizer.

*Native operations.* Kops @kops26 starts from the same observation as our macros: a kernel JIT that translates instruction by instruction misses rotates and conditional selections. It lets kernel modules add operations in two forms, a sequence of eBPF instructions that the existing verifier checks and a native one that the compiler emits, and proves in Lean that the two compute the same. The division of labour is the reverse of ours. There the program names the operation, and the extension is trusted once proved. Here the compiler has to find the idiom in deployed bytecode, and to preserve what the bytecode does when it faults or runs out of units in the middle of it. Several of our defects lay in that second part.

*Speculating JITs.* Barrière et al. verify a JIT with speculation on top of CompCert @barriere. SafeJIT proves a speculating engine for JavaScript down to its executable @safejit. Its theorem, that the binary never crashes, covers garbage collector, runtime and parser, which goes further than ours in extent, while ours says what the result is. We do not verify tiering.

*Verified compilers.* CompCert @compcert and CakeML @cakeml set the standard we measure against. Both prove their compilers for all source programs. We reach that without the optimizer, and on ARMv8-A with a fallback to it. With the optimizer we rely on a proved check for each program, in the tradition of translation validation @pnueli98. CompCert ends at assembly language and CakeML at machine code. The machine-code models are where we profit most from others' work @lnsym @zellic.

*Parallel execution of blocks.* Block-STM executes optimistically and repeats what conflicts @blockstm. On our workload that approach has little to gain (@needs). Fission does not try to avoid the conflict. It makes the conflicting part small. The idea is close to operation-level or commutative concurrency in databases, with the difference that the operations are not declared by anyone but extracted from bytecode, and need not commute.

*Fast and checked engines.* The Fang engine of the `rattlesnake` project is faster than ours in the race of its author @blockrace, and also when we repeat it (@race). Much of its lead over an unchanged Agave comes from work around the programs, such as signatures, accounts and calls between programs, and its compiler alone is ahead of `trjitt` too. Its proof takes the other road. The compiler, in Rust, is not proved, and a proved checker reads what it wrote for each program, in the tradition of translation validation @pnueli98. That leaves the compiler free to change, and a refused program runs on Agave's compiler. We prove the compiler itself, use such checks where optimized code goes beyond what we have proved, and use them for kept paths. Fang's theorem covers x86-64 on Rattle's model of the processor, ours x86-64 and ARMv8-A on models from outside. Fang's lets code run on for some instructions after the units are spent, and the run then fails with the same error. In both systems the runtime around the code is tested and not proved. Fang shows that there is room above our compiler, and that a proof need not cost speed.

= Conclusion

Proving the code generator of a fast compiler was worth its cost for the defects alone. One of them let a program write to the validator's memory. The theorems now reach the optimized code of mainnet's token program on x86-64, and on ARMv8-A a compiler exists for which no program is left out, if at the price of speed.

Measuring what transactions really share showed that the critical path of these mainnet slots was largely an effect of coarse locks. A lock on half a megabyte stood for three words. An executor that knows this, together with faster programs and with copying and hashing only what changed, replays the slots 4.66 times as fast as the validator it started from, on as many execution tiles and inside the same sandbox.

The gaps we consider most important are a proof that the coverage check always succeeds, calls between programs, the optimized ARMv8-A code that still falls back, and a verified link between the fission engine and its model.

*Artifact.* Code, proofs and reports are at #link("https://github.com/emberian/trjitt") and #link("https://github.com/emberian/emberdancer"), under the Apache 2.0 licence. `docs/paper/verify_paper_claims.py` checks the declarations and figures named here against the pinned commits. That a declaration exists does not show that it is proved. Building the library and running its axiom gates does.

*Use of AI.* Most of the code, proofs and reports, and the text of this paper, were written with AI models under the author's direction: Anthropic's Claude Opus 5.5, Claude Opus 5.6 and Claude Fable 5.2, OpenAI's GPT-6.3 Astra, Google's Gemini 4 Carbon and Gemini 4 Neon, and Moonshot AI's Kimi. The commits name them. The Lean kernel checks the proofs whoever wrote them. Statements, definitions and measurements have no such check, and errors in them are ours.

*Acknowledgments.* This work stands on LNSym, Zellic's x86-64 semantics, `lean-svm-jit`, Agave, Firedancer, LiteSVM and Mesa.

#bibliography("refs.yml", style: "association-for-computing-machinery", title: "References")
