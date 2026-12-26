# The order of the blocks

A run of a large program uses a few hundred of its blocks, spread over all of its code. Compiled in
the program's own order, those blocks share cache lines and pages with code that does not run. So the
compilers take a hint: the instruction numbers of the blocks to place first
(`TrjittHostConfig.order` in `include/trjitt_host.h`).

## What is proved

The hint is data nobody has to trust. `BlockOrder.arrange_spec`: whatever the hint holds, every block
of the program is in the plan exactly once. The emitter joins blocks in any order, so nothing about
machine code had to be proved again on x86-64. On ARM64 a block falls into the next one only if that is
where it goes on, and jumps otherwise. `ExportsProved.image_x64` and `image_arm64` hold for every hint: a
run of the image ends with what the interpreter computes. Numbers that start no block, come twice or lie
outside the program do no harm. `LAZY` fragments stay in program order.

Two more changes keep code that runs together close together, and need no hint. The bodies that blocks
share (memory checks, calls) are laid out in the order in which the code first asks for them. A call
ends its block and does not start one, so the instructions in front of it and the call are charged
together.

## Where hints come from

A host interprets a run now and then, lists the blocks it entered, and passes the list to
`trjitt_profile_add_run` with the kind of instruction (the first byte of its data).
A host notes a block behind every jump, call and return, taken or not, which costs nothing in straight code. A block that a run
falls into from the code in front of it is not noted. The library adds those: `trjitt_profile_program` gives it the text, and
from each noted start it goes on to the next jump, call or exit, past every block start on the way. Without them such blocks stayed
in the tail, pages from the code that runs into them.
`trjitt_profile_order` puts blocks that most runs use first, then the usual blocks of each kind, then
what ran at all; within a part, a block is followed by the one that most often came next. A profile can
be written out and read back, so what was learned survives a restart (`ffi/block_profile.c`).

* The Agave adapters read profiles from `TRJITT_PROFILE_DIR` when they compile, and make them with
  `TRJITT_PROFILE_RUNS=n`: the first `n` runs of each program are interpreted.
* emberdancer records the first 64 calls that are interpreted because a program is not compiled yet, and
  lays its first native code out by them. A program compiled after fewer than 16 is compiled once more:
  when it has run 2,000 units per instruction, one call in 16 is interpreted until there are 32. Profiles
  are kept in the same file as the compiled code.

To learn from a set of blocks before a timed run, replay them with a file for the compiled code. Programs
that got too few calls while they waited are laid out in that replay or a later one, when they have run
enough (`EMBERDANCER_JIT_SAMPLE=1` interprets every call from then on until there are 32).

## What it is worth

The 128 raced blocks of the [block race](running-block-race.md) in emberdancer, on one isolated Zen 5
core, every receipt right, medians of 3 processes with 3 passes each:

| The same library | inside programs | whole blocks | cycles |
| :--- | ---: | ---: | ---: |
| blocks in program order | 1,328 ms | 1,753 ms | 6.92 G |
| order learned on the 64 blocks before | 1,214 ms | 1,636 ms | 6.47 G |

By round -158, -111 and -122 ms inside programs. 90 of 565 programs had enough recorded runs to be laid
out. The number of instructions is the same: what is saved is fetching them.

In Agave with an order taken from another engine's profile (an order that the adapter learned itself has not been timed), paired medians of 3 rounds: -83 ms for the
order and the shared bodies, -245 ms together with the blocks that end at calls.

On ARM64 it is worth almost nothing on the machine at hand: an M2 has 192 KB of first-level instruction
cache, a Zen 5 core 32 KB. 194 recorded mainnet calls of 22 programs in shuffled order, accounts in a region
table, on a busy M2 Max, inside programs, per call:

| | run 1 | run 2 |
| :--- | ---: | ---: |
| `Quick` | 1,932 ns | 1,593 ns |
| `Full` | 1,887 ns | 1,584 ns |
| `Full`, order learned on every other call | 1,874 ns | 1,575 ns |

Only the rows of one run compare with each other. `tests/mainnet_run_bench.c` prints this, with instructions
and cycles, and checks every result.

## How much of a run is noted

emberdancer noted the first 2,032 blocks of a call until 2026-12-25; what came later stayed in the tail. 46 of 558 programs of the
race window have calls that enter more. Now it notes 32,752. Orders from the first 64 calls, lines of code that later calls touch
(the recorded blocks of each call laid over modelled layouts, not timed):

| program | program order | first 2,032 noted | all noted | least |
| :--- | ---: | ---: | ---: | ---: |
| `GcKJeQNP..`, calls that evaluate its model | 17,621 | 17,375 | 15,605 | 11,646 |
| `EtrnLzgb..` | 266 | 250 | 241 | 201 |

`GcKJeQNP..` is an ensemble of decision trees compiled to sBPF: 224,000 blocks `ldxb; jgt`, 231,000 leaves `add64 r0, weight; ja`.
One call in ten evaluates it and enters 14,000 to 45,000 blocks, each once; the others enter 90. Which way it takes depends on the
data, so its calls share only three quarters of their blocks. Other rules for the order (bands by frequency, no kinds, chains
through all parts) change its lines by 0.4 % at most.

`tests/block_profile.c` checks the orders of small profiles worked out by hand and damaged profiles.
`tests/block_order.c` runs one program under useless and hostile hints, for every budget up to its end.
`tests/block_profile_icache.c` compares the block starts of a profile with those of the compiler (`tests/BlockLeaders.lean`), for every
opcode in every version and for whole programs, and lays out made-up runs.
