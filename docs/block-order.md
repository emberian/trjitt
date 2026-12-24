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
`trjitt_profile_order` puts blocks that most runs use first, then the usual blocks of each kind, then
what ran at all; within a part, a block is followed by the one that most often came next. A profile can
be written out and read back, so what was learned survives a restart (`ffi/block_profile.c`).

* The Agave adapters read profiles from `TRJITT_PROFILE_DIR` when they compile, and make them with
  `TRJITT_PROFILE_RUNS=n`: the first `n` runs of each program are interpreted.
* emberdancer samples one call in 64 until a program has its first layout, compiles it again after 32
  and after 128 recorded runs, and keeps profiles in the same file as the compiled code.

Calls that are interpreted because a program is not compiled yet are not recorded. To learn from a set
of blocks before a timed run, replay them once so that everything is compiled, then again with every
call sampled (`EMBERDANCER_JIT_SAMPLE=1`), then time with sampling off.

## What it is worth

The 128 raced blocks of the [block race](running-block-race.md) in emberdancer, on one isolated Zen 5
core, every receipt right, medians of 3 processes with 3 passes each:

| The same library | inside programs | whole blocks | cycles |
| :--- | ---: | ---: | ---: |
| blocks in program order | 1,328 ms | 1,753 ms | 6.92 G |
| order learned on the 64 blocks before | 1,214 ms | 1,636 ms | 6.47 G |

By round -158, -111 and -122 ms inside programs. 90 of 565 programs had enough recorded runs to be laid
out. The number of instructions is the same: what is saved is fetching them.

In Agave with an order taken from another engine's profile, paired medians of 3 rounds: -83 ms for the
order and the shared bodies, -245 ms together with the blocks that end at calls.

On ARM64 it is not worth much on the machine at hand: an M2 has 192 KB of first-level instruction cache,
a Zen 5 core 32 KB. `tests/mainnet_run_bench.c` runs recorded mainnet calls in shuffled order and prints
time, instructions and cycles for Quick, Full and Full with a learned order.

`tests/block_profile.c` checks the orders of small profiles worked out by hand and damaged profiles.
`tests/block_order.c` runs one program under useless and hostile hints, for every budget up to its end.
