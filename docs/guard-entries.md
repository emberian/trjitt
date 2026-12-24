# Window probes and indirect entries

## Two entry maps

The full optimizer starts with `DirectEntries.specialize`. It checks that
decoding every nonempty raw slot gives the corresponding packed instruction.
A mismatch leaves the original entry policy in place. Programs without
indirect calls skip the comparison.

The raw interpreter may enter at **any** in-range PC. It can rejoin native
code at the entry PC, PC zero, call sites, direct callees, continuations,
post-exit boundaries, loop headers and longer branch targets. The checked
source equivalence permits changing those rejoin points before any rewrite.
The lockstep simulation relates states by VM equality, allowing the two
executions to have different cold flags.

`Reach.directView` reconstructs all native destinations from packed heads
and strides, so a direct target still has a block after an indirect target
moves to raw dispatch. Reads of the indirect PC table use the original
rejoin policy. The fused forward walk can carry a predecessor state or a
two-predecessor meet into a direct-only block. Macro selection checks
interior in-degrees and retains every indirect rejoin in programs with
`callx`. A reachable indirect call still ends direct-only reachability
pruning. An unreachable one no longer forces a keep-all result.

## Guard placement

On x86-64 every probe of a slice, the first and the second, is a call of a
stub shared by all slices with the same slot, permission and span
(`emitProbeSite`, `emitProbe`): 14 bytes at the site for offset 0. The stub keeps the
sibling register. It looks in the table of flat regions, then tries the
`ext_regions` entry that the guess table names for the page (`emitGuessTry`;
with direct mapping every account is such an entry), and only then calls the resolver. The ARM64
probe uses a scaled paired load and compares the signed remaining length
against a zero-extended offset. Subtraction cannot overflow signed 64 bits
because the table length is at most 2³² and the span is a 32-bit value.

`WindowEdges.plan` works from the end of the layout so a successful check
can cover a whole conditional chain. Eligibility requires matching slots,
bases, minimum offsets and permissions. It accepts read-only scalar load
runs up to 128 bytes with no base writes or spills. Only the fallthrough
after a successful probe can debit the child's CU and jump to the body.
The architectural comparison still precedes the child debit and loads.
The original comparison remains the replay continuation. Other incoming
edges use the canonical entry. ARM64 keeps these routes within an island.

`planned_fallthrough` proves capability transfer for the selected edge
through the packed load sequence and branch. Its native premises are that
the body was reached and the window registers were preserved. The
instruction proofs in `IndexedWinGuard` separately cover the two probes
given their resolved code placement, frame and table invariants.

## Reproduce the counts

Build the shared library, then compile the test against the same library
so the large inputs run through native Lean code.

```sh
lake env lean -M 8000 -c GuardEntries.c tests/GuardEntries.lean
lake env leanc -O2 -o guard_stats GuardEntries.c -L.lake/build/lib \
  -Wl,-rpath,$PWD/.lake/build/lib -lleansvm_jit
./guard_stats corpus/mainnet/*.so
```

The first-probe column counts guarded slices. The bypass column counts
child probes covered on eligible fallthroughs before island partitioning.
Neither column estimates dynamic hit frequency. The direct-only column
counts emitted blocks whose PC table landing uses raw dispatch.
`tests/cold_replay.c` checks native execution at every CU boundary of
small examples, including truncated mappings and indirect entry inside
a diamond.

The initial full-pipeline run with dominator coloring on the eight pinned
ELFs gave these static counts. The bypass column excludes cold replay.
Canonical guards remain in the image even on routes eligible for reuse.

| Program | First probes | Bypassable probes | Direct-only blocks | Diamond macros |
|---|---:|---:|---:|---:|
| Jupiter v6 | 19,157 | 826 | 16,883 | 1,195 |
| Lean Proof Market | 249 | 4 | 0 | 16 |
| Meteora DLMM | 19,241 | 306 | 15,087 | 1,339 |
| Orca Whirlpool | 13,834 | 109 | 13,206 | 2,364 |
| Pump.fun | 18,458 | 110 | 14,637 | 2,367 |
| Raydium CPMM | 7,814 | 150 | 5,639 | 590 |
| SPL Token | 2,109 | 143 | 2,199 | 31 |
| SPL Token-2022 | 5,113 | 182 | 7,145 | 198 |
| Total | 85,975 | 1,830 | 74,796 | 8,100 |

The seven programs with indirect calls contributed 8,084 of the diamond
macros. Their matches covered minimum, maximum, Boolean materialization
and conditional select. The 128-bit arithmetic and saturating subtraction
rules fired in the targeted fixtures.
