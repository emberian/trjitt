# Persistent block execution on the RX 6750 XT

**Keeping accounts in VRAM helped. The host-planned schedule still won.**
The single-dispatch grid delivered 1.178× and 1.097× the throughput of
the same grid with full account copies. The host-planned dispatches
delivered 1.186× and 1.322× the throughput of the resident grid at 1,024
and 4,096 transactions respectively. All three schedules agreed on every
transaction status and every final account byte.

## Measurements

AMD Radeon RX 6750 XT, NAVI22, 40 CUs, 2,560 stream processors, RADV Mesa
24.2.8-1ubuntu1~24.10.1, Vulkan 1.3, SDK 1.4.313.0. The persistent grid
launches 120 workgroups of 32 invocations with required subgroup size 32.
The runner used logical CPU 8. Each figure is the median of 11 samples
after one warmup. Rates count all transactions including failures.

| Transactions | Schedule | Dispatches | Compute ms | Device ms | Wall ms | tx/s wall |
|---:|---|---:|---:|---:|---:|---:|
| 1,024 | Persistent, resident | 1 | 2.8770 | 2.8849 | 3.0999 | 330,338 |
| 1,024 | Host barriers, resident | 99 | 2.4031 | 2.4108 | 2.6140 | 391,741 |
| 1,024 | Persistent, full copies | 1 | 2.8266 | 2.9462 | 3.6518 | 280,409 |
| 4,096 | Persistent, resident | 1 | 10.9620 | 10.9710 | 11.7111 | 349,754 |
| 4,096 | Host barriers, resident | 387 | 8.0536 | 8.0612 | 8.8555 | 462,540 |
| 4,096 | Persistent, full copies | 1 | 10.9633 | 11.3701 | 12.8429 | 318,930 |
| 32 × 1,024 | Persistent, resident replay | 32 | 89.2760 | 89.2850 | 90.1900 | 363,322 |

**Replay sustained 354.81 blocks/s** over 32 consecutive generated blocks
in one command buffer and one submission. Amounts and PDA seeds change
per slot. Each slot consumes the preceding slot's committed balances.
The runner clears queue storage between dispatches and retains all statuses
until the end. This models catch-up using a synthetic trace with a real
mainnet program. The rates exclude ledger decoding, signature checks, fees,
CU accounting and validator services.

Vulkan timestamp queries bracket the dispatch span including intervening
barriers and clears. Device time also includes initial queue clearing
and any explicit account or staging transfers. Wall time starts with
dependency construction for live blocks, or copying the precomputed trace
for replay. It includes packing, mapped writes, command recording, a
four-byte status download per transaction and waiting for queue idle.
The full-copy row adds CPU staging and upload and download of the account
pool. Fixture generation, pipeline creation, initial resident pool setup,
validation-only resident readback, hashing and reference evaluation are
outside the timers.

The baseline groups transactions by conflict level and program, then
records one dispatch per group per hop with a Vulkan memory barrier between
dispatches. All dispatches share a submission. This workload lets the host
predict three hops per transaction. It avoids dynamic queue contention and
ticket updates. A single dispatch removes the intermediate API barriers
but the hot accounts still impose a long serial dependency chain.

## Workload and implementation

[The runner](../gpu/megakernel/megakernel_runner.c) checks the SHA-256 of
`corpus/mainnet/spl_token.so`, loads its text and two error-log table
entries, and appends hand-assembled sBPF router and PDA programs.
The router adds the low bit of a read-only quote to the requested amount,
stores the amount into Transfer data and calls `sol_invoke_signed_c`.
The callee starts at ELF text slot 225. Both the successful three-account
Transfer path and the insufficient-funds path run through exit. Logging
returns success without emitting text. A caller can return an error or
trap after both balance stores.

The interpreter is specialized to these trusted programs. The syscall
handlers check fixed argument addresses and counts and project the wire
record into the expected guest fields. The accounts have a common mint,
a signing owner, no delegate and no native balance. There is no general
guest pointer parser, arbitrary ELF loader or signer privilege verifier.
The first 165 bytes of each 256-byte record hold token data. The PDA
workload writes its digest and bump starting at byte 168 of its own record.

* Every 32nd transaction uses one of two shared sources and reads the
  other. Other transfers include readers of the first source. A reverse
  walk indexes later readers and writers per account, deduplicating
  RAW, WAR and WAW edges. A separate pairwise test checks the graph.
* Each 64-byte record includes indices, fields, an outgoing edge range,
  immutable initial ticket count and mutable count. The two sizes use
  1,008 and 16,320 four-byte edges, totaling 69,568 and 327,424 bytes
  (67.94 and 79.94 bytes/tx). The pools occupy 512 KiB and 2 MiB.
  Vulkan reported 12,868,124,672 bytes both local and coherently mappable.
  A smaller visible heap selects cached staging. Forced staging passed
  all cases in a separate warmup plus one sample.
* [The grid](../gpu/megakernel/grid.glsl) seeds ready jobs and steals up
  to 32 entries with one head CAS. An atomic tail reservation precedes
  publication of a nonzero slot after a buffer fence. The bounded rings
  have space for the entire block without slot reuse. Idle groups retire
  and producers retry after publication. The buffers fit within the
  nominal 96 MiB cache. Vulkan gives no guarantee of cache placement or
  simultaneous residency of all groups.
* Each subgroup selects one program and issues the minimum live PC.
  Suspension saves program, PC and eleven registers. Four slots and a
  private overlay belong to each transaction. At outer success the grid
  writes the balances or PDA outputs. Errors and traps skip these writes.
  Only then can lanes decrement successor tickets in parallel. A previous
  count of one publishes a new ready job. Atomicity here relies on all
  conflicting observers following this ticket protocol.
* [The PDA queue](../gpu/megakernel/pda.glsl) assigns one job per subgroup.
  Lane i hashes the four-byte seed, bump base − i, 32-byte program ID and
  `ProgramDerivedAddress`. Each lane runs both SHA-256 compression blocks
  and tests Edwards decompression over the field modulo 2^255 − 19.
  Reversing the ballot before finding its highest set bit selects the
  lowest valid lane and hence highest bump. A shuffle collects its digest.
  Empty ballots retry the next 32 candidates down through bump one.
  The C oracle uses OpenSSL SHA-256 and a big-integer Kronecker symbol.

## Validation and proof scope

| Case | Success | Insufficient funds | Caller error | Null load trap | Depth limit |
|---|---:|---:|---:|---:|---:|
| 1,024 | 878 | 53 | 72 | 21 | 0 |
| 4,096 | 3,515 | 212 | 287 | 82 | 0 |
| Replay | 28,096 | 1,696 | 2,304 | 672 | 0 |
| Extra depth test | 769 | 46 | 63 | 18 | 128 |

The depth test recursively invokes the router through four saved callers
and also attempts a fifth push. Across all eight rows including this test
and warmups, the direct-mapping run checked 589,824 transaction outcomes.
For every sample, the runner compared all final account bytes with the
sequential C model and hashed each image independently on the CPU. The
benchmark root is SHA-256 over the ordered fixed-size account array,
including padding. Solana's validator bank hash has a different definition.

| Case | SHA-256 |
|---|---|
| 1,024 | `95faf71e6d6f69a7e6ccda5d95b049177b2db5f33eb3bfca144fb4687d126a5e` |
| 4,096 | `0c71b3f4cd52a26d4047d2a1d0304402b09908a1e0a5c2b200535c214cb364a4` |
| Replay | `3df995b6be225ae6b42b424e4170b20d5f35e171d7a9fa599ba05b5a02df66fb` |
| Depth | `8baf52d882e4f016b366d82e0912177978f25e1382c6512b01a35774ece18a48` |

[BlockMegakernel.lean](../Trjitt/Gpu/BlockMegakernel.lean) proves
`megakernel_eq_seq_consensus` for every list of modeled transactions,
initial account map and finite sequence of picks that drains the grid.
The conclusion is equality to `txs.foldl execTxSeqConsensus a`. The
separate `drain` theorem constructs such a schedule for every block.

Programs are deterministic functions issuing guest actions under fuel.
Each frame sees only declared accounts and private writes. Undeclared
stores trap. Program queues and ticket counts are reconstructed from
the ordered live jobs. Removing a predecessor subtracts one ticket
exactly on conflicts. Earlier live jobs commute with a ready job and
preserve its readable projection. Thus finishing all remaining jobs in
order gives the same map before and after every pick, including a CPI
suspension or rollback. Kernel-reduced examples exercise overtaking,
two nested calls, and a contended chain with a transient write of 12
discarded back to 11 before the third job commits 12.

The proof covers the abstract scheduler under linearized steps. The
Vulkan publication protocol, sBPF specialization and correspondence to
the C model are tested empirically. The scoped compiled audit checked
233 declarations across two modules with zero P0 findings or warnings.

## Reproduction

Use the pinned corpus, a Linux Vulkan 1.3 system with RADV, SDK tools,
a C11 compiler and OpenSSL development files. Set `VULKAN_SDK` to the SDK
root. CPU affinity is machine specific. Set `STAGING=1` to force fallback.

```sh
lake build trjitt-check-env Trjitt.Gpu.BlockMegakernel
lake env .lake/build/bin/trjitt-check-env Trjitt.Gpu.BlockMegakernel
python3 scripts/check_no_sins.py
REPS=11 taskset -c 8 gpu/megakernel/build_and_bench.sh
```
