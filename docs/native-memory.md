# Native code memory on x86-64

Use `lean_svm_jit_compile_program_with_mode` to choose a policy per ELF. Full remains the default. The two new modes use the register assignment, native call frames, memory translation and syscall helpers from the x86-64 backend.

## Initial measurements before region coalescing

| Policy | Native bytes at load | Native bytes after block one | Load and verify, including emission | First replay | Warm median |
|---|---:|---:|---:|---:|---:|
| Compact eager | 96,006,966 | 96,007,251 | 1,757.69 ms | 55.97 ms | 56.63 ms |
| On the fly | 0 | 8,292,701 | 234.17 ms | 242.96 ms | 64.47 ms |

Slot 482,653,434 contains 106 programs and 2,960 recorded calls. Each row ran in a separate pinned process with wall-clock timing and 20 warm rounds. All calls passed the replay checks. Both modes retained the same byte count through round 20. Adding load and first replay gives **477.13 ms** for on the fly. Startup remains above the 200 ms target. The smaller images also cost warm execution time. In a separate eight-round comparison, quick used 186,735,461 bytes and took 46.18 ms warm. Full used 249,395,980 bytes and took 46.73 ms warm.

## Region and window coalescing

On the same slot, separate processes pinned to one core compared the six-block emitter with the 24-block emitter on a shared host (one-minute load averages of 2.19–3.09). Each process verified all 2,960 calls on its first replay and 20 warm rounds. The first replay excludes loading the ELFs. The active size stayed constant after round zero.

| Policy | Active bytes before → after | First replay (ms) | Warm median (ms) |
|---|---:|---:|---:|
| On the fly | 8,295,245 → 9,364,361 | 266.71 → 272.83 | 45.25 → 38.59 |
| Compact eager | 96,009,795 → 92,988,199 | 39.66 → 37.68 | 39.56 → 39.24 |

Lazy took about 15% less time on warm replay and 6 ms longer on first use. Compact saved 3 MB. Its warm timing difference was small compared with run-to-run variation.

The larger regions reduce dispatches during warm execution. The emitter follows fallthroughs and prioritizes unpublished loop headers. Conditional forward targets more than 32 slots beyond the fallthrough wait for actual execution. Before publishing a fragment, the runtime can redirect relative branches and direct call target loads to previously published leaders. A local resolver stub remains available when the distance exceeds the signed 32-bit displacement range.

Both modes track copies of the fixed 4 KiB frame pointer through signed immediate adjustments within a block. Other memory accesses can share a checked address in RDX until the base changes, another probe runs, or an instruction clobbers RDX. Mixed reads and writes require both permissions and identical host mappings. A failed span check restores the unspent budget and enters the single-step path at the first access. This preserves partial stores and defers copy-on-write callbacks to the exact store. [Regression cases](../tests/lazy_windows.c) exercise these boundaries and a call back into a published fragment.

## What the sizes measure

`lean_svm_jit_program_code_len` counts emitted bytes including embedded data and cold continuations. `lean_svm_jit_program_code` returns NULL and length zero for the two new x86-64 modes because the image can span multiple mappings. The following measurements use the same programs in both columns.

| Workload | Compact eager | On the fly after execution |
|---|---:|---:|
| Corpus Jupiter, two generic inputs | 2,682,523 | 5,110 |
| Eight corpus ELFs, 18 scenarios | 11,469,540 | 115,532 |
| Slot Jupiter, 26 calls | 2,683,991 | 210,615 |

Peak anonymous RX mappings sampled from the replay processes were 96,243,712 bytes for compact and 8,544,256 bytes for on the fly. Whole-process peak RSS was 5,488,488 KiB and 5,399,292 KiB respectively. The replay process also owns the recorded inputs, reference program images and VM state. An independent load-only test retained handles while reading one ELF at a time. Its peak RSS on the 106 ELFs was 377,312 KiB for compact and 265,516 KiB for on the fly, before demand compilation.

## Execution and ownership

* `LEAN_SVM_MODE_COMPACT` emits the full text in PC order. A direct call takes a PC-relative address. For indirect calls, each group of 64 PCs has a leader bitmap and a stream offset. The stream contains a full first offset and byte deltas with an escape for long blocks. Interior landings and budget interruptions can add cold code.
* `LEAN_SVM_MODE_ON_THE_FLY` keeps relocated text, read-only data and leader bits. A miss compiles a bounded region of the current function. Calls follow their return continuation during compilation. The callee is compiled only if execution enters it. Publishing all emitted leaders lets overlapping paths share code. A failed block debit enters a separately cached precise prefix, preserving partial stores, traps and CU accounting.
* Each handle owns its dispatch pages and its mappings. A cold resolver can append to the last executable page only while it is the sole caller, executing outside the page in a separate runtime. The mutex excludes new entrants during the RW-to-RX transition. If another invocation is live, emission starts on a fresh page. No lock spans guest execution or host callbacks.
* Tiered promotion consumes the saved compiler inputs and drains quick readers before unmapping. In an eight-ELF test, anonymous RX bytes went from 22,183,936 before promotion to 29,388,800 after eight calls. The corresponding full image contained 29,361,961 bytes before page rounding. With all 106 handles forced through eight zero-budget invocations each, anonymous RX grew from 186,961,920 bytes to 249,610,240 bytes. The latter covers the 249,395,980-byte full generation and page rounding. Peak process RSS during promotion was 581,888 KiB.

## Validation and scope

The new [emitter](../Trjitt/Backend/X64Lazy.lean) uses the existing decoder to classify version-specific opcodes. It checks common cases in one scan and sends rejected inputs to the full verifier for canonical errors. [Frontend differential tests](../tests/LazyFrontend.lean) cover 172,032 cases. These tests and replay parity do not establish a whole-machine proof for the new scan, dispatcher, page publisher or compact layout. The existing quick and full theorems do not cover these modes.

In a [prepared replay directory](mainnet-block-bench.md), run each mode separately. Setting `BLOCK_STAT=off` selects wall-clock timing without PMU access. The `compile` rows include verification, the `active` rows report each handle after a round, and `block,0` includes first-use emission.

```sh
export LD_LIBRARY_PATH="$PWD/trjitt/.lake/build/lib:${LD_LIBRARY_PATH:-}"
for policy in Compact Lazy; do
    BLOCK_STAT=off BLOCK_ENGINES="$policy" bench/target/release/block-replay records 20 > "$policy.log"
done
```
