# Compiling in the background

A program that arrives during a slot has to run at once, and a program that runs often should run fast. `tiered` starts a program in a version that costs almost nothing to make and replaces it later with a better one, compiled by other threads. A thread that executes transactions never waits for `quick` or `full` code. This page describes how that works in `ffi/lean_svm_jit_cabi.c`, the C interface, and what it measures.

The threads and the replacement are C, and tested. A model of the replacement is proved: in `Trjitt/TieredProtocol.lean` every atomic operation of `cabi_invoke`, `cabi_gen_acquire`, `cabi_gen_release`, `cabi_publish_gen` and of the jobs is one step, the steps of any number of threads interleave in any order, and a load may return any version published so far. Then a thread executes only mapped code (`Reach.runs_mapped`), a version is unmapped at most once (`Reach.unmaps_le_one`), none is forgotten (`Reach.handed_over`), and a last version is never replaced (`Reach.replaced_not_last`), which `cabi_publish_gen` relies on because the readers of a last version do not count themselves in. `Trjitt/TieredSound.lean` joins this to the theorems about the code of `quick` and `full` ([README](../README.md#proofs-and-their-limits)): every call that runs one of these versions comes back with what the interpreter computes, whatever the schedule.

Not in the model: freeing a handle during a call, which the host must not do, and more than `2^62` threads. Nothing is proved about what the first version computes when it is `lazy` code.

## Before and now

The first version of `tiered` compiled `quick` when a program arrived and `full` in the middle of a call, on the thread that executed it. On 27 mainnet slots that cost 26.6 s of waiting, and 20 slots took longer than 400 ms on one core. Now:

- On x86-64 a program starts as `lazy`: one scan of its text (`1.9 ms` for `jupiter_v6.so`) and no code. On ARM64 it starts as `quick`.
- After `TRJITT_TIER1_CALLS` calls (2) it is queued for `quick`, after `TRJITT_TIER2_CALLS` (64) for `full`. One or two background threads take the queues, `quick` first.
- A host with an interpreter of its own can start with nothing. With `TRJITT_HOST_FLAG_ASYNC` the compile call copies the text and returns, and `trjitt_host_exec` answers `TRJITT_HOST_NOT_READY` (`-11`) until `quick` is there.
- The queues hold 256 programs each. When one is full, the request is dropped and made again at a later call.

## How a version is replaced

A handle has an atomic pointer to its current version (`CabiGen`).

**Running the last version** costs one atomic load. Nothing is counted and nothing is locked:

```c
CabiGen *fast = __atomic_load_n(&obj->active_gen, __ATOMIC_ACQUIRE);
if (__builtin_expect(fast != NULL && fast->is_final, 1)) {
    if (__builtin_expect(fast->fn != NULL, 1)) {
        fast->fn(ctx);
        return (int64_t)ctx->exit_code;
    }
    return lazy_run(fast->lazy, ctx);
}
```

**Running an earlier version** counts the reader in and out, in one atomic word per version (`pin_state`): the number of readers, and a bit that says the version is closing. A reader enters only while that bit is clear. If it is set, a newer version is already published, and the reader loads the pointer again.

**Replacing a version.** The background thread exchanges the pointer, then sets the closing bit of the old version. If nobody is inside, nobody will be, and it unmaps the old code. Otherwise the last reader to leave puts the version on a list, and a background thread unmaps it. So no executing thread unmaps memory. The small records of old versions stay until the handle is freed, so looking at one is always safe.

**No lost promotion.** All 64 calls may arrive while `quick` is still being compiled. The caller increments the count and then reads the state; the compiler writes the state and then reads the count, both sequentially consistent, and a compare-and-swap decides who queues `full`. It is queued once.

**`lazy` code** is written to pages of its own, linked, and then made executable for good. No page goes back to writable.

**Freeing a handle** during compilation marks it as abandoned. A queued job holds a reference, sees the mark and gives up. The read-only data of a program has its own reference count, because every version uses it.

## C interface

```c
#define TRJITT_HOST_FLAG_ASYNC      (1U << 5)
#define TRJITT_HOST_NOT_READY       (-11)
#define TRJITT_DEFAULT_TIER1_CALLS  2U
#define TRJITT_DEFAULT_TIER2_CALLS  64U

int64_t trjitt_host_compile_async(
    const uint8_t *code, uint64_t code_len,
    uint64_t entry_pc, uint32_t sbpf_ver,
    const TrjittHostConfig *cfg,
    TrjittHostProgram **out);

int64_t trjitt_host_compile_with_registries_async(
    const uint8_t *code, uint64_t code_len,
    uint64_t entry_pc, uint32_t sbpf_ver,
    const TrjittHostConfig *cfg,
    const uint32_t *syscall_keys, uint64_t syscall_keys_count,
    const uint32_t *func_keys_and_pcs, uint64_t func_pairs_count,
    TrjittHostProgram **out);

int     trjitt_host_is_ready(const TrjittHostProgram *prog);
int64_t trjitt_host_async_status(const TrjittHostProgram *prog);
void    trjitt_host_flush_promotions(void);
void    trjitt_host_tier_stats(TrjittTierStats *out_stats);

int32_t lean_svm_jit_program_active_mode(const LeanSvmCompiledProgram *prog);
void    lean_svm_jit_flush_promotions(void);
```

Settings, all optional:

- `TRJITT_TIER1_CALLS` (2) and `TRJITT_TIER2_CALLS` (64): calls before `quick` and before `full`.
- `TRJITT_BG_THREADS`: background threads, 1 to 4; by default 2 with 8 or more CPUs, else 1.
- `TRJITT_BG_PROMO_WORKERS`: threads per background compilation, 1 to 16; by default a share of the CPUs, at most 4.

## Measurements

### Eight threads, 32 cold programs (`tests/zero_stall_tiering.c`)

Eight mainnet programs (`jupiter_v6.so`, `orca_whirlpool.so`, `meteora_dlmm.so`, `pump_fun.so`, `spl_token_2022.so`, `raydium_cpmm.so`, `spl_token.so`, `lean_proof_market.so`) and 24 generated ones, 50,000 calls per phase, on an i9-12900 with 24 threads. Every result is checked.

| Phase / Mode | 32-Contract Cold Admission | Calls (8 Threads) | `p50` Call Latency | `p99` Call Latency | `p99.9` Call Latency | `max` Call Latency | Live Tier Split Observed | Superseded RX Reclaimed (`munmap`) |
|---|---:|---:|---:|---:|---:|---:|---|---|
| `LEAN_SVM_MODE_TIERED` (`Lazy -> bg Quick -> bg Full`) | `29.039 ms` (`0.907 ms`/contract) | `50,000` (`100%` bit-exact) | `1.43 µs` | `12.86 µs` | `830.65 µs` | `3.721 ms` | `Lazy=19,338`, `Quick=29,225`, `Full=1,437` -> `32/32 Full` | `32 Lazy + 32 Quick` = `29.68 MiB` unmapped (`/proc/self/maps` `r-xp`: `28.93 MiB` live `Full`, `0.00 MiB` post-free) |
| `TRJITT_HOST_FLAG_ASYNC` (`Tier-0 -> bg Quick -> bg Full`) | `0.716 ms` (`22.37 µs`/contract incl. `1.7 MiB` Jupiter `.text`) | `50,000` (`100%` bit-exact) | `0.52 µs` | `1.94 µs` | `7.31 µs` | `0.106 ms` | `Tier0=6,366`, `Quick=9,829`, `Full=33,805` -> `32/32 Full` | `32 Quick` RX mappings unmapped (`0` errors) |
| 512 programs at once (`+ 64` mid-flight `free`s + `-4` bad-bytecode check) | `0.115 ms` (`512` submits) | `448` live + `64` cancelled + `1` invalid | — | — | — | — | `448/448` ready & verified, `bad_r10 -> -4` | `0` blocks, `0` leaks, `0` crashes |

The test has limits on latency, so it can fail on a busy machine.

### 27 mainnet slots in a row

Slots 482,658,242 to 482,658,268: `16,539` transactions, `55,841` VM calls, 369 programs that arrive cold, 105 of them in the first slot. Ryzen AI 9 HX PRO 370; `1T` is one isolated Zen 5 core at `4.000 GHz`, `16T` the Zen 5c cores.

| Config | `tiered` | Cold Compile (ms) | Cold Exec (ms) | Cold Total (ms) | Warm `p50` (ms) | Warm `p95` (ms) | Warm `max` (ms) | Slots `>= 400 ms` | `Σ` Compile (ms) | `Σ` Exec (ms) | `Σ` Total (ms) | Active Code (MB) | Retained RSS (MiB) |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `1T` (`4.0 GHz` isolated) | Before | 6,432.616 | 3,273.357 | 9,705.973 | 721.960 | 3,778.308 | 4,114.649 | 20 / 27 | 19,302.581 | 20,114.684 | 39,417.264 | 698.93 | 1,186.04 |
| `1T` (`4.0 GHz` isolated) | Now | 143.888 | 217.237 | 361.125 | 68.820 | 153.929 | 161.167 | `0 / 27` | 389.109 | 1,954.575 | 2,343.683 | 46.65 | 1,205.48 |
| `16T` (Zen 5c mask) | Before | 1,175.635 | 4,864.148 | 6,039.783 | 937.766 | 3,360.004 | 3,919.082 | 21 / 27 | 7,062.552 | 28,768.655 | 35,831.208 | 698.93 | 1,697.05 |
| `16T` (Zen 5c mask) | Now | 83.337 | 366.963 | 450.300 | 69.816 | 170.048 | 176.952 | `1 / 27` | 206.480 | 2,419.286 | 2,625.766 | 291.96 | 1,391.95 |

On one core the total fell from `39,417` to `2,344 ms` and no slot takes 400 ms any more. With 16 threads one slot does, the first; stock Agave has one too. The process does not get smaller on one core, although it holds far less code.

### One slot, 25 times

Slot `482,653,434`, 106 programs, 2,960 calls, i9-12900. The first round is cold.

| Engine | Affinity | Batch Compile (ms)* | Upfront Code Bytes | Cold Block 0 Exec (ms) | Warm Rounds 1–24 Median (ms) | Warm Rounds 20–24 Median (ms) | Warm Max Round (ms) | Warm Rounds `>= 400 ms` | Parity Verified |
|---|---|---:|---:|---:|---:|---:|---:|---:|---|
| `Tiered`, before | `1T` | 8,438.732 | 187,019,085 | 3,891.148 | 1,375.077 | — | > 3,800 | Multiple | `2960/2960` |
| `Tiered`, now | `1T` | 1,031.737 | `0` | 291.779 | 48.963 | 48.978 | 57.701 | `0 / 24` | `2960/2960 x 25` |
| `Tiered`, before | `16T_auto` | 2,368.490 | 187,019,085 | 4,941.332 | 1,806.893 | — | > 4,900 | Multiple | `2960/2960` |
| `Tiered`, now | `16T_auto` | 543.500 | `0` | 331.545 | 30.201 | 29.107 | 51.397 | `0 / 24` | `2960/2960 x 25` |
| `Lazy` | `16T_auto` | 471.265 | `0` | 281.357 | 46.892 | 45.941 | 49.434 | `0 / 24` | `2960/2960 x 25` |
| `Compact` | `16T_auto` | 644.016 | 92,979,542 | 36.426 | 35.681 | 35.317 | 36.492 | `0 / 24` | `2960/2960 x 25` |
| `Quick` | `16T_auto` | 2,067.834 | 187,021,099 | 29.035 | 28.747 | 28.856 | 29.242 | `0 / 24` | `2960/2960 x 25` |
| `Full` | `16T_auto` | 2,890.706 | 248,340,397 | 29.646 | 30.365 | 30.146 | 31.838 | `0 / 24` | `2960/2960 x 25` |

Compile times include the measuring around each program; compiled as a batch, `tiered` takes about 66 ms on 16 threads and 133 ms on one. In the end `tiered` runs as fast as `quick` and `full`, and its cold round takes about as long as that of `lazy`.
