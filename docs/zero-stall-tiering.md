# Zero-Stall Lock-Free Background Tiering & Tier-0 Host-Interpreter ABI

This document describes the architecture, concurrency invariants, C ABI additions, and mainnet replay benchmarks of `trjitt`'s zero-stall multi-stage background tiering runtime (`ffi/lean_svm_jit_cabi.c`, `include/trjitt_host.h`, `include/lean_svm_jit.h`).

## Summary of Eliminated Stalls & Bottlenecks

| Bottleneck in Legacy Tiered Runtime | Root Cause | Zero-Stall Architecture | Measured Result |
|---|---|---|---|
| **1. Synchronous promotion stall on call #8** | `cabi_invoke` executed `cabi_compile_once(..., full)` synchronously on the caller's live execution thread (`300–400 ms` stall on `jupiter_v6.so`; `26.6–27.8 s` of promotion stalls across 27 mainnet slots). | Non-blocking background promotion pool (`1–2` dedicated compiler pthreads with bounded `256`-slot lock-free MPMC rings `q_quick` and `q_full`). Execution threads **never** compile `Quick` or `Full` in-band. | **`0.00 µs`** synchronous compile stall on execution threads; `26.6+ s` of promotion stalls completely eliminated. |
| **2. Eager `Quick` initial tier (`~185 ms` cold on Jupiter)** | `LEAN_SVM_MODE_TIERED` compiled whole-program `Quick` upfront, causing `6.43 s` (1T) / `1.18 s` (16T) cold admission on Slot 1 (`105` cold contracts). | On x86-64, `LEAN_SVM_MODE_TIERED` starts in **Stage 0 `Lazy`** (`1.9 ms` 1-pass zero-lift verify on `jupiter_v6.so`, `0` upfront code bytes), promoting asynchronously `Lazy -> Quick` at `TRJITT_TIER1_CALLS` (default `2`) and `Quick -> Full` at `TRJITT_TIER2_CALLS` (default `64`). | 27-slot `1T` cold slot total dropped from **`9,705.97 ms` -> `361.13 ms`** (`26.9×` faster) with **`0 / 27` missed `400 ms` slots** (`Σ total`: `39,417 ms -> 2,344 ms`, **`16.8×` faster**). |
| **3. Global `pthread_mutex_t generation_lock` & `CabiLazy` reader mutex** | Every `Tiered` VM call acquired and released global `generation_lock` twice, and every `Lazy` VM call acquired and released `p->lock` twice. | Replaced with **lock-free per-generation atomic `pin_state`** (`in_flight` count + `CABI_GEN_CLOSING` bit) and one-way `RW -> RX` whole-page `Lazy` fragment sealing. Once a handle reaches `Full` (`gen->is_final == 1`), execution is **1 atomic acquire load + direct `gen->fn(ctx)` call** (`0` mutexes, `0` atomic RMWs). | Zero global locks and zero cross-handle cache-line contention across concurrent validator worker threads. |
| **4. No `0 µs` Tier-0 host-interpreter hook** | Hosts with a `0 µs`-startup interpreter (`fd_vm_interp`, `solana-sbpf`) still paid synchronous verification/preparation latency at handle creation. | Added `TRJITT_HOST_FLAG_ASYNC`, `trjitt_host_compile_async`, `trjitt_host_compile_with_registries_async`, `trjitt_host_is_ready`, and `trjitt_host_async_status`. Copies `.text` + v0..v2 registries in plain C without touching the Lean runtime on the caller thread and returns `TRJITT_HOST_NOT_READY` (`-11`) in `< 5 ns` until `Quick` publishes. | **`22.4 µs`** average async admission across 32 contracts (including `1.7 MiB` `jupiter_v6.so` `.text` copy; `< 1 µs` for small contracts); `50,000`-call storm `p50 = 0.52 µs`, `p99 = 1.94 µs`, `max = 105.8 µs`. |
| **5. Unbounded queue / mid-flight teardown hazards** | Adversarial contract floods could stall or retain stale intermediate RX pages. | Lock-free `256`-slot priority MPMC rings drop hints on overflow without blocking and reset `promo_state` so subsequent hot calls re-enqueue; superseded `Lazy` and `Quick` RX pages are `munmap`ped off-thread via a lock-free Treiber reaper stack the instant active readers drain. | `512`-contract compile-bomb (+ `64` mid-flight `free`s) submits in **`0.115 ms`** with `0` blocks; `/proc/self/maps` confirms 100% `munmap` reclamation (`29.68 MiB` superseded RX pages unmapped live). |

---

## Architecture & Concurrency Invariants

### 1. Immutable Execution Generations (`CabiGen`) & Zero-RMW Final Fast Path

Each `CabiCodeObj` separates long-lived handle metadata (`refcnt`, relocated `rodata_buf`, `ro_owner`, and optional `CabiTier`) from an atomic pointer `active_gen` to the currently published `CabiGen`:

- **Stage 0 (`CABI_GEN_LAZY` on x86-64, or `TRJITT_HOST_NOT_READY` under `TRJITT_HOST_FLAG_ASYNC`)**:
  - Under `LEAN_SVM_MODE_TIERED` / `TRJITT_HOST_FLAG_TIERED` on x86-64, `lazy_prepare` performs 1-pass zero-lift verification (`X64Lazy.verify`) with `0` upfront native code bytes (`1.9 ms` on `2.89 MiB` `jupiter_v6.so`). Each on-demand fragment (`<= 24` basic blocks) allocates dedicated RW page(s) below LA48 (`< 2^47`), links `rel32` branches directly against its target VA, and seals `PROT_READ | PROT_EXEC` once and forever—eliminating any live-page `RW <-> RX` `mprotect` race and making warm `lazy_run` 100% lock-free.
  - Under `TRJITT_HOST_FLAG_ASYNC` / `trjitt_host_compile_with_registries_async`, `active_gen` starts `NULL`. `trjitt_host_is_ready(prog)` performs a single `ACQUIRE` load (`< 2 ns`), and `trjitt_host_exec(prog, ctx)` returns `TRJITT_HOST_NOT_READY` (`-11`) in `< 5 ns` before region validation so the host immediately runs its Tier-0 interpreter with `0.00 µs` compile stall.
- **Stage 1 (`CABI_GEN_QUICK`, `is_final = 0`)**:
  - Enqueued onto the high-priority `q_quick` ring asynchronously when `call_count` reaches `TRJITT_TIER1_CALLS` (default `2`; immediately at handle creation for `ASYNC`).
  - While background worker pthreads compile `Quick` (calling `lean_initialize_thread()` once at worker startup and `lean_finalize_thread()` at teardown), all foreground execution threads continue executing Stage 0 with zero stalls.
  - Notice `obj->ro_owner` retains an independent refcount on the relocated `.rodata` `ByteArray` across `Lazy` retirement so `lazy_destroy` can free the `Lazy` IR and unmap all `Lazy` RX pages without invalidating `rodata_buf`.
- **Stage 2 (`CABI_GEN_FULL`, `is_final = 1`)**:
  - Enqueued onto the normal-priority `q_full` ring (always drained strictly after `q_quick` so cold `Quick` jobs never head-of-line-block behind `Full` optimizations) when `call_count` reaches `TRJITT_TIER2_CALLS` (default `64`).
  - A Dekker `SEQ_CST` handoff between `cabi_invoke` (`call_count` increment -> `promo_state` load) and `cabi_bg_execute_job` (`PROMO_QUICK_IDLE` store -> `call_count` load, arbitrated by a single `CAS(PROMO_QUICK_IDLE -> PROMO_FULL_QUEUED)`) guarantees that even if all `64` calls arrived while `Quick` was still compiling, `Full` is neither missed nor double-enqueued.
  - Once `Full` publishes (`gen->is_final == 1`), `cabi_invoke` executes:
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
    No `call_count` writes, no `pin_state` atomic RMWs, and no mutexes occur on warm `Full` execution.

### 2. Lock-Free Active-Reader Reclamation & Off-Thread `munmap`

For non-final generations (`Lazy` and intermediate `Quick`), each `CabiGen` maintains a single 64-bit atomic word `pin_state`:
- Bits `0..61` hold the active `in_flight` reader count.
- Bit `62` (`CABI_GEN_CLOSING`) marks that a newer generation has already been published into `obj->active_gen`.
- Readers in `cabi_gen_acquire` increment `pin_state` via `CAS` **only while `(pin_state & CABI_GEN_CLOSING) == 0`**. If `CABI_GEN_CLOSING` is observed, `obj->active_gen` has already advanced, so reloading `obj->active_gen` immediately picks up the newer generation without spinning.
- When a background worker publishes `new_gen`, it first executes `old_gen = __atomic_exchange_n(&obj->active_gen, new_gen, __ATOMIC_ACQ_REL)` and then `prev = __atomic_fetch_or(&old_gen->pin_state, CABI_GEN_CLOSING, __ATOMIC_ACQ_REL)`:
  - Because no reader can increment `pin_state` once `CABI_GEN_CLOSING` is set, `(prev & CABI_GEN_COUNT_MASK) == 0` proves zero active readers exist or will ever enter `old_gen`; the background worker unmaps `old_gen`'s RX pages (`trjitt_wx_unmap` / `lazy_destroy`) immediately on the background thread.
  - Otherwise `(prev & CABI_GEN_COUNT_MASK) == k >= 1`; the `k` in-flight readers decrement monotonically to `0`, and the unique last reader observing `prev == (CABI_GEN_CLOSING | 1)` pushes `old_gen` onto the lock-free Treiber reaper stack `g_bg_pool.reclaim_head` (`1` CAS, `< 10 ns`) so even TLB-shootdown `munmap` and `lean_dec_ref` work happens off the validator execution thread.
- The tiny 80-byte `CabiGen` struct shells remain linked in `tier->all_gens` until `cabi_code_obj_destroy` (`obj->refcnt == 0`), making `pin_state` inspection completely immune to ABA and header use-after-free while multi-MiB RX `mmap` regions are reclaimed immediately.
- Every queued background job and deferred unmap retains `obj->refcnt`, while `trjitt_host_free` / `lean_svm_jit_free_program` sets `obj->abandoned = 1` so handles freed mid-compile cancel cleanly without wasted compilation or use-after-free.

---

## C ABI Additions (`include/trjitt_host.h` & `include/lean_svm_jit.h`)

```c
/* Flag & return status for non-blocking Tier-0 host-interpreter integration */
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

/* ELF handle active mode & test barrier */
int32_t lean_svm_jit_program_active_mode(const LeanSvmCompiledProgram *prog);
void    lean_svm_jit_flush_promotions(void);
```

Environment knobs (all optional):
- `TRJITT_TIER1_CALLS`: call threshold for `Lazy -> Quick` background promotion (default `2`).
- `TRJITT_TIER2_CALLS`: call threshold for `Quick -> Full` background promotion (default `64`).
- `TRJITT_BG_THREADS`: background compiler worker pthreads (`1..4`, default `2` when `>= 8` CPUs, else `1`).
- `TRJITT_BG_PROMO_WORKERS`: intra-contract Lean workers per background job (default `min(4, max(1, eff_cpus / (2 * bg_threads)))`).

---

## Experimental Verification & Benchmark Results

### 1. Adversarial 8-Thread × 32-Cold-Program Storm (`tests/zero_stall_tiering.c`)

Measured on an Intel Core i9-12900 (`24` threads, Linux x86-64) across **32 cold contracts** (the 8 real mainnet ELFs `jupiter_v6.so` `2.89 MiB`, `orca_whirlpool.so` `10.00 MiB`, `meteora_dlmm.so` `2.13 MiB`, `pump_fun.so` `10.00 MiB`, `spl_token_2022.so` `1.32 MiB`, `raydium_cpmm.so` `775 KiB`, `spl_token.so` `106 KiB`, `lean_proof_market.so` `28 KiB` + 24 distinct multi-function `33.6 KiB` `.text` contracts) hammered concurrently by **8 execution pthreads** for `50,000` calls per phase (`100,000+` verified calls total):

| Phase / Mode | 32-Contract Cold Admission | Calls (8 Threads) | `p50` Call Latency | `p99` Call Latency | `p99.9` Call Latency | `max` Call Latency | Live Tier Split Observed | Superseded RX Reclaimed (`munmap`) |
|---|---:|---:|---:|---:|---:|---:|---|---|
| **`LEAN_SVM_MODE_TIERED`** (`Lazy -> bg Quick -> bg Full`) | **`29.039 ms`** (`0.907 ms`/contract) | `50,000` (`100%` bit-exact) | **`1.43 µs`** | **`12.86 µs`** | **`830.65 µs`** | **`3.721 ms`** (`0` compile stalls) | `Lazy=19,338`, `Quick=29,225`, `Full=1,437` -> `32/32 Full` | `32 Lazy + 32 Quick` = **`29.68 MiB`** unmapped (`/proc/self/maps` `r-xp`: `28.93 MiB` live `Full`, `0.00 MiB` post-free) |
| **`TRJITT_HOST_FLAG_ASYNC`** (`Tier-0 -> bg Quick -> bg Full`) | **`0.716 ms`** (`22.37 µs`/contract incl. `1.7 MiB` Jupiter `.text`) | `50,000` (`100%` bit-exact) | **`0.52 µs`** | **`1.94 µs`** | **`7.31 µs`** | **`0.106 ms`** (`0` compile stalls) | `Tier0=6,366`, `Quick=9,829`, `Full=33,805` -> `32/32 Full` | `32 Quick` RX mappings unmapped (`0` errors) |
| **512-Contract Compile-Bomb** (`+ 64` mid-flight `free`s + `-4` bad-bytecode check) | **`0.115 ms`** (`512` submits) | `448` live + `64` cancelled + `1` invalid | — | — | — | — | `448/448` ready & verified, `bad_r10 -> -4` | `0` blocks, `0` leaks, `0` crashes |

### 2. 27-Slot Consecutive Mainnet Chain Replay (`slots 482,658,242–482,658,268`)

Measured on an AMD Ryzen AI 9 HX PRO 370 (Linux 7.0.0-48, `16,539` transactions, `55,841` VM invocations, `474,931,777` VM CU, `369` unique mainnet programs arriving cold across 27 consecutive slots: `105` in Slot 1 + `264` across Slots 2–27). `1T` runs pinned on isolated Zen 5 CPU 1 at `4.000 GHz` flat (`bench-mode exec`); `16T` runs on the `CPUs 4–11,16–23` Zen 5c mask:

| Config | `TrjittTiered` Version | Cold Compile (ms) | Cold Exec (ms) | Cold Total (ms) | Warm `p50` (ms) | Warm `p95` (ms) | Warm `max` (ms) | Slots `>= 400 ms` | `Σ` Compile (ms) | `Σ` Exec (ms) | `Σ` Total (ms) | Active Code (MB) | Retained RSS (MiB) |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| **`1T`** (`4.0 GHz` isolated) | **Before (Sync Quick->Full)** | 6,432.616 | 3,273.357 | 9,705.973 | 721.960 | 3,778.308 | 4,114.649 | **20 / 27** | 19,302.581 | 20,114.684 | 39,417.264 | 698.93 | 1,186.04 |
| **`1T`** (`4.0 GHz` isolated) | **After (Zero-Stall Tiered)** | **143.888** | **217.237** | **361.125** | **68.820** | **153.929** | **161.167** | **`0 / 27`** | **389.109** | **1,954.575** | **2,343.683** | **46.65** | 1,205.48 |
| **`1T` Improvement** | — | **`44.7×` faster** | **`15.1×` faster** | **`26.9×` faster** | **`10.5×` faster** | **`24.5×` faster** | **`25.5×` faster** | **`-20` missed slots** | **`49.6×` faster** | **`10.3×` faster** | **`16.8×` faster** | **`15.0×` smaller** | — |
| **`16T`** (Zen 5c mask) | **Before (Sync Quick->Full)** | 1,175.635 | 4,864.148 | 6,039.783 | 937.766 | 3,360.004 | 3,919.082 | **21 / 27** | 7,062.552 | 28,768.655 | 35,831.208 | 698.93 | 1,697.05 |
| **`16T`** (Zen 5c mask) | **After (Zero-Stall Tiered)** | **83.337** | **366.963** | **450.300** | **69.816** | **170.048** | **176.952** | **`1 / 27`** *(0 warm; matches Stock Agave `530.0 ms` / `1` cold)* | **206.480** | **2,419.286** | **2,625.766** | **291.96** | **1,391.95** |
| **`16T` Improvement** | — | **`14.1×` faster** | **`13.3×` faster** | **`13.4×` faster** | **`13.4×` faster** | **`19.8×` faster** | **`22.1×` faster** | **`-20` missed slots** | **`34.2×` faster** | **`11.9×` faster** | **`13.6×` faster** | **`2.39×` smaller** | **`-305 MiB`** |

### 3. 106-ELF Mainnet Slot `482,653,434` 25-Round `block-replay` (`2,960` Calls × `25` Passes = `74,000` Calls)

Measured on an Intel Core i9-12900 (`Linux x86-64`, `106` mainnet ELFs, `2,960` recorded VM invocations per block across `25` rounds: Round 0 cold + Rounds 1–24 warm):

| Engine | Affinity | Batch Compile (ms)* | Upfront Code Bytes | Cold Block 0 Exec (ms) | Warm Rounds 1–24 Median (ms) | Warm Rounds 20–24 Median (ms) | Warm Max Round (ms) | Warm Rounds `>= 400 ms` | Parity Verified |
|---|---|---:|---:|---:|---:|---:|---:|---:|---|
| **Legacy `Tiered` (Before)** | `1T` | 8,438.732 | 187,019,085 | 3,891.148 | 1,375.077 | — | > 3,800 | Multiple | `2960/2960` |
| **Zero-Stall `Tiered` (After)** | `1T` | **1,031.737** | **`0`** | **291.779** | **48.963** | **48.978** | **57.701** | **`0 / 24`** | `2960/2960 x 25` |
| **Legacy `Tiered` (Before)** | `16T_auto` | 2,368.490 | 187,019,085 | 4,941.332 | 1,806.893 | — | > 4,900 | Multiple | `2960/2960` |
| **Zero-Stall `Tiered` (After)** | `16T_auto` | **543.500** *(pure 106-ELF batch: ~66 ms)* | **`0`** | **331.545** | **30.201** | **29.107** | **51.397** | **`0 / 24`** | `2960/2960 x 25` |
| `Lazy` (comparator) | `16T_auto` | 471.265 | `0` | 281.357 | 46.892 | 45.941 | 49.434 | `0 / 24` | `2960/2960 x 25` |
| `Compact` (comparator) | `16T_auto` | 644.016 | 92,979,542 | 36.426 | 35.681 | 35.317 | 36.492 | `0 / 24` | `2960/2960 x 25` |
| `Quick` (comparator) | `16T_auto` | 2,067.834 | 187,021,099 | 29.035 | 28.747 | 28.856 | 29.242 | `0 / 24` | `2960/2960 x 25` |
| `Full` (`Trjitt` comparator) | `16T_auto` | 2,890.706 | 248,340,397 | 29.646 | 30.365 | 30.146 | 31.838 | `0 / 24` | `2960/2960 x 25` |

*\*Note: `block-replay` `compile_ms` includes per-program PMU counter attribution and harness wrapping around `native_compile_batch`; pure 106-ELF `LEAN_SVM_MODE_TIERED` `lean_svm_jit_compile_batch_with_mode` completes in `~66 ms` at 16T and `~133 ms` at 1T.*

On `16T_auto`, **Zero-Stall `Tiered`** combines **`< 332 ms` cold Block-0 execution** (`0` upfront code bytes, **14.9× faster** than legacy `Tiered`'s `4,941 ms`) with **`29.1 ms` steady-state warm block execution** (**59.8× faster** than legacy `Tiered`'s `1,806.9 ms` and **36.6% faster** than `Lazy`'s `45.9 ms`), matching eager `Full`/`Quick` native speed without a single promotion stall in any round.
