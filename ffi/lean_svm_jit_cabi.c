/*
 * lean_svm_jit_cabi.c
 * Drop-in implementation of all 10 `include/lean_svm_jit.h` C ABI entrypoints
 * backed by verified Lean 4 `Trjitt.CAbiExports` (`@[export trjitt_cabi_*]`)
 * and a persistent, thread-safe, zero-alloc W^X native code arena cache.
 */
#ifndef _GNU_SOURCE
#define _GNU_SOURCE
#endif

#include "../include/lean_svm_jit.h"
#include "../include/trjitt_host.h"
#include "../include/trjitt_kind.h"
#include "../include/trjitt_wx_internal.h"
#include "../include/trjitt_cache_internal.h"

#include <errno.h>
#include <limits.h>
#include <pthread.h>
#ifdef __linux__
#include <linux/futex.h>
#include <sched.h>
#include <sys/syscall.h>
#endif
#include <stdlib.h>
#include <string.h>
#include <unistd.h>

/* ============================================================================
 * Compile-time ABI layout assertions (must match `lean_svm_jit.h` & `trjitt_ffi.c`)
 * ============================================================================ */

_Static_assert(offsetof(LeanSvmJitContext, regs) == 0x00, "LeanSvmJitContext.regs");
_Static_assert(offsetof(LeanSvmJitContext, cu_remaining) == 0x58, "LeanSvmJitContext.cu_remaining");
_Static_assert(offsetof(LeanSvmJitContext, exit_code) == 0x60, "LeanSvmJitContext.exit_code");
_Static_assert(offsetof(LeanSvmJitContext, syscall_id) == 0x64, "LeanSvmJitContext.syscall_id");
_Static_assert(offsetof(LeanSvmJitContext, next_pc) == 0x68, "LeanSvmJitContext.next_pc");
_Static_assert(offsetof(LeanSvmJitContext, call_depth) == 0x70, "LeanSvmJitContext.call_depth");
_Static_assert(offsetof(LeanSvmJitContext, rodata_ptr) == 0x78, "LeanSvmJitContext.rodata_ptr");
_Static_assert(offsetof(LeanSvmJitContext, rodata_len) == 0x80, "LeanSvmJitContext.rodata_len");
_Static_assert(offsetof(LeanSvmJitContext, stack_ptr) == 0x88, "LeanSvmJitContext.stack_ptr");
_Static_assert(offsetof(LeanSvmJitContext, stack_len) == 0x90, "LeanSvmJitContext.stack_len");
_Static_assert(offsetof(LeanSvmJitContext, heap_ptr) == 0x98, "LeanSvmJitContext.heap_ptr");
_Static_assert(offsetof(LeanSvmJitContext, heap_len) == 0xA0, "LeanSvmJitContext.heap_len");
_Static_assert(offsetof(LeanSvmJitContext, input_ptr) == 0xA8, "LeanSvmJitContext.input_ptr");
_Static_assert(offsetof(LeanSvmJitContext, input_len) == 0xB0, "LeanSvmJitContext.input_len");
_Static_assert(offsetof(LeanSvmJitContext, syscall_trampoline) == 0xB8, "LeanSvmJitContext.syscall_trampoline");
_Static_assert(offsetof(LeanSvmJitContext, call_frames) == 0xC0, "LeanSvmJitContext.call_frames");
_Static_assert(sizeof(LeanSvmJitContext) == 0xCC0, "sizeof(LeanSvmJitContext) == 0xCC0");

_Static_assert(offsetof(LeanSvmElfInfo, sbpf_version) == 0x00, "LeanSvmElfInfo.sbpf_version");
_Static_assert(offsetof(LeanSvmElfInfo, text_off) == 0x08, "LeanSvmElfInfo.text_off");
_Static_assert(offsetof(LeanSvmElfInfo, text_len) == 0x10, "LeanSvmElfInfo.text_len");
_Static_assert(offsetof(LeanSvmElfInfo, rodata_off) == 0x18, "LeanSvmElfInfo.rodata_off");
_Static_assert(offsetof(LeanSvmElfInfo, rodata_len) == 0x20, "LeanSvmElfInfo.rodata_len");
_Static_assert(offsetof(LeanSvmElfInfo, entry_pc) == 0x28, "LeanSvmElfInfo.entry_pc");
_Static_assert(offsetof(LeanSvmElfInfo, text_vaddr) == 0x30, "LeanSvmElfInfo.text_vaddr");
_Static_assert(offsetof(LeanSvmElfInfo, rodata_vaddr) == 0x38, "LeanSvmElfInfo.rodata_vaddr");
_Static_assert(sizeof(LeanSvmElfInfo) == 0x40, "sizeof(LeanSvmElfInfo) == 0x40");

/* `struct TrjittNativeCtx` (declared in `include/trjitt_host.h`) matches `ffi/trjitt_ffi.c`
 * byte-for-byte. */
typedef trjitt_host_syscall_cb_t trjitt_syscall_cb_t;

_Static_assert(sizeof(TrjittNativeCtx) == 0x918, "sizeof(TrjittNativeCtx) == 0x918");
_Static_assert(offsetof(TrjittNativeCtx, rodata_vaddr) == 0xA8, "TrjittNativeCtx.rodata_vaddr");
_Static_assert(offsetof(TrjittNativeCtx, syscall_trampoline) == 0xB0, "TrjittNativeCtx.syscall_trampoline");
_Static_assert(offsetof(TrjittNativeCtx, halt_pc) == 0xC0, "TrjittNativeCtx.halt_pc");
_Static_assert(offsetof(TrjittNativeCtx, stack_wptr) == 0xC8, "TrjittNativeCtx.stack_wptr");
_Static_assert(offsetof(TrjittNativeCtx, fault_vaddr) == 0xF8, "TrjittNativeCtx.fault_vaddr");
_Static_assert(offsetof(TrjittNativeCtx, fault_len) == 0x100, "TrjittNativeCtx.fault_len");
_Static_assert(offsetof(TrjittNativeCtx, fault_kind) == 0x104, "TrjittNativeCtx.fault_kind");
_Static_assert(offsetof(TrjittNativeCtx, ext_regions_ptr) == 0x108, "TrjittNativeCtx.ext_regions_ptr");
_Static_assert(offsetof(TrjittNativeCtx, ext_regions_count) == 0x110, "TrjittNativeCtx.ext_regions_count");

_Static_assert(offsetof(TrjittExtRegion, vm_addr) == 0x00, "TrjittExtRegion.vm_addr");
_Static_assert(offsetof(TrjittExtRegion, len) == 0x08, "TrjittExtRegion.len");
_Static_assert(offsetof(TrjittExtRegion, host_ptr) == 0x10, "TrjittExtRegion.host_ptr");
_Static_assert(offsetof(TrjittExtRegion, flags) == 0x18, "TrjittExtRegion.flags");
_Static_assert(offsetof(TrjittExtRegion, region_index) == 0x1C, "TrjittExtRegion.region_index");
_Static_assert(sizeof(TrjittExtRegion) == 0x20, "sizeof(TrjittExtRegion) == 0x20");

_Static_assert(offsetof(TrjittHostConfig, text_vaddr) == 0x00, "TrjittHostConfig.text_vaddr");
_Static_assert(offsetof(TrjittHostConfig, max_call_depth) == 0x08, "TrjittHostConfig.max_call_depth");
_Static_assert(offsetof(TrjittHostConfig, stack_frame_size) == 0x0C, "TrjittHostConfig.stack_frame_size");
_Static_assert(offsetof(TrjittHostConfig, enable_stack_frame_gaps) == 0x10, "TrjittHostConfig.enable_stack_frame_gaps");
_Static_assert(sizeof(TrjittHostConfig) == 0x20, "sizeof(TrjittHostConfig) == 0x20");

/* Shared C-ABI context bridge helpers exported by `ffi/trjitt_ffi.c`. */
extern void trjitt_from_lean_svm_ctx(
    TrjittNativeCtx *dst,
    LeanSvmJitContext *src,
    uint64_t rodata_vaddr
);
extern void trjitt_to_lean_svm_ctx(
    LeanSvmJitContext *dst,
    const TrjittNativeCtx *src
);

/* Lean 4 runtime & `@[export trjitt_cabi_*]` declarations from `Trjitt/CAbiExports.lean`. */
extern void lean_initialize_runtime_module(void);
extern void lean_init_task_manager_using(unsigned num_workers);
extern void lean_initialize_thread(void);
extern void lean_finalize_thread(void);
extern lean_object *initialize_trjitt_Trjitt_CAbiExports(uint8_t builtin);

/* Runs the initializer of every module this library imports, the proofs' and Lean's own among them. On Linux the build
 * puts a definition in front of this one that runs only what the exports read (`runtimeInit` in lakefile.lean). */
__attribute__((weak)) lean_object *trjitt_initialize(uint8_t builtin) {
    return initialize_trjitt_Trjitt_CAbiExports(builtin);
}

extern uint64_t trjitt_cabi_abi_version(uint32_t unused);
extern lean_obj_res trjitt_cabi_parse_elf(lean_obj_arg elf);
extern uint32_t trjitt_frame_use(uint32_t sbpf_ver, lean_obj_arg text, uint8_t any_call);
extern uint64_t trjitt_cabi_verify_sbpf(lean_obj_arg code, uint32_t sbpf_ver);
extern lean_obj_res trjitt_cabi_compile_code_preset_workers(
    uint32_t workers, uint8_t quick,
    lean_obj_arg code, uint64_t start_pc, uint32_t sbpf_ver, uint32_t arch
);
extern lean_obj_res trjitt_cabi_compile_code_with_config_preset_workers(
    uint32_t workers, uint8_t quick,
    lean_obj_arg code, uint64_t start_pc, uint32_t sbpf_ver, uint32_t arch,
    uint64_t text_vaddr, uint32_t max_call_depth, uint32_t stack_frame_size,
    uint8_t enable_stack_frame_gaps, lean_obj_arg order
);
extern lean_obj_res trjitt_cabi_specialize_slot(
    lean_obj_arg code, uint64_t start_pc, uint32_t sbpf_ver, uint32_t arch, uint64_t text_vaddr,
    uint32_t max_call_depth, uint32_t stack_frame_size, uint8_t enable_stack_frame_gaps,
    lean_obj_arg regs, lean_obj_arg rodata, lean_obj_arg stack, lean_obj_arg heap,
    lean_obj_arg input, lean_obj_arg mask, lean_obj_arg cpi_mask, lean_obj_arg sysvars,
    uint64_t rodata_vaddr, uint8_t writable, uint32_t max_steps, uint32_t max_forks, uint32_t flags);
extern lean_obj_res trjitt_cabi_specialize_slot_ext(
    lean_obj_arg code, uint64_t start_pc, uint32_t sbpf_ver, uint32_t arch, uint64_t text_vaddr,
    uint32_t max_call_depth, uint32_t stack_frame_size, uint8_t enable_stack_frame_gaps,
    lean_obj_arg regs, lean_obj_arg rodata, lean_obj_arg stack, lean_obj_arg heap,
    lean_obj_arg input, lean_obj_arg mask, lean_obj_arg ext_blob, lean_obj_arg cpi_mask,
    lean_obj_arg sysvars, uint64_t rodata_vaddr, uint8_t writable, uint32_t max_steps,
    uint32_t max_forks, uint32_t flags);
extern lean_obj_res trjitt_cabi_compile_code_with_registries_preset_workers(
    uint32_t workers, uint8_t quick,
    lean_obj_arg code, uint64_t start_pc, uint32_t sbpf_ver, uint32_t arch,
    uint64_t text_vaddr, uint32_t max_call_depth, uint32_t stack_frame_size,
    uint8_t enable_stack_frame_gaps,
    lean_obj_arg syscall_keys, lean_obj_arg func_keys_and_pcs, lean_obj_arg order
);
extern lean_obj_res trjitt_cabi_compile_resumable(
    uint32_t workers, uint8_t quick,
    lean_obj_arg code, uint64_t start_pc, uint32_t sbpf_ver, uint32_t arch,
    uint64_t text_vaddr, uint32_t max_call_depth, uint32_t stack_frame_size,
    uint8_t enable_stack_frame_gaps,
    lean_obj_arg syscall_keys, lean_obj_arg func_keys_and_pcs, lean_obj_arg order
);
extern lean_obj_res trjitt_cabi_compile_batch_workers(
    lean_obj_arg jobs, uint32_t arch, uint32_t total_workers
);
extern lean_obj_res trjitt_cabi_compile_elf_preset_workers(
    uint32_t workers, uint8_t quick, lean_obj_arg elf, uint32_t arch
);
extern lean_obj_res trjitt_cabi_sem_prepare(
    lean_obj_arg code, uint64_t start_pc, uint32_t sbpf_ver,
    uint64_t text_vaddr, uint32_t max_call_depth, uint32_t stack_frame_size,
    uint8_t enable_stack_frame_gaps,
    lean_obj_arg syscall_keys, lean_obj_arg func_keys_and_pcs, uint8_t resolved
);
extern lean_obj_res trjitt_cabi_sem_exec(lean_obj_arg prog, uint64_t ctx_ptr);

#if defined(__GNUC__) || defined(__clang__)
#define TRJITT_CABI_API __attribute__((visibility("default")))
#else
#define TRJITT_CABI_API LEAN_EXPORT
#endif

/* ============================================================================
 * CPU-Affinity Worker Detection & Thread-Safe One-Time Lean 4 Task Pool Init
 * ============================================================================ */

static uint32_t cabi_env_threads(void) {
    const char *env = getenv("TRJITT_THREADS");
    if (!env || !*env) return 0U;
    char *end = NULL;
    errno = 0;
    long val = strtol(env, &end, 10);
    if (errno != 0 || end == env || *end != '\0' || val < 1L) return 0U;
    if (val > 64L) return 64U;
    return (uint32_t)val;
}

static uint32_t cabi_sysconf_cpus(void) {
    long n = sysconf(_SC_NPROCESSORS_ONLN);
    if (n <= 1L) return 1U;
    if (n > 32L) return 32U;
    return (uint32_t)n;
}

static uint32_t cabi_affinity_cpus(void) {
#ifdef __linux__
    cpu_set_t mask;
    CPU_ZERO(&mask);
    if (sched_getaffinity(0, sizeof(cpu_set_t), &mask) == 0) {
        int count = CPU_COUNT(&mask);
        if (count >= 1) {
            return (count > 32) ? 32U : (uint32_t)count;
        }
    }
#endif
    return cabi_sysconf_cpus();
}

static uint32_t cabi_effective_workers(void) {
    uint32_t env_t = cabi_env_threads();
    if (env_t >= 1U) return env_t;
    return cabi_affinity_cpus();
}

#define CABI_TLS_UNATTACHED ((void *)0)
#define CABI_TLS_FOREIGN    ((void *)(uintptr_t)1U)
#define CABI_TLS_OWNED      ((void *)(uintptr_t)2U)

static pthread_once_t g_cabi_lean_once = PTHREAD_ONCE_INIT;
static int g_cabi_lean_ok = 0;
static pthread_key_t g_cabi_thread_tls_key;
static int g_cabi_thread_tls_key_ok = 0;

static void cabi_foreign_thread_tls_dtor(void *val) {
    /* POSIX resets the key value to NULL before invoking this destructor. */
    if (val == CABI_TLS_FOREIGN && g_cabi_lean_ok) {
        lean_finalize_thread();
    }
}

static void cabi_init_lean_runtime_once(void) {
    if (pthread_key_create(&g_cabi_thread_tls_key, cabi_foreign_thread_tls_dtor) == 0) {
        g_cabi_thread_tls_key_ok = 1;
    }
    /* Note: `lean_initialize_runtime_module()` initializes Lean TLS on this caller thread. */
    lean_initialize_runtime_module();
    if (g_cabi_thread_tls_key_ok) {
        (void)pthread_setspecific(g_cabi_thread_tls_key, CABI_TLS_FOREIGN);
    }
    lean_object *res = trjitt_initialize(1 /* builtin */);
    if (lean_io_result_is_ok(res)) {
        lean_dec_ref(res);
        lean_io_mark_end_initialization();
        uint32_t env_t = cabi_env_threads();
        uint32_t pool_threads;
        if (env_t == 1U) {
            pool_threads = 1U;
        } else if (env_t > 1U) {
            pool_threads = env_t;
        } else {
            uint32_t eff = cabi_effective_workers();
            uint32_t sys = cabi_sysconf_cpus();
            pool_threads = (eff > sys) ? eff : sys;
            if (pool_threads < 1U) pool_threads = 1U;
            if (pool_threads > 32U) pool_threads = 32U;
        }
        lean_init_task_manager_using((unsigned)pool_threads);
        g_cabi_lean_ok = 1;
    } else {
        lean_dec_ref(res);
        g_cabi_lean_ok = 0;
    }
}

static int cabi_ensure_lean(void) {
    pthread_once(&g_cabi_lean_once, cabi_init_lean_runtime_once);
    return g_cabi_lean_ok;
}

/* Attach an arbitrary foreign caller thread to Lean's per-thread allocator/task TLS
 * at most once, scheduling `lean_finalize_thread()` automatically on pthread exit. */
static int cabi_ensure_lean_thread(void) {
    pthread_once(&g_cabi_lean_once, cabi_init_lean_runtime_once);
    if (!g_cabi_lean_ok) return 0;
    if (g_cabi_thread_tls_key_ok) {
        void *cur = pthread_getspecific(g_cabi_thread_tls_key);
        if (cur == CABI_TLS_UNATTACHED) {
            lean_initialize_thread();
            (void)pthread_setspecific(g_cabi_thread_tls_key, CABI_TLS_FOREIGN);
        }
    }
    return 1;
}

static void cabi_attach_owned_worker_thread(void) {
    pthread_once(&g_cabi_lean_once, cabi_init_lean_runtime_once);
    if (!g_cabi_lean_ok) return;
    if (g_cabi_thread_tls_key_ok) {
        if (pthread_getspecific(g_cabi_thread_tls_key) == CABI_TLS_UNATTACHED) {
            lean_initialize_thread();
        }
        (void)pthread_setspecific(g_cabi_thread_tls_key, CABI_TLS_OWNED);
    } else {
        lean_initialize_thread();
    }
}

static void cabi_detach_owned_worker_thread(void) {
    if (!g_cabi_lean_ok) return;
    if (g_cabi_thread_tls_key_ok) {
        (void)pthread_setspecific(g_cabi_thread_tls_key, CABI_TLS_UNATTACHED);
    }
    lean_finalize_thread();
}

/* ============================================================================
 * Fast 128-bit content hash (32-byte unrolled folding + fast zero-block skip)
 *
 * It picks the cache slot and nothing more: collisions are easy to construct, and program bytes
 * come from whoever deployed them, so a lookup also compares the content (`cabi_cache_find`).
 * ============================================================================ */

static inline uint64_t cabi_mix64(uint64_t z) {
    z ^= z >> 30;
    z *= 0xbf58476d1ce4e5b9ULL;
    z ^= z >> 27;
    z *= 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
}

static void cabi_hash128(const uint8_t *data, size_t len, uint64_t *out_h1, uint64_t *out_h2) {
    uint64_t h1 = 0x9e3779b97f4a7c15ULL ^ (uint64_t)len;
    uint64_t h2 = 0x517cc1b727220a95ULL ^ ((uint64_t)len * 0x9e3779b97f4a7c15ULL);
    size_t i = 0;
    /* 32-byte blocks: skip per-word multiply pipeline on all-zero runs (e.g., Solana
     * ProgramData trailing zero padding) while mixing position + run count so every byte
     * position remains faithfully distinguished. */
    while (i + 32 <= len) {
        uint64_t w0, w1, w2, w3;
        memcpy(&w0, data + i,      8);
        memcpy(&w1, data + i + 8,  8);
        memcpy(&w2, data + i + 16, 8);
        memcpy(&w3, data + i + 24, 8);
        if ((w0 | w1 | w2 | w3) == 0ULL) {
            size_t run_start = i;
            i += 32;
            while (i + 32 <= len) {
                memcpy(&w0, data + i,      8);
                memcpy(&w1, data + i + 8,  8);
                memcpy(&w2, data + i + 16, 8);
                memcpy(&w3, data + i + 24, 8);
                if ((w0 | w1 | w2 | w3) != 0ULL) break;
                i += 32;
            }
            uint64_t ztag = ((uint64_t)(i - run_start) << 1) ^ ((uint64_t)run_start * 0x9e3779b97f4a7c15ULL) ^ 1ULL;
            h1 = (h1 ^ ztag) * 0x9e3779b185ebca87ULL;
            h1 = (h1 << 31) | (h1 >> 33);
            h2 = (h2 + ztag) * 0xc2b2ae3d27d4eb4fULL;
            h2 = (h2 << 27) | (h2 >> 37);
            continue;
        }
        uint64_t ws[4] = { w0, w1, w2, w3 };
        for (size_t k = 0; k < 4; k++) {
            uint64_t w = ws[k];
            h1 = (h1 ^ w) * 0x9e3779b185ebca87ULL;
            h1 = (h1 << 31) | (h1 >> 33);
            h2 = (h2 + w) * 0xc2b2ae3d27d4eb4fULL;
            h2 = (h2 << 27) | (h2 >> 37);
        }
        i += 32;
    }
    for (; i + 8 <= len; i += 8) {
        uint64_t w = 0;
        memcpy(&w, data + i, sizeof(w));
        h1 = (h1 ^ w) * 0x9e3779b185ebca87ULL;
        h1 = (h1 << 31) | (h1 >> 33);
        h2 = (h2 + w) * 0xc2b2ae3d27d4eb4fULL;
        h2 = (h2 << 27) | (h2 >> 37);
    }
    if (i < len) {
        uint64_t tail = 0;
        memcpy(&tail, data + i, len - i);
        h1 = (h1 ^ tail) * 0x9e3779b185ebca87ULL;
        h2 = (h2 + tail) * 0xc2b2ae3d27d4eb4fULL;
    }
    *out_h1 = cabi_mix64(h1 ^ (h2 >> 17));
    *out_h2 = cabi_mix64(h2 ^ (h1 >> 23));
}

/* ============================================================================
 * Per-Program W^X Dedicated Page Mappings & RWLock-Backed Refcounted Cache
 *
 * Every compiled program gets its own page-aligned W^X `mmap` that transitions
 * RW -> RX ONCE before its pointer is published. Live executable pages are
 * NEVER re-`mprotect`ed back to RW, completely eliminating the Linux
 * multi-threaded W^X `SIGSEGV` race.
 *
 * Concurrency:
 * - Warm cache lookups acquire `pthread_rwlock_rdlock(&g_cabi_rwlock)` ->
 *   ZERO mutex serialization across concurrent validator threads!
 * - Object refcounts use lock-free atomics (`__atomic_fetch_add` /
 *   `__atomic_sub_fetch`), so releasing a retained object after execution
 *   takes ZERO locks as well.
 * - Cold inserts, cache rollovers, and teardown acquire `wrlock`.
 * ============================================================================ */

/* A tier owns the original inputs, independent of the host buffers. Only the
 * promoting thread consumes these references. All other callers use immutable
 * executable objects until the last reference to the initial object goes away. */
typedef struct {
    lean_object *bytes, *syscalls, *functions;
    lean_object *order;                     /* block starts to place first, 4 bytes each, or NULL */
    uint64_t entry_pc;
    uint32_t sbpf_ver, arch;
    int elf, configured, resumable;
    uint32_t frame_use;
    int frame_use_known; /* slot preparation has already checked this text */
    TrjittHostConfig cfg;
} CabiInput;

/* Raw plain-C copy used by `trjitt_host_compile_*_async` (< 2 us on caller tile,
 * zero Lean runtime / TLS interaction on the caller thread). */
typedef struct CabiRawAsync {
    uint8_t         *code;
    size_t           code_len;
    uint32_t        *syscalls;
    uint64_t         syscalls_count;
    uint32_t        *functions;
    uint64_t         func_u32_count;
    uint32_t        *order;
    uint64_t         order_count;
    uint64_t         entry_pc;
    uint32_t         sbpf_ver;
    uint32_t         arch;
    int              configured;
    TrjittHostConfig cfg;
} CabiRawAsync;

typedef enum {
    PROMO_ASYNC_UNQUEUED = 0U, /* Async handle created when ring was full; retry on probe/exec */
    PROMO_ASYNC_QUEUED   = 1U, /* Async Quick compile queued/running */
    PROMO_LAZY_IDLE      = 2U, /* Stage 0 (Lazy) active; promotes to Quick at tier1_calls */
    PROMO_QUICK_QUEUED   = 3U, /* Stage 0 (Lazy) active; bg Quick compile queued/running */
    PROMO_QUICK_IDLE     = 4U, /* Stage 1 (Quick) active; promotes to Full at tier2_calls */
    PROMO_FULL_QUEUED    = 5U, /* Stage 1 (Quick) active; bg Full compile queued/running */
    PROMO_DONE           = 6U, /* Terminal state (Full published, Quick-only published, or error) */
} CabiPromoState;

struct CabiGen;
struct CabiCodeObj;

typedef struct {
    CabiInput         input;
    CabiRawAsync     *raw_async;
    uint32_t          call_count;
    uint32_t          tier1_calls;
    uint32_t          tier2_calls;
    uint32_t          promo_state;
    uint8_t           quick_only;
    int64_t           async_err;
    pthread_mutex_t   meta_lock; /* ONLY used by cold generation list link & code_ptr snapshot */
    struct CabiGen   *all_gens;
    const uint8_t    *host_snap_ptr;
    uint64_t          host_snap_len;
} CabiTier;

static uint32_t cabi_env_u32(const char *name, uint32_t def_val, uint32_t min_val, uint32_t max_val) {
    const char *env = getenv(name);
    if (!env || !*env) return def_val;
    char *end = NULL;
    errno = 0;
    unsigned long v = strtoul(env, &end, 10);
    if (errno != 0 || end == env || *end != '\0') return def_val;
    if (v < (unsigned long)min_val) return min_val;
    if (v > (unsigned long)max_val) return max_val;
    return (uint32_t)v;
}

static pthread_once_t g_tier_thresh_once = PTHREAD_ONCE_INIT;
static uint32_t g_cached_tier1_calls = TRJITT_DEFAULT_TIER1_CALLS;
static uint32_t g_cached_tier2_calls = TRJITT_DEFAULT_TIER2_CALLS;

static void cabi_load_tier_thresholds_once(void) {
    uint32_t t1 = cabi_env_u32("TRJITT_TIER1_CALLS", TRJITT_DEFAULT_TIER1_CALLS, 1U, 100000000U);
    uint32_t t2 = cabi_env_u32("TRJITT_TIER2_CALLS", TRJITT_DEFAULT_TIER2_CALLS, 1U, 100000000U);
    if (t2 <= t1) t2 = t1 + 1U;
    g_cached_tier1_calls = t1;
    g_cached_tier2_calls = t2;
}

static void cabi_init_tier_thresholds(CabiTier *tier) {
    pthread_once(&g_tier_thresh_once, cabi_load_tier_thresholds_once);
    tier->tier1_calls = g_cached_tier1_calls;
    tier->tier2_calls = g_cached_tier2_calls;
}

static uint32_t cabi_default_mode(void) {
    const char *value = getenv("TRJITT_OPT_PRESET");
    if (value && !strcmp(value, "quick")) return LEAN_SVM_MODE_QUICK;
    if (value && (!strcmp(value, "auto") || !strcmp(value, "tiered"))) return LEAN_SVM_MODE_TIERED;
    if (value && (!strcmp(value, "lazy") || !strcmp(value, "on-the-fly") ||
                  !strcmp(value, "on_the_fly") || !strcmp(value, "otf"))) {
        return LEAN_SVM_MODE_ON_THE_FLY;
    }
    if (value && !strcmp(value, "compact")) return LEAN_SVM_MODE_COMPACT;
    return LEAN_SVM_MODE_FULL;
}

#define CABI_HOST_ALL_FLAGS (TRJITT_HOST_FLAG_EXEC_SEMANTICS | TRJITT_HOST_FLAG_QUICK | \
                             TRJITT_HOST_FLAG_TIERED | TRJITT_HOST_FLAG_LAZY | \
                             TRJITT_HOST_FLAG_COMPACT | TRJITT_HOST_FLAG_ASYNC)

static uint32_t cabi_host_mode(const TrjittHostConfig *cfg) {
    uint32_t flags = cfg ? cfg->flags : 0U;
    if ((flags & ~CABI_HOST_ALL_FLAGS) != 0U) return UINT32_MAX;
    uint32_t mode_bits = flags & (TRJITT_HOST_FLAG_QUICK | TRJITT_HOST_FLAG_TIERED |
                                  TRJITT_HOST_FLAG_LAZY | TRJITT_HOST_FLAG_COMPACT);
    if ((mode_bits & (mode_bits - 1U)) != 0U) return UINT32_MAX;
    if ((flags & TRJITT_HOST_FLAG_ASYNC) != 0U) {
        if (mode_bits == TRJITT_HOST_FLAG_LAZY || mode_bits == TRJITT_HOST_FLAG_COMPACT) {
            return UINT32_MAX;
        }
    }
    if (mode_bits == TRJITT_HOST_FLAG_QUICK) return LEAN_SVM_MODE_QUICK;
    if (mode_bits == TRJITT_HOST_FLAG_TIERED) return LEAN_SVM_MODE_TIERED;
    if (mode_bits == TRJITT_HOST_FLAG_LAZY) return LEAN_SVM_MODE_ON_THE_FLY;
    if (mode_bits == TRJITT_HOST_FLAG_COMPACT) return LEAN_SVM_MODE_COMPACT;
    return cabi_default_mode();
}

/* The root object owns the verified image, the immutable one-way RW->RX
 * fragment mappings, and a sparse two-level dispatch directory. `p->lock`
 * only serializes cold fragment compilation in `lazy_resolve`; warm execution
 * (`lazy_run`) is 100% lock-free and never flips live RX pages back to RW. */
typedef struct LazyImage {
    struct LazyImage *next;
    void *base;
    size_t length;
    int in_reserve; /* code in `g_lazy_reserve`, not a mapping of its own */
} LazyImage;

typedef struct {
    void *entry[256];
    void **slow; /* allocated only for interrupted blocks */
} LazyPage;

typedef struct CabiLazy {
    pthread_mutex_t lock;
    lean_object *ir, *ro, *helpers, *published;
    LazyPage **pages;
    LazyImage *images;
    size_t slots, active, page_size;
    void *runtime;
    const uint8_t *index;
} CabiLazy;

extern lean_obj_res trjitt_lazy_prepare(lean_obj_arg, uint8_t, uint64_t, uint32_t);
extern lean_obj_res trjitt_lazy_prepare_config(lean_obj_arg, uint64_t, uint32_t, uint64_t, uint32_t, uint32_t, uint8_t);
extern lean_obj_res trjitt_lazy_prepare_host(
    lean_obj_arg, uint64_t, uint32_t, uint64_t, uint32_t, uint32_t, uint8_t,
    lean_obj_arg, lean_obj_arg
);
extern lean_obj_res trjitt_compact_runtime_workers(uint32_t, lean_obj_arg, uint64_t, uint64_t, uint64_t);
extern lean_obj_res trjitt_lazy_runtime(lean_obj_arg, uint64_t, uint64_t, uint64_t);
extern lean_obj_res trjitt_lazy_function(lean_obj_arg, uint32_t, uint8_t, uint64_t,
                                         uint64_t, lean_obj_arg, lean_obj_arg);

/* A last place to put code. Resolving a fragment happens in the middle of a guest run, which has
 * already changed guest memory and cannot be started over by us, so running out of mappings at
 * that point must not end it. One region is mapped, executable, when the process creates its
 * first lazy handle, along with a second, normally inaccessible view of the same pages; a
 * fragment whose own pages cannot be had is written through that view. Making it writable and
 * inaccessible again changes one whole mapping and so needs no new one. The space is handed out
 * front to back and reused once no live handle has code in it. */
#if defined(__linux__) && defined(__x86_64__) && defined(MFD_CLOEXEC)
#define LAZY_RESERVE_BYTES (8U << 20)
static struct {
    pthread_mutex_t lock;
    uint8_t        *rx, *rw;    /* the two views; NULL when the kernel refused them */
    size_t          used;
    size_t          images;     /* live fragments */
} g_lazy_reserve = { .lock = PTHREAD_MUTEX_INITIALIZER };
static pthread_once_t g_lazy_reserve_once = PTHREAD_ONCE_INIT;

static void lazy_reserve_init(void) {
    int fd = memfd_create("trjitt-code", MFD_CLOEXEC);
    if (fd < 0) return;
    if (ftruncate(fd, LAZY_RESERVE_BYTES) == 0) {
        void *rx = mmap(NULL, LAZY_RESERVE_BYTES, PROT_READ | PROT_EXEC, MAP_SHARED, fd, 0);
        void *rw = mmap(NULL, LAZY_RESERVE_BYTES, PROT_NONE, MAP_SHARED, fd, 0);
        if (rx != MAP_FAILED && rw != MAP_FAILED && trjitt_wx_ptr_below_la48(rx, LAZY_RESERVE_BYTES)) {
            g_lazy_reserve.rx = (uint8_t *)rx;
            g_lazy_reserve.rw = (uint8_t *)rw;
        } else {
            if (rx != MAP_FAILED) munmap(rx, LAZY_RESERVE_BYTES);
            if (rw != MAP_FAILED) munmap(rw, LAZY_RESERVE_BYTES);
        }
    }
    close(fd);
}

static void lazy_reserve_release(void) {
    pthread_mutex_lock(&g_lazy_reserve.lock);
    if (--g_lazy_reserve.images == 0) g_lazy_reserve.used = 0;
    pthread_mutex_unlock(&g_lazy_reserve.lock);
}
#define LAZY_RESERVE 1
#else
#define LAZY_RESERVE 0
static void lazy_reserve_init(void) {}
static void lazy_reserve_release(void) {}
static pthread_once_t g_lazy_reserve_once = PTHREAD_ONCE_INIT;
#endif

static size_t lazy_total_mapped_bytes(const CabiLazy *p) {
    size_t sum = 0;
    for (const LazyImage *im = p ? p->images : NULL; im != NULL; im = im->next) {
        sum += im->length;
    }
    return sum;
}

static void lazy_destroy(CabiLazy *p) {
    if (!p) return;
    for (size_t i = 0; i < (p->slots + 255) / 256; ++i) {
        if (p->pages[i]) free(p->pages[i]->slow);
        free(p->pages[i]);
    }
    free(p->pages);
    while (p->images) {
        LazyImage *im = p->images;
        p->images = im->next;
        if (im->in_reserve) lazy_reserve_release();
        else trjitt_wx_unmap(im->base, im->length);
        free(im);
    }
    if (p->helpers) lean_dec_ref(p->helpers);
    lean_dec_ref(p->published);
    lean_dec_ref(p->ir);
    lean_dec_ref(p->ro);
    pthread_mutex_destroy(&p->lock);
    free(p);
}

static void *lazy_publish(CabiLazy *p, lean_object *code) {
    size_t n = lean_sarray_size(code);
    if (!n) return NULL;
    LazyImage *im = malloc(sizeof(*im));
    if (!im) return NULL;
    if (trjitt_wx_map_code(lean_sarray_cptr(code), n, &im->base, &im->length, NULL)) {
        free(im);
        return NULL;
    }
    im->in_reserve = 0;
    im->next = p->images;
    p->images = im;
    __atomic_fetch_add(&p->active, n, __ATOMIC_RELEASE);
    return im->base;
}

/* Allocate dedicated RW page(s) below LA48 for one fragment so we know the
 * exact destination address before linking (`rel32` branches) and transition
 * RW -> RX once and forever on publication (zero live-page W^X races). */
static void *lazy_alloc_rw_pages(size_t need, size_t page_size, size_t *out_cap) {
    size_t cap = 0;
    if (need == 0 || !trjitt_wx_round_up_checked(need, page_size, &cap) || cap == 0) {
        return NULL;
    }
#if defined(__APPLE__) && (defined(__aarch64__) || defined(_M_ARM64))
    void *mem = mmap(NULL, cap, PROT_READ | PROT_WRITE | PROT_EXEC,
                     MAP_PRIVATE | MAP_ANONYMOUS | MAP_JIT, -1, 0);
#elif defined(__linux__) && defined(__x86_64__)
    void *mem = trjitt_wx_take_pages(cap, page_size);
#else
    void *mem = mmap(NULL, cap, PROT_READ | PROT_WRITE,
                     MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
#endif
    if (mem == MAP_FAILED) return NULL;
    if (!trjitt_wx_ptr_below_la48(mem, cap)) {
        munmap(mem, cap);
        return NULL;
    }
    *out_cap = cap;
    return mem;
}

static int lazy_seal_rx_pages(void *dst, const uint8_t *src, size_t n, size_t cap) {
    if (!dst || !src || !n || n > cap) return -1;
#if defined(__APPLE__) && (defined(__aarch64__) || defined(_M_ARM64))
    (void)cap;
    pthread_jit_write_protect_np(0);
    memcpy(dst, src, n);
    pthread_jit_write_protect_np(1);
    trjitt_wx_sync_icache(dst, n);
    return 0;
#else
#if defined(__linux__) && defined(__x86_64__) && defined(MADV_HUGEPAGE)
    if (cap >= 256U * 1024U) (void)madvise(dst, cap, MADV_HUGEPAGE);
#endif
    memcpy(dst, src, n);
    if (mprotect(dst, cap, PROT_READ | PROT_EXEC) != 0) return -1;
    trjitt_wx_sync_icache(dst, n);
    return 0;
#endif
}

static lean_object *lazy_link_at(CabiLazy *p, uint32_t pc, uint32_t slow, uintptr_t dst_addr) {
    lean_inc_ref(p->ir);
    lean_inc_ref(p->helpers);
    lean_inc_ref(p->published);
    return trjitt_lazy_function(p->ir, pc, (uint8_t)slow, (uintptr_t)p->runtime,
                                dst_addr, p->helpers, p->published);
}

/* Under p->lock, before publication, shorten branches and RIP-relative
 * call target loads to already published entries. Keep the local resolver
 * veneer whenever the two mappings are outside rel32 range. Neither
 * previously published code nor the shared runtime is modified. */
static void lazy_bind_links_at(CabiLazy *p, uint8_t *dst_base, lean_object *code, lean_object *links) {
    const size_t n = lean_sarray_size(code);
    const uint8_t *data = lean_sarray_cptr(links);
    for (size_t i = 0; i + 8 <= lean_sarray_size(links); i += 8) {
        uint32_t pc, pos;
        memcpy(&pc, data + i, 4);
        memcpy(&pos, data + i + 4, 4);
        if (pc >= p->slots || n < 4 || pos > n - 4) continue;
        LazyPage *page = p->pages[pc >> 8];
        if (!page || !page->entry[pc & 255]) continue;
        int64_t delta = (int64_t)(uintptr_t)page->entry[pc & 255] -
                        (int64_t)(uintptr_t)(dst_base + pos + 4);
        if (delta < INT32_MIN || delta > INT32_MAX) continue;
        int32_t rel = (int32_t)delta;
        memcpy(lean_sarray_cptr(code) + pos, &rel, sizeof(rel));
    }
}

/* Link the fragment for `pc` at an address of its own and publish it there. Returns its address
 * and the link result `*out_r` (code, entries, links; to be released), or NULL with nothing
 * changed. Under `p->lock`. */
static void *lazy_place_own_pages(CabiLazy *p, uint32_t pc, uint32_t slow, LazyImage *im,
                                  lean_object **out_r) {
    size_t cap = 0, need = p->page_size;
    for (int attempt = 0; attempt < 2; attempt++) {
        void *dst = lazy_alloc_rw_pages(need, p->page_size, &cap);
        if (!dst) return NULL;
        lean_object *r = lazy_link_at(p, pc, slow, (uintptr_t)dst);
        lean_object *code = lean_ctor_get(r, 0);
        size_t n = lean_sarray_size(code);
        if (n > 0 && n <= cap) {
            lazy_bind_links_at(p, (uint8_t *)dst, code, lean_ctor_get(r, 2));
            if (lazy_seal_rx_pages(dst, lean_sarray_cptr(code), n, cap) == 0) {
                *im = (LazyImage){ p->images, dst, cap, 0 };
                *out_r = r;
                return dst;
            }
            attempt = 2;
        }
        munmap(dst, cap);
        lean_dec_ref(r);
        if (n == 0) return NULL;
        need = n;
    }
    return NULL;
}

static void *lazy_place_in_reserve(CabiLazy *p, uint32_t pc, uint32_t slow, LazyImage *im,
                                   lean_object **out_r) {
    void *fn = NULL;
#if LAZY_RESERVE
    pthread_mutex_lock(&g_lazy_reserve.lock);
    size_t at = (g_lazy_reserve.used + 63U) & ~(size_t)63U;
    if (g_lazy_reserve.rx && at < LAZY_RESERVE_BYTES) {
        uint8_t *dst = g_lazy_reserve.rx + at;
        lean_object *r = lazy_link_at(p, pc, slow, (uintptr_t)dst);
        lean_object *code = lean_ctor_get(r, 0);
        size_t n = lean_sarray_size(code);
        if (n > 0 && n <= LAZY_RESERVE_BYTES - at &&
            mprotect(g_lazy_reserve.rw, LAZY_RESERVE_BYTES, PROT_READ | PROT_WRITE) == 0) {
            lazy_bind_links_at(p, dst, code, lean_ctor_get(r, 2));
            memcpy(g_lazy_reserve.rw + at, lean_sarray_cptr(code), n);
            (void)mprotect(g_lazy_reserve.rw, LAZY_RESERVE_BYTES, PROT_NONE);
            trjitt_wx_sync_icache(dst, n);
            g_lazy_reserve.used = at + n;
            g_lazy_reserve.images++;
            *im = (LazyImage){ p->images, dst, n, 1 };
            *out_r = r;
            fn = dst;
        } else {
            lean_dec_ref(r);
        }
    }
    pthread_mutex_unlock(&g_lazy_reserve.lock);
#else
    (void)p; (void)pc; (void)slow; (void)im; (void)out_r;
#endif
    return fn;
}

/* Called by emitted code for a block it has no address for. NULL stops the run with -10; it is
 * returned only when neither pages nor reserve could be had, records nothing, and the next
 * request for the same block tries again. */
static void *lazy_resolve(CabiLazy *p, uint32_t pc, uint32_t slow) {
    if (pc >= p->slots) return NULL;
    pthread_mutex_lock(&p->lock);
    LazyPage *page = p->pages[pc >> 8];
    if (!page) {
        page = calloc(1, sizeof(*page));
        if (!page) {
            pthread_mutex_unlock(&p->lock);
            return NULL;
        }
        __atomic_store_n(&p->pages[pc >> 8], page, __ATOMIC_RELEASE);
    }
    if (slow && !page->slow) {
        page->slow = calloc(256, sizeof(void *));
        if (!page->slow) {
            pthread_mutex_unlock(&p->lock);
            return NULL;
        }
    }
    void **slot = &(slow ? page->slow : page->entry)[pc & 255];
    void *fn = *slot;
    if (!fn && !slow && p->index) {
        const uint8_t *group = p->index + 12 * (pc >> 6);
        uint64_t mask, bit = UINT64_C(1) << (pc & 63);
        memcpy(&mask, group, 8);
        if (mask & bit) {
            unsigned rank = (unsigned)__builtin_popcountll(mask & (bit - 1));
            uint32_t offset, addr;
            memcpy(&offset, group + 8, 4);
            const uint8_t *stream = p->index + offset;
            memcpy(&addr, stream, 4);
            stream += 4;
            while (rank--) {
                unsigned delta = *stream++;
                if (delta < 255) addr += delta;
                else {
                    memcpy(&addr, stream, 4);
                    stream += 4;
                }
            }
            fn = (uint8_t *)p->runtime + addr;
            __atomic_store_n(slot, fn, __ATOMIC_RELEASE);
        }
    }
    if (!fn) {
        if (!cabi_ensure_lean_thread()) {
            pthread_mutex_unlock(&p->lock);
            return NULL;
        }
        LazyImage *im = malloc(sizeof(*im));
        lean_object *r = NULL;
        if (im) fn = lazy_place_own_pages(p, pc, slow, im, &r);
        if (im && !fn) fn = lazy_place_in_reserve(p, pc, slow, im, &r);
        if (!fn) {
            free(im);
        } else {
            lean_object *entries = lean_ctor_get(r, 1);
            size_t n = lean_sarray_size(lean_ctor_get(r, 0));
            p->images = im;
            __atomic_fetch_add(&p->active, n, __ATOMIC_RELEASE);
            if (slow) {
                __atomic_store_n(slot, fn, __ATOMIC_RELEASE);
            } else {
                for (size_t i = 0; i + 8 <= lean_sarray_size(entries); i += 8) {
                    uint32_t key, off;
                    memcpy(&key, lean_sarray_cptr(entries) + i, 4);
                    memcpy(&off, lean_sarray_cptr(entries) + i + 4, 4);
                    if (key >= p->slots || off >= n) continue;
                    LazyPage *q = p->pages[key >> 8];
                    if (!q) {
                        q = calloc(1, sizeof(*q));
                        if (!q) continue;
                        __atomic_store_n(&p->pages[key >> 8], q, __ATOMIC_RELEASE);
                    }
                    lean_sarray_cptr(p->published)[key >> 3] |= (uint8_t)(1u << (key & 7));
                    __atomic_store_n(&q->entry[key & 255], (uint8_t *)fn + off, __ATOMIC_RELEASE);
                }
            }
            lean_dec_ref(r);
        }
    }
    pthread_mutex_unlock(&p->lock);
    return fn;
}

static void *start_runtime(CabiLazy *p, int compact, uint32_t workers) {
    void *fn = __atomic_load_n(&p->runtime, __ATOMIC_ACQUIRE);
    if (!fn) {
        pthread_mutex_lock(&p->lock);
        fn = p->runtime;
        if (!fn) {
            if (!cabi_ensure_lean_thread()) {
                pthread_mutex_unlock(&p->lock);
                return NULL;
            }
            lean_inc_ref(p->ir);
            lean_object *r = compact
                ? trjitt_compact_runtime_workers(
                    workers < 1U ? 1U : workers,
                    p->ir, (uintptr_t)p, (uintptr_t)lazy_resolve, (uintptr_t)p->pages)
                : trjitt_lazy_runtime(
                    p->ir, (uintptr_t)p, (uintptr_t)lazy_resolve, (uintptr_t)p->pages);
            fn = lazy_publish(p, lean_ctor_get(r, 0));
            if (fn) {
                p->helpers = lean_ctor_get(r, 1);
                lean_inc_ref(p->helpers);
                lean_mark_mt(p->helpers);
                if (compact) {
                    /* Do not recompile leaders on a fallthrough from an
                     * interior callx. Only their dispatch slots are cold. */
                    p->index = (uint8_t *)fn + lean_unbox_uint32(lean_array_get_core(p->helpers, 17));
                    size_t bytes = lean_sarray_size(p->published);
                    for (size_t i = 0; i < bytes; i += 8)
                        memcpy(lean_sarray_cptr(p->published) + i, p->index + 12 * (i / 8),
                               bytes - i < 8 ? bytes - i : 8);
                }
                __atomic_store_n(&p->runtime, fn, __ATOMIC_RELEASE);
            }
            lean_dec_ref(r);
        }
        pthread_mutex_unlock(&p->lock);
    }
    return fn;
}

/* 100% lock-free warm execution: fragments seal dedicated pages RW->RX once,
 * and outer generation `pin_state` prevents `lazy_destroy` while active. */
static int64_t lazy_run(CabiLazy *p, TrjittNativeCtx *ctx) {
    void *fn = start_runtime(p, 0, 1U);
    if (!fn) return -10;
    ((trjitt_fn_t)fn)(ctx);
    return ctx->exit_code == UINT32_MAX ? -10 : (int64_t)ctx->exit_code;
}

/* ============================================================================
 * Lock-Free Per-Generation Reader Reclamation & Background JIT Worker Pool
 *
 * - `CabiGen` owns one immutable execution stage (`Lazy`, `Compact`, `Quick`,
 *   or `Full`). The tiny 80-byte `CabiGen` struct shell lives in `tier->all_gens`
 *   until `cabi_code_obj_destroy`, completely eliminating ABA / header UAF,
 *   while multi-MiB RX `mmap` pages (`map_base` / `CabiLazy`) are unmapped as
 *   soon as `pin_state` drains to `GEN_CLOSING | 0`.
 * - Once a handle reaches its terminal stage (`gen->is_final == 1`, e.g. `Full`),
 *   `cabi_invoke` skips `pin_state` RMWs completely: 1 atomic acquire load +
 *   direct `gen->fn(ctx)` call (0 locks, 0 atomic RMWs!).
 * ============================================================================ */

typedef enum {
    CABI_GEN_LAZY    = 1U,
    CABI_GEN_COMPACT = 2U,
    CABI_GEN_QUICK   = 3U,
    CABI_GEN_FULL    = 4U,
} CabiGenKind;

#define CABI_GEN_CLOSING    (1ULL << 62)
#define CABI_GEN_COUNT_MASK (CABI_GEN_CLOSING - 1ULL)

typedef struct CabiGen {
    uint8_t             kind;         /* CabiGenKind */
    uint8_t             is_final;     /* 1 => never superseded while CabiCodeObj lives */
    uint8_t             reclaimed;    /* atomic 0->1 guard so payload unmaps at most once */
    uint8_t             pad0;
    uint32_t            pad1;
    uint64_t            pin_state;    /* bits 0..61: active in_flight readers; bit 62: CLOSING */
    trjitt_fn_t         fn;           /* native entry for QUICK / FULL (NULL for LAZY / COMPACT) */
    void               *map_base;     /* dedicated W^X RX mapping */
    size_t              map_len;      /* page-rounded mmap size */
    size_t              code_len;     /* exact native code byte count */
    CabiLazy           *lazy;         /* non-NULL for LAZY / COMPACT */
    uint8_t            * borrowed_snap;/* lazily allocated non-exec copy if borrowed while non-final */
    struct CabiCodeObj *owner;        /* back-pointer for deferred background reaper stack */
    struct CabiGen     *all_next;     /* linked in `tier->all_gens` until `cabi_code_obj_destroy` */
    struct CabiGen     *reclaim_next; /* lock-free Treiber stack link for background unmap */
} CabiGen;

typedef struct CabiCodeObj {
    CabiGen     *active_gen; /* atomic acquire/release pointer to current generation */
    CabiTier    *tier;       /* non-NULL for TIERED and ASYNC handles */
    uint8_t     *rodata_buf;
    uint64_t     rodata_len;
    lean_object *ro_owner;   /* keeps borrowed Lean rodata ByteArray alive across Lazy retirement */
    uint8_t     *cache_key;  /* the bytes this object was compiled from, when it is in a cache */
    uint64_t     frame_size; /* see `cabi_stack_covers`; 0 when the stack is never reached unchecked */
    uint64_t     frame_span; /* distance from the entry frame to the deepest one */
    uint64_t     frame_step; /* and from one frame to the next */
    uint64_t     max_calls;  /* the configured call depth + 1; 0 until known */
    uint32_t     refcnt;     /* manipulated exclusively via __atomic_* */
    uint8_t      abandoned;  /* set to 1 on handle free / cache eviction to skip queued bg work */
} CabiCodeObj;

static pthread_rwlock_t g_cabi_rwlock = PTHREAD_RWLOCK_INITIALIZER;
static CabiCache g_code_cache, g_elf_cache;

/* Atomic diagnostic telemetry counters (`trjitt_host_tier_stats`). */
static uint64_t g_stat_bg_quick_completed  = 0ULL;
static uint64_t g_stat_bg_full_completed   = 0ULL;
static uint64_t g_stat_bg_queue_drops      = 0ULL;
static uint64_t g_stat_bg_compile_errors   = 0ULL;
static uint64_t g_stat_reclaimed_lazy_gens = 0ULL;
static uint64_t g_stat_reclaimed_quick_gens = 0ULL;
static uint64_t g_stat_reclaimed_rx_bytes  = 0ULL;

static uint32_t cabi_frame_use(uint32_t ver, lean_object *text, int any_call) {
    lean_inc_ref(text);
    return trjitt_frame_use(ver, text, any_call ? 1U : 0U);
}

/* Record how much stack `obj` reaches through r10 without a bounds check. v0 and v3 fix r10 per
 * call depth, and their native code relies on that. `use` comes from `Trjitt.FrameUse.frameUse`,
 * which is 0 for v1 and v2. Called while the object is private to its compiling thread. */
static void cabi_set_frame_need(CabiCodeObj *obj, uint32_t use, const TrjittHostConfig *cfg) {
    uint64_t depth = (cfg != NULL) ? cfg->max_call_depth : 64ULL;
    obj->max_calls = depth + 1ULL;
    if ((use & 1U) == 0U) return;
    uint64_t size  = (cfg != NULL && cfg->stack_frame_size != 0U) ? cfg->stack_frame_size : 4096ULL;
    uint64_t step  = (cfg != NULL && cfg->enable_stack_frame_gaps != 0U) ? 2ULL * size : size;
    obj->frame_size = size;
    obj->frame_step = step;
    obj->frame_span = ((use & 2U) != 0U && depth > 1ULL) ? (depth - 1ULL) * step : 0ULL;
}

/* Trjitt.Ir.UnitsOk at native entry, including tracked and frameless calls. */
static inline int cabi_units_ok(const TrjittNativeCtx *ctx) {
    return 0 <= ctx->cu && ctx->cu < (1LL << 62);
}

/* `Trjitt.Ir.StackCovers`: the stack holds every frame from the one below the entry r10 to the
 * deepest one the call depth limit allows. Frame stores go through `stack_ptr` whatever
 * `stack_wlen` says (hosts use a short store view to learn how much stack a program dirties), so
 * a store view elsewhere cannot be honored. */
static inline int cabi_stack_covers(const CabiCodeObj *obj, const TrjittNativeCtx *ctx) {
    if (!cabi_units_ok(ctx)) return 0;
    if (obj->frame_size == 0ULL) return 1;
    uint64_t top = ctx->regs[10] - LEAN_SVM_MM_STACK_START;
    uint64_t len = ctx->stack_len;
    return ctx->regs[10] >= LEAN_SVM_MM_STACK_START &&
           (ctx->stack_wptr == ctx->stack_ptr || ctx->stack_wlen == 0ULL) &&
           top >= obj->frame_size && obj->frame_span <= len && top <= len - obj->frame_span;
}

static inline void cabi_code_obj_retain(CabiCodeObj *obj) {
    __atomic_fetch_add(&obj->refcnt, 1U, __ATOMIC_RELAXED);
}

static inline void cabi_code_obj_release(CabiCodeObj *obj);

static void cabi_drop_input_ptr(CabiInput *in) {
    if (!in) return;
    if (in->bytes) { lean_dec_ref(in->bytes); in->bytes = NULL; }
    if (in->syscalls) { lean_dec_ref(in->syscalls); in->syscalls = NULL; }
    if (in->functions) { lean_dec_ref(in->functions); in->functions = NULL; }
    if (in->order) { lean_dec_ref(in->order); in->order = NULL; }
}

static CabiInput cabi_retain_input(const CabiInput *src) {
    CabiInput copy = *src;
    if (copy.bytes) { lean_mark_mt(copy.bytes); lean_inc_ref(copy.bytes); }
    if (copy.syscalls) { lean_mark_mt(copy.syscalls); lean_inc_ref(copy.syscalls); }
    if (copy.functions) { lean_mark_mt(copy.functions); lean_inc_ref(copy.functions); }
    if (copy.order) { lean_mark_mt(copy.order); lean_inc_ref(copy.order); }
    return copy;
}

static void cabi_free_raw_async(CabiRawAsync *raw) {
    if (!raw) return;
    free(raw->code);
    free(raw->syscalls);
    free(raw->functions);
    free(raw->order);
    free(raw);
}

static void cabi_gen_reclaim_payload(CabiGen *gen, int count_as_superseded) {
    if (!gen) return;
    uint8_t expected = 0U;
    if (!__atomic_compare_exchange_n(&gen->reclaimed, &expected, 1U, 0,
                                     __ATOMIC_ACQ_REL, __ATOMIC_RELAXED)) {
        return;
    }
    if (gen->map_base) {
        size_t bytes = gen->map_len;
        trjitt_wx_unmap(gen->map_base, gen->map_len);
        gen->map_base = NULL;
        gen->map_len  = 0;
        if (count_as_superseded && gen->kind == CABI_GEN_QUICK) {
            __atomic_fetch_add(&g_stat_reclaimed_quick_gens, 1ULL, __ATOMIC_RELAXED);
            __atomic_fetch_add(&g_stat_reclaimed_rx_bytes, (uint64_t)bytes, __ATOMIC_RELAXED);
        }
    }
    if (gen->lazy) {
        size_t lazy_bytes = count_as_superseded ? lazy_total_mapped_bytes(gen->lazy) : 0U;
        lazy_destroy(gen->lazy);
        gen->lazy = NULL;
        if (count_as_superseded && gen->kind == CABI_GEN_LAZY) {
            __atomic_fetch_add(&g_stat_reclaimed_lazy_gens, 1ULL, __ATOMIC_RELAXED);
            __atomic_fetch_add(&g_stat_reclaimed_rx_bytes, (uint64_t)lazy_bytes, __ATOMIC_RELAXED);
        }
    }
}

static void cabi_gen_free_shell(CabiGen *gen) {
    if (!gen) return;
    cabi_gen_reclaim_payload(gen, 0);
    free(gen->borrowed_snap);
    free(gen);
}

static void cabi_code_obj_destroy(CabiCodeObj *obj) {
    if (obj == NULL) return;
    if (g_cabi_lean_ok &&
        (obj->tier != NULL || obj->ro_owner != NULL ||
         (obj->active_gen != NULL && obj->active_gen->lazy != NULL))) {
        (void)cabi_ensure_lean_thread();
    }
    if (obj->tier) {
        cabi_drop_input_ptr(&obj->tier->input);
        cabi_free_raw_async(obj->tier->raw_async);
        CabiGen *g = obj->tier->all_gens;
        while (g != NULL) {
            CabiGen *next = g->all_next;
            int was_superseded = (__atomic_load_n(&g->pin_state, __ATOMIC_RELAXED) & CABI_GEN_CLOSING) != 0ULL;
            cabi_gen_reclaim_payload(g, was_superseded);
            cabi_gen_free_shell(g);
            g = next;
        }
        pthread_mutex_destroy(&obj->tier->meta_lock);
        free(obj->tier);
    } else {
        cabi_gen_free_shell(obj->active_gen);
    }
    if (obj->ro_owner != NULL) {
        lean_dec_ref(obj->ro_owner);
    } else {
        free(obj->rodata_buf);
    }
    free(obj->cache_key);
    free(obj);
}

static inline void cabi_code_obj_release(CabiCodeObj *obj) {
    if (obj == NULL) return;
    if (__atomic_sub_fetch(&obj->refcnt, 1U, __ATOMIC_ACQ_REL) == 0U) {
        cabi_code_obj_destroy(obj);
    }
}

/* ============================================================================
 * Bounded Lock-Free MPMC Background Promotion Pool (256-slot Quick + 256-slot Full)
 * ============================================================================ */

#define CABI_BG_RING_CAP  256U
#define CABI_BG_RING_MASK (CABI_BG_RING_CAP - 1U)
#define CABI_BG_MAX_WORKERS 4U

typedef enum {
    BG_JOB_QUICK = 0U,
    BG_JOB_FULL  = 1U,
} CabiBgJobKind;

typedef struct {
    uint64_t     seq;
    CabiCodeObj *obj;
    uint8_t      job_kind;
} CabiBgSlot;

typedef struct {
    CabiBgSlot slots[CABI_BG_RING_CAP];
    uint64_t   enqueue_pos __attribute__((aligned(64)));
    uint64_t   dequeue_pos __attribute__((aligned(64)));
} CabiBgRing;

typedef struct {
    CabiBgRing      q_quick; /* High priority: Async->Quick and Lazy->Quick */
    CabiBgRing      q_full;  /* Normal priority: Quick->Full (drained only when q_quick is empty) */
    CabiGen        *reclaim_head __attribute__((aligned(64))); /* Treiber stack for off-thread munmap */
    uint64_t        pending_jobs __attribute__((aligned(64))); /* queued + in-flight compile jobs */
    uint32_t        reclaim_active;
    uint32_t        sleeping_workers;
    uint32_t        wake_seq;
    uint32_t        done_seq;
    uint32_t        shutdown;
    uint32_t        num_threads;
    uint32_t        promo_workers;
    pthread_t       threads[CABI_BG_MAX_WORKERS];
#ifndef __linux__
    pthread_mutex_t wake_lock;
    pthread_cond_t  wake_cond;
    pthread_cond_t  done_cond;
#endif
} CabiBgPool;

static CabiBgPool g_bg_pool;
static pthread_once_t g_bg_once = PTHREAD_ONCE_INIT;
static uint32_t g_bg_started = 0U;

static void cabi_ring_init(CabiBgRing *ring) {
    for (uint32_t i = 0; i < CABI_BG_RING_CAP; ++i) {
        ring->slots[i].seq = (uint64_t)i;
        ring->slots[i].obj = NULL;
        ring->slots[i].job_kind = 0U;
    }
    ring->enqueue_pos = 0ULL;
    ring->dequeue_pos = 0ULL;
}

static int cabi_ring_try_push(CabiBgRing *ring, CabiCodeObj *obj, uint8_t job_kind) {
    uint64_t pos = __atomic_load_n(&ring->enqueue_pos, __ATOMIC_RELAXED);
    CabiBgSlot *slot = NULL;
    for (;;) {
        slot = &ring->slots[pos & CABI_BG_RING_MASK];
        uint64_t seq = __atomic_load_n(&slot->seq, __ATOMIC_ACQUIRE);
        intptr_t dif = (intptr_t)seq - (intptr_t)pos;
        if (dif == 0) {
            if (__atomic_compare_exchange_n(&ring->enqueue_pos, &pos, pos + 1ULL, 1,
                                            __ATOMIC_RELAXED, __ATOMIC_RELAXED)) {
                break;
            }
        } else if (dif < 0) {
            return 0; /* Ring full: never block caller! */
        } else {
            pos = __atomic_load_n(&ring->enqueue_pos, __ATOMIC_RELAXED);
        }
    }
    slot->obj      = obj;
    slot->job_kind = job_kind;
    __atomic_store_n(&slot->seq, pos + 1ULL, __ATOMIC_RELEASE);
    return 1;
}

static int cabi_ring_try_pop(CabiBgRing *ring, CabiCodeObj **out_obj, uint8_t *out_kind) {
    uint64_t pos = __atomic_load_n(&ring->dequeue_pos, __ATOMIC_RELAXED);
    CabiBgSlot *slot = NULL;
    for (;;) {
        slot = &ring->slots[pos & CABI_BG_RING_MASK];
        uint64_t seq = __atomic_load_n(&slot->seq, __ATOMIC_ACQUIRE);
        intptr_t dif = (intptr_t)seq - (intptr_t)(pos + 1ULL);
        if (dif == 0) {
            if (__atomic_compare_exchange_n(&ring->dequeue_pos, &pos, pos + 1ULL, 1,
                                            __ATOMIC_RELAXED, __ATOMIC_RELAXED)) {
                break;
            }
        } else if (dif < 0) {
            return 0; /* Ring empty */
        } else {
            pos = __atomic_load_n(&ring->dequeue_pos, __ATOMIC_RELAXED);
        }
    }
    *out_obj  = slot->obj;
    *out_kind = slot->job_kind;
    slot->obj = NULL;
    __atomic_store_n(&slot->seq, pos + (uint64_t)CABI_BG_RING_CAP, __ATOMIC_RELEASE);
    return 1;
}

static void cabi_bg_wake_one(void) {
#ifdef __linux__
    __atomic_add_fetch(&g_bg_pool.wake_seq, 1U, __ATOMIC_SEQ_CST);
    if (__atomic_load_n(&g_bg_pool.sleeping_workers, __ATOMIC_SEQ_CST) > 0U) {
        (void)syscall(SYS_futex, &g_bg_pool.wake_seq, FUTEX_WAKE_PRIVATE, 1, NULL, NULL, 0);
    }
#else
    if (__atomic_load_n(&g_bg_pool.sleeping_workers, __ATOMIC_ACQUIRE) > 0U) {
        pthread_mutex_lock(&g_bg_pool.wake_lock);
        pthread_cond_signal(&g_bg_pool.wake_cond);
        pthread_mutex_unlock(&g_bg_pool.wake_lock);
    }
#endif
}

static void cabi_bg_wake_all(void) {
#ifdef __linux__
    __atomic_add_fetch(&g_bg_pool.wake_seq, 1U, __ATOMIC_SEQ_CST);
    (void)syscall(SYS_futex, &g_bg_pool.wake_seq, FUTEX_WAKE_PRIVATE, INT_MAX, NULL, NULL, 0);
#else
    pthread_mutex_lock(&g_bg_pool.wake_lock);
    pthread_cond_broadcast(&g_bg_pool.wake_cond);
    pthread_mutex_unlock(&g_bg_pool.wake_lock);
#endif
}

static void cabi_bg_notify_done(void) {
#ifdef __linux__
    __atomic_add_fetch(&g_bg_pool.done_seq, 1U, __ATOMIC_SEQ_CST);
    (void)syscall(SYS_futex, &g_bg_pool.done_seq, FUTEX_WAKE_PRIVATE, INT_MAX, NULL, NULL, 0);
#else
    pthread_mutex_lock(&g_bg_pool.wake_lock);
    pthread_cond_broadcast(&g_bg_pool.done_cond);
    pthread_mutex_unlock(&g_bg_pool.wake_lock);
#endif
}

static void cabi_bg_drain_reclaim(void) {
    CabiGen *list = __atomic_exchange_n(&g_bg_pool.reclaim_head, NULL, __ATOMIC_ACQ_REL);
    if (!list) return;
    __atomic_add_fetch(&g_bg_pool.reclaim_active, 1U, __ATOMIC_ACQ_REL);
    while (list != NULL) {
        CabiGen *next = list->reclaim_next;
        list->reclaim_next = NULL;
        CabiCodeObj *owner = list->owner;
        cabi_gen_reclaim_payload(list, 1);
        cabi_code_obj_release(owner);
        list = next;
    }
    if (__atomic_sub_fetch(&g_bg_pool.reclaim_active, 1U, __ATOMIC_ACQ_REL) == 0U &&
        __atomic_load_n(&g_bg_pool.pending_jobs, __ATOMIC_ACQUIRE) == 0ULL &&
        __atomic_load_n(&g_bg_pool.reclaim_head, __ATOMIC_ACQUIRE) == NULL) {
        cabi_bg_notify_done();
    }
}

static void cabi_bg_ensure_started(void);

/* Non-blocking off-thread RX unmap enqueue (< 10 ns 1-CAS push on execution thread). */
static void cabi_defer_reclaim_gen(CabiGen *gen) {
    if (!gen || !gen->owner) {
        cabi_gen_reclaim_payload(gen, 1);
        return;
    }
    if (!__atomic_load_n(&g_bg_started, __ATOMIC_ACQUIRE) ||
        __atomic_load_n(&g_bg_pool.shutdown, __ATOMIC_ACQUIRE)) {
        cabi_gen_reclaim_payload(gen, 1);
        return;
    }
    cabi_code_obj_retain(gen->owner);
    CabiGen *head = __atomic_load_n(&g_bg_pool.reclaim_head, __ATOMIC_RELAXED);
    do {
        gen->reclaim_next = head;
    } while (!__atomic_compare_exchange_n(&g_bg_pool.reclaim_head, &head, gen, 1,
                                          __ATOMIC_RELEASE, __ATOMIC_RELAXED));
    cabi_bg_wake_one();
}

/* Lock-free generation pin for non-final handles (0 mutexes, 0 cross-handle contention). */
static inline CabiGen *cabi_gen_acquire(CabiCodeObj *obj) {
    for (;;) {
        CabiGen *gen = __atomic_load_n(&obj->active_gen, __ATOMIC_ACQUIRE);
        if (gen == NULL) return NULL;
        if (gen->is_final) return gen;
        uint64_t s = __atomic_load_n(&gen->pin_state, __ATOMIC_RELAXED);
        while ((s & CABI_GEN_CLOSING) == 0ULL) {
            if (__atomic_compare_exchange_n(&gen->pin_state, &s, s + 1ULL, 1,
                                            __ATOMIC_ACQUIRE, __ATOMIC_RELAXED)) {
                return gen;
            }
        }
        /* `CABI_GEN_CLOSING` is set only after `obj->active_gen` advances; reload once. */
    }
}

static inline void cabi_gen_release(CabiGen *gen) {
    if (gen == NULL || gen->is_final) return;
    uint64_t prev = __atomic_fetch_sub(&gen->pin_state, 1ULL, __ATOMIC_ACQ_REL);
    if (prev == (CABI_GEN_CLOSING | 1ULL)) {
        /* Last active reader of a superseded generation: hand munmap/lazy_destroy to bg worker! */
        cabi_defer_reclaim_gen(gen);
    }
}

/* Called on background worker thread to publish `new_gen` and retire `old_gen`. */
static void cabi_publish_gen(CabiCodeObj *obj, CabiGen *new_gen) {
    CabiGen *old_gen = __atomic_exchange_n(&obj->active_gen, new_gen, __ATOMIC_ACQ_REL);
    if (old_gen != NULL && !old_gen->is_final) {
        uint64_t prev = __atomic_fetch_or(&old_gen->pin_state, CABI_GEN_CLOSING, __ATOMIC_ACQ_REL);
        if ((prev & CABI_GEN_COUNT_MASK) == 0ULL) {
            /* Zero active readers at retirement linearization point: unmap right here on bg thread! */
            cabi_gen_reclaim_payload(old_gen, 1);
        }
    }
}

static int cabi_bg_try_enqueue(CabiCodeObj *obj, uint8_t job_kind) {
    cabi_bg_ensure_started();
    if (!__atomic_load_n(&g_bg_started, __ATOMIC_ACQUIRE) ||
        __atomic_load_n(&g_bg_pool.shutdown, __ATOMIC_ACQUIRE)) {
        return 0;
    }
    CabiBgRing *ring = (job_kind == BG_JOB_QUICK) ? &g_bg_pool.q_quick : &g_bg_pool.q_full;
    __atomic_add_fetch(&g_bg_pool.pending_jobs, 1ULL, __ATOMIC_ACQ_REL);
    cabi_code_obj_retain(obj);
    if (!cabi_ring_try_push(ring, obj, job_kind)) {
        cabi_code_obj_release(obj);
        if (__atomic_sub_fetch(&g_bg_pool.pending_jobs, 1ULL, __ATOMIC_ACQ_REL) == 0ULL) {
            cabi_bg_notify_done();
        }
        return 0;
    }
    cabi_bg_wake_one();
    return 1;
}

static void cabi_nudge_async_enqueue(CabiCodeObj *obj, CabiTier *tier) {
    if (__atomic_load_n(&tier->promo_state, __ATOMIC_ACQUIRE) == PROMO_ASYNC_UNQUEUED) {
        uint32_t exp = PROMO_ASYNC_UNQUEUED;
        if (__atomic_compare_exchange_n(&tier->promo_state, &exp, PROMO_ASYNC_QUEUED, 0,
                                        __ATOMIC_ACQ_REL, __ATOMIC_RELAXED)) {
            if (!cabi_bg_try_enqueue(obj, BG_JOB_QUICK)) {
                __atomic_fetch_add(&g_stat_bg_queue_drops, 1ULL, __ATOMIC_RELAXED);
                __atomic_store_n(&tier->promo_state, PROMO_ASYNC_UNQUEUED, __ATOMIC_RELEASE);
            }
        }
    }
}

typedef struct {
    uint32_t version;
    uint64_t entry_pc, rodata_vaddr;
} CabiElfMeta;

static CabiGen *cabi_gen_create_native(
    const uint8_t *bytes, size_t len, uint8_t quick, uint8_t is_final, CabiCodeObj *owner
) {
    void *mem = NULL;
    size_t map_len = 0;
    if (trjitt_wx_map_code(bytes, len, &mem, &map_len, NULL) != TRJITT_WX_OK) {
        return NULL;
    }
    CabiGen *gen = (CabiGen *)calloc(1, sizeof(*gen));
    if (gen == NULL) {
        trjitt_wx_unmap(mem, map_len);
        return NULL;
    }
    gen->kind     = quick ? CABI_GEN_QUICK : CABI_GEN_FULL;
    gen->is_final = is_final;
    gen->fn       = (trjitt_fn_t)mem;
    gen->map_base = mem;
    gen->map_len  = map_len;
    gen->code_len = len;
    gen->owner    = owner;
    return gen;
}

/* Consumes one owned compiler result `res` and constructs a `CabiGen`
 * (plus optional `rodata` copy when `elf && meta != NULL`). */
static int64_t cabi_materialize_gen(
    lean_object *res, int elf, uint8_t quick, uint8_t is_final, CabiCodeObj *owner,
    CabiGen **out_gen, uint8_t **out_ro_buf, uint64_t *out_ro_len, CabiElfMeta *meta
) {
    lean_object *status_obj = lean_ctor_get(res, 0);
    if (elf && lean_array_size(status_obj) < 4U) {
        lean_dec_ref(res);
        return -3;
    }
    int64_t status = (int64_t)lean_unbox_uint64(
        elf ? lean_array_get_core(status_obj, 0) : status_obj
    );
    if (status != 0) {
        lean_dec_ref(res);
        return status;
    }

    lean_object *payload = lean_ctor_get(res, 1);
    lean_object *native = elf ? lean_ctor_get(payload, 0) : payload;
    size_t len = lean_sarray_size(native);
    if (!len) {
        lean_dec_ref(res);
        return -8;
    }
    size_t ro_len = 0;
    uint8_t *ro_copy = NULL;
    if (elf && __atomic_load_n(&owner->active_gen, __ATOMIC_ACQUIRE) == NULL &&
        lean_array_size(status_obj) > 4U) {
        cabi_set_frame_need(owner, (uint32_t)lean_unbox_uint64(lean_array_get_core(status_obj, 4)), NULL);
    }
    if (elf && meta) {
        meta->version = (uint32_t)lean_unbox_uint64(lean_array_get_core(status_obj, 1));
        meta->entry_pc = lean_unbox_uint64(lean_array_get_core(status_obj, 2));
        meta->rodata_vaddr = lean_unbox_uint64(lean_array_get_core(status_obj, 3));
        lean_object *ro = lean_ctor_get(payload, 1);
        ro_len = lean_sarray_size(ro);
        if (ro_len) {
            ro_copy = malloc(ro_len);
            if (!ro_copy || !trjitt_wx_ptr_below_la48(ro_copy, ro_len)) {
                free(ro_copy);
                lean_dec_ref(res);
                return -10;
            }
            memcpy(ro_copy, lean_sarray_cptr(ro), ro_len);
        }
    }
    CabiGen *gen = cabi_gen_create_native(lean_sarray_cptr(native), len, quick, is_final, owner);
    lean_dec_ref(res);
    if (!gen) {
        free(ro_copy);
        return -10;
    }
    if (out_ro_buf) *out_ro_buf = ro_copy;
    else free(ro_copy);
    if (out_ro_len) *out_ro_len = (uint64_t)ro_len;
    *out_gen = gen;
    return 0;
}

static int64_t cabi_compile_to_gen(
    CabiInput in, uint8_t quick, uint8_t is_final, uint32_t workers, CabiCodeObj *owner,
    CabiGen **out_gen, uint8_t **out_ro_buf, uint64_t *out_ro_len, CabiElfMeta *meta
) {
    uint32_t w = (workers < 1U) ? 1U : workers;
    lean_object *res;
    if (!in.elf && __atomic_load_n(&owner->active_gen, __ATOMIC_ACQUIRE) == NULL) {
        uint32_t use = in.frame_use_known ? in.frame_use
                                          : cabi_frame_use(in.sbpf_ver, in.bytes, in.functions != NULL);
        cabi_set_frame_need(owner, use, (in.configured || in.syscalls) ? &in.cfg : NULL);
    }
    if (in.elf) {
        res = trjitt_cabi_compile_elf_preset_workers(w, quick, in.bytes, in.arch);
    } else if (in.syscalls) {
        res = (in.resumable ? trjitt_cabi_compile_resumable : trjitt_cabi_compile_code_with_registries_preset_workers)(
            w, quick, in.bytes, in.entry_pc, in.sbpf_ver, in.arch, in.cfg.text_vaddr,
            in.cfg.max_call_depth, in.cfg.stack_frame_size, !!in.cfg.enable_stack_frame_gaps,
            in.syscalls, in.functions, in.order ? in.order : lean_alloc_sarray(1, 0, 0));
    } else if (in.configured) {
        res = trjitt_cabi_compile_code_with_config_preset_workers(
            w, quick, in.bytes, in.entry_pc, in.sbpf_ver, in.arch, in.cfg.text_vaddr,
            in.cfg.max_call_depth, in.cfg.stack_frame_size, !!in.cfg.enable_stack_frame_gaps,
            in.order ? in.order : lean_alloc_sarray(1, 0, 0));
    } else {
        res = trjitt_cabi_compile_code_preset_workers(
            w, quick, in.bytes, in.entry_pc, in.sbpf_ver, in.arch);
    }
    return cabi_materialize_gen(res, in.elf, quick, is_final, owner, out_gen,
                                out_ro_buf, out_ro_len, meta);
}

static lean_obj_res cabi_mk_u32_le_byte_array(const uint32_t *vals, uint64_t count);

static void cabi_bg_materialize_raw_async(CabiTier *tier) {
    CabiRawAsync *raw = tier->raw_async;
    if (!raw) return;
    lean_object *code_ba = trjitt_mk_lean_byte_array(raw->code, raw->code_len);
    lean_mark_mt(code_ba);
    lean_object *sys_ba = NULL;
    lean_object *fn_ba  = NULL;
    if (raw->syscalls != NULL || raw->functions != NULL) {
        sys_ba = cabi_mk_u32_le_byte_array(raw->syscalls, raw->syscalls_count);
        fn_ba  = cabi_mk_u32_le_byte_array(raw->functions, raw->func_u32_count);
        lean_mark_mt(sys_ba);
        lean_mark_mt(fn_ba);
    }
    lean_object *order_ba = NULL;
    if (raw->order != NULL) {
        order_ba = cabi_mk_u32_le_byte_array(raw->order, raw->order_count);
        lean_mark_mt(order_ba);
    }
    tier->input = (CabiInput){
        .bytes      = code_ba,
        .syscalls   = sys_ba,
        .functions  = fn_ba,
        .order      = order_ba,
        .entry_pc   = raw->entry_pc,
        .sbpf_ver   = raw->sbpf_ver,
        .arch       = raw->arch,
        .elf        = 0,
        .configured = raw->configured,
        .cfg        = raw->cfg,
    };
    cabi_free_raw_async(raw);
    tier->raw_async = NULL;
}

static void cabi_tier_register_gen(CabiTier *tier, CabiGen *gen) {
    pthread_mutex_lock(&tier->meta_lock);
    gen->all_next = tier->all_gens;
    tier->all_gens = gen;
    pthread_mutex_unlock(&tier->meta_lock);
}

static void cabi_bg_execute_job(CabiCodeObj *obj, uint8_t job_kind) {
    CabiTier *tier = obj->tier;
    if (!tier || __atomic_load_n(&obj->abandoned, __ATOMIC_ACQUIRE)) {
        return;
    }
    if (!cabi_ensure_lean()) {
        if (__atomic_load_n(&obj->active_gen, __ATOMIC_ACQUIRE) == NULL) {
            __atomic_store_n(&tier->async_err, -10, __ATOMIC_RELEASE);
        }
        __atomic_store_n(&tier->promo_state, PROMO_DONE, __ATOMIC_RELEASE);
        return;
    }
    if (tier->raw_async != NULL) {
        cabi_bg_materialize_raw_async(tier);
    }
    if (tier->input.bytes == NULL) {
        __atomic_store_n(&tier->promo_state, PROMO_DONE, __ATOMIC_RELEASE);
        return;
    }

    /* Execute each background job inline (`promo_workers = 1`) on this `SCHED_IDLE`
     * background worker pthread: inter-contract parallelism comes from `g_bg_pool.num_threads`
     * (1..2 pthreads) without waking `SCHED_OTHER` Lean task-pool threads that would
     * contend for L3 cache or preempt live foreground validator execution threads! */
    uint32_t promo_workers = g_bg_pool.promo_workers >= 1U ? g_bg_pool.promo_workers : 1U;

    uint8_t is_quick = (job_kind == BG_JOB_QUICK) ? 1U : 0U;
    uint8_t is_final = (!is_quick || tier->quick_only) ? 1U : 0U;
    CabiInput in_copy = cabi_retain_input(&tier->input);

    CabiGen *new_gen = NULL;
    int64_t rc = cabi_compile_to_gen(
        in_copy, is_quick, is_final, promo_workers, obj, &new_gen, NULL, NULL, NULL
    );
    if (rc != 0) {
        __atomic_fetch_add(&g_stat_bg_compile_errors, 1ULL, __ATOMIC_RELAXED);
        cabi_drop_input_ptr(&tier->input);
        if (__atomic_load_n(&obj->active_gen, __ATOMIC_ACQUIRE) == NULL) {
            __atomic_store_n(&tier->async_err, rc, __ATOMIC_RELEASE);
        }
        __atomic_store_n(&tier->promo_state, PROMO_DONE, __ATOMIC_RELEASE);
        return;
    }

    cabi_tier_register_gen(tier, new_gen);
    if (is_final) {
        cabi_drop_input_ptr(&tier->input);
        cabi_publish_gen(obj, new_gen);
        __atomic_store_n(&tier->promo_state, PROMO_DONE, __ATOMIC_RELEASE);
        if (is_quick) {
            __atomic_fetch_add(&g_stat_bg_quick_completed, 1ULL, __ATOMIC_RELAXED);
        } else {
            __atomic_fetch_add(&g_stat_bg_full_completed, 1ULL, __ATOMIC_RELAXED);
        }
        return;
    }

    /* Stage 1 (`Quick`) completed on a 2-promotion handle: publish `Quick` & retire `Lazy`! */
    cabi_publish_gen(obj, new_gen);
    __atomic_fetch_add(&g_stat_bg_quick_completed, 1ULL, __ATOMIC_RELAXED);

    if (__atomic_load_n(&obj->abandoned, __ATOMIC_ACQUIRE)) {
        cabi_drop_input_ptr(&tier->input);
        __atomic_store_n(&tier->promo_state, PROMO_DONE, __ATOMIC_RELEASE);
        return;
    }

    /* Dekker SEQ_CST handoff: publish `PROMO_QUICK_IDLE` FIRST, then re-read `call_count`.
     * If execution threads already reached `tier2_calls` while `Quick` was compiling
     * (including concurrently at the exact transition boundary), whoever wins the single
     * `PROMO_QUICK_IDLE -> PROMO_FULL_QUEUED` CAS enqueues `Full` into `q_full` BEFORE
     * this job decrements `pending_jobs` (seamless `flush_promotions` visibility!). */
    __atomic_store_n(&tier->promo_state, PROMO_QUICK_IDLE, __ATOMIC_SEQ_CST);
    if (__atomic_load_n(&tier->call_count, __ATOMIC_SEQ_CST) >= tier->tier2_calls) {
        uint32_t exp = PROMO_QUICK_IDLE;
        if (__atomic_compare_exchange_n(&tier->promo_state, &exp, PROMO_FULL_QUEUED, 0,
                                        __ATOMIC_ACQ_REL, __ATOMIC_RELAXED)) {
            if (!cabi_bg_try_enqueue(obj, BG_JOB_FULL)) {
                __atomic_fetch_add(&g_stat_bg_queue_drops, 1ULL, __ATOMIC_RELAXED);
                __atomic_store_n(&tier->promo_state, PROMO_QUICK_IDLE, __ATOMIC_RELEASE);
            }
        }
    }
}

static void *cabi_bg_worker_main(void *arg) {
    (void)arg;
#ifdef __linux__
#ifdef SCHED_IDLE
    /* On 1..2 core affinity pins (`taskset -c 1`), run background JIT promotion at
     * `SCHED_IDLE` so foreground slot execution always gets >99% of the pinned core. */
    if (cabi_affinity_cpus() <= 2U) {
        struct sched_param sp;
        memset(&sp, 0, sizeof(sp));
        (void)sched_setscheduler(0, SCHED_IDLE, &sp);
    }
#endif
#endif
    (void)cabi_ensure_lean();
    cabi_attach_owned_worker_thread();

    for (;;) {
        cabi_bg_drain_reclaim();

        if (__atomic_load_n(&g_bg_pool.shutdown, __ATOMIC_ACQUIRE)) {
            CabiCodeObj *dropped = NULL;
            uint8_t dkind = 0U;
            while (cabi_ring_try_pop(&g_bg_pool.q_quick, &dropped, &dkind) ||
                   cabi_ring_try_pop(&g_bg_pool.q_full, &dropped, &dkind)) {
                cabi_code_obj_release(dropped);
                (void)__atomic_sub_fetch(&g_bg_pool.pending_jobs, 1ULL, __ATOMIC_ACQ_REL);
            }
            cabi_bg_drain_reclaim();
            cabi_bg_notify_done();
            break;
        }

        CabiCodeObj *job_obj = NULL;
        uint8_t job_kind = 0U;
        /* Always drain high-priority `q_quick` (`Async->Quick` / `Lazy->Quick`) before `q_full`! */
        if (cabi_ring_try_pop(&g_bg_pool.q_quick, &job_obj, &job_kind) ||
            cabi_ring_try_pop(&g_bg_pool.q_full, &job_obj, &job_kind)) {
            cabi_bg_execute_job(job_obj, job_kind);
            cabi_code_obj_release(job_obj);
            cabi_bg_drain_reclaim();
            if (__atomic_sub_fetch(&g_bg_pool.pending_jobs, 1ULL, __ATOMIC_ACQ_REL) == 0ULL &&
                __atomic_load_n(&g_bg_pool.reclaim_head, __ATOMIC_ACQUIRE) == NULL &&
                __atomic_load_n(&g_bg_pool.reclaim_active, __ATOMIC_ACQUIRE) == 0U) {
                cabi_bg_notify_done();
            }
            continue;
        }

#ifdef __linux__
        uint32_t seq = __atomic_load_n(&g_bg_pool.wake_seq, __ATOMIC_ACQUIRE);
        __atomic_add_fetch(&g_bg_pool.sleeping_workers, 1U, __ATOMIC_SEQ_CST);
        if (__atomic_load_n(&g_bg_pool.pending_jobs, __ATOMIC_SEQ_CST) == 0ULL &&
            __atomic_load_n(&g_bg_pool.reclaim_head, __ATOMIC_SEQ_CST) == NULL &&
            !__atomic_load_n(&g_bg_pool.shutdown, __ATOMIC_SEQ_CST)) {
            (void)syscall(SYS_futex, &g_bg_pool.wake_seq, FUTEX_WAIT_PRIVATE, seq, NULL, NULL, 0);
        }
        __atomic_sub_fetch(&g_bg_pool.sleeping_workers, 1U, __ATOMIC_RELEASE);
#else
        pthread_mutex_lock(&g_bg_pool.wake_lock);
        __atomic_add_fetch(&g_bg_pool.sleeping_workers, 1U, __ATOMIC_SEQ_CST);
        if (__atomic_load_n(&g_bg_pool.pending_jobs, __ATOMIC_ACQUIRE) == 0ULL &&
            __atomic_load_n(&g_bg_pool.reclaim_head, __ATOMIC_ACQUIRE) == NULL &&
            !__atomic_load_n(&g_bg_pool.shutdown, __ATOMIC_ACQUIRE)) {
            pthread_cond_wait(&g_bg_pool.wake_cond, &g_bg_pool.wake_lock);
        }
        __atomic_sub_fetch(&g_bg_pool.sleeping_workers, 1U, __ATOMIC_RELEASE);
        pthread_mutex_unlock(&g_bg_pool.wake_lock);
#endif
    }

    cabi_detach_owned_worker_thread();
    return NULL;
}

static void cabi_bg_init_once(void) {
    cabi_ring_init(&g_bg_pool.q_quick);
    cabi_ring_init(&g_bg_pool.q_full);
    g_bg_pool.reclaim_head     = NULL;
    g_bg_pool.pending_jobs     = 0ULL;
    g_bg_pool.reclaim_active   = 0U;
    g_bg_pool.sleeping_workers = 0U;
    g_bg_pool.wake_seq         = 0U;
    g_bg_pool.done_seq         = 0U;
    g_bg_pool.shutdown         = 0U;
#ifndef __linux__
    pthread_mutex_init(&g_bg_pool.wake_lock, NULL);
    pthread_cond_init(&g_bg_pool.wake_cond, NULL);
    pthread_cond_init(&g_bg_pool.done_cond, NULL);
#endif
    uint32_t eff = cabi_effective_workers();
    uint32_t def_bg = (eff >= 8U) ? 2U : 1U;
    uint32_t target = cabi_env_u32("TRJITT_BG_THREADS", def_bg, 1U, CABI_BG_MAX_WORKERS);
    uint32_t def_pw = eff / (2U * target);
    if (def_pw < 1U) def_pw = 1U;
    if (def_pw > 4U) def_pw = 4U;
    g_bg_pool.promo_workers = cabi_env_u32("TRJITT_BG_PROMO_WORKERS", def_pw, 1U, 16U);
    uint32_t spawned = 0U;
    g_bg_pool.num_threads = target;
    for (uint32_t i = 0; i < target; ++i) {
        if (pthread_create(&g_bg_pool.threads[spawned], NULL, cabi_bg_worker_main, NULL) == 0) {
            ++spawned;
        }
    }
    g_bg_pool.num_threads = spawned;
    if (spawned > 0U) {
        __atomic_store_n(&g_bg_started, 1U, __ATOMIC_RELEASE);
    }
}

static void cabi_bg_ensure_started(void) {
    pthread_once(&g_bg_once, cabi_bg_init_once);
}

static void cabi_flush_promotions_impl(void) {
    if (!__atomic_load_n(&g_bg_started, __ATOMIC_ACQUIRE)) return;
    for (;;) {
        uint32_t dseq = __atomic_load_n(&g_bg_pool.done_seq, __ATOMIC_ACQUIRE);
        if (__atomic_load_n(&g_bg_pool.pending_jobs, __ATOMIC_ACQUIRE) == 0ULL &&
            __atomic_load_n(&g_bg_pool.reclaim_head, __ATOMIC_ACQUIRE) == NULL &&
            __atomic_load_n(&g_bg_pool.reclaim_active, __ATOMIC_ACQUIRE) == 0U) {
            break;
        }
        cabi_bg_wake_all();
#ifdef __linux__
        (void)syscall(SYS_futex, &g_bg_pool.done_seq, FUTEX_WAIT_PRIVATE, dseq, NULL, NULL, 0);
#else
        pthread_mutex_lock(&g_bg_pool.wake_lock);
        if (__atomic_load_n(&g_bg_pool.done_seq, __ATOMIC_ACQUIRE) == dseq &&
            (__atomic_load_n(&g_bg_pool.pending_jobs, __ATOMIC_ACQUIRE) != 0ULL ||
             __atomic_load_n(&g_bg_pool.reclaim_head, __ATOMIC_ACQUIRE) != NULL ||
             __atomic_load_n(&g_bg_pool.reclaim_active, __ATOMIC_ACQUIRE) != 0U)) {
            pthread_cond_wait(&g_bg_pool.done_cond, &g_bg_pool.wake_lock);
        }
        pthread_mutex_unlock(&g_bg_pool.wake_lock);
#endif
    }
}

#if defined(__GNUC__) || defined(__clang__)
__attribute__((destructor))
static void cabi_caches_teardown(void) {
    if (__atomic_load_n(&g_bg_started, __ATOMIC_ACQUIRE)) {
        __atomic_store_n(&g_bg_pool.shutdown, 1U, __ATOMIC_SEQ_CST);
        cabi_bg_wake_all();
        for (uint32_t i = 0; i < g_bg_pool.num_threads; ++i) {
            (void)pthread_join(g_bg_pool.threads[i], NULL);
        }
        __atomic_store_n(&g_bg_started, 0U, __ATOMIC_RELEASE);
    }
    pthread_rwlock_wrlock(&g_cabi_rwlock);
    for (uint32_t i = 0; i < CABI_CACHE_SLOTS; ++i) {
        cabi_code_obj_release(g_code_cache.entries[i].obj);
        cabi_code_obj_release(g_elf_cache.entries[i].obj);
        g_code_cache.entries[i].obj = NULL;
        g_elf_cache.entries[i].obj  = NULL;
    }
    pthread_rwlock_unlock(&g_cabi_rwlock);
}
#endif

/* Invoke outside the cache lock, with zero mutexes and zero compile stalls. */
static int64_t cabi_invoke(CabiCodeObj *obj, TrjittNativeCtx *ctx);

static int64_t cabi_exec_fn(
    CabiCodeObj *obj,
    uint64_t rodata_vaddr,
    LeanSvmJitContext *ctx
) {
    TrjittNativeCtx nctx;
    trjitt_from_lean_svm_ctx(&nctx, ctx, rodata_vaddr);
    if (!trjitt_wx_ptr_below_la48(&nctx, sizeof(nctx)) ||
        !trjitt_wx_ptr_below_la48(nctx.rodata_ptr, (size_t)nctx.rodata_len) ||
        !trjitt_wx_ptr_below_la48(nctx.stack_ptr,  (size_t)nctx.stack_len) ||
        !trjitt_wx_ptr_below_la48(nctx.heap_ptr,   (size_t)nctx.heap_len) ||
        !trjitt_wx_ptr_below_la48(nctx.input_ptr,  (size_t)nctx.input_len) ||
        !cabi_stack_covers(obj, &nctx)) {
        ctx->exit_code = LEAN_SVM_EXIT_MEM_VIOLATION;
        return -10;
    }
    if (cabi_invoke(obj, &nctx) < 0) return -10;
    trjitt_to_lean_svm_ctx(ctx, &nctx);
    return (int64_t)ctx->exit_code;
}

static CabiTier *cabi_tier_create(CabiInput owned_in, uint32_t initial_state, uint8_t quick_only) {
    CabiTier *tier = (CabiTier *)calloc(1, sizeof(*tier));
    if (!tier) return NULL;
    if (pthread_mutex_init(&tier->meta_lock, NULL) != 0) {
        free(tier);
        return NULL;
    }
    if (owned_in.bytes) lean_mark_mt(owned_in.bytes);
    if (owned_in.syscalls) lean_mark_mt(owned_in.syscalls);
    if (owned_in.functions) lean_mark_mt(owned_in.functions);
    if (owned_in.order) lean_mark_mt(owned_in.order);
    tier->input       = owned_in;
    tier->promo_state = initial_state;
    tier->quick_only  = quick_only;
    cabi_init_tier_thresholds(tier);
    return tier;
}

static int64_t cabi_materialize_eager_obj(
    lean_object *res, int elf, uint8_t quick, uint8_t is_final,
    CabiCodeObj **out, CabiElfMeta *meta
) {
    CabiCodeObj *obj = (CabiCodeObj *)calloc(1, sizeof(*obj));
    if (!obj) {
        lean_dec_ref(res);
        return -10;
    }
    __atomic_store_n(&obj->refcnt, 1U, __ATOMIC_RELAXED);
    CabiGen *gen = NULL;
    uint8_t *ro_buf = NULL;
    uint64_t ro_len = 0ULL;
    int64_t rc = cabi_materialize_gen(
        res, elf, quick, is_final, obj, &gen, &ro_buf, &ro_len, meta
    );
    if (rc != 0) {
        free(obj);
        return rc;
    }
    obj->active_gen = gen;
    obj->rodata_buf = ro_buf;
    obj->rodata_len = ro_len;
    *out = obj;
    return 0;
}

static int64_t cabi_compile_eager_obj(
    CabiInput in, uint8_t quick, uint8_t is_final, uint32_t workers,
    CabiCodeObj **out, CabiElfMeta *meta
) {
    CabiCodeObj *obj = (CabiCodeObj *)calloc(1, sizeof(*obj));
    if (!obj) {
        cabi_drop_input_ptr(&in);
        return -10;
    }
    __atomic_store_n(&obj->refcnt, 1U, __ATOMIC_RELAXED);
    CabiGen *gen = NULL;
    uint8_t *ro_buf = NULL;
    uint64_t ro_len = 0ULL;
    int64_t rc = cabi_compile_to_gen(
        in, quick, is_final, workers, obj, &gen, &ro_buf, &ro_len, meta
    );
    if (rc != 0) {
        free(obj);
        return rc;
    }
    obj->active_gen = gen;
    obj->rodata_buf = ro_buf;
    obj->rodata_len = ro_len;
    *out = obj;
    return 0;
}

static int64_t lazy_prepare(
    CabiInput in, uint8_t compact, uint8_t is_final, CabiCodeObj **out, CabiElfMeta *meta
) {
    lean_object *r;
    if (in.order) lean_dec_ref(in.order); /* fragments are compiled as they run: nothing to order */
    if (!in.elf && in.configured && in.syscalls == NULL && in.functions == NULL) {
        r = trjitt_lazy_prepare_config(
            in.bytes, in.entry_pc, in.sbpf_ver,
            in.cfg.text_vaddr, in.cfg.max_call_depth, in.cfg.stack_frame_size,
            !!in.cfg.enable_stack_frame_gaps);
    } else if (!in.elf && (in.syscalls != NULL || in.functions != NULL)) {
        lean_object *sys_ba = in.syscalls ? in.syscalls : lean_alloc_sarray(1, 0, 0);
        lean_object *fn_ba  = in.functions ? in.functions : lean_alloc_sarray(1, 0, 0);
        r = trjitt_lazy_prepare_host(
            in.bytes, in.entry_pc, in.sbpf_ver,
            in.cfg.text_vaddr, in.cfg.max_call_depth, in.cfg.stack_frame_size,
            !!in.cfg.enable_stack_frame_gaps, sys_ba, fn_ba);
    } else {
        r = trjitt_lazy_prepare(in.bytes, (uint8_t)in.elf, in.entry_pc, in.sbpf_ver);
    }
    lean_object *m = lean_ctor_get(r, 0);
    int64_t rc = (int64_t)lean_unbox_uint64(lean_array_get_core(m, 0));
    if (rc) {
        lean_dec_ref(r);
        return rc;
    }
    size_t slots = lean_unbox_uint64(lean_array_get_core(m, 4));
    CabiCodeObj *obj = calloc(1, sizeof(*obj));
    CabiGen *gen     = calloc(1, sizeof(*gen));
    CabiLazy *p      = calloc(1, sizeof(*p));
    LazyPage **pages = calloc((slots + 255) / 256, sizeof(*pages));
    lean_object *payload = lean_ctor_get(r, 1);
    lean_object *ro = lean_ctor_get(payload, 1);
    if (!p || !obj || !gen || !pages ||
        !trjitt_wx_ptr_below_la48(lean_sarray_cptr(ro), lean_sarray_size(ro)) ||
        pthread_mutex_init(&p->lock, NULL)) {
        free(obj);
        free(gen);
        free(p);
        free(pages);
        lean_dec_ref(r);
        return -10;
    }
    if (meta) {
        meta->version = (uint32_t)lean_unbox_uint64(lean_array_get_core(m, 1));
        meta->entry_pc = lean_unbox_uint64(lean_array_get_core(m, 2));
        meta->rodata_vaddr = lean_unbox_uint64(lean_array_get_core(m, 3));
    }
    p->pages = pages;
    p->slots = slots;
    p->page_size = trjitt_wx_page_size();
    size_t mask_size = (slots + 7) / 8;
    (void)pthread_once(&g_lazy_reserve_once, lazy_reserve_init);
    p->published = lean_alloc_sarray(1, mask_size, mask_size);
    memset(lean_sarray_cptr(p->published), 0, mask_size);
    lean_mark_mt(p->published);
    p->ir = lean_ctor_get(payload, 0);
    p->ro = ro;
    lean_inc_ref(p->ir);
    lean_inc_ref(ro);
    lean_mark_mt(p->ir);
    lean_mark_mt(ro);

    /* `obj->ro_owner` retains `ro` independently of `p->ro` so `rodata_buf` stays live
     * after a `Tiered` handle promotes past `Lazy` and `lazy_destroy(p)` runs! */
    lean_inc_ref(ro);
    obj->ro_owner   = ro;
    obj->rodata_buf = lean_sarray_cptr(ro);
    obj->rodata_len = lean_sarray_size(ro);
    cabi_set_frame_need(obj, (uint32_t)lean_unbox_uint64(lean_array_get_core(m, 5)),
                        (!in.elf && (in.configured || in.syscalls)) ? &in.cfg : NULL);
    __atomic_store_n(&obj->refcnt, 1U, __ATOMIC_RELAXED);

    gen->kind     = compact ? CABI_GEN_COMPACT : CABI_GEN_LAZY;
    gen->is_final = is_final;
    gen->lazy     = p;
    gen->owner    = obj;
    obj->active_gen = gen;

    lean_dec_ref(r);
    *out = obj;
    return 0;
}

static int64_t cabi_attach_tier(CabiCodeObj *obj, CabiInput saved_in, uint32_t init_state) {
    CabiTier *tier = cabi_tier_create(saved_in, init_state, 0U);
    if (!tier) {
        cabi_drop_input_ptr(&saved_in);
        return -10;
    }
    obj->active_gen->all_next = NULL;
    tier->all_gens = obj->active_gen;
    obj->tier = tier;
    return 0;
}

static int64_t cabi_compile_workers(CabiInput in, uint32_t mode, uint32_t workers,
                                    CabiCodeObj **out, CabiElfMeta *meta) {
    if ((mode == LEAN_SVM_MODE_ON_THE_FLY || mode == LEAN_SVM_MODE_COMPACT) &&
        in.arch == TRJITT_ARCH_X86_64) {
        uint8_t compact = (mode == LEAN_SVM_MODE_COMPACT) ? 1U : 0U;
        int64_t status = lazy_prepare(in, compact, /*is_final=*/1U, out, meta);
        if (!status && compact && !start_runtime((*out)->active_gen->lazy, 1, workers)) {
            cabi_code_obj_release(*out);
            *out = NULL;
            return -10;
        }
        return status;
    }

    if (mode == LEAN_SVM_MODE_TIERED) {
        CabiInput saved = cabi_retain_input(&in);
        if (in.arch == TRJITT_ARCH_X86_64) {
            /* Stage 0 on x86-64: < 2 ms zero-lift Lazy admission, 0 upfront native code bytes! */
            int64_t rc = lazy_prepare(in, /*compact=*/0U, /*is_final=*/0U, out, meta);
            if (rc != 0) {
                cabi_drop_input_ptr(&saved);
                return rc;
            }
            if (cabi_attach_tier(*out, saved, PROMO_LAZY_IDLE) != 0) {
                cabi_code_obj_release(*out);
                *out = NULL;
                return -10;
            }
            return 0;
        }
        /* ARM64 fallback initial stage: Quick -> async background Full. */
        int64_t rc = cabi_compile_eager_obj(in, /*quick=*/1U, /*is_final=*/0U, workers, out, meta);
        if (rc != 0) {
            cabi_drop_input_ptr(&saved);
            return rc;
        }
        if (cabi_attach_tier(*out, saved, PROMO_QUICK_IDLE) != 0) {
            cabi_code_obj_release(*out);
            *out = NULL;
            return -10;
        }
        return 0;
    }

    uint8_t quick = (mode == LEAN_SVM_MODE_QUICK) ? 1U : 0U;
    return cabi_compile_eager_obj(in, quick, /*is_final=*/1U, workers, out, meta);
}

static int64_t cabi_compile(CabiInput in, uint32_t mode, CabiCodeObj **out, CabiElfMeta *meta) {
    return cabi_compile_workers(in, mode, cabi_effective_workers(), out, meta);
}

static int64_t cabi_invoke(CabiCodeObj *obj, TrjittNativeCtx *ctx) {
    /* Zero-RMW, zero-lock fast path once terminal generation (`Full`, or standalone
     * `Quick` / `Lazy` / `Compact`) is active: 1 atomic acquire load + direct call! */
    CabiGen *fast = __atomic_load_n(&obj->active_gen, __ATOMIC_ACQUIRE);
    if (__builtin_expect(fast != NULL && fast->is_final, 1)) {
        if (__builtin_expect(fast->fn != NULL, 1)) {
            fast->fn(ctx);
            return (int64_t)ctx->exit_code;
        }
        return lazy_run(fast->lazy, ctx);
    }

    /* Non-blocking background promotion heat check (never blocks, drops hint if ring full). */
    CabiTier *tier = obj->tier;
    if (tier != NULL) {
        uint32_t limit = tier->tier2_calls;
        uint32_t c = __atomic_load_n(&tier->call_count, __ATOMIC_RELAXED);
        uint32_t calls = (c < limit)
            ? __atomic_add_fetch(&tier->call_count, 1U, __ATOMIC_SEQ_CST)
            : c;
        uint32_t pstate = __atomic_load_n(&tier->promo_state, __ATOMIC_SEQ_CST);
        if (pstate == PROMO_LAZY_IDLE && calls >= tier->tier1_calls) {
            uint32_t exp = PROMO_LAZY_IDLE;
            if (__atomic_compare_exchange_n(&tier->promo_state, &exp, PROMO_QUICK_QUEUED, 0,
                                            __ATOMIC_ACQ_REL, __ATOMIC_RELAXED)) {
                if (!cabi_bg_try_enqueue(obj, BG_JOB_QUICK)) {
                    __atomic_fetch_add(&g_stat_bg_queue_drops, 1ULL, __ATOMIC_RELAXED);
                    __atomic_store_n(&tier->promo_state, PROMO_LAZY_IDLE, __ATOMIC_RELEASE);
                }
            }
        } else if (pstate == PROMO_QUICK_IDLE && calls >= tier->tier2_calls) {
            uint32_t exp = PROMO_QUICK_IDLE;
            if (__atomic_compare_exchange_n(&tier->promo_state, &exp, PROMO_FULL_QUEUED, 0,
                                            __ATOMIC_ACQ_REL, __ATOMIC_RELAXED)) {
                if (!cabi_bg_try_enqueue(obj, BG_JOB_FULL)) {
                    __atomic_fetch_add(&g_stat_bg_queue_drops, 1ULL, __ATOMIC_RELAXED);
                    __atomic_store_n(&tier->promo_state, PROMO_QUICK_IDLE, __ATOMIC_RELEASE);
                }
            }
        }
    }

    CabiGen *gen = cabi_gen_acquire(obj);
    if (__builtin_expect(gen == NULL, 0)) {
        if (tier != NULL) {
            int64_t err = __atomic_load_n(&tier->async_err, __ATOMIC_ACQUIRE);
            if (err < 0) return err;
            cabi_nudge_async_enqueue(obj, tier);
        }
        return TRJITT_HOST_NOT_READY;
    }

    int64_t rc;
    if (gen->fn != NULL) {
        gen->fn(ctx);
        rc = (int64_t)ctx->exit_code;
    } else {
        rc = lazy_run(gen->lazy, ctx);
    }
    cabi_gen_release(gen);
    return rc;
}

static int64_t cabi_compile_elf_to_obj_workers(
    const uint8_t *elf, uint64_t elf_len, uint32_t arch, uint32_t mode, uint32_t workers,
    CabiCodeObj **out_obj, uint32_t *out_ver, uint64_t *out_entry_pc, uint64_t *out_rodata_vaddr
) {
    if (!cabi_ensure_lean_thread()) return -10;
    CabiElfMeta meta;
    CabiInput in = { .bytes = trjitt_mk_lean_byte_array(elf, (size_t)elf_len), .arch = arch, .elf = 1 };
    int64_t rc = cabi_compile_workers(in, mode, workers, out_obj, &meta);
    if (rc) return rc;
    *out_ver = meta.version;
    *out_entry_pc = meta.entry_pc;
    *out_rodata_vaddr = meta.rodata_vaddr;
    return 0;
}

static int64_t cabi_compile_elf_to_obj(
    const uint8_t *elf, uint64_t elf_len, uint32_t arch, uint32_t mode,
    CabiCodeObj **out_obj, uint32_t *out_ver, uint64_t *out_entry_pc, uint64_t *out_rodata_vaddr
) {
    return cabi_compile_elf_to_obj_workers(
        elf, elf_len, arch, mode, cabi_effective_workers(),
        out_obj, out_ver, out_entry_pc, out_rodata_vaddr
    );
}

/* ============================================================================
 * Exports 1..6: Core Verified JIT & Verifier C ABI
 * ============================================================================ */

TRJITT_CABI_API uint64_t lean_svm_jit_abi_version(void) {
    if (!cabi_ensure_lean_thread()) {
        return 0x000100000000000FULL;
    }
    return trjitt_cabi_abi_version(0U);
}

TRJITT_CABI_API int64_t lean_svm_jit_parse_elf(
    const uint8_t *elf,
    uint64_t elf_len,
    LeanSvmElfInfo *out_info
) {
    if (out_info != NULL) {
        memset(out_info, 0, sizeof(*out_info));
    }
    if (elf == NULL || out_info == NULL || elf_len < 64ULL) {
        return -1;
    }
    if (!cabi_ensure_lean_thread()) return -10;

    lean_object *elf_ba = trjitt_mk_lean_byte_array(elf, (size_t)elf_len);
    lean_object *arr = trjitt_cabi_parse_elf(elf_ba); /* consumes elf_ba */

    if (lean_array_size(arr) < 9U) {
        lean_dec_ref(arr);
        return -3;
    }
    int64_t status = (int64_t)lean_unbox_uint64(lean_array_get_core(arr, 0));
    if (status == 0) {
        out_info->sbpf_version = lean_unbox_uint64(lean_array_get_core(arr, 1));
        out_info->text_off     = lean_unbox_uint64(lean_array_get_core(arr, 2));
        out_info->text_len     = lean_unbox_uint64(lean_array_get_core(arr, 3));
        out_info->rodata_off   = lean_unbox_uint64(lean_array_get_core(arr, 4));
        out_info->rodata_len   = lean_unbox_uint64(lean_array_get_core(arr, 5));
        out_info->entry_pc     = lean_unbox_uint64(lean_array_get_core(arr, 6));
        out_info->text_vaddr   = lean_unbox_uint64(lean_array_get_core(arr, 7));
        out_info->rodata_vaddr = lean_unbox_uint64(lean_array_get_core(arr, 8));
    }
    lean_dec_ref(arr);
    return status;
}

TRJITT_CABI_API int64_t lean_svm_jit_verify_sbpf(
    const uint8_t *code,
    uint64_t code_len,
    uint32_t sbpf_ver
) {
    if (code == NULL || code_len == 0ULL || (code_len & 7ULL) != 0ULL || sbpf_ver > 3U) {
        return -1;
    }
    if (!cabi_ensure_lean_thread()) return -10;

    lean_object *code_ba = trjitt_mk_lean_byte_array(code, (size_t)code_len);
    uint64_t rc_bits = trjitt_cabi_verify_sbpf(code_ba, sbpf_ver); /* consumes code_ba */
    return (int64_t)rc_bits;
}

TRJITT_CABI_API int64_t lean_svm_jit_compile_block(
    const uint8_t *code,
    uint64_t code_len,
    uint64_t start_pc,
    uint32_t sbpf_ver,
    uint8_t *out_buf,
    uint64_t out_cap
) {
    if (code == NULL || out_buf == NULL || code_len == 0ULL ||
        (code_len & 7ULL) != 0ULL || sbpf_ver > 3U || start_pc >= (code_len / 8ULL)) {
        return -1;
    }
    uint32_t arch = trjitt_wx_host_arch();
    if (arch == TRJITT_ARCH_UNKNOWN) return -1;
    if (!cabi_ensure_lean_thread()) return -10;

    lean_object *code_ba = trjitt_mk_lean_byte_array(code, (size_t)code_len);
    lean_object *pair = trjitt_cabi_compile_code_preset_workers(
        cabi_effective_workers(), cabi_default_mode() != LEAN_SVM_MODE_FULL,
        code_ba, start_pc, sbpf_ver, arch);

    /* Propagate exact negative verifier / compilation status codes (-2..-8) faithfully. */
    int64_t status = (int64_t)lean_unbox_uint64(lean_ctor_get(pair, 0));
    if (status != 0) {
        lean_dec_ref(pair);
        return status;
    }
    lean_object *native_ba = lean_ctor_get(pair, 1);
    size_t n_len = lean_sarray_size(native_ba);
    if (n_len == 0) {
        lean_dec_ref(pair);
        return -8;
    }
    if ((uint64_t)n_len > out_cap) {
        lean_dec_ref(pair);
        return -2;
    }
    memcpy(out_buf, lean_sarray_cptr(native_ba), n_len);
    lean_dec_ref(pair);
    return (int64_t)n_len;
}

/* Keep a copy of the bytes `obj` was compiled from, for later lookups to compare with. */
static int cabi_set_cache_key(CabiCodeObj *obj, const uint8_t *bytes, uint64_t len) {
    obj->cache_key = (uint8_t *)malloc((size_t)len);
    if (obj->cache_key == NULL) return 0;
    memcpy(obj->cache_key, bytes, (size_t)len);
    return 1;
}

TRJITT_CABI_API int64_t lean_svm_jit_exec_native(
    const uint8_t *code,
    uint64_t code_len,
    uint32_t sbpf_ver,
    uint32_t mode,
    LeanSvmJitContext *ctx
) {
    if (mode == LEAN_SVM_MODE_EAGER) mode = cabi_default_mode();
    if (mode > LEAN_SVM_MODE_COMPACT) return -1;
    if (code == NULL || ctx == NULL || code_len == 0ULL ||
        (code_len & 7ULL) != 0ULL || sbpf_ver > 3U) {
        return -1;
    }
    uint32_t arch = trjitt_wx_host_arch();
    if (arch == TRJITT_ARCH_UNKNOWN) return -10;

    uint64_t entry_pc = ctx->next_pc;
    uint64_t rodata_vaddr = (sbpf_ver == 3U) ? 0ULL : LEAN_SVM_MM_RODATA_START;

    uint64_t h1 = 0, h2 = 0;
    cabi_hash128(code, (size_t)code_len, &h1, &h2);
    /* Spread multiple entry points of the same text across the table. */
    h1 ^= entry_pc ^ sbpf_ver;
    h1 ^= cabi_mix64(mode); /* independent quick, full and tiered cache entries */

    /* Fast path: concurrent cache lookup under a read lock (ZERO mutex serialization across threads!). */
    pthread_rwlock_rdlock(&g_cabi_rwlock);
    const CabiCacheEntry *hit = cabi_cache_find(&g_code_cache, h1, h2, code, code_len, mode, 1, entry_pc, sbpf_ver);
    CabiCodeObj *obj = NULL;
    if (hit != NULL) {
        obj = hit->obj;
        cabi_code_obj_retain(obj);
    }
    pthread_rwlock_unlock(&g_cabi_rwlock);
    if (obj != NULL) {
        int64_t rc = cabi_exec_fn(obj, rodata_vaddr, ctx);
        cabi_code_obj_release(obj);
        return rc;
    }

    /* Cold path: verify + optimize + compile in Lean, map dedicated W^X pages, insert in cache. */
    if (!cabi_ensure_lean_thread()) return -10;

    CabiInput in = { .bytes = trjitt_mk_lean_byte_array(code, (size_t)code_len),
                     .entry_pc = entry_pc, .sbpf_ver = sbpf_ver, .arch = arch };
    CabiCodeObj *fresh = NULL;
    int64_t status = cabi_compile(in, mode, &fresh, NULL);
    if (status) return status;
    if (!cabi_set_cache_key(fresh, code, code_len)) {
        cabi_code_obj_release(fresh);
        return -10;
    }

    pthread_rwlock_wrlock(&g_cabi_rwlock);
    const CabiCacheEntry *existing = cabi_cache_find(&g_code_cache, h1, h2, code, code_len, mode, 1, entry_pc, sbpf_ver);
    if (existing != NULL) {
        obj = existing->obj;
        cabi_code_obj_retain(obj);
        pthread_rwlock_unlock(&g_cabi_rwlock);
        cabi_code_obj_release(fresh);
    } else {
        obj = fresh; /* caller retains fresh's initial refcnt == 1 */
        cabi_code_obj_retain(obj);
        CabiCodeObj *victim = cabi_cache_insert(&g_code_cache, (CabiCacheEntry){
            .h1 = h1, .h2 = h2, .content = obj->cache_key, .len = code_len, .mode = mode, .entry_pc = entry_pc,
            .sbpf_ver = sbpf_ver, .rodata_vaddr = rodata_vaddr, .obj = obj
        });
        pthread_rwlock_unlock(&g_cabi_rwlock);
        if (victim) __atomic_store_n(&victim->abandoned, 1U, __ATOMIC_RELEASE);
        cabi_code_obj_release(victim);
    }

    int64_t rc = cabi_exec_fn(obj, rodata_vaddr, ctx);
    cabi_code_obj_release(obj);
    return rc;
}

TRJITT_CABI_API int64_t lean_svm_jit_run_elf(
    const uint8_t *elf,
    uint64_t elf_len,
    uint32_t mode,
    LeanSvmJitContext *ctx
) {
    if (mode == LEAN_SVM_MODE_EAGER) mode = cabi_default_mode();
    if (mode > LEAN_SVM_MODE_COMPACT) return -1;
    if (elf == NULL || ctx == NULL || elf_len < 64ULL) {
        return -1;
    }
    uint32_t arch = trjitt_wx_host_arch();
    if (arch == TRJITT_ARCH_UNKNOWN) return -10;

    uint64_t h1 = 0, h2 = 0;
    cabi_hash128(elf, (size_t)elf_len, &h1, &h2);
    h1 ^= cabi_mix64(mode); /* independent quick, full and tiered cache entries */

    /* Fast path: concurrent cache lookup under a read lock -> sub-microsecond native execution! */
    pthread_rwlock_rdlock(&g_cabi_rwlock);
    const CabiCacheEntry *hit = cabi_cache_find(&g_elf_cache, h1, h2, elf, elf_len, mode, 0, 0, 0);
    CabiCodeObj *obj = NULL;
    uint64_t entry_pc_cached = 0;
    uint64_t ro_vaddr_cached = 0;
    if (hit != NULL) {
        obj             = hit->obj;
        entry_pc_cached = hit->entry_pc;
        ro_vaddr_cached = hit->rodata_vaddr;
        cabi_code_obj_retain(obj);
    }
    pthread_rwlock_unlock(&g_cabi_rwlock);
    if (obj != NULL) {
        ctx->rodata_ptr = (uint64_t)(uintptr_t)obj->rodata_buf;
        ctx->rodata_len = obj->rodata_len;
        ctx->next_pc    = entry_pc_cached;
        int64_t rc = cabi_exec_fn(obj, ro_vaddr_cached, ctx);
        cabi_code_obj_release(obj);
        return rc;
    }

    /* Cold path: parse + relocate + verify + optimize + compile via Lean `Trjitt.CAbiExports`. */
    CabiCodeObj *fresh = NULL;
    uint32_t sbpf_ver = 0;
    uint64_t entry_pc = 0;
    uint64_t rodata_vaddr = 0;
    int64_t status = cabi_compile_elf_to_obj(
        elf, elf_len, arch, mode, &fresh, &sbpf_ver, &entry_pc, &rodata_vaddr
    );
    if (status != 0) return status;
    if (!cabi_set_cache_key(fresh, elf, elf_len)) {
        cabi_code_obj_release(fresh);
        return -10;
    }

    pthread_rwlock_wrlock(&g_cabi_rwlock);
    const CabiCacheEntry *existing = cabi_cache_find(&g_elf_cache, h1, h2, elf, elf_len, mode, 0, 0, 0);
    if (existing != NULL) {
        obj             = existing->obj;
        entry_pc_cached = existing->entry_pc;
        ro_vaddr_cached = existing->rodata_vaddr;
        cabi_code_obj_retain(obj);
        pthread_rwlock_unlock(&g_cabi_rwlock);
        cabi_code_obj_release(fresh);
    } else {
        obj             = fresh; /* caller retains fresh's initial refcnt == 1 */
        entry_pc_cached = entry_pc;
        ro_vaddr_cached = rodata_vaddr;
        cabi_code_obj_retain(obj);
        CabiCodeObj *victim = cabi_cache_insert(&g_elf_cache, (CabiCacheEntry){
            .h1 = h1, .h2 = h2, .content = obj->cache_key, .len = elf_len, .mode = mode, .entry_pc = entry_pc,
            .sbpf_ver = sbpf_ver, .rodata_vaddr = rodata_vaddr, .obj = obj
        });
        pthread_rwlock_unlock(&g_cabi_rwlock);
        if (victim) __atomic_store_n(&victim->abandoned, 1U, __ATOMIC_RELEASE);
        cabi_code_obj_release(victim);
    }

    ctx->rodata_ptr = (uint64_t)(uintptr_t)obj->rodata_buf;
    ctx->rodata_len = obj->rodata_len;
    ctx->next_pc    = entry_pc_cached;
    int64_t rc = cabi_exec_fn(obj, ro_vaddr_cached, ctx);
    cabi_code_obj_release(obj);
    return rc;
}

/* ============================================================================
 * Compiled-Program Handle C ABI: zero-hash, lock-free O(1) warm execution
 * ============================================================================ */

struct LeanSvmCompiledProgram {
    CabiCodeObj *obj;
    uint32_t     sbpf_ver;
    uint64_t     entry_pc;
    uint64_t     rodata_vaddr;
    struct TrjittLive *live;    /* `trjitt_host_enable_kinds_program`, or NULL */
};

static int64_t cabi_make_program(CabiCodeObj *obj, CabiElfMeta meta, LeanSvmCompiledProgram **out_prog) {
    LeanSvmCompiledProgram *prog = (LeanSvmCompiledProgram *)calloc(1U, sizeof(*prog));
    if (prog == NULL) {
        cabi_code_obj_release(obj);
        return -10;
    }
    prog->obj          = obj;
    prog->sbpf_ver     = meta.version;
    prog->entry_pc     = meta.entry_pc;
    prog->rodata_vaddr = meta.rodata_vaddr;
    *out_prog = prog;
    return 0;
}

TRJITT_CABI_API int64_t lean_svm_jit_compile_program(
    const uint8_t *elf, uint64_t elf_len, LeanSvmCompiledProgram **out_prog
) {
    return lean_svm_jit_compile_program_with_mode(elf, elf_len, cabi_default_mode(), out_prog);
}

TRJITT_CABI_API int64_t lean_svm_jit_compile_program_with_mode(
    const uint8_t *elf,
    uint64_t elf_len,
    uint32_t mode,
    LeanSvmCompiledProgram **out_prog
) {
    if (out_prog != NULL) *out_prog = NULL;
    if (elf == NULL || out_prog == NULL || elf_len < 64ULL || mode > LEAN_SVM_MODE_COMPACT) {
        return -1;
    }
    uint32_t arch = trjitt_wx_host_arch();
    if (arch == TRJITT_ARCH_UNKNOWN) return -10;

    CabiCodeObj *obj = NULL;
    uint32_t sbpf_ver = 0;
    uint64_t entry_pc = 0;
    uint64_t rodata_vaddr = 0;
    int64_t status = cabi_compile_elf_to_obj(
        elf, elf_len, arch, mode, &obj, &sbpf_ver, &entry_pc, &rodata_vaddr
    );
    if (status != 0) return status;

    return cabi_make_program(obj, (CabiElfMeta){sbpf_ver, entry_pc, rodata_vaddr}, out_prog);
}

static int uses_dispatch(uint32_t mode, uint32_t arch) {
    if (arch != TRJITT_ARCH_X86_64) return 0;
    return mode == LEAN_SVM_MODE_ON_THE_FLY ||
           mode == LEAN_SVM_MODE_COMPACT ||
           mode == LEAN_SVM_MODE_TIERED;
}

static int cabi_valid_item(const LeanSvmJitBatchItem *item) {
    return item->elf && item->elf_len >= 64 && item->mode <= LEAN_SVM_MODE_COMPACT;
}

typedef struct {
    size_t   orig_idx;
    uint64_t elf_len;
} CabiWorkOrder;

static int cabi_cmp_work_desc(const void *a, const void *b) {
    const CabiWorkOrder *wa = (const CabiWorkOrder *)a;
    const CabiWorkOrder *wb = (const CabiWorkOrder *)b;
    if (wa->elf_len > wb->elf_len) return -1;
    if (wa->elf_len < wb->elf_len) return 1;
    if (wa->orig_idx < wb->orig_idx) return -1;
    if (wa->orig_idx > wb->orig_idx) return 1;
    return 0;
}

static int64_t cabi_compile_dispatch_program(
    const LeanSvmJitBatchItem *item,
    uint32_t arch,
    uint32_t inner_workers,
    LeanSvmCompiledProgram **out_prog
) {
    *out_prog = NULL;
    CabiCodeObj *obj = NULL;
    uint32_t sbpf_ver = 0;
    uint64_t entry_pc = 0;
    uint64_t rodata_vaddr = 0;
    int64_t st = cabi_compile_elf_to_obj_workers(
        item->elf, item->elf_len, arch, item->mode, inner_workers,
        &obj, &sbpf_ver, &entry_pc, &rodata_vaddr
    );
    if (st != 0) return st;
    return cabi_make_program(obj, (CabiElfMeta){sbpf_ver, entry_pc, rodata_vaddr}, out_prog);
}

typedef struct {
    const LeanSvmJitBatchItem *items;
    LeanSvmJitBatchResult     *results;
    const CabiWorkOrder       *order;
    size_t                     count;
    size_t                     next_idx;
    uint32_t                   arch;
    uint32_t                   inner_workers;
} CabiDispatchPool;

static void cabi_dispatch_worker_drain(CabiDispatchPool *pool) {
    for (;;) {
        size_t k = __atomic_fetch_add(&pool->next_idx, 1U, __ATOMIC_RELAXED);
        if (k >= pool->count) break;
        size_t idx = pool->order[k].orig_idx;
        pool->results[idx].status = cabi_compile_dispatch_program(
            &pool->items[idx], pool->arch, pool->inner_workers, &pool->results[idx].program
        );
    }
}

static void *cabi_dispatch_pthread_entry(void *arg) {
    cabi_attach_owned_worker_thread();
    cabi_dispatch_worker_drain((CabiDispatchPool *)arg);
    cabi_detach_owned_worker_thread();
    return NULL;
}

TRJITT_CABI_API int64_t lean_svm_jit_compile_batch_with_mode(
    const LeanSvmJitBatchItem *items, size_t count, LeanSvmJitBatchResult *results
) {
    if (!count) return 0;
    if (!items || !results || count > SIZE_MAX / sizeof(*items) ||
        count > SIZE_MAX / sizeof(*results)) return -1;
    uint32_t arch = trjitt_wx_host_arch();
    if (arch == TRJITT_ARCH_UNKNOWN || !cabi_ensure_lean_thread()) return -10;

    CabiWorkOrder *eager_order = calloc(count, sizeof(*eager_order));
    CabiWorkOrder *disp_order  = calloc(count, sizeof(*disp_order));
    if (!eager_order || !disp_order) {
        free(eager_order);
        free(disp_order);
        return -10;
    }

    size_t eager_count = 0;
    size_t disp_count  = 0;
    for (size_t i = 0; i < count; ++i) {
        const LeanSvmJitBatchItem *item = &items[i];
        results[i] = (LeanSvmJitBatchResult){ .status = -1, .program = NULL };
        if (!cabi_valid_item(item)) continue;
        if (uses_dispatch(item->mode, arch)) {
            disp_order[disp_count++] = (CabiWorkOrder){ .orig_idx = i, .elf_len = item->elf_len };
        } else {
            eager_order[eager_count++] = (CabiWorkOrder){ .orig_idx = i, .elf_len = item->elf_len };
        }
    }

    uint32_t eff_workers = cabi_effective_workers();

    if (eager_count > 1U && eff_workers > 1U) {
        qsort(eager_order, eager_count, sizeof(*eager_order), cabi_cmp_work_desc);
    }
    if (disp_count > 1U && eff_workers > 1U) {
        qsort(disp_order, disp_count, sizeof(*disp_order), cabi_cmp_work_desc);
    }

    if (eager_count > 0U) {
        lean_object *jobs = lean_alloc_array(eager_count, eager_count);
        for (size_t k = 0; k < eager_count; ++k) {
            size_t idx = eager_order[k].orig_idx;
            const LeanSvmJitBatchItem *item = &items[idx];
            int quick = item->mode == LEAN_SVM_MODE_QUICK || item->mode == LEAN_SVM_MODE_TIERED;
            lean_object *job = lean_alloc_ctor(0, 2, 0);
            lean_ctor_set(job, 0, trjitt_mk_lean_byte_array(item->elf, item->elf_len));
            lean_ctor_set(job, 1, lean_box(quick));
            lean_array_set_core(jobs, k, job);
        }

        lean_object *batch = trjitt_cabi_compile_batch_workers(jobs, arch, eff_workers);
        if (lean_array_size(batch) != eager_count) {
            lean_dec_ref(batch);
            free(eager_order);
            free(disp_order);
            return -10;
        }
        for (size_t k = 0; k < eager_count; ++k) {
            size_t idx = eager_order[k].orig_idx;
            const LeanSvmJitBatchItem *item = &items[idx];
            uint8_t quick = item->mode == LEAN_SVM_MODE_QUICK || item->mode == LEAN_SVM_MODE_TIERED;
            uint8_t is_final = (item->mode != LEAN_SVM_MODE_TIERED) ? 1U : 0U;
            lean_object *res = lean_array_get_core(batch, k);
            lean_inc_ref(res);
            CabiCodeObj *obj = NULL;
            CabiElfMeta meta;
            int64_t status = cabi_materialize_eager_obj(res, 1, quick, is_final, &obj, &meta);
            if (!status && item->mode == LEAN_SVM_MODE_TIERED) {
                lean_object *bytes = trjitt_mk_lean_byte_array(item->elf, item->elf_len);
                CabiInput saved = { .bytes = bytes, .arch = arch, .elf = 1 };
                if (cabi_attach_tier(obj, saved, PROMO_QUICK_IDLE) != 0) {
                    cabi_code_obj_release(obj);
                    status = -10;
                }
            }
            if (!status) status = cabi_make_program(obj, meta, &results[idx].program);
            results[idx].status = status;
        }
        lean_dec_ref(batch);
    }

    if (disp_count > 0U) {
        size_t n_threads = (disp_count < (size_t)eff_workers) ? disp_count : (size_t)eff_workers;
        if (n_threads <= 1U) {
            for (size_t k = 0; k < disp_count; ++k) {
                size_t idx = disp_order[k].orig_idx;
                results[idx].status = cabi_compile_dispatch_program(
                    &items[idx], arch, eff_workers, &results[idx].program
                );
            }
        } else {
            uint32_t inner_workers = (uint32_t)((size_t)eff_workers / n_threads);
            if (inner_workers < 1U) inner_workers = 1U;
            CabiDispatchPool pool = {
                .items         = items,
                .results       = results,
                .order         = disp_order,
                .count         = disp_count,
                .next_idx      = 0U,
                .arch          = arch,
                .inner_workers = inner_workers,
            };
            pthread_t tids[64];
            size_t extra = n_threads - 1U;
            if (extra > 64U) extra = 64U;
            size_t spawned = 0;
            for (size_t t = 0; t < extra; ++t) {
                if (pthread_create(&tids[spawned], NULL, cabi_dispatch_pthread_entry, &pool) == 0) {
                    ++spawned;
                } else {
                    break;
                }
            }
            cabi_dispatch_worker_drain(&pool);
            for (size_t t = 0; t < spawned; ++t) {
                pthread_join(tids[t], NULL);
            }
        }
    }

    free(eager_order);
    free(disp_order);
    return 0;
}

/* Borrow an immutable contiguous slice for contiguous generations (`Quick`/`Full`),
 * or NULL (len=0) for discontiguous `Lazy`/`Compact` or pending `Async` handles.
 * Non-final contiguous generations (`Quick` before `Full`) lazily snapshot into a
 * non-executable buffer so `Quick`'s RX pages can still be `munmap`ped immediately
 * on promotion without invalidating a caller's borrowed pointer. */
static const uint8_t *borrow_code(CabiCodeObj *obj, uint64_t *len, int latch_host_pair) {
    if (len) *len = 0;
    if (!obj) return NULL;

    CabiTier *tier = obj->tier;
    if (tier && latch_host_pair) {
        pthread_mutex_lock(&tier->meta_lock);
        if (tier->host_snap_ptr != NULL) {
            const uint8_t *p = tier->host_snap_ptr;
            if (len) *len = tier->host_snap_len;
            pthread_mutex_unlock(&tier->meta_lock);
            return p;
        }
        pthread_mutex_unlock(&tier->meta_lock);
    }

    CabiGen *gen = cabi_gen_acquire(obj);
    if (!gen) return NULL;
    if (gen->lazy != NULL || gen->map_base == NULL || gen->code_len == 0U) {
        cabi_gen_release(gen);
        return NULL;
    }

    const uint8_t *res_ptr = NULL;
    uint64_t res_len = (uint64_t)gen->code_len;
    if (gen->is_final) {
        res_ptr = (const uint8_t *)gen->map_base;
    } else if (tier != NULL) {
        pthread_mutex_lock(&tier->meta_lock);
        if (!gen->borrowed_snap) {
            gen->borrowed_snap = (uint8_t *)malloc(gen->code_len);
            if (gen->borrowed_snap) {
                memcpy(gen->borrowed_snap, gen->map_base, gen->code_len);
            }
        }
        res_ptr = gen->borrowed_snap;
        if (!res_ptr) res_len = 0ULL;
        pthread_mutex_unlock(&tier->meta_lock);
    } else {
        res_ptr = (const uint8_t *)gen->map_base;
    }

    if (tier && latch_host_pair && res_ptr != NULL) {
        pthread_mutex_lock(&tier->meta_lock);
        if (tier->host_snap_ptr == NULL) {
            tier->host_snap_ptr = res_ptr;
            tier->host_snap_len = res_len;
        } else {
            res_ptr = tier->host_snap_ptr;
            res_len = tier->host_snap_len;
        }
        pthread_mutex_unlock(&tier->meta_lock);
    }

    cabi_gen_release(gen);
    if (len) *len = res_len;
    return res_ptr;
}

static uint64_t cabi_live_code_len(CabiCodeObj *obj) {
    if (!obj) return 0ULL;
    CabiGen *gen = cabi_gen_acquire(obj);
    if (!gen) return 0ULL;
    uint64_t n = (gen->lazy != NULL)
        ? (uint64_t)__atomic_load_n(&gen->lazy->active, __ATOMIC_ACQUIRE)
        : (uint64_t)gen->code_len;
    cabi_gen_release(gen);
    return n;
}

TRJITT_CABI_API const uint8_t *lean_svm_jit_program_code(
    const LeanSvmCompiledProgram *prog, uint64_t *len
) {
    return borrow_code(prog ? prog->obj : NULL, len, 0);
}

TRJITT_CABI_API uint64_t lean_svm_jit_program_code_len(const LeanSvmCompiledProgram *prog) {
    return cabi_live_code_len(prog ? prog->obj : NULL);
}

TRJITT_CABI_API int32_t lean_svm_jit_program_active_mode(const LeanSvmCompiledProgram *prog) {
    if (!prog || !prog->obj) return -1;
    CabiGen *gen = __atomic_load_n(&prog->obj->active_gen, __ATOMIC_ACQUIRE);
    if (!gen) return -1;
    switch (gen->kind) {
        case CABI_GEN_LAZY:    return (int32_t)LEAN_SVM_MODE_ON_THE_FLY;
        case CABI_GEN_COMPACT: return (int32_t)LEAN_SVM_MODE_COMPACT;
        case CABI_GEN_QUICK:   return (int32_t)LEAN_SVM_MODE_QUICK;
        case CABI_GEN_FULL:    return (int32_t)LEAN_SVM_MODE_FULL;
        default:               return -1;
    }
}

TRJITT_CABI_API void lean_svm_jit_flush_promotions(void) {
    cabi_flush_promotions_impl();
}

TRJITT_CABI_API int64_t lean_svm_jit_exec_program(
    const LeanSvmCompiledProgram *prog,
    LeanSvmJitContext *ctx
) {
    if (prog == NULL || prog->obj == NULL || ctx == NULL) {
        return -1;
    }
    ctx->rodata_ptr = (uint64_t)(uintptr_t)prog->obj->rodata_buf;
    ctx->rodata_len = prog->obj->rodata_len;
    ctx->next_pc    = prog->entry_pc;
    return cabi_exec_fn(prog->obj, prog->rodata_vaddr, ctx);
}

TRJITT_CABI_API void lean_svm_jit_free_program(LeanSvmCompiledProgram *prog) {
    if (prog == NULL) return;
    trjitt_host_disable_kinds_program(prog);
    if (prog->obj) __atomic_store_n(&prog->obj->abandoned, 1U, __ATOMIC_RELEASE);
    cabi_code_obj_release(prog->obj);
    free(prog);
}

/* ============================================================================
 * Exports 7..10: Drop-in `mmap`-backed LiteSVM Runtime C ABI
 *
 * Full 64-frame Agave stack backing (`256 KiB` for v1..v3; `512 KiB` when v0
 * 4 KiB frame guard gaps apply) and version-aware `r10` initialization so:
 * - Call depths 1..64 never fault on stack overflow;
 * - v1..v2 (`manualStackFrameBump`) start `r10` at top-of-stack (`+ stack_len`)
 *   so dynamic `add64 r10, -frameSize` (> 4096 B frames included) never underflows!
 * ============================================================================ */

#define LITESVM_STACK_OFF      0x01000ULL
#define LITESVM_STACK_LEN_64   0x40000ULL /* 256 KiB = 64 * 4 KiB frames (v1..v3) */
#define LITESVM_STACK_LEN_V0   0x80000ULL /* 512 KiB = 64 * 8 KiB gapped frames (v0) */
#define LITESVM_STACK_CAP      LITESVM_STACK_LEN_V0
#define LITESVM_HEAP_OFF       (LITESVM_STACK_OFF + LITESVM_STACK_CAP) /* 0x81000 */
#define LITESVM_HEAP_LEN       0x08000ULL /* 32 KiB */
#define LITESVM_INPUT_OFF      (LITESVM_HEAP_OFF + LITESVM_HEAP_LEN)   /* 0x89000 */
#define LITESVM_INPUT_LEN      0x10000ULL /* 64 KiB */
#define LITESVM_MMAP_SIZE      (LITESVM_INPUT_OFF + LITESVM_INPUT_LEN) /* 0x99000 */

struct LiteSvmInstance {
    LeanSvmJitContext ctx; /* offset 0: `litesvm_context(vm) == (LeanSvmJitContext *)vm` */
};

_Static_assert(offsetof(struct LiteSvmInstance, ctx) == 0, "LiteSvmInstance.ctx at offset 0");
_Static_assert(sizeof(struct LiteSvmInstance) <= LITESVM_STACK_OFF, "ctx fits in first page");

TRJITT_CABI_API LiteSvmInstance *litesvm_new(void) {
    void *mem = mmap(NULL, (size_t)LITESVM_MMAP_SIZE, PROT_READ | PROT_WRITE,
                     MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (mem == MAP_FAILED) return NULL;
    if (!trjitt_wx_ptr_below_la48(mem, (size_t)LITESVM_MMAP_SIZE)) {
        munmap(mem, (size_t)LITESVM_MMAP_SIZE);
        return NULL;
    }
    uint8_t *base = (uint8_t *)mem;
    LiteSvmInstance *vm = (LiteSvmInstance *)mem;
    memset(&vm->ctx, 0, sizeof(vm->ctx));
    vm->ctx.stack_ptr    = (uint64_t)(uintptr_t)(base + LITESVM_STACK_OFF);
    vm->ctx.stack_len    = LITESVM_STACK_LEN_64;
    vm->ctx.heap_ptr     = (uint64_t)(uintptr_t)(base + LITESVM_HEAP_OFF);
    vm->ctx.heap_len     = LITESVM_HEAP_LEN;
    vm->ctx.input_ptr    = (uint64_t)(uintptr_t)(base + LITESVM_INPUT_OFF);
    vm->ctx.input_len    = LITESVM_INPUT_LEN;
    vm->ctx.regs[1]      = LEAN_SVM_MM_INPUT_START;
    vm->ctx.regs[10]     = LEAN_SVM_MM_STACK_START + 4096ULL;
    vm->ctx.cu_remaining = 200000ULL;
    return vm;
}

TRJITT_CABI_API int64_t litesvm_free(LiteSvmInstance *vm) {
    if (vm == NULL) return 0;
    return (munmap((void *)vm, (size_t)LITESVM_MMAP_SIZE) == 0) ? 0 : -1;
}

TRJITT_CABI_API LeanSvmJitContext *litesvm_context(LiteSvmInstance *vm) {
    return vm ? &vm->ctx : NULL;
}

TRJITT_CABI_API int64_t litesvm_execute_elf(
    LiteSvmInstance *vm,
    const uint8_t *elf,
    uint64_t elf_len,
    uint64_t cu_limit,
    uint64_t *out_r0
) {
    if (vm == NULL || elf == NULL) return -1;

    /* Inspect ELF64 `e_flags` (offset 48) for version-accurate stack sizing and `r10`. */
    uint32_t sbpf_ver = 3U;
    if (elf_len >= 64ULL) {
        uint32_t ef = 0;
        memcpy(&ef, elf + 48, sizeof(ef));
        if (ef <= 3U) sbpf_ver = ef;
    }

    LeanSvmJitContext *ctx = &vm->ctx;
    uint64_t default_stack_ptr = (uint64_t)(uintptr_t)((uint8_t *)vm + LITESVM_STACK_OFF);
    if (ctx->stack_ptr == default_stack_ptr) {
        ctx->stack_len = (sbpf_ver == 0U) ? LITESVM_STACK_LEN_V0 : LITESVM_STACK_LEN_64;
    }

    uint64_t init_r10;
    if (sbpf_ver == 1U || sbpf_ver == 2U) {
        /* sBPF v1..v2 use `manualStackFrameBump` (downward `add64 r10, -frameSize`). */
        init_r10 = LEAN_SVM_MM_STACK_START + ctx->stack_len;
    } else {
        /* sBPF v0 & v3 use fixed 4 KiB frames starting at `MM_STACK_START + 4096`. */
        init_r10 = LEAN_SVM_MM_STACK_START + 4096ULL;
    }

    ctx->regs[0]      = 0ULL;
    ctx->regs[1]      = LEAN_SVM_MM_INPUT_START;
    ctx->regs[2]      = 0ULL;
    ctx->regs[3]      = 0ULL;
    ctx->regs[4]      = 0ULL;
    ctx->regs[5]      = 0ULL;
    ctx->regs[6]      = 0ULL;
    ctx->regs[7]      = 0ULL;
    ctx->regs[8]      = 0ULL;
    ctx->regs[9]      = 0ULL;
    ctx->regs[10]     = init_r10;
    ctx->cu_remaining = cu_limit;
    ctx->exit_code    = 0U;
    ctx->syscall_id   = 0U;
    ctx->next_pc      = 0ULL;
    ctx->call_depth   = 0ULL;

    int64_t rc = lean_svm_jit_run_elf(elf, elf_len, LEAN_SVM_MODE_EAGER, ctx);
    if (out_r0 != NULL) {
        *out_r0 = ctx->regs[0];
    }
    return rc;
}

/* ============================================================================
 * Host-embedding C ABI (`include/trjitt_host.h`): compile once, execute many times
 * against a host-owned `TrjittNativeCtx`. Each program owns one W^X mapping.
 * ============================================================================ */

struct TrjittHostProgram {
    CabiCodeObj *obj;
    lean_object *sem_prog;
    uint8_t      is_semantics;
    struct TrjittLive *live;    /* `trjitt_host_enable_kinds`, or NULL */
};

TRJITT_CABI_API uint64_t trjitt_host_ctx_size(void) {
    return (uint64_t)sizeof(TrjittNativeCtx);
}

static lean_obj_res cabi_mk_u32_le_byte_array(const uint32_t *vals, uint64_t count) {
    if (count == 0ULL) {
        return lean_alloc_sarray(1, 0, 0);
    }
    size_t nbytes = (size_t)count * 4U;
    lean_object *ba = lean_alloc_sarray(1, nbytes, nbytes);
    uint8_t *dst = lean_sarray_cptr(ba);
#if defined(__BYTE_ORDER__) && __BYTE_ORDER__ == __ORDER_BIG_ENDIAN__
    for (uint64_t i = 0ULL; i < count; i++) {
        uint32_t v = vals[i];
        dst[i * 4ULL + 0ULL] = (uint8_t)(v & 0xFFU);
        dst[i * 4ULL + 1ULL] = (uint8_t)((v >> 8) & 0xFFU);
        dst[i * 4ULL + 2ULL] = (uint8_t)((v >> 16) & 0xFFU);
        dst[i * 4ULL + 3ULL] = (uint8_t)((v >> 24) & 0xFFU);
    }
#else
    memcpy(dst, vals, nbytes);
#endif
    return ba;
}

static int64_t cabi_finish_sem_prepare(lean_object *pair, TrjittHostProgram **out) {
    int64_t status = (int64_t)lean_unbox_uint64(lean_ctor_get(pair, 0));
    if (status != 0) {
        lean_dec_ref(pair);
        return status;
    }
    lean_object *vprog = lean_ctor_get(pair, 1);
    lean_inc_ref(vprog);
    lean_dec_ref(pair);
    /* `TrjittHostProgram` may be shared concurrently across threads (`Send + Sync`). */
    lean_mark_mt(vprog);

    TrjittHostProgram *prog = (TrjittHostProgram *)malloc(sizeof(*prog));
    if (prog == NULL) {
        lean_dec_ref(vprog);
        return -10;
    }
    prog->obj          = NULL;
    prog->sem_prog     = vprog;
    prog->is_semantics = 1U;
    prog->live         = NULL;
    *out = prog;
    return 0;
}

/* Consumes the three byte arrays. */
static int64_t cabi_prepare_semantics(lean_object *code, uint64_t entry_pc, uint32_t sbpf_ver, const TrjittHostConfig *cfg,
                                      lean_object *syscalls, lean_object *functions, uint8_t resolved, TrjittHostProgram **out) {
    return cabi_finish_sem_prepare(trjitt_cabi_sem_prepare(
        code, entry_pc, sbpf_ver, cfg != NULL ? cfg->text_vaddr : TRJITT_HOST_DEFAULT_TEXT_VADDR,
        cfg != NULL ? cfg->max_call_depth : 64U, cfg != NULL && cfg->stack_frame_size != 0U ? cfg->stack_frame_size : 4096U,
        cfg != NULL && cfg->enable_stack_frame_gaps != 0U ? 1U : 0U, syscalls, functions, resolved), out);
}

/* The hint of `cfg`, or NULL if it has none. Only a hint, so an unusable one is no error. */
static const TrjittBlockOrder *cabi_order_of(const TrjittHostConfig *cfg) {
    const TrjittBlockOrder *o = cfg ? cfg->order : NULL;
    return o && o->starts && o->count && o->count <= UINT32_MAX / 4U ? o : NULL;
}

static lean_object *cabi_order_bytes(const TrjittHostConfig *cfg) {
    const TrjittBlockOrder *o = cabi_order_of(cfg);
    return o ? cabi_mk_u32_le_byte_array(o->starts, o->count) : NULL;
}

static int64_t cabi_finish_host_compile(CabiInput in, const TrjittHostConfig *cfg,
                                        TrjittHostProgram **out) {
    uint32_t mode = in.resumable ? (cfg && (cfg->flags & TRJITT_HOST_FLAG_QUICK) ? LEAN_SVM_MODE_QUICK : LEAN_SVM_MODE_FULL)
                                 : cabi_host_mode(cfg);
    if (mode == UINT32_MAX) {
        cabi_drop_input_ptr(&in);
        return -1;
    }
    CabiCodeObj *obj = NULL;
    int64_t rc = cabi_compile(in, mode, &obj, NULL);
    if (rc) return rc;
    TrjittHostProgram *prog = malloc(sizeof(*prog));
    if (!prog) {
        cabi_code_obj_release(obj);
        return -10;
    }
    *prog = (TrjittHostProgram){ .obj = obj };
    *out = prog;
    return 0;
}

static int64_t cabi_compile_host_async_impl(
    const uint8_t *code,
    uint64_t code_len,
    uint64_t entry_pc,
    uint32_t sbpf_ver,
    const TrjittHostConfig *cfg,
    const uint32_t *syscall_keys,
    uint64_t syscall_keys_count,
    const uint32_t *func_keys_and_pcs,
    uint64_t func_pairs_count,
    int has_registries,
    TrjittHostProgram **out
) {
    if (out != NULL) *out = NULL;
    if (code == NULL || out == NULL || code_len == 0ULL ||
        (code_len & 7ULL) != 0ULL || sbpf_ver > 3U || code_len > (uint64_t)SIZE_MAX) {
        return -1;
    }
    if (syscall_keys_count > 0ULL &&
        (syscall_keys == NULL || syscall_keys_count > (uint64_t)(SIZE_MAX / 4U))) {
        return -1;
    }
    if (func_pairs_count > 0ULL &&
        (func_keys_and_pcs == NULL || func_pairs_count > (uint64_t)(SIZE_MAX / 8U))) {
        return -1;
    }
    if (cfg != NULL && (cfg->flags & TRJITT_HOST_FLAG_EXEC_SEMANTICS) != 0U) {
        return -1;
    }
    uint32_t mode = cabi_host_mode(cfg);
    if (mode == UINT32_MAX ||
        (cfg != NULL && (cfg->flags & (TRJITT_HOST_FLAG_LAZY | TRJITT_HOST_FLAG_COMPACT)) != 0U)) {
        return -1;
    }
    uint32_t arch = trjitt_wx_host_arch();
    if (arch == TRJITT_ARCH_UNKNOWN) return -1;

    uint64_t text_vaddr = (cfg != NULL) ? cfg->text_vaddr
                                        : TRJITT_HOST_DEFAULT_TEXT_VADDR;
    uint32_t max_call_depth = (cfg != NULL) ? cfg->max_call_depth : 64U;
    uint32_t stack_frame_size = (cfg != NULL && cfg->stack_frame_size != 0U)
                                    ? cfg->stack_frame_size : 4096U;
    uint8_t  enable_gaps = (cfg != NULL && cfg->enable_stack_frame_gaps != 0U) ? 1U : 0U;

    CabiRawAsync *raw = (CabiRawAsync *)calloc(1, sizeof(*raw));
    if (!raw) return -10;
    raw->code = (uint8_t *)malloc((size_t)code_len);
    if (!raw->code) {
        cabi_free_raw_async(raw);
        return -10;
    }
    memcpy(raw->code, code, (size_t)code_len);
    raw->code_len = (size_t)code_len;

    if (has_registries) {
        size_t sys_bytes = (size_t)syscall_keys_count * 4U;
        size_t fn_bytes  = (size_t)func_pairs_count * 8U;
        raw->syscalls = (uint32_t *)malloc(sys_bytes > 0U ? sys_bytes : 4U);
        raw->functions = (uint32_t *)malloc(fn_bytes > 0U ? fn_bytes : 4U);
        if (!raw->syscalls || !raw->functions) {
            cabi_free_raw_async(raw);
            return -10;
        }
        if (sys_bytes > 0U) memcpy(raw->syscalls, syscall_keys, sys_bytes);
        if (fn_bytes > 0U) memcpy(raw->functions, func_keys_and_pcs, fn_bytes);
        raw->syscalls_count = syscall_keys_count;
        raw->func_u32_count = func_pairs_count * 2ULL;
    }
    const TrjittBlockOrder *order = cabi_order_of(cfg);
    if (order != NULL) {
        raw->order = (uint32_t *)malloc((size_t)order->count * 4U);
        if (!raw->order) {
            cabi_free_raw_async(raw);
            return -10;
        }
        memcpy(raw->order, order->starts, (size_t)order->count * 4U);
        raw->order_count = order->count;
    }

    raw->entry_pc   = entry_pc;
    raw->sbpf_ver   = sbpf_ver;
    raw->arch       = arch;
    raw->configured = (cfg != NULL) || has_registries;
    raw->cfg        = (TrjittHostConfig){
        .text_vaddr              = text_vaddr,
        .max_call_depth          = max_call_depth,
        .stack_frame_size        = stack_frame_size,
        .enable_stack_frame_gaps = enable_gaps,
    };

    uint8_t quick_only = ((cfg != NULL && (cfg->flags & TRJITT_HOST_FLAG_QUICK) != 0U) ||
                          (cfg == NULL && mode == LEAN_SVM_MODE_QUICK)) ? 1U : 0U;
    CabiTier *tier = cabi_tier_create((CabiInput){0}, PROMO_ASYNC_QUEUED, quick_only);
    CabiCodeObj *obj = (CabiCodeObj *)calloc(1, sizeof(*obj));
    TrjittHostProgram *prog = (TrjittHostProgram *)calloc(1, sizeof(*prog));
    if (!tier || !obj || !prog) {
        cabi_free_raw_async(raw);
        if (tier) {
            pthread_mutex_destroy(&tier->meta_lock);
            free(tier);
        }
        free(obj);
        free(prog);
        return -10;
    }
    tier->raw_async = raw;
    obj->tier       = tier;
    __atomic_store_n(&obj->refcnt, 1U, __ATOMIC_RELAXED);
    prog->obj       = obj;

    if (!cabi_bg_try_enqueue(obj, BG_JOB_QUICK)) {
        __atomic_fetch_add(&g_stat_bg_queue_drops, 1ULL, __ATOMIC_RELAXED);
        __atomic_store_n(&tier->promo_state, PROMO_ASYNC_UNQUEUED, __ATOMIC_RELEASE);
    }

    *out = prog;
    return 0;
}

TRJITT_CABI_API int64_t trjitt_host_compile_async(
    const uint8_t *code,
    uint64_t code_len,
    uint64_t entry_pc,
    uint32_t sbpf_ver,
    const TrjittHostConfig *cfg,
    TrjittHostProgram **out
) {
    return cabi_compile_host_async_impl(
        code, code_len, entry_pc, sbpf_ver, cfg, NULL, 0ULL, NULL, 0ULL, 0, out
    );
}

TRJITT_CABI_API int64_t trjitt_host_compile_with_registries_async(
    const uint8_t *code,
    uint64_t code_len,
    uint64_t entry_pc,
    uint32_t sbpf_ver,
    const TrjittHostConfig *cfg,
    const uint32_t *syscall_keys,
    uint64_t syscall_keys_count,
    const uint32_t *func_keys_and_pcs,
    uint64_t func_pairs_count,
    TrjittHostProgram **out
) {
    return cabi_compile_host_async_impl(
        code, code_len, entry_pc, sbpf_ver, cfg,
        syscall_keys, syscall_keys_count, func_keys_and_pcs, func_pairs_count, 1, out
    );
}

TRJITT_CABI_API int64_t trjitt_host_compile_with_config(
    const uint8_t *code,
    uint64_t code_len,
    uint64_t entry_pc,
    uint32_t sbpf_ver,
    const TrjittHostConfig *cfg,
    TrjittHostProgram **out
) {
    if (cfg != NULL && (cfg->flags & TRJITT_HOST_FLAG_EXEC_SEMANTICS) != 0U) {
        if ((cfg->flags & ~TRJITT_HOST_FLAG_EXEC_SEMANTICS) != 0U) {
            if (out != NULL) *out = NULL;
            return -1;
        }
        if (out != NULL) *out = NULL;
        if (code == NULL || out == NULL || code_len == 0ULL ||
            (code_len & 7ULL) != 0ULL || sbpf_ver > 3U) {
            return -1;
        }
        if (!cabi_ensure_lean_thread()) return -10;
        /* The calls in this text are resolved, as for the native compilers. */
        return cabi_prepare_semantics(trjitt_mk_lean_byte_array(code, (size_t)code_len), entry_pc, sbpf_ver, cfg,
                                      lean_alloc_sarray(1, 0, 0), lean_alloc_sarray(1, 0, 0), 1U, out);
    }
    if (cfg != NULL && (cfg->flags & TRJITT_HOST_FLAG_ASYNC) != 0U) {
        return cabi_compile_host_async_impl(
            code, code_len, entry_pc, sbpf_ver, cfg, NULL, 0ULL, NULL, 0ULL, 0, out
        );
    }
    if (out != NULL) *out = NULL;
    if (code == NULL || out == NULL || code_len == 0ULL ||
        (code_len & 7ULL) != 0ULL || sbpf_ver > 3U) {
        return -1;
    }
    uint32_t arch = trjitt_wx_host_arch();
    if (arch == TRJITT_ARCH_UNKNOWN) return -1;
    if (!cabi_ensure_lean_thread()) return -10;

    CabiInput in = { .bytes = trjitt_mk_lean_byte_array(code, (size_t)code_len),
                     .entry_pc = entry_pc, .sbpf_ver = sbpf_ver, .arch = arch,
                     .configured = cfg != NULL, .order = cabi_order_bytes(cfg) };
    if (cfg) in.cfg = *cfg;
    in.cfg.order = NULL; /* the caller's memory; the input has its own copy */
    return cabi_finish_host_compile(in, cfg, out);
}

static int64_t cabi_compile_registries(
    int resumable,
    const uint8_t *code,
    uint64_t code_len,
    uint64_t entry_pc,
    uint32_t sbpf_ver,
    const TrjittHostConfig *cfg,
    const uint32_t *syscall_keys,
    uint64_t syscall_keys_count,
    const uint32_t *func_keys_and_pcs,
    uint64_t func_pairs_count,
    TrjittHostProgram **out
) {
    if (cfg != NULL && (cfg->flags & TRJITT_HOST_FLAG_ASYNC) != 0U) {
        return cabi_compile_host_async_impl(
            code, code_len, entry_pc, sbpf_ver, cfg,
            syscall_keys, syscall_keys_count, func_keys_and_pcs, func_pairs_count, 1, out
        );
    }
    if (out != NULL) *out = NULL;
    if (code == NULL || out == NULL || code_len == 0ULL ||
        (code_len & 7ULL) != 0ULL || sbpf_ver > 3U) {
        return -1;
    }
    if (syscall_keys_count > 0ULL &&
        (syscall_keys == NULL || syscall_keys_count > (uint64_t)(SIZE_MAX / 4U))) {
        return -1;
    }
    if (func_pairs_count > 0ULL &&
        (func_keys_and_pcs == NULL || func_pairs_count > (uint64_t)(SIZE_MAX / 8U))) {
        return -1;
    }
    int is_sem = (cfg != NULL && (cfg->flags & TRJITT_HOST_FLAG_EXEC_SEMANTICS) != 0U);
    if (is_sem && (cfg->flags & ~TRJITT_HOST_FLAG_EXEC_SEMANTICS) != 0U) {
        return -1;
    }
    uint32_t arch = trjitt_wx_host_arch();
    if (!is_sem && arch == TRJITT_ARCH_UNKNOWN) return -1;
    if (!cabi_ensure_lean_thread()) return -10;

    uint64_t text_vaddr = (cfg != NULL) ? cfg->text_vaddr
                                        : TRJITT_HOST_DEFAULT_TEXT_VADDR;
    uint32_t max_call_depth = (cfg != NULL) ? cfg->max_call_depth : 64U;
    uint32_t stack_frame_size = (cfg != NULL && cfg->stack_frame_size != 0U)
                                    ? cfg->stack_frame_size : 4096U;
    uint8_t  enable_gaps = (cfg != NULL && cfg->enable_stack_frame_gaps != 0U) ? 1U : 0U;

    lean_object *code_ba = trjitt_mk_lean_byte_array(code, (size_t)code_len);
    lean_object *sys_ba  = cabi_mk_u32_le_byte_array(syscall_keys, syscall_keys_count);
    lean_object *func_ba = cabi_mk_u32_le_byte_array(func_keys_and_pcs, func_pairs_count * 2ULL);
    if (is_sem) return cabi_prepare_semantics(code_ba, entry_pc, sbpf_ver, cfg, sys_ba, func_ba, 0U, out);
    CabiInput in = {
        .resumable = resumable, .bytes = code_ba, .syscalls = sys_ba, .functions = func_ba, .order = cabi_order_bytes(cfg),
        .entry_pc = entry_pc, .sbpf_ver = sbpf_ver, .arch = arch,
        .cfg = { .text_vaddr = text_vaddr, .max_call_depth = max_call_depth,
                 .stack_frame_size = stack_frame_size, .enable_stack_frame_gaps = enable_gaps }
    };
    return cabi_finish_host_compile(in, cfg, out);
}

TRJITT_CABI_API int64_t trjitt_host_compile_with_registries(
    const uint8_t *code,
    uint64_t code_len,
    uint64_t entry_pc,
    uint32_t sbpf_ver,
    const TrjittHostConfig *cfg,
    const uint32_t *syscall_keys,
    uint64_t syscall_keys_count,
    const uint32_t *func_keys_and_pcs,
    uint64_t func_pairs_count,
    TrjittHostProgram **out
) {
    return cabi_compile_registries(0, code, code_len, entry_pc, sbpf_ver, cfg,
                                   syscall_keys, syscall_keys_count, func_keys_and_pcs, func_pairs_count, out);
}

TRJITT_CABI_API int64_t trjitt_host_compile_resumable_with_registries(
    const uint8_t *code,
    uint64_t code_len,
    uint64_t entry_pc,
    uint32_t sbpf_ver,
    const TrjittHostConfig *cfg,
    const uint32_t *syscall_keys,
    uint64_t syscall_keys_count,
    const uint32_t *func_keys_and_pcs,
    uint64_t func_pairs_count,
    TrjittHostProgram **out
) {
    if (out) *out = NULL;
    if (trjitt_wx_host_arch() != TRJITT_ARCH_X86_64 || (cfg && (cfg->flags & ~TRJITT_HOST_FLAG_QUICK))) return -1;
    return cabi_compile_registries(1, code, code_len, entry_pc, sbpf_ver, cfg,
                                   syscall_keys, syscall_keys_count, func_keys_and_pcs, func_pairs_count, out);
}

TRJITT_CABI_API uint32_t trjitt_host_resume_index(const uint8_t *image, uint64_t len, uint32_t pc) {
    uint32_t h[4];
    if (!image || len < sizeof(h)) return 0;
    memcpy(h, image, sizeof(h));
    if (h[0] != 0x31520eebU || h[1] <= sizeof(h) || h[1] >= h[2] ||
        h[2] + 12ULL * h[3] != len || len >= 0x80000000ULL) return 0;
    uint32_t lo = 0, hi = h[3];
    while (lo < hi) {
        uint32_t i = lo + (hi - lo) / 2, row[3];
        memcpy(row, image + h[2] + 12ULL * i, sizeof(row));
        if (pc < row[0]) hi = i;
        else if (pc > row[0]) lo = i + 1U;
        else return row[1] > sizeof(h) && row[1] < h[1] ? i + 1U : 0;
    }
    return 0;
}

/* Bit of the Lean export's flags: skip what every matching call has in common. */
#define CABI_SLOT_RESUME (1U << 3)

/* Entries `id | u64 length | data` for `Trjitt.CAbiExports.parseSysvars`; NULL when out of memory. */
static lean_object *cabi_sysvar_table(const TrjittSlotSysvar *v, uint32_t n) {
    size_t len = 0;
    for (uint32_t i = 0; i < n; i++) len += 40U + (size_t)v[i].data_len;
    lean_object *res = lean_alloc_sarray(1, len, len);
    uint8_t *p = lean_sarray_cptr(res);
    for (uint32_t i = 0; i < n; i++) {
        memcpy(p, v[i].id, 32);
        for (int b = 0; b < 8; b++) p[32 + b] = (uint8_t)(v[i].data_len >> (8 * b));
        if (v[i].data_len) memcpy(p + 40, v[i].data, (size_t)v[i].data_len);
        p += 40U + (size_t)v[i].data_len;
    }
    return res;
}

static lean_object *cabi_ext_regions_blob(const TrjittExtRegion *exts, uint64_t n,
                                          const uint8_t *const *masks) {
    size_t total = 0U;
    for (uint64_t i = 0; i < n; i++) {
        if (exts[i].len > (1ULL << 26) || (exts[i].len != 0ULL && exts[i].host_ptr == NULL))
            return NULL;
        size_t add = 24U + 2U * (size_t)exts[i].len;
        if (SIZE_MAX - total < add) return NULL;
        total += add;
    }
    lean_object *res = lean_alloc_sarray(1, total, total);
    uint8_t *p = lean_sarray_cptr(res);
    for (uint64_t i = 0; i < n; i++) {
        uint64_t va = exts[i].vm_addr, len = exts[i].len;
        for (int b = 0; b < 8; b++) p[b]     = (uint8_t)(va  >> (8 * b));
        for (int b = 0; b < 8; b++) p[8 + b] = (uint8_t)(len >> (8 * b));
        p[16] = (exts[i].flags & TRJITT_EXT_REGION_WRITABLE) != 0U ? 1U : 0U;
        memset(p + 17, 0, 7);
        if (len != 0ULL) {
            memcpy(p + 24, exts[i].host_ptr, (size_t)len);
            if (masks != NULL && masks[i] != NULL) {
                memcpy(p + 24 + (size_t)len, masks[i], (size_t)len);
            } else {
                memset(p + 24 + (size_t)len, 0, (size_t)len);
            }
        }
        p += 24U + 2U * (size_t)len;
    }
    return res;
}

static int64_t cabi_specialize_impl(
    const uint8_t *code, uint64_t code_len, uint64_t entry_pc, uint32_t sbpf_ver,
    const TrjittHostConfig *cfg, const TrjittNativeCtx *t, const uint8_t *unknown_input_mask,
    int allow_ext, const uint8_t *const *unknown_ext_masks,
    const TrjittSlotSpecConfig *spec, uint32_t flags, TrjittSlotResumeInfo *info,
    TrjittSlotFacts *facts, uint32_t *path_slots, uint8_t *stack_snapshot, uint8_t *heap_snapshot,
    TrjittHostProgram **out
) {
    if (out != NULL) *out = NULL;
    if (info != NULL) memset(info, 0, sizeof(*info));
    if (facts != NULL) memset(facts, 0, sizeof(*facts));
    if (code == NULL || out == NULL || t == NULL || info == NULL || code_len == 0ULL ||
        (code_len & 7ULL) != 0ULL || sbpf_ver > 3U ||
        (!allow_ext && t->ext_regions_count != 0ULL) ||
        (t->ext_regions_count != 0ULL && (t->ext_regions_ptr == NULL || t->ext_regions_count > 4096ULL)) ||
        (t->input_len != 0ULL && unknown_input_mask == NULL) ||
        (spec->n_sysvars != 0U && spec->sysvars == NULL) || spec->n_sysvars > 1024U ||
        (cfg != NULL && cfg->flags != 0U)) {
        return -1;
    }
    for (uint32_t i = 0; i < spec->n_sysvars; i++) {
        if (spec->sysvars[i].data_len > (1ULL << 24) ||
            (spec->sysvars[i].data_len != 0ULL && spec->sysvars[i].data == NULL)) return -1;
    }
    for (uint64_t i = 0; i < t->ext_regions_count; i++) {
        if (t->ext_regions_ptr[i].len > (1ULL << 26) ||
            (t->ext_regions_ptr[i].len != 0ULL && t->ext_regions_ptr[i].host_ptr == NULL)) return -1;
    }
    uint32_t arch = trjitt_wx_host_arch();
    if (arch == TRJITT_ARCH_UNKNOWN) return -1;
    if (!cabi_ensure_lean_thread()) return -10;

    uint64_t text_vaddr = (cfg != NULL) ? cfg->text_vaddr
                                        : TRJITT_HOST_DEFAULT_TEXT_VADDR;
    uint32_t max_call_depth = (cfg != NULL) ? cfg->max_call_depth : 64U;
    uint32_t stack_frame_size = (cfg != NULL && cfg->stack_frame_size != 0U)
                                    ? cfg->stack_frame_size : 4096U;
    uint8_t  enable_gaps = (cfg != NULL && cfg->enable_stack_frame_gaps != 0U) ? 1U : 0U;
    uint8_t  writable = (uint8_t)((t->stack_wlen != 0ULL ? 1U : 0U) |
                                  (t->heap_wlen != 0ULL ? 2U : 0U) |
                                  (t->input_wlen != 0ULL ? 4U : 0U));
    uint8_t regs_le[88];
    for (int i = 0; i < 11; i++) {
        for (int b = 0; b < 8; b++) regs_le[8 * i + b] = (uint8_t)(t->regs[i] >> (8 * b));
    }
    lean_object *sysvars = cabi_sysvar_table(spec->sysvars, spec->n_sysvars);
    if (sysvars == NULL) return -10;
    lean_object *ext_blob = NULL;
    if (allow_ext && t->ext_regions_count != 0ULL) {
        ext_blob = cabi_ext_regions_blob(t->ext_regions_ptr, t->ext_regions_count, unknown_ext_masks);
        if (ext_blob == NULL) {
            lean_dec_ref(sysvars);
            return -10;
        }
    }
    lean_object *text = trjitt_mk_lean_byte_array(code, (size_t)code_len);
    uint32_t frame_use = cabi_frame_use(sbpf_ver, text, 0);
    lean_object *res = (ext_blob != NULL)
        ? trjitt_cabi_specialize_slot_ext(
            text, entry_pc, sbpf_ver, arch,
            text_vaddr, max_call_depth, stack_frame_size, enable_gaps,
            trjitt_mk_lean_byte_array(regs_le, sizeof(regs_le)),
            trjitt_mk_lean_byte_array(t->rodata_ptr, (size_t)t->rodata_len),
            trjitt_mk_lean_byte_array(t->stack_ptr, (size_t)t->stack_len),
            trjitt_mk_lean_byte_array(t->heap_ptr, (size_t)t->heap_len),
            trjitt_mk_lean_byte_array(t->input_ptr, (size_t)t->input_len),
            trjitt_mk_lean_byte_array(unknown_input_mask, (size_t)t->input_len),
            ext_blob,
            trjitt_mk_lean_byte_array(spec->cpi_write_mask,
                                      spec->cpi_write_mask != NULL ? (size_t)t->input_len : 0U),
            sysvars, t->rodata_vaddr, writable, spec->max_prefix_steps, spec->max_forks, flags)
        : trjitt_cabi_specialize_slot(
            text, entry_pc, sbpf_ver, arch,
            text_vaddr, max_call_depth, stack_frame_size, enable_gaps,
            trjitt_mk_lean_byte_array(regs_le, sizeof(regs_le)),
            trjitt_mk_lean_byte_array(t->rodata_ptr, (size_t)t->rodata_len),
            trjitt_mk_lean_byte_array(t->stack_ptr, (size_t)t->stack_len),
            trjitt_mk_lean_byte_array(t->heap_ptr, (size_t)t->heap_len),
            trjitt_mk_lean_byte_array(t->input_ptr, (size_t)t->input_len),
            trjitt_mk_lean_byte_array(unknown_input_mask, (size_t)t->input_len),
            trjitt_mk_lean_byte_array(spec->cpi_write_mask,
                                      spec->cpi_write_mask != NULL ? (size_t)t->input_len : 0U),
            sysvars, t->rodata_vaddr, writable, spec->max_prefix_steps, spec->max_forks, flags);
    lean_object *stats   = lean_ctor_get(res, 0);
    lean_object *rest    = lean_ctor_get(res, 1);
    lean_object *snaps   = lean_ctor_get(rest, 0);
    lean_object *pair    = lean_ctor_get(rest, 1);
    lean_object *stk     = lean_ctor_get(snaps, 0);
    lean_object *hp      = lean_ctor_get(lean_ctor_get(snaps, 1), 0);
    lean_object *callees = lean_ctor_get(lean_ctor_get(snaps, 1), 1);
    int log_fits = 1;
#define CABI_STAT(i) lean_unbox_uint64(lean_array_get_core(stats, (i)))
    int snap_ok = lean_array_size(stats) >= 26U &&
                  lean_array_size(stats) == 26U + (size_t)CABI_STAT(12) &&
                  lean_sarray_size(stk) == (size_t)t->stack_len &&
                  lean_sarray_size(hp) == (size_t)t->heap_len;
    if (snap_ok) {
        info->ok                    = (uint32_t)CABI_STAT(0);
        info->skipped_steps         = (uint32_t)CABI_STAT(1);
        info->resume_pc             = (uint32_t)CABI_STAT(2);
        info->residual_prefix_steps = (uint32_t)CABI_STAT(3);
        info->kept_slots            = (uint32_t)CABI_STAT(4);
        info->total_slots           = (uint32_t)CABI_STAT(5);
        info->cpi_free              = (uint32_t)CABI_STAT(6);
        info->syscall_free          = (uint32_t)CABI_STAT(7);
        for (int i = 0; i < 11; i++) info->regs[i] = CABI_STAT(13 + (size_t)i);
        if (path_slots != NULL) *path_slots = (uint32_t)CABI_STAT(8);
        if (facts != NULL && info->ok != 0U) {
            uint64_t n_callees = CABI_STAT(11), n_syscalls = CABI_STAT(12);
            facts->kept_indirect_calls = (uint32_t)CABI_STAT(9);
            facts->callees_known = CABI_STAT(10) == 0ULL && n_callees <= TRJITT_SLOT_MAX_CALLEES &&
                                   lean_sarray_size(callees) >= 32U * (size_t)n_callees;
            if (facts->callees_known) {
                facts->n_callees = (uint32_t)n_callees;
                memcpy(facts->callees, lean_sarray_cptr(callees), 32U * (size_t)n_callees);
            }
            /* The log follows all callees, also when there are too many to list. */
            const size_t log_len = lean_sarray_size(callees) - 32U * (size_t)n_callees;
            facts->min_units = (uint32_t)CABI_STAT(24 + (size_t)n_syscalls);
            facts->n_skipped_syscalls = (uint32_t)CABI_STAT(25 + (size_t)n_syscalls);
            log_fits = log_len <= sizeof(facts->skipped_log);
            if (log_fits) {
                facts->skipped_log_len = (uint32_t)log_len;
                memcpy(facts->skipped_log, lean_sarray_cptr(callees) + 32U * (size_t)n_callees, log_len);
            }
            facts->syscalls_known = n_syscalls <= TRJITT_SLOT_MAX_SYSCALLS;
            if (facts->syscalls_known) {
                facts->n_syscalls = (uint32_t)n_syscalls;
                for (size_t i = 0; i < (size_t)n_syscalls; i++) facts->syscalls[i] = (uint32_t)CABI_STAT(24 + i);
            }
        }
        if (stack_snapshot != NULL && t->stack_len != 0ULL)
            memcpy(stack_snapshot, lean_sarray_cptr(stk), (size_t)t->stack_len);
        if (heap_snapshot != NULL && t->heap_len != 0ULL)
            memcpy(heap_snapshot, lean_sarray_cptr(hp), (size_t)t->heap_len);
    }
#undef CABI_STAT
    lean_inc_ref(pair);
    lean_dec_ref(res);
    int64_t rc = -10;
    CabiCodeObj *obj = NULL;
    if (!log_fits) {
        /* More than the host can be told: the call keeps its system calls. */
        lean_dec_ref(pair);
        return cabi_specialize_impl(code, code_len, entry_pc, sbpf_ver, cfg, t, unknown_input_mask,
                                    allow_ext, unknown_ext_masks, spec,
                                    flags & ~(TRJITT_SLOT_SPEC_SKIP_SYSCALLS | TRJITT_SLOT_SPEC_PHASES),
                                    info, facts, path_slots, stack_snapshot, heap_snapshot, out);
    }
    if (!snap_ok) {
        rc = (int64_t)lean_unbox_uint64(lean_ctor_get(pair, 0));
        lean_dec_ref(pair);
        if (rc == 0) rc = -10;
        goto fail;
    }
    obj = (CabiCodeObj *)calloc(1, sizeof(*obj));
    if (!obj) {
        lean_dec_ref(pair);
        goto fail;
    }
    __atomic_store_n(&obj->refcnt, 1U, __ATOMIC_RELAXED);
    CabiGen *gen = NULL;
    uint8_t *ro_buf = NULL;
    uint64_t ro_len = 0ULL;
    cabi_set_frame_need(obj, frame_use, cfg);
    rc = cabi_materialize_gen(pair, /*elf=*/0, /*quick=*/0U, /*is_final=*/1U, obj, &gen,
                              &ro_buf, &ro_len, NULL);
    if (rc != 0) {
        free(obj);
        goto fail;
    }
    obj->active_gen = gen;
    obj->rodata_buf = ro_buf;
    obj->rodata_len = ro_len;
    TrjittHostProgram *prog = malloc(sizeof(*prog));
    if (!prog) {
        cabi_code_obj_release(obj);
        rc = -10;
        goto fail;
    }
    *prog = (TrjittHostProgram){ .obj = obj };
    *out = prog;
    return 0;
fail:
    memset(info, 0, sizeof(*info));
    if (facts != NULL) memset(facts, 0, sizeof(*facts));
    return rc;
}

static int64_t cabi_specialize(
    const uint8_t *code, uint64_t code_len, uint64_t entry_pc, uint32_t sbpf_ver,
    const TrjittHostConfig *cfg, const TrjittNativeCtx *t, const uint8_t *unknown_input_mask,
    const TrjittSlotSpecConfig *spec, uint32_t flags, TrjittSlotResumeInfo *info,
    TrjittSlotFacts *facts, uint32_t *path_slots, uint8_t *stack_snapshot, uint8_t *heap_snapshot,
    TrjittHostProgram **out
) {
    return cabi_specialize_impl(code, code_len, entry_pc, sbpf_ver, cfg, t, unknown_input_mask,
                                0, NULL, spec, flags, info, facts, path_slots, stack_snapshot,
                                heap_snapshot, out);
}

TRJITT_CABI_API int64_t trjitt_host_specialize_slot_ext(
    const uint8_t *code, uint64_t code_len, uint64_t entry_pc, uint32_t sbpf_ver,
    const TrjittHostConfig *cfg, const TrjittNativeCtx *t, const uint8_t *unknown_input_mask,
    const uint8_t *const *unknown_ext_masks, const TrjittSlotSpecConfig *spec,
    TrjittSlotResumeInfo *info, TrjittSlotFacts *facts,
    uint8_t *stack_snapshot, uint8_t *heap_snapshot, TrjittHostProgram **out
) {
    const uint32_t known = TRJITT_SLOT_SPEC_STD_MEM_SYSCALLS | TRJITT_SLOT_SPEC_STD_SYSCALLS |
                           TRJITT_SLOT_SPEC_CALLS_LAND;
    if (spec == NULL || spec->struct_size != sizeof(*spec) || (spec->flags & ~known) != 0U ||
        spec->reserved != 0U || t == NULL ||
        (t->ext_regions_count != 0ULL && unknown_ext_masks == NULL) ||
        (t->stack_len != 0ULL && stack_snapshot == NULL) ||
        (t->heap_len != 0ULL && heap_snapshot == NULL)) {
        if (out != NULL) *out = NULL;
        return -1;
    }
    TrjittSlotSpecConfig c = *spec;
    if (c.max_prefix_steps == 0U) c.max_prefix_steps = 200000U;
    if (c.max_forks == 0U) c.max_forks = 16384U;
    return cabi_specialize_impl(code, code_len, entry_pc, sbpf_ver, cfg, t, unknown_input_mask,
                                1, unknown_ext_masks, &c, c.flags | CABI_SLOT_RESUME,
                                info, facts, NULL, stack_snapshot, heap_snapshot, out);
}

/* ---- Sub-millisecond pool- & user-general sparse prefix specializer (`Trjitt.Ir.SlotSpecFast`) ---- */

extern lean_obj_res trjitt_cabi_prepare_slot_prog(
    lean_obj_arg code, uint64_t start_pc, uint32_t sbpf_ver,
    uint64_t text_vaddr, uint32_t max_call_depth, uint32_t stack_frame_size,
    uint8_t enable_stack_frame_gaps);
extern lean_obj_res trjitt_cabi_prepare_slot_prog_with_registries(
    lean_obj_arg code, uint64_t start_pc, uint32_t sbpf_ver,
    uint64_t text_vaddr, uint32_t max_call_depth, uint32_t stack_frame_size,
    uint8_t enable_stack_frame_gaps, lean_obj_arg syscall_keys, lean_obj_arg func_keys_and_pcs);
extern lean_obj_res trjitt_cabi_slot_lazy(lean_obj_arg prog);
extern lean_obj_res trjitt_cabi_fast_prefix_resume_code(
    lean_obj_arg prog, uint64_t resume_pc, uint32_t arch, uint8_t quick);

extern lean_obj_res trjitt_cabi_fast_prefix(
    lean_obj_arg prog, lean_obj_arg regs, lean_obj_arg rodata, lean_obj_arg stack,
    lean_obj_arg heap, lean_obj_arg input, lean_obj_arg mask, lean_obj_arg ext_blob,
    lean_obj_arg cpi_mask, lean_obj_arg sysvars, uint64_t rodata_vaddr, uint8_t writable,
    uint32_t max_steps, uint32_t flags, uint32_t max_log);

struct TrjittSlotProg {
    lean_object      *prepped;
    uint64_t          entry_pc;
    uint32_t          arch;
    uint32_t          frame_use;
    int               has_cfg;
    TrjittHostConfig  cfg;
    CabiCodeObj      *base_obj;
};

typedef TrjittFastRegPatch FastRegPatch;
typedef TrjittFastMemPatch FastMemPatch;

struct TrjittFastPrefix {
    int           ok;
    uint32_t      resume_pc;
    uint64_t      cu_cost;
    uint64_t      base_regs[11];
    FastRegPatch *reg_patches;
    uint32_t      n_reg_patches;
    FastMemPatch *mem_patches;
    uint32_t      n_mem_patches;
    size_t        need_stage;
    uint8_t      *const_pool;
    uint64_t      const_pool_len;
    CabiCodeObj  *resume_obj;
    CabiCodeObj  *base_obj;
};

static inline int cabi_needs_stage(const FastMemPatch *p) {
    return p->kind == 2U && p->dst_tag != 0xFFFFFFFDU && p->dst_tag != 0xFFFFFFFEU;
}

static uint32_t cabi_rd_u32_le(const uint8_t *p) {
    return (uint32_t)p[0] | ((uint32_t)p[1] << 8) | ((uint32_t)p[2] << 16) | ((uint32_t)p[3] << 24);
}

static uint64_t cabi_rd_u64_le(const uint8_t *p) {
    return (uint64_t)cabi_rd_u32_le(p) | ((uint64_t)cabi_rd_u32_le(p + 4) << 32);
}

static int64_t cabi_lazy_obj_from_ir(
    lean_object *lazy_ir, size_t slots, uint32_t frame_use, uint8_t is_final,
    const TrjittHostConfig *cfg, CabiCodeObj **out
) {
    CabiCodeObj *obj  = (CabiCodeObj *)calloc(1U, sizeof(*obj));
    CabiGen     *gen  = (CabiGen *)calloc(1U, sizeof(*gen));
    CabiLazy    *p    = (CabiLazy *)calloc(1U, sizeof(*p));
    LazyPage   **pages = (LazyPage **)calloc((slots + 255U) / 256U, sizeof(*pages));
    lean_object *ro   = lean_alloc_sarray(1, 0, 0);
    if (!obj || !gen || !p || !pages || !ro ||
        !trjitt_wx_ptr_below_la48(lean_sarray_cptr(ro), lean_sarray_size(ro)) ||
        pthread_mutex_init(&p->lock, NULL) != 0) {
        free(obj); free(gen); free(p); free(pages);
        if (ro) lean_dec_ref(ro);
        return -10;
    }
    size_t mask_size = (slots + 7U) / 8U;
    (void)pthread_once(&g_lazy_reserve_once, lazy_reserve_init);
    p->pages     = pages;
    p->slots     = slots;
    p->page_size = trjitt_wx_page_size();
    p->published = lean_alloc_sarray(1, mask_size, mask_size);
    memset(lean_sarray_cptr(p->published), 0, mask_size);
    lean_mark_mt(p->published);
    lean_inc_ref(lazy_ir);
    lean_mark_mt(lazy_ir);
    lean_mark_mt(ro);
    p->ir = lazy_ir;
    p->ro = ro;
    lean_inc_ref(ro);
    obj->ro_owner   = ro;
    obj->rodata_buf = lean_sarray_cptr(ro);
    obj->rodata_len = 0ULL;
    cabi_set_frame_need(obj, frame_use, cfg);
    __atomic_store_n(&obj->refcnt, 1U, __ATOMIC_RELAXED);
    gen->kind     = CABI_GEN_LAZY;
    gen->is_final = is_final;
    gen->lazy     = p;
    gen->owner    = obj;
    obj->active_gen = gen;
    *out = obj;
    return 0;
}

static int64_t cabi_slot_prog_prepare_impl(
    const uint8_t *code, uint64_t code_len, uint64_t entry_pc, uint32_t sbpf_ver,
    const TrjittHostConfig *cfg,
    int use_registries,
    const uint32_t *syscall_keys, uint64_t syscall_keys_count,
    const uint32_t *func_keys_and_pcs, uint64_t func_pairs_count,
    TrjittSlotProg **out
) {
    if (out != NULL) *out = NULL;
    if (code == NULL || out == NULL || code_len == 0ULL || (code_len & 7ULL) != 0ULL ||
        sbpf_ver > 3U || (cfg != NULL && cfg->flags != 0U) ||
        (syscall_keys == NULL && syscall_keys_count != 0ULL) ||
        (func_keys_and_pcs == NULL && func_pairs_count != 0ULL)) {
        return -1;
    }
    uint32_t arch = trjitt_wx_host_arch();
    if (arch == TRJITT_ARCH_UNKNOWN) return -1;
    if (!cabi_ensure_lean_thread()) return -10;

    uint64_t text_vaddr = (cfg != NULL) ? cfg->text_vaddr
                                        : TRJITT_HOST_DEFAULT_TEXT_VADDR;
    uint32_t max_call_depth = (cfg != NULL) ? cfg->max_call_depth : 64U;
    uint32_t stack_frame_size = (cfg != NULL && cfg->stack_frame_size != 0U)
                                    ? cfg->stack_frame_size : 4096U;
    uint8_t  enable_gaps = (cfg != NULL && cfg->enable_stack_frame_gaps != 0U) ? 1U : 0U;

    /* One owned copy of each host buffer. The Lean export consumes its references;
     * the tier keeps the originals for later promotion, even after the slot is freed. */
    CabiInput base_in = {
        .bytes      = trjitt_mk_lean_byte_array(code, (size_t)code_len),
        .syscalls   = use_registries ? cabi_mk_u32_le_byte_array(syscall_keys, syscall_keys_count) : NULL,
        .functions  = use_registries ? cabi_mk_u32_le_byte_array(func_keys_and_pcs, func_pairs_count * 2ULL) : NULL,
        .entry_pc   = entry_pc,
        .sbpf_ver   = sbpf_ver,
        .arch       = arch,
        .configured = 1,
    };
    CabiInput slot = cabi_retain_input(&base_in);
    lean_object *res = use_registries
        ? trjitt_cabi_prepare_slot_prog_with_registries(
              slot.bytes, entry_pc, sbpf_ver, text_vaddr, max_call_depth, stack_frame_size, enable_gaps,
              slot.syscalls, slot.functions)
        : trjitt_cabi_prepare_slot_prog(
              slot.bytes, entry_pc, sbpf_ver, text_vaddr, max_call_depth, stack_frame_size, enable_gaps);
    int64_t status = (int64_t)lean_unbox_uint64(lean_ctor_get(res, 0));
    lean_object *opt = lean_ctor_get(res, 1);
    if (status != 0 || lean_is_scalar(opt)) {
        cabi_drop_input_ptr(&base_in);
        lean_dec_ref(res);
        return status != 0 ? status : -10;
    }
    lean_object *prepped = lean_ctor_get(opt, 0);
    lean_inc_ref(prepped);
    lean_mark_mt(prepped);
    lean_dec_ref(res);

    TrjittSlotProg *sp = (TrjittSlotProg *)calloc(1U, sizeof(*sp));
    if (!sp) {
        cabi_drop_input_ptr(&base_in);
        lean_dec_ref(prepped);
        return -10;
    }
    sp->prepped   = prepped;
    sp->entry_pc  = entry_pc;
    sp->arch      = arch;
    if (cfg != NULL) {
        sp->has_cfg = 1;
        sp->cfg     = *cfg;
    } else {
        sp->has_cfg = 0;
        sp->cfg = (TrjittHostConfig){
            .text_vaddr = text_vaddr,
            .max_call_depth = max_call_depth,
            .stack_frame_size = stack_frame_size,
            .enable_stack_frame_gaps = enable_gaps,
        };
    }

    lean_inc_ref(prepped);
    lean_object *lazy = trjitt_cabi_slot_lazy(prepped);
    uint32_t resolved_use = lean_unbox_uint32(lean_ctor_get(lazy, 1));
    /* The lazy base counts resolved internal calls. Resume and eager compilation
     * count every raw CALL_IMM when a registry was supplied, even an empty one. */
    sp->frame_use = use_registries ? cabi_frame_use(sbpf_ver, base_in.bytes, 1) : resolved_use;
    base_in.cfg = sp->cfg;
    int64_t brc;
    if (arch == TRJITT_ARCH_X86_64) {
        /* X64Lazy.verify sets numSlots to text.size / 8. Registry resolution preserves size. */
        brc = cabi_lazy_obj_from_ir(lean_ctor_get(lazy, 0), (size_t)(code_len / 8U),
                                    resolved_use, /*is_final=*/0U, &sp->cfg, &sp->base_obj);
        if (brc != 0) {
            cabi_drop_input_ptr(&base_in);
        } else {
            brc = cabi_attach_tier(sp->base_obj, base_in, PROMO_LAZY_IDLE);
            if (brc != 0) cabi_code_obj_release(sp->base_obj);
        }
    } else {
        base_in.frame_use = sp->frame_use;
        base_in.frame_use_known = 1;
        brc = cabi_compile(base_in, LEAN_SVM_MODE_TIERED, &sp->base_obj, NULL);
    }
    lean_dec_ref(lazy);
    if (brc != 0) {
        lean_dec_ref(sp->prepped);
        free(sp);
        return brc;
    }
    *out = sp;
    return 0;
}

TRJITT_CABI_API int64_t trjitt_slot_prog_prepare(
    const uint8_t *code, uint64_t code_len, uint64_t entry_pc, uint32_t sbpf_ver,
    const TrjittHostConfig *cfg, TrjittSlotProg **out
) {
    return cabi_slot_prog_prepare_impl(code, code_len, entry_pc, sbpf_ver, cfg,
                                       0, NULL, 0ULL, NULL, 0ULL, out);
}

TRJITT_CABI_API int64_t trjitt_slot_prog_prepare_with_registries(
    const uint8_t *code, uint64_t code_len, uint64_t entry_pc, uint32_t sbpf_ver,
    const TrjittHostConfig *cfg,
    const uint32_t *syscall_keys, uint64_t syscall_keys_count,
    const uint32_t *func_keys_and_pcs, uint64_t func_pairs_count,
    TrjittSlotProg **out
) {
    return cabi_slot_prog_prepare_impl(code, code_len, entry_pc, sbpf_ver, cfg,
                                       1, syscall_keys, syscall_keys_count,
                                       func_keys_and_pcs, func_pairs_count, out);
}

TRJITT_CABI_API void trjitt_slot_prog_free(TrjittSlotProg *prog) {
    if (prog == NULL) return;
    if (prog->base_obj != NULL) cabi_code_obj_release(prog->base_obj);
    if (prog->prepped != NULL) {
        if (g_cabi_lean_ok) (void)cabi_ensure_lean_thread();
        lean_dec_ref(prog->prepped);
    }
    free(prog);
}

/* The plan lists the bytes of stack and heap that differ from the template's, a byte or two at a time. A constant run grows to whole words over
 * the template's bytes beside it, which every call has there, and takes in the next one where that is near. Returns 0 without memory. */
static int cabi_join_patches(TrjittFastPrefix *fp, const TrjittNativeCtx *t) {
    const uint32_t n = fp->n_mem_patches;
    if (n == 0U) return 1;
    FastMemPatch *q = (FastMemPatch *)calloc(n, sizeof(*q));
    uint64_t need = 0ULL;
    for (uint32_t i = 0; i < n; i++) if (fp->mem_patches[i].kind == 1U) need += (uint64_t)fp->mem_patches[i].len + 32ULL;
    uint8_t *pool = (uint8_t *)malloc((size_t)need + 1U);
    if (q == NULL || pool == NULL) { free(q); free(pool); return 0; }
    uint32_t k = 0U;
    uint64_t used = 0ULL;
    for (uint32_t i = 0; i < n; i++) {
        const FastMemPatch p = fp->mem_patches[i];
        const uint8_t *home = p.dst_tag == 0xFFFFFFFDU ? t->stack_ptr : p.dst_tag == 0xFFFFFFFEU ? t->heap_ptr : NULL;
        if (p.kind != 1U || p.len == 0U) { q[k++] = p; continue; }
        uint64_t lo = p.dst_off, hi = p.dst_off + p.len;
        FastMemPatch *last = k > 0U && q[k - 1U].dst_tag == p.dst_tag ? &q[k - 1U] : NULL;
        if (home != NULL) {
            /* the patches of a region come in the order of their places */
            const uint64_t floor = last != NULL ? last->dst_off + last->len : 0ULL, size = p.dst_tag == 0xFFFFFFFDU ? t->stack_len : t->heap_len;
            const FastMemPatch *after = i + 1U < n && fp->mem_patches[i + 1U].dst_tag == p.dst_tag ? &fp->mem_patches[i + 1U] : NULL;
            const uint64_t ceil = after != NULL ? after->dst_off : size;
            lo &= ~7ULL; hi = (hi + 7ULL) & ~7ULL;
            if (last != NULL && last->kind == 1U && lo <= floor + 16ULL) lo = floor;
            if (lo < floor) lo = floor;
            if (hi > ceil) hi = ceil;
            if (lo > p.dst_off || hi < p.dst_off + p.len || hi > size) { free(q); free(pool); return 0; }
        }
        uint8_t *at = pool + used;
        if (home != NULL) memcpy(at, home + lo, (size_t)(hi - lo));
        memcpy(at + (p.dst_off - lo), fp->const_pool + p.src_or_const_off, p.len);
        if (home != NULL && last != NULL && last->kind == 1U && last->dst_off + last->len == lo) last->len += (uint32_t)(hi - lo);
        else {
            q[k] = p;
            q[k].dst_off = lo; q[k].len = (uint32_t)(hi - lo); q[k].src_or_const_off = used;
            k++;
        }
        used += hi - lo;
    }
    free(fp->mem_patches); free(fp->const_pool);
    fp->mem_patches = q; fp->n_mem_patches = k;
    fp->const_pool = pool; fp->const_pool_len = used;
    return 1;
}

/* The plan counts the bytes of the stack without the gaps between frames; native code finds frame `k` at `2 * k` frames from the
 * stack's start. Patches of the stack move there, cut where a frame ends. Returns 0 without memory. */
static int cabi_patches_over_gaps(TrjittFastPrefix *fp, uint64_t frame) {
    uint64_t n = 0ULL;
    for (uint32_t i = 0; i < fp->n_mem_patches; i++) {
        const FastMemPatch *p = &fp->mem_patches[i];
        n += p->dst_tag == 0xFFFFFFFDU && p->len != 0U ? (p->dst_off + p->len - 1ULL) / frame - p->dst_off / frame + 1ULL : 1ULL;
    }
    if (n == 0ULL) return 1;
    FastMemPatch *q = n <= UINT32_MAX ? (FastMemPatch *)calloc((size_t)n, sizeof(*q)) : NULL;
    if (q == NULL) return 0;
    uint32_t k = 0U;
    for (uint32_t i = 0; i < fp->n_mem_patches; i++) {
        FastMemPatch p = fp->mem_patches[i];
        while (p.dst_tag == 0xFFFFFFFDU && p.len != 0U) {
            const uint64_t room = frame - p.dst_off % frame;
            FastMemPatch part = p;
            if (part.len > room) part.len = (uint32_t)room;
            part.dst_off += p.dst_off / frame * frame;
            q[k++] = part;
            p.dst_off += part.len; p.src_or_const_off += part.len; p.len -= part.len;
        }
        if (p.dst_tag != 0xFFFFFFFDU || p.len == fp->mem_patches[i].len) q[k++] = p;
    }
    free(fp->mem_patches);
    fp->mem_patches   = q;
    fp->n_mem_patches = k;
    return 1;
}

/* Compile the same registry-resolved IR that certified the prefix. */
static int64_t cabi_compile_prepped_resume(
    const TrjittSlotProg *prog, uint32_t resume_pc, uint8_t quick, CabiCodeObj **out
) {
    *out = NULL;
    quick = quick != 0U;
    lean_inc_ref(prog->prepped);
    lean_object *pair = trjitt_cabi_fast_prefix_resume_code(
        prog->prepped, (uint64_t)resume_pc, prog->arch, quick);
    CabiCodeObj *obj = (CabiCodeObj *)calloc(1U, sizeof(*obj));
    if (!obj) {
        lean_dec_ref(pair);
        return -10;
    }
    __atomic_store_n(&obj->refcnt, 1U, __ATOMIC_RELAXED);
    cabi_set_frame_need(obj, prog->frame_use, prog->has_cfg ? &prog->cfg : NULL);
    CabiGen *gen = NULL;
    uint8_t *ro_buf = NULL;
    uint64_t ro_len = 0ULL;
    int64_t rc = cabi_materialize_gen(pair, /*elf=*/0, quick, /*is_final=*/1U,
                                      obj, &gen, &ro_buf, &ro_len, NULL);
    if (rc != 0 || gen == NULL) {
        free(obj);
        return rc != 0 ? rc : -10;
    }
    obj->active_gen = gen;
    obj->rodata_buf = ro_buf;
    obj->rodata_len = ro_len;
    *out = obj;
    return 0;
}

TRJITT_CABI_API int64_t trjitt_slot_prog_fast_prefix(
    const TrjittSlotProg *prog, const TrjittNativeCtx *t,
    const uint8_t *unknown_input_mask, const uint8_t *const *unknown_ext_masks,
    const TrjittSlotSpecConfig *spec, TrjittFastPrefixInfo *info, TrjittFastPrefix **out
) {
    if (out != NULL) *out = NULL;
    if (info != NULL) memset(info, 0, sizeof(*info));
    const uint32_t known = TRJITT_SLOT_SPEC_STD_MEM_SYSCALLS | TRJITT_SLOT_SPEC_STD_SYSCALLS |
                           TRJITT_SLOT_SPEC_CALLS_LAND | TRJITT_SLOT_SPEC_SKIP_SYSCALLS |
                           TRJITT_SLOT_SPEC_PATCHES_ONLY | TRJITT_SLOT_SPEC_PREFER_LEADER;
    if (prog == NULL || t == NULL || out == NULL ||
        (spec != NULL && (spec->struct_size != sizeof(*spec) || (spec->flags & ~known) != 0U ||
                          spec->reserved != 0U ||
                          (spec->n_sysvars != 0U && spec->sysvars == NULL) ||
                          spec->n_sysvars > 1024U)) ||
        (t->input_len != 0ULL && unknown_input_mask == NULL) ||
        (t->ext_regions_count != 0ULL && (t->ext_regions_ptr == NULL || t->ext_regions_count > 4096ULL ||
                                          unknown_ext_masks == NULL))) {
        return -1;
    }
    uint32_t n_sysvars = spec != NULL ? spec->n_sysvars : 0U;
    for (uint32_t i = 0; i < n_sysvars; i++) {
        if (spec->sysvars[i].data_len > (1ULL << 24) ||
            (spec->sysvars[i].data_len != 0ULL && spec->sysvars[i].data == NULL)) return -1;
    }
    if (!cabi_ensure_lean_thread()) return -10;

    lean_object *sysvars = cabi_sysvar_table(spec != NULL ? spec->sysvars : NULL, n_sysvars);
    if (sysvars == NULL) return -10;
    lean_object *ext_blob = cabi_ext_regions_blob(t->ext_regions_ptr, t->ext_regions_count, unknown_ext_masks);
    if (ext_blob == NULL) {
        lean_dec_ref(sysvars);
        return -10;
    }

    uint8_t regs_le[88];
    for (int i = 0; i < 11; i++) {
        for (int b = 0; b < 8; b++) regs_le[8 * i + b] = (uint8_t)(t->regs[i] >> (8 * b));
    }
    uint8_t writable = (uint8_t)((t->stack_wlen != 0ULL ? 1U : 0U) |
                                 (t->heap_wlen != 0ULL ? 2U : 0U) |
                                 (t->input_wlen != 0ULL ? 4U : 0U));
    uint32_t flags = spec != NULL ? spec->flags : TRJITT_SLOT_SPEC_STD_SYSCALLS;
    uint32_t max_steps = (spec != NULL && spec->max_prefix_steps != 0U) ? spec->max_prefix_steps : 50000U;
    const uint8_t *cpi_mask = spec != NULL ? spec->cpi_write_mask : NULL;

    lean_inc_ref(prog->prepped);
    lean_object *res = trjitt_cabi_fast_prefix(
        prog->prepped,
        trjitt_mk_lean_byte_array(regs_le, sizeof(regs_le)),
        trjitt_mk_lean_byte_array(t->rodata_ptr, (size_t)t->rodata_len),
        trjitt_mk_lean_byte_array(t->stack_ptr, (size_t)t->stack_len),
        trjitt_mk_lean_byte_array(t->heap_ptr, (size_t)t->heap_len),
        trjitt_mk_lean_byte_array(t->input_ptr, (size_t)t->input_len),
        trjitt_mk_lean_byte_array(unknown_input_mask, (size_t)t->input_len),
        ext_blob,
        trjitt_mk_lean_byte_array(cpi_mask, cpi_mask != NULL ? (size_t)t->input_len : 0U),
        sysvars, t->rodata_vaddr, writable, max_steps, flags, TRJITT_SLOT_MAX_LOG);

    lean_object *stats    = lean_ctor_get(res, 0);
    lean_object *rest     = lean_ctor_get(res, 1);
    lean_object *blobs    = lean_ctor_get(rest, 0);
    lean_object *lazy_ir  = lean_ctor_get(rest, 1);
    lean_object *pblob    = lean_ctor_get(blobs, 0);
    lean_object *log_ba   = lean_ctor_get(blobs, 1);

    if (lean_array_size(stats) < 18U) {
        int64_t err = lean_array_size(stats) >= 2U
            ? (int64_t)lean_unbox_uint64(lean_array_get_core(stats, 1)) : -10;
        lean_dec_ref(res);
        return err != 0 ? err : -10;
    }

#define FP_STAT(i) lean_unbox_uint64(lean_array_get_core(stats, (i)))
    uint32_t ok           = (uint32_t)FP_STAT(0);
    uint32_t skipped      = (uint32_t)FP_STAT(1);
    uint32_t resume_pc    = (uint32_t)FP_STAT(2);
    uint64_t cu_cost      = FP_STAT(3);
    uint32_t total_slots  = (uint32_t)FP_STAT(4);
    uint32_t n_skip_calls = (uint32_t)FP_STAT(5);
    uint32_t n_reg_p      = (uint32_t)FP_STAT(6);

    TrjittFastPrefix *fp = (TrjittFastPrefix *)calloc(1U, sizeof(*fp));
    if (!fp) {
        lean_dec_ref(res);
        return -10;
    }
    /* A prefix must reproduce whole records, even if the caller omits info. */
    size_t log_len = lean_sarray_size(log_ba);
    if (log_len > TRJITT_SLOT_MAX_LOG) {
        ok = skipped = n_skip_calls = n_reg_p = 0U;
        resume_pc = (uint32_t)prog->entry_pc;
        cu_cost = 0ULL;
        log_len = 0U;
    }
    fp->ok        = (int)ok;
    fp->resume_pc = resume_pc;
    fp->cu_cost   = cu_cost;
    for (int i = 0; i < 11; i++) fp->base_regs[i] = FP_STAT(7 + (size_t)i);
#undef FP_STAT

    const uint8_t *pb     = lean_sarray_cptr(pblob);
    size_t         pb_len = lean_sarray_size(pblob);
    uint32_t       patch_bytes = (uint32_t)n_reg_p;

    if (ok != 0U) {
        if (pb_len < (size_t)n_reg_p * 16U) {
            free(fp);
            lean_dec_ref(res);
            return -10;
        }
        if (n_reg_p > 0U) {
            fp->reg_patches = (FastRegPatch *)calloc(n_reg_p, sizeof(FastRegPatch));
            if (!fp->reg_patches) {
                free(fp); lean_dec_ref(res); return -10;
            }
            for (uint32_t i = 0; i < n_reg_p; i++) {
                const uint8_t *q = pb + (size_t)i * 16U;
                fp->reg_patches[i] = (FastRegPatch){
                    .reg     = q[0],
                    .byte    = q[1],
                    .src_tag = cabi_rd_u32_le(q + 4),
                    .src_off = cabi_rd_u64_le(q + 8),
                };
            }
            fp->n_reg_patches = n_reg_p;
        }

        /* First pass over memory patches to count records and const pool size */
        size_t off = (size_t)n_reg_p * 16U;
        uint32_t n_mem = 0U;
        size_t const_sz = 0U;
        while (off < pb_len) {
            if (pb_len - off < 32U) {
                free(fp->reg_patches); free(fp); lean_dec_ref(res); return -10;
            }
            uint8_t  kind = pb[off];
            uint32_t len  = cabi_rd_u32_le(pb + off + 20U);
            off += 32U;
            if (kind == 1U) {
                if (pb_len - off < (size_t)len) {
                    free(fp->reg_patches); free(fp); lean_dec_ref(res); return -10;
                }
                off += (size_t)len;
                const_sz += (size_t)len;
            }
            patch_bytes += len;
            n_mem++;
        }
        if (n_mem > 0U) {
            fp->mem_patches = (FastMemPatch *)calloc(n_mem, sizeof(FastMemPatch));
            if (!fp->mem_patches) {
                free(fp->reg_patches); free(fp); lean_dec_ref(res); return -10;
            }
            if (const_sz > 0U) {
                fp->const_pool = (uint8_t *)malloc(const_sz);
                if (!fp->const_pool) {
                    free(fp->mem_patches); free(fp->reg_patches); free(fp); lean_dec_ref(res); return -10;
                }
                fp->const_pool_len = (uint64_t)const_sz;
            }
            off = (size_t)n_reg_p * 16U;
            size_t coff = 0U;
            for (uint32_t i = 0; i < n_mem; i++) {
                const uint8_t *q = pb + off;
                uint8_t  kind = q[0];
                uint32_t dtag = cabi_rd_u32_le(q + 4);
                uint64_t doff = cabi_rd_u64_le(q + 8);
                uint32_t stag = cabi_rd_u32_le(q + 16);
                uint32_t len  = cabi_rd_u32_le(q + 20);
                uint64_t soff = cabi_rd_u64_le(q + 24);
                off += 32U;
                if (kind == 1U) {
                    if (len > 0U) memcpy(fp->const_pool + coff, pb + off, (size_t)len);
                    soff = (uint64_t)coff;
                    coff += (size_t)len;
                    off  += (size_t)len;
                }
                fp->mem_patches[i] = (FastMemPatch){
                    .kind             = kind,
                    .dst_tag          = dtag,
                    .dst_off          = doff,
                    .src_tag          = stag,
                    .len              = len,
                    .src_or_const_off = soff,
                };
            }
            fp->n_mem_patches = n_mem;
        }
        if (!cabi_join_patches(fp, t) ||
            (prog->has_cfg && prog->cfg.enable_stack_frame_gaps != 0U &&
             !cabi_patches_over_gaps(fp, prog->cfg.stack_frame_size != 0U ? prog->cfg.stack_frame_size : 4096ULL))) {
            free(fp->const_pool); free(fp->mem_patches); free(fp->reg_patches); free(fp);
            lean_dec_ref(res);
            return -10;
        }
        patch_bytes = n_reg_p;
        /* The plan is immutable after joining runs and splitting at frame gaps. */
        for (uint32_t i = 0; i < fp->n_mem_patches; i++) {
            const FastMemPatch *mp = &fp->mem_patches[i];
            patch_bytes += mp->len;
            if (cabi_needs_stage(mp)) fp->need_stage += (size_t)mp->len;
        }

        int64_t rrc;
        if (flags & TRJITT_SLOT_SPEC_PATCHES_ONLY) {
            rrc = 0;
        } else if (prog->arch == TRJITT_ARCH_X86_64) {
            rrc = cabi_lazy_obj_from_ir(
                lazy_ir, (size_t)total_slots, prog->frame_use, /*is_final=*/1U,
                prog->has_cfg ? &prog->cfg : NULL, &fp->resume_obj);
        } else {
            rrc = cabi_compile_prepped_resume(prog, resume_pc, 1U, &fp->resume_obj);
        }
        if (rrc != 0) {
            free(fp->const_pool); free(fp->mem_patches); free(fp->reg_patches); free(fp);
            lean_dec_ref(res);
            return rrc;
        }
    }

    __atomic_fetch_add(&prog->base_obj->refcnt, 1U, __ATOMIC_RELAXED);
    fp->base_obj = prog->base_obj;

    if (info != NULL) {
        info->ok                 = ok;
        info->skipped_steps      = skipped;
        info->resume_pc          = resume_pc;
        info->total_slots        = total_slots;
        info->cu_cost            = cu_cost;
        info->n_skipped_syscalls = n_skip_calls;
        info->n_reg_patches      = fp->n_reg_patches;
        info->n_mem_patches      = fp->n_mem_patches;
        info->patch_bytes        = patch_bytes;
        info->skipped_log_len    = (uint32_t)log_len;
        if (log_len > 0U) memcpy(info->skipped_log, lean_sarray_cptr(log_ba), log_len);
    }

    lean_dec_ref(res);
    *out = fp;
    return 0;
}

static inline const uint8_t *cabi_fast_src_ptr(const TrjittNativeCtx *ctx, uint32_t tag,
                                               uint64_t off, uint64_t len) {
    if (tag == 0xFFFFFFFFU) {
        if (off <= ctx->input_len && len <= ctx->input_len - off) return ctx->input_ptr + off;
        return NULL;
    }
    if ((uint64_t)tag < ctx->ext_regions_count) {
        const TrjittExtRegion *er = &ctx->ext_regions_ptr[tag];
        if (off <= er->len && len <= er->len - off) return er->host_ptr + off;
    }
    return NULL;
}

static inline uint8_t *cabi_fast_dst_ptr(TrjittNativeCtx *ctx, uint32_t tag,
                                         uint64_t off, uint64_t len) {
    if (tag == 0xFFFFFFFDU) {
        if (off <= ctx->stack_len && len <= ctx->stack_len - off) return ctx->stack_ptr + off;
        return NULL;
    }
    if (tag == 0xFFFFFFFEU) {
        if (off <= ctx->heap_len && len <= ctx->heap_len - off) return ctx->heap_ptr + off;
        return NULL;
    }
    if (tag == 0xFFFFFFFFU) {
        if (off <= ctx->input_len && len <= ctx->input_len - off) return ctx->input_ptr + off;
        return NULL;
    }
    if ((uint64_t)tag < ctx->ext_regions_count) {
        const TrjittExtRegion *er = &ctx->ext_regions_ptr[tag];
        if ((er->flags & TRJITT_EXT_REGION_WRITABLE) != 0U &&
            off <= er->len && len <= er->len - off) return er->host_ptr + off;
    }
    return NULL;
}

/* Most patches are a word or two. */
static inline void cabi_patch_copy(uint8_t *d, const uint8_t *s, uint32_t n) {
    if (n > 64U) { memcpy(d, s, n); return; }
    for (; n >= 8U; d += 8, s += 8, n -= 8U) { uint64_t x; memcpy(&x, s, 8); memcpy(d, &x, 8); }
    if ((n & 4U) != 0U) { uint32_t x; memcpy(&x, s, 4); memcpy(d, &x, 4); d += 4; s += 4; }
    if ((n & 2U) != 0U) { uint16_t x; memcpy(&x, s, 2); memcpy(d, &x, 2); d += 2; s += 2; }
    if ((n & 1U) != 0U) *d = *s;
}

static inline int64_t cabi_exec_plain(const TrjittHostProgram *prog, TrjittNativeCtx *ctx);

TRJITT_CABI_API int64_t trjitt_fast_prefix_exec(const TrjittFastPrefix *fp, TrjittNativeCtx *ctx) {
    if (fp == NULL || ctx == NULL) return -1;
    if (!cabi_units_ok(ctx)) return -10; /* before applying the prefix */
    if (!fp->ok || fp->resume_obj == NULL || ctx->cu < (int64_t)fp->cu_cost) {
        const TrjittHostProgram base_view = { .obj = fp->base_obj };
        return cabi_exec_plain(&base_view, ctx);
    }

    /* Resolve all copy-patch sources BEFORE mutating input/ext_regions in place
     * when a prefix copies from input/ext_regions into overlapping writable memory. */
    uint64_t regs[11];
    memcpy(regs, fp->base_regs, sizeof(regs));
    for (uint32_t i = 0; i < fp->n_reg_patches; i++) {
        const FastRegPatch *rp = &fp->reg_patches[i];
        const uint8_t *sp = cabi_fast_src_ptr(ctx, rp->src_tag, rp->src_off, 1ULL);
        if (__builtin_expect(sp == NULL || rp->reg >= 11U || rp->byte >= 8U, 0)) {
            const TrjittHostProgram base_view = { .obj = fp->base_obj };
            return cabi_exec_plain(&base_view, ctx);
        }
        uint32_t sh = (uint32_t)rp->byte * 8U;
        regs[rp->reg] = (regs[rp->reg] & ~(0xFFULL << sh)) | ((uint64_t)(*sp) << sh);
    }

    /* Snapshot source bytes for any in-place input/ext_regions copy patches first
     * so `SparseFastPlan.apply` (which reads pre-patch `m0`) is preserved bit-exact. */
    uint8_t  inline_stage[256];
    uint8_t *heap_stage = NULL;
    uint8_t *stage = inline_stage;
    if (fp->need_stage > sizeof(inline_stage)) {
        heap_stage = (uint8_t *)malloc(fp->need_stage);
        if (!heap_stage) return -10;
        stage = heap_stage;
    }
    size_t soff = 0U;
    if (fp->need_stage != 0U) {
        for (uint32_t i = 0; i < fp->n_mem_patches; i++) {
            const FastMemPatch *mp = &fp->mem_patches[i];
            if (cabi_needs_stage(mp)) {
                const uint8_t *sp = cabi_fast_src_ptr(ctx, mp->src_tag, mp->src_or_const_off, mp->len);
                if (__builtin_expect(sp == NULL, 0)) {
                    free(heap_stage);
                    const TrjittHostProgram base_view = { .obj = fp->base_obj };
                    return cabi_exec_plain(&base_view, ctx);
                }
                cabi_patch_copy(stage + soff, sp, mp->len);
                soff += (size_t)mp->len;
            }
        }
    }

    soff = 0U;
    for (uint32_t i = 0; i < fp->n_mem_patches; i++) {
        const FastMemPatch *mp = &fp->mem_patches[i];
        uint8_t *dp = cabi_fast_dst_ptr(ctx, mp->dst_tag, mp->dst_off, mp->len);
        if (__builtin_expect(dp == NULL, 0)) {
            free(heap_stage);
            return -1;
        }
        if (mp->kind == 1U) {
            cabi_patch_copy(dp, fp->const_pool + mp->src_or_const_off, mp->len);
        } else if (mp->dst_tag == 0xFFFFFFFDU || mp->dst_tag == 0xFFFFFFFEU) {
            const uint8_t *sp = cabi_fast_src_ptr(ctx, mp->src_tag, mp->src_or_const_off, mp->len);
            if (__builtin_expect(sp == NULL, 0)) { free(heap_stage); return -1; }
            cabi_patch_copy(dp, sp, mp->len);
        } else {
            cabi_patch_copy(dp, stage + soff, mp->len);
            soff += (size_t)mp->len;
        }
    }
    free(heap_stage);

    memcpy(ctx->regs, regs, sizeof(regs));
    ctx->cu -= (int64_t)fp->cu_cost;
    const TrjittHostProgram resume_view = { .obj = fp->resume_obj };
    return cabi_exec_plain(&resume_view, ctx);
}

TRJITT_CABI_API void trjitt_fast_prefix_free(TrjittFastPrefix *fp) {
    if (fp == NULL) return;
    if (fp->resume_obj != NULL) cabi_code_obj_release(fp->resume_obj);
    if (fp->base_obj != NULL) cabi_code_obj_release(fp->base_obj);
    free(fp->const_pool);
    free(fp->mem_patches);
    free(fp->reg_patches);
    free(fp);
}

TRJITT_CABI_API const uint8_t *trjitt_fast_prefix_compile_resume(
    const TrjittSlotProg *sprog, TrjittFastPrefix *fp, uint8_t quick, uint64_t *out_code_len
) {
    if (out_code_len != NULL) *out_code_len = 0ULL;
    if (sprog == NULL || fp == NULL || !fp->ok || sprog->prepped == NULL) return NULL;
    if (!cabi_ensure_lean_thread()) return NULL;

    CabiCodeObj *obj = NULL;
    if (cabi_compile_prepped_resume(sprog, fp->resume_pc, quick, &obj) != 0) return NULL;
    CabiGen *gen = obj->active_gen;
    CabiCodeObj *old = fp->resume_obj;
    fp->resume_obj = obj;
    if (old != NULL) cabi_code_obj_release(old);
    if (out_code_len != NULL) *out_code_len = (uint64_t)gen->code_len;
    return (const uint8_t *)gen->map_base;
}

TRJITT_CABI_API trjitt_fn_t trjitt_fast_prefix_fn_ptr(const TrjittFastPrefix *fp) {
    if (fp == NULL || !fp->ok || fp->resume_obj == NULL || fp->resume_obj->tier != NULL) return NULL;
    CabiGen *gen = __atomic_load_n(&fp->resume_obj->active_gen, __ATOMIC_ACQUIRE);
    if (!gen || !gen->is_final || !gen->fn) return NULL;
    return gen->fn;
}

TRJITT_CABI_API int trjitt_fast_prefix_export_patches(
    const TrjittFastPrefix *fp,
    uint64_t out_base_regs[11],
    const TrjittFastRegPatch **out_reg_patches, uint32_t *out_n_reg_patches,
    const TrjittFastMemPatch **out_mem_patches, uint32_t *out_n_mem_patches,
    const uint8_t **out_const_pool, uint64_t *out_const_pool_len
) {
    if (fp == NULL || !fp->ok) return -1;
    if (out_base_regs != NULL) memcpy(out_base_regs, fp->base_regs, sizeof(fp->base_regs));
    if (out_reg_patches != NULL) *out_reg_patches = fp->reg_patches;
    if (out_n_reg_patches != NULL) *out_n_reg_patches = fp->n_reg_patches;
    if (out_mem_patches != NULL) *out_mem_patches = fp->mem_patches;
    if (out_n_mem_patches != NULL) *out_n_mem_patches = fp->n_mem_patches;
    if (out_const_pool != NULL) *out_const_pool = fp->const_pool;
    if (out_const_pool_len != NULL) *out_const_pool_len = fp->const_pool_len;
    return 0;
}

TRJITT_CABI_API int64_t trjitt_host_specialize_slot(
    const uint8_t *code, uint64_t code_len, uint64_t entry_pc, uint32_t sbpf_ver,
    const TrjittHostConfig *cfg, const TrjittNativeCtx *t, const uint8_t *unknown_input_mask,
    const TrjittSlotSpecConfig *spec, TrjittSlotResumeInfo *info, TrjittSlotFacts *facts,
    uint8_t *stack_snapshot, uint8_t *heap_snapshot, TrjittHostProgram **out
) {
    const uint32_t known = TRJITT_SLOT_SPEC_STD_MEM_SYSCALLS | TRJITT_SLOT_SPEC_STD_SYSCALLS |
                           TRJITT_SLOT_SPEC_CALLS_LAND | TRJITT_SLOT_SPEC_SKIP_SYSCALLS | TRJITT_SLOT_SPEC_PHASES;
    if (spec == NULL || spec->struct_size != sizeof(*spec) || (spec->flags & ~known) != 0U ||
        spec->reserved != 0U || t == NULL || ((spec->flags & TRJITT_SLOT_SPEC_SKIP_SYSCALLS) != 0U && facts == NULL) || (t->stack_len != 0ULL && stack_snapshot == NULL) ||
        (t->heap_len != 0ULL && heap_snapshot == NULL)) {
        if (out != NULL) *out = NULL;
        return -1;
    }
    TrjittSlotSpecConfig c = *spec;
    if (c.max_prefix_steps == 0U) c.max_prefix_steps = 200000U;
    if (c.max_forks == 0U) c.max_forks = 16384U;
    return cabi_specialize(code, code_len, entry_pc, sbpf_ver, cfg, t, unknown_input_mask, &c,
                           c.flags | CABI_SLOT_RESUME, info, facts, NULL, stack_snapshot, heap_snapshot,
                           out);
}

TRJITT_CABI_API int64_t trjitt_host_specialize_for_slot(
    const uint8_t *code, uint64_t code_len, uint64_t entry_pc, uint32_t sbpf_ver,
    const TrjittHostConfig *cfg, const TrjittNativeCtx *t, const uint8_t *unknown_input_mask,
    uint32_t max_prefix_steps, TrjittSlotSpecInfo *info, TrjittHostProgram **out
) {
    TrjittSlotSpecConfig c = { .struct_size = sizeof(c),
                               .max_prefix_steps = max_prefix_steps == 0U ? 4096U : max_prefix_steps };
    TrjittSlotResumeInfo r;
    uint32_t path_slots = 0U;
    if (info != NULL) memset(info, 0, sizeof(*info));
    int64_t rc = cabi_specialize(code, code_len, entry_pc, sbpf_ver, cfg, t, unknown_input_mask, &c, 0U,
                                 &r, NULL, &path_slots, NULL, NULL, out);
    if (rc == 0 && info != NULL) {
        *info = (TrjittSlotSpecInfo){ .certified = r.ok, .prefix_steps = r.residual_prefix_steps,
                                      .kept_slots = r.kept_slots, .path_slots = path_slots,
                                      .total_slots = r.total_slots };
    }
    return rc;
}

TRJITT_CABI_API int64_t trjitt_host_specialize_resume(
    const uint8_t *code, uint64_t code_len, uint64_t entry_pc, uint32_t sbpf_ver,
    const TrjittHostConfig *cfg, const TrjittNativeCtx *t, const uint8_t *unknown_input_mask,
    uint32_t max_prefix_steps, uint32_t flags, TrjittSlotResumeInfo *info,
    uint8_t *stack_snapshot, uint8_t *heap_snapshot, TrjittHostProgram **out
) {
    TrjittSlotSpecConfig c = { .struct_size = sizeof(c),
                               .flags = flags & TRJITT_SLOT_SPEC_STD_MEM_SYSCALLS,
                               .max_prefix_steps = max_prefix_steps == 0U ? 4096U : max_prefix_steps,
                               .max_forks = 1024U };
    return trjitt_host_specialize_slot(code, code_len, entry_pc, sbpf_ver, cfg, t, unknown_input_mask, &c,
                                       info, NULL, stack_snapshot, heap_snapshot, out);
}

TRJITT_CABI_API int64_t trjitt_host_compile(
    const uint8_t *code,
    uint64_t code_len,
    uint64_t entry_pc,
    uint32_t sbpf_ver,
    TrjittHostProgram **out
) {
    return trjitt_host_compile_with_config(code, code_len, entry_pc, sbpf_ver, NULL, out);
}

TRJITT_CABI_API uint64_t trjitt_host_code_len(const TrjittHostProgram *prog) {
    if (!prog || !prog->obj) return 0ULL;
    CabiTier *tier = prog->obj->tier;
    if (tier != NULL) {
        pthread_mutex_lock(&tier->meta_lock);
        if (tier->host_snap_ptr != NULL) {
            uint64_t n = tier->host_snap_len;
            pthread_mutex_unlock(&tier->meta_lock);
            return n;
        }
        pthread_mutex_unlock(&tier->meta_lock);
    }
    return cabi_live_code_len(prog->obj);
}

TRJITT_CABI_API uint64_t trjitt_host_live_code_len(const TrjittHostProgram *prog) {
    if (!prog || prog->is_semantics || !prog->obj) return 0ULL;
    return cabi_live_code_len(prog->obj);
}

TRJITT_CABI_API int trjitt_host_attach_thread(void) {
    return cabi_ensure_lean_thread();
}

TRJITT_CABI_API void trjitt_host_detach_thread(void) {
    if (!g_cabi_lean_ok || !g_cabi_thread_tls_key_ok) return;
    if (pthread_getspecific(g_cabi_thread_tls_key) == CABI_TLS_FOREIGN) {
        (void)pthread_setspecific(g_cabi_thread_tls_key, CABI_TLS_UNATTACHED);
        lean_finalize_thread();
    }
}

TRJITT_CABI_API const uint8_t *trjitt_host_code_ptr(const TrjittHostProgram *prog) {
    return borrow_code(prog ? prog->obj : NULL, NULL, 1);
}

TRJITT_CABI_API trjitt_fn_t trjitt_host_fn_ptr(const TrjittHostProgram *prog) {
    if (!prog || prog->is_semantics || !prog->obj || prog->obj->tier) return NULL;
    CabiGen *gen = __atomic_load_n(&prog->obj->active_gen, __ATOMIC_ACQUIRE);
    if (!gen || !gen->is_final || !gen->fn) return NULL;
    return gen->fn;
}

TRJITT_CABI_API int32_t trjitt_host_active_preset(const TrjittHostProgram *prog) {
    if (!prog) return -1;
    if (prog->is_semantics) return (int32_t)TRJITT_HOST_FLAG_EXEC_SEMANTICS;
    if (!prog->obj) return -1;
    CabiGen *gen = __atomic_load_n(&prog->obj->active_gen, __ATOMIC_ACQUIRE);
    if (!gen) return (int32_t)TRJITT_HOST_FLAG_ASYNC;
    switch (gen->kind) {
        case CABI_GEN_LAZY:    return (int32_t)TRJITT_HOST_FLAG_LAZY;
        case CABI_GEN_COMPACT: return (int32_t)TRJITT_HOST_FLAG_COMPACT;
        case CABI_GEN_QUICK:   return (int32_t)TRJITT_HOST_FLAG_QUICK;
        case CABI_GEN_FULL:    return 0;
        default:               return -1;
    }
}

TRJITT_CABI_API int trjitt_host_is_ready(const TrjittHostProgram *prog) {
    if (!prog) return 0;
    if (prog->is_semantics) return (prog->sem_prog != NULL) ? 1 : 0;
    if (!prog->obj) return 0;
    if (__atomic_load_n(&prog->obj->active_gen, __ATOMIC_ACQUIRE) != NULL) {
        return 1;
    }
    if (prog->obj->tier != NULL &&
        __atomic_load_n(&prog->obj->tier->async_err, __ATOMIC_ACQUIRE) == 0) {
        cabi_nudge_async_enqueue(prog->obj, prog->obj->tier);
    }
    return 0;
}

TRJITT_CABI_API int64_t trjitt_host_async_status(const TrjittHostProgram *prog) {
    if (!prog) return -1;
    if (prog->is_semantics) return (prog->sem_prog != NULL) ? 0 : -1;
    if (!prog->obj) return -1;
    if (__atomic_load_n(&prog->obj->active_gen, __ATOMIC_ACQUIRE) != NULL) {
        return 0;
    }
    if (prog->obj->tier != NULL) {
        int64_t err = __atomic_load_n(&prog->obj->tier->async_err, __ATOMIC_ACQUIRE);
        if (err < 0) return err;
        cabi_nudge_async_enqueue(prog->obj, prog->obj->tier);
    }
    return TRJITT_HOST_NOT_READY;
}

TRJITT_CABI_API void trjitt_host_flush_promotions(void) {
    cabi_flush_promotions_impl();
}

TRJITT_CABI_API void trjitt_host_tier_stats(TrjittTierStats *out_stats) {
    if (!out_stats) return;
    out_stats->bg_quick_completed   = __atomic_load_n(&g_stat_bg_quick_completed, __ATOMIC_RELAXED);
    out_stats->bg_full_completed    = __atomic_load_n(&g_stat_bg_full_completed, __ATOMIC_RELAXED);
    out_stats->bg_queue_drops       = __atomic_load_n(&g_stat_bg_queue_drops, __ATOMIC_RELAXED);
    out_stats->bg_compile_errors    = __atomic_load_n(&g_stat_bg_compile_errors, __ATOMIC_RELAXED);
    out_stats->reclaimed_lazy_gens  = __atomic_load_n(&g_stat_reclaimed_lazy_gens, __ATOMIC_RELAXED);
    out_stats->reclaimed_quick_gens = __atomic_load_n(&g_stat_reclaimed_quick_gens, __ATOMIC_RELAXED);
    out_stats->reclaimed_rx_bytes   = __atomic_load_n(&g_stat_reclaimed_rx_bytes, __ATOMIC_RELAXED);
    out_stats->active_bg_jobs       = __atomic_load_n(&g_bg_started, __ATOMIC_ACQUIRE)
        ? __atomic_load_n(&g_bg_pool.pending_jobs, __ATOMIC_ACQUIRE)
        : 0ULL;
}

TRJITT_CABI_API int64_t trjitt_host_exec_semantics(const TrjittHostProgram *prog, TrjittNativeCtx *ctx) {
    if (prog == NULL || ctx == NULL || !prog->is_semantics || prog->sem_prog == NULL) {
        return -1;
    }
    if (ctx->ext_regions_count > 0ULL &&
        (ctx->ext_regions_ptr == NULL ||
         ctx->ext_regions_count > (uint64_t)(SIZE_MAX / sizeof(TrjittExtRegion)))) {
        return -10;
    }
    if (!cabi_ensure_lean_thread()) return -10;
    ctx->exit_code   = 0U;
    ctx->fault_vaddr = 0ULL;
    ctx->fault_len   = 0U;
    ctx->fault_kind  = TRJITT_FAULT_NONE;
    lean_inc_ref(prog->sem_prog);
    lean_object *io_res = trjitt_cabi_sem_exec(prog->sem_prog, (uint64_t)(uintptr_t)ctx);
    if (!lean_io_result_is_ok(io_res)) {
        lean_dec_ref(io_res);
        return -10;
    }
    uint64_t ec = lean_unbox_uint64(lean_io_result_get_value(io_res));
    lean_dec_ref(io_res);
    return (int64_t)ec;
}

static int64_t live_exec(const TrjittHostProgram *prog, struct TrjittLive *live, TrjittNativeCtx *ctx, uint64_t *stack_end);

static inline int64_t cabi_exec_plain(const TrjittHostProgram *prog, TrjittNativeCtx *ctx) {
    if (prog->is_semantics) {
        return trjitt_host_exec_semantics(prog, ctx);
    }
    if (prog->obj == NULL) return -1;
    /* < 5 ns lock-free Tier-0 fallback check before validating regions or mutating `ctx`: */
    if (__builtin_expect(__atomic_load_n(&prog->obj->active_gen, __ATOMIC_ACQUIRE) == NULL, 0)) {
        CabiTier *tier = prog->obj->tier;
        if (tier != NULL) {
            int64_t err = __atomic_load_n(&tier->async_err, __ATOMIC_ACQUIRE);
            if (err < 0) return err;
            cabi_nudge_async_enqueue(prog->obj, tier);
        }
        return TRJITT_HOST_NOT_READY;
    }
    if (!trjitt_wx_ptr_below_la48(ctx, sizeof(*ctx)) ||
        !trjitt_wx_ptr_below_la48(ctx->rodata_ptr, (size_t)ctx->rodata_len) ||
        !trjitt_wx_ptr_below_la48(ctx->stack_ptr,  (size_t)ctx->stack_len) ||
        !trjitt_wx_ptr_below_la48(ctx->heap_ptr,   (size_t)ctx->heap_len) ||
        !trjitt_wx_ptr_below_la48(ctx->input_ptr,  (size_t)ctx->input_len) ||
        !cabi_stack_covers(prog->obj, ctx)) {
        return -10;
    }
    if (ctx->ext_regions_count > 0ULL) {
        if (ctx->ext_regions_ptr == NULL ||
            ctx->ext_regions_count > (uint64_t)(SIZE_MAX / sizeof(TrjittExtRegion))) {
            return -10;
        }
        size_t table_bytes = (size_t)ctx->ext_regions_count * sizeof(TrjittExtRegion);
        if (!trjitt_wx_ptr_below_la48(ctx->ext_regions_ptr, table_bytes)) {
            return -10;
        }
        for (uint64_t i = 0; i < ctx->ext_regions_count; i++) {
            const TrjittExtRegion *r = &ctx->ext_regions_ptr[i];
            if (!trjitt_wx_ptr_below_la48(r->host_ptr, (size_t)r->len)) {
                return -10;
            }
        }
        trjitt_host_guess_regions(ctx);
    }
    ctx->exit_code   = 0U;
    ctx->fault_vaddr = 0ULL;
    ctx->fault_len   = 0U;
    ctx->fault_kind  = TRJITT_FAULT_NONE;
    return cabi_invoke(prog->obj, ctx);
}

TRJITT_CABI_API int64_t trjitt_host_exec(const TrjittHostProgram *prog, TrjittNativeCtx *ctx) {
    if (prog == NULL || ctx == NULL) return -1;
    if (__builtin_expect(prog->live != NULL, 0)) {
        if (!cabi_units_ok(ctx)) return -10;
        return live_exec(prog, prog->live, ctx, NULL);
    }
    return cabi_exec_plain(prog, ctx);
}

#include "own_stack.h"
#include "region_mem.h"

TRJITT_CABI_API int64_t trjitt_host_exec_program(
    const LeanSvmCompiledProgram *prog, TrjittNativeCtx *ctx
) {
    if (prog == NULL || prog->obj == NULL || ctx == NULL) return -1;
    if (!trjitt_wx_ptr_below_la48(ctx, sizeof(*ctx))) return -10;
    uint8_t *saved_ptr = ctx->rodata_ptr;
    uint64_t saved_len = ctx->rodata_len, saved_addr = ctx->rodata_vaddr;
    ctx->rodata_ptr = prog->obj->rodata_buf;
    ctx->rodata_len = prog->obj->rodata_len;
    ctx->rodata_vaddr = prog->rodata_vaddr;
    const TrjittHostProgram view = { .obj = prog->obj, .live = prog->live };
    int64_t rc = trjitt_host_exec(&view, ctx);
    ctx->rodata_ptr = saved_ptr;
    ctx->rodata_len = saved_len;
    ctx->rodata_vaddr = saved_addr;
    return rc;
}

TRJITT_CABI_API void trjitt_host_free(TrjittHostProgram *prog) {
    if (prog == NULL) return;
    trjitt_host_disable_kinds(prog);
    if (prog->is_semantics) {
        if (prog->sem_prog != NULL) {
            if (g_cabi_lean_ok) (void)cabi_ensure_lean_thread();
            lean_dec_ref(prog->sem_prog);
        }
        free(prog);
        return;
    }
    if (prog->obj) __atomic_store_n(&prog->obj->abandoned, 1U, __ATOMIC_RELEASE);
    cabi_code_obj_release(prog->obj);
    free(prog);
}

/* ============================================================================
 * Native 8-lane AVX-512 lockstep backend: compilation entry points.
 * The runtime that executes the images is `ffi/trjitt_simd8.c`.
 * ============================================================================ */

/* ---- Static contract analysis (`Trjitt.Analysis.analyzeShapeCAbi`) ---- */

extern lean_obj_res trjitt_cabi_analyze_shape(
    lean_obj_arg elf, lean_obj_arg regs_le, uint64_t stack_len, uint64_t heap_len,
    lean_obj_arg input, lean_obj_arg mask, lean_obj_arg acct_table, uint64_t budget);

_Static_assert(sizeof(trjitt_contract_summary_t) == 0x270, "trjitt_contract_summary_t layout");

TRJITT_CABI_API int64_t trjitt_host_analyze_elf(
    const uint8_t *elf,
    uint64_t elf_len,
    const TrjittNativeCtx *t,
    const uint8_t *unknown_input_mask,
    const trjitt_account_slot_t *accounts,
    uint32_t n_accounts,
    uint64_t max_steps,
    trjitt_contract_summary_t *out
) {
    if (out != NULL) memset(out, 0, sizeof(*out));
    if (elf == NULL || elf_len == 0ULL || t == NULL || out == NULL ||
        t->ext_regions_count != 0ULL ||
        (t->input_len != 0ULL && (unknown_input_mask == NULL || t->input_ptr == NULL)) ||
        (n_accounts != 0U && accounts == NULL)) {
        return -1;
    }
    if (!cabi_ensure_lean_thread()) return -10;

    uint8_t regs_le[88];
    for (int i = 0; i < 11; i++) {
        for (int b = 0; b < 8; b++) regs_le[8 * i + b] = (uint8_t)(t->regs[i] >> (8 * b));
    }
    size_t table_len = (size_t)n_accounts * 16U;
    uint8_t *table = (uint8_t *)malloc(table_len != 0U ? table_len : 1U);
    if (table == NULL) return -10;
    for (uint32_t i = 0; i < n_accounts; i++) {
        for (int b = 0; b < 8; b++) {
            table[16U * i + (size_t)b] = (uint8_t)(accounts[i].hdr_off >> (8 * b));
            table[16U * i + 8U + (size_t)b] = (uint8_t)(accounts[i].data_len >> (8 * b));
        }
    }
    struct timespec t0, t1;
    clock_gettime(CLOCK_MONOTONIC, &t0);
    lean_object *res = trjitt_cabi_analyze_shape(
        trjitt_mk_lean_byte_array(elf, (size_t)elf_len),
        trjitt_mk_lean_byte_array(regs_le, sizeof(regs_le)),
        t->stack_len, t->heap_len,
        trjitt_mk_lean_byte_array(t->input_ptr, (size_t)t->input_len),
        trjitt_mk_lean_byte_array(unknown_input_mask, (size_t)t->input_len),
        trjitt_mk_lean_byte_array(table, table_len),
        max_steps);
    clock_gettime(CLOCK_MONOTONIC, &t1);
    free(table);
    if (lean_sarray_size(res) != sizeof(*out)) {
        lean_dec_ref(res);
        return -10;
    }
    memcpy(out, lean_sarray_cptr(res), sizeof(*out));
    lean_dec_ref(res);
    out->analysis_ns = (uint64_t)(t1.tv_sec - t0.tv_sec) * 1000000000ULL +
                       (uint64_t)(t1.tv_nsec - t0.tv_nsec);
    return 0;
}

extern lean_obj_res trjitt_cabi_compile_simd8(
    lean_obj_arg code, uint64_t start_pc, uint32_t sbpf_ver, uint64_t text_vaddr,
    uint32_t max_call_depth, uint32_t stack_frame_size, uint8_t enable_stack_frame_gaps,
    lean_obj_arg syscall_keys, lean_obj_arg func_keys_and_pcs);
extern lean_obj_res trjitt_cabi_compile_simd8_elf(lean_obj_arg elf);
extern int64_t trjitti_simd8_load_image(const uint8_t *image, size_t image_len,
                                        const uint8_t *rodata, uint64_t rodata_len,
                                        uint64_t rodata_vaddr, TrjittSimd8Program **out);

TRJITT_CABI_API int64_t trjitt_host_compile_simd8(
    const uint8_t *code, uint64_t code_len, uint64_t entry_pc, uint32_t sbpf_ver,
    const TrjittHostConfig *cfg,
    const uint32_t *syscall_keys, uint64_t syscall_keys_count,
    const uint32_t *func_keys_and_pcs, uint64_t func_pairs_count,
    TrjittSimd8Program **out
) {
    if (out != NULL) *out = NULL;
    if (code == NULL || out == NULL || code_len == 0ULL || (code_len & 7ULL) != 0ULL ||
        sbpf_ver > 3U || (cfg != NULL && cfg->flags != 0U) ||
        (syscall_keys == NULL && syscall_keys_count != 0ULL) ||
        (func_keys_and_pcs == NULL && func_pairs_count != 0ULL)) {
        return -1;
    }
    if (!cabi_ensure_lean_thread()) return -10;
    uint64_t text_vaddr = (cfg != NULL) ? cfg->text_vaddr
                                        : TRJITT_HOST_DEFAULT_TEXT_VADDR;
    uint32_t max_call_depth = (cfg != NULL) ? cfg->max_call_depth : 64U;
    uint32_t stack_frame_size = (cfg != NULL && cfg->stack_frame_size != 0U)
                                    ? cfg->stack_frame_size : 4096U;
    uint8_t  enable_gaps = (cfg != NULL && cfg->enable_stack_frame_gaps != 0U) ? 1U : 0U;
    lean_object *pair = trjitt_cabi_compile_simd8(
        trjitt_mk_lean_byte_array(code, (size_t)code_len), entry_pc, sbpf_ver, text_vaddr,
        max_call_depth, stack_frame_size, enable_gaps,
        cabi_mk_u32_le_byte_array(syscall_keys, syscall_keys_count),
        cabi_mk_u32_le_byte_array(func_keys_and_pcs, func_pairs_count * 2ULL));
    int64_t status = (int64_t)lean_unbox_uint64(lean_ctor_get(pair, 0));
    if (status == 0) {
        lean_object *image = lean_ctor_get(pair, 1);
        status = trjitti_simd8_load_image(lean_sarray_cptr(image), lean_sarray_size(image),
                                          NULL, 0ULL, 0ULL, out);
    }
    lean_dec_ref(pair);
    return status;
}

TRJITT_CABI_API int64_t trjitt_host_compile_simd8_elf(
    const uint8_t *elf, uint64_t elf_len, TrjittSimd8Program **out
) {
    if (out != NULL) *out = NULL;
    if (elf == NULL || out == NULL || elf_len < 64ULL) return -1;
    if (!cabi_ensure_lean_thread()) return -10;
    lean_object *res = trjitt_cabi_compile_simd8_elf(trjitt_mk_lean_byte_array(elf, (size_t)elf_len));
    lean_object *meta = lean_ctor_get(res, 0);
    if (lean_array_size(meta) < 4U) {
        lean_dec_ref(res);
        return -3;
    }
    int64_t status = (int64_t)lean_unbox_uint64(lean_array_get_core(meta, 0));
    if (status == 0) {
        lean_object *payload = lean_ctor_get(res, 1);
        lean_object *image = lean_ctor_get(payload, 0);
        lean_object *ro = lean_ctor_get(payload, 1);
        status = trjitti_simd8_load_image(
            lean_sarray_cptr(image), lean_sarray_size(image),
            lean_sarray_cptr(ro), (uint64_t)lean_sarray_size(ro),
            lean_unbox_uint64(lean_array_get_core(meta, 3)), out);
    }
    lean_dec_ref(res);
    return status;
}

extern lean_object *trjitt_cabi_certify_program(lean_obj_arg elf);
extern uint32_t trjitt_cabi_certify_fission_tape(lean_obj_arg programs, lean_obj_arg words);

/* The Lean object itself, with one reference that is the caller's. */
TRJITT_CABI_API TrjittCertProgram *trjitt_certify_program(const uint8_t *elf, uint64_t elf_len) {
    if (elf == NULL || !cabi_ensure_lean_thread()) return NULL;
    lean_object *r = trjitt_cabi_certify_program(trjitt_mk_lean_byte_array(elf, (size_t)elf_len));
    if (lean_is_scalar(r)) return NULL;
    lean_object *p = lean_ctor_get(r, 0);
    lean_inc(p);
    lean_dec_ref(r);
    return (TrjittCertProgram *)p;
}

TRJITT_CABI_API void trjitt_certify_program_free(TrjittCertProgram *program) {
    if (program != NULL && cabi_ensure_lean_thread()) lean_dec((lean_object *)program);
}

extern lean_object *trjitt_cabi_scan_intrinsics(lean_obj_arg program);
extern lean_object *trjitt_cabi_certify_intrinsic(lean_obj_arg program, uint64_t entry_pc);

/* Record `i` of five words (`record` in `Trjitt/Decompile/Udiv128Host.lean`). */
static TrjittIntrinsic cabi_intrinsic_at(lean_object *words, uint32_t i) {
    uint64_t w[5];
    memcpy(w, lean_sarray_cptr(words) + 40U * (size_t)i, sizeof(w));
    return (TrjittIntrinsic){w[0], (uint32_t)w[1], (uint32_t)w[2], (uint32_t)w[3], (uint32_t)w[4]};
}

/* One record and the words of its cost (`intrinsicWords` in `Trjitt/Decompile/Udiv128Code.lean`). */
TRJITT_CABI_API int32_t trjitt_certify_intrinsic_cost(TrjittCertProgram *program, uint64_t entry_pc, TrjittIntrinsic *out, uint64_t *words, uint32_t cap) {
    if (program == NULL || out == NULL || (words == NULL && cap != 0U)) return -1;
    if (!cabi_ensure_lean_thread()) return -10;
    lean_inc((lean_object *)program);
    lean_object *r = trjitt_cabi_certify_intrinsic((lean_object *)program, entry_pc);
    const size_t size = lean_sarray_size(r);
    int32_t n = -2;
    if (size >= 40U) {
        *out = cabi_intrinsic_at(r, 0U);
        n = (int32_t)((size - 40U) / 8U);
        if ((uint32_t)n <= cap && n > 0) memcpy(words, lean_sarray_cptr(r) + 40U, (size_t)n * 8U);
    }
    lean_dec_ref(r);
    return n;
}

TRJITT_CABI_API int32_t trjitt_certify_intrinsic(TrjittCertProgram *program, uint64_t entry_pc, TrjittIntrinsic *out) {
    const int32_t n = trjitt_certify_intrinsic_cost(program, entry_pc, out, NULL, 0U);
    return n >= 0 ? 1 : n == -2 ? 0 : n;
}

TRJITT_CABI_API int32_t trjitt_host_scan_intrinsics(const uint8_t *elf, uint64_t elf_len, TrjittIntrinsic *out, uint32_t cap) {
    if (elf == NULL || (out == NULL && cap != 0U)) return -1;
    if (!cabi_ensure_lean_thread()) return -10;
    TrjittCertProgram *p = trjitt_certify_program(elf, elf_len);
    if (p == NULL) return -1;
    lean_object *words = trjitt_cabi_scan_intrinsics((lean_object *)p);
    const uint32_t n = (uint32_t)(lean_sarray_size(words) / 40U);
    for (uint32_t i = 0U; i < n && i < cap; i++) out[i] = cabi_intrinsic_at(words, i);
    lean_dec_ref(words);
    return (int32_t)n;
}

TRJITT_CABI_API int32_t trjitt_certify_fission_tape(
    TrjittCertProgram *const *programs, uint32_t n_programs, const uint64_t *words, uint64_t n_words
) {
    if (words == NULL || n_words == 0ULL || n_words > (SIZE_MAX >> 4) || (n_programs != 0U && programs == NULL)) return -1;
    for (uint32_t i = 0U; i < n_programs; i++) if (programs[i] == NULL) return -1;
    if (!cabi_ensure_lean_thread()) return -10;
    lean_object *ps = lean_alloc_array(n_programs, n_programs);
    for (uint32_t i = 0U; i < n_programs; i++) {
        lean_inc((lean_object *)programs[i]);
        lean_array_set_core(ps, i, (lean_object *)programs[i]);
    }
    const uint32_t rc = trjitt_cabi_certify_fission_tape(
        ps, trjitt_mk_lean_byte_array((const uint8_t *)words, (size_t)n_words * 8U));
    return (rc <= 1U) ? (int32_t)rc : -1;
}

extern lean_object *trjitt_cabi_lower_tapes(lean_obj_arg programs, lean_obj_arg words, uint32_t arch);

TRJITT_CABI_API int64_t trjitt_lower_tapes(
    TrjittCertProgram *const *programs, uint32_t n_programs, const uint64_t *words, uint64_t n_words, uint64_t *out, uint64_t cap
) {
    if (words == NULL || n_words == 0ULL || n_words > (SIZE_MAX >> 4) || (n_programs != 0U && programs == NULL) || (cap != 0ULL && out == NULL)) return -1;
    for (uint32_t i = 0U; i < n_programs; i++) if (programs[i] == NULL) return -1;
    if (!cabi_ensure_lean_thread()) return -10;
    lean_object *ps = lean_alloc_array(n_programs, n_programs);
    for (uint32_t i = 0U; i < n_programs; i++) {
        lean_inc((lean_object *)programs[i]);
        lean_array_set_core(ps, i, (lean_object *)programs[i]);
    }
#if defined(__aarch64__) || defined(_M_ARM64)
    const uint32_t arch = 1U;
#else
    const uint32_t arch = 2U;
#endif
    lean_object *r = trjitt_cabi_lower_tapes(ps, trjitt_mk_lean_byte_array((const uint8_t *)words, (size_t)n_words * 8U), arch);
    const size_t bytes = lean_sarray_size(r), n = (bytes + 7U) / 8U;
    if ((uint64_t)n <= cap && n != 0U) {
        out[n - 1U] = 0ULL;
        memcpy(out, lean_sarray_cptr(r), bytes);
    }
    lean_dec_ref(r);
    return (int64_t)n;
}

extern lean_object *trjitt_cabi_certify_account_roles(lean_obj_arg programs, lean_obj_arg words);

TRJITT_CABI_API int32_t trjitt_certify_account_roles(
    TrjittCertProgram *const *programs, uint32_t n_programs, const uint64_t *words, uint64_t n_words,
    TrjittAccountRole *roles, uint32_t n_roles
) {
    if (words == NULL || n_words == 0ULL || n_words > (SIZE_MAX >> 4) || (n_programs != 0U && programs == NULL) || (n_roles != 0U && roles == NULL)) return -1;
    for (uint32_t i = 0U; i < n_programs; i++) if (programs[i] == NULL) return -1;
    if (!cabi_ensure_lean_thread()) return -10;
    lean_object *ps = lean_alloc_array(n_programs, n_programs);
    for (uint32_t i = 0U; i < n_programs; i++) {
        lean_inc((lean_object *)programs[i]);
        lean_array_set_core(ps, i, (lean_object *)programs[i]);
    }
    lean_object *r = trjitt_cabi_certify_account_roles(
        ps, trjitt_mk_lean_byte_array((const uint8_t *)words, (size_t)n_words * 8U));
    /* a word that says whether the certificate is accepted, then three words for each account */
    const uint64_t n = (uint64_t)lean_sarray_size(r) / 8ULL;
    const uint8_t *p = lean_sarray_cptr(r);
    uint64_t ok = 2ULL;
    if (n != 0ULL) memcpy(&ok, p, 8U);
    int32_t rc = (ok <= 1ULL) ? (int32_t)ok : -1;
    if (rc == 1 && (n - 1ULL) / 3ULL != n_roles) rc = -1;
    if (rc == 1) for (uint32_t i = 0U; i < n_roles; i++) {
        uint64_t v[3];
        memcpy(v, p + 8U + 24U * (size_t)i, 24U);
        roles[i] = (TrjittAccountRole){.role = (uint32_t)v[0], .reserved = 0U, .min_lamports = v[1], .min_amount = v[2]};
    }
    lean_dec_ref(r);
    return rc;
}

extern lean_object *trjitt_cabi_certify_footprint(lean_obj_arg programs, lean_obj_arg words);

TRJITT_CABI_API int64_t trjitt_certify_footprint(
    TrjittCertProgram *const *programs, uint32_t n_programs, const uint64_t *words, uint64_t n_words, uint64_t *out, uint64_t cap
) {
    if (words == NULL || n_words == 0ULL || n_words > (SIZE_MAX >> 4) || (n_programs != 0U && programs == NULL) || (cap != 0ULL && out == NULL)) return -1;
    for (uint32_t i = 0U; i < n_programs; i++) if (programs[i] == NULL) return -1;
    if (!cabi_ensure_lean_thread()) return -10;
    lean_object *ps = lean_alloc_array(n_programs, n_programs);
    for (uint32_t i = 0U; i < n_programs; i++) {
        lean_inc((lean_object *)programs[i]);
        lean_array_set_core(ps, i, (lean_object *)programs[i]);
    }
    lean_object *r = trjitt_cabi_certify_footprint(
        ps, trjitt_mk_lean_byte_array((const uint8_t *)words, (size_t)n_words * 8U));
    /* a word that says whether the certificate is accepted, then the footprint */
    const uint64_t n = (uint64_t)lean_sarray_size(r) / 8ULL;
    uint64_t ok = 2ULL;
    if (n != 0ULL) memcpy(&ok, lean_sarray_cptr(r), 8U);
    int64_t rc = (ok == 0ULL) ? 0 : -1;
    if (ok == 1ULL && n > 1ULL) {
        rc = (int64_t)(n - 1ULL);
        if (n - 1ULL <= cap) memcpy(out, lean_sarray_cptr(r) + 8U, (size_t)(n - 1ULL) * 8U);
    }
    lean_dec_ref(r);
    return rc;
}

extern lean_object *trjitt_cabi_certify_delta_lens(lean_obj_arg programs, lean_obj_arg words, lean_obj_arg run_words);

TRJITT_CABI_API int64_t trjitt_certify_delta_lens(
    TrjittCertProgram *const *programs, uint32_t n_programs,
    const uint64_t *words, uint64_t n_words,
    const uint64_t *run_words, uint64_t n_run_words,
    uint64_t *out, uint64_t cap
) {
    if (words == NULL || n_words == 0ULL || n_words > (SIZE_MAX >> 4) ||
        run_words == NULL || n_run_words == 0ULL || n_run_words > (SIZE_MAX >> 4) ||
        (n_programs != 0U && programs == NULL) || (cap != 0ULL && out == NULL)) return -1;
    for (uint32_t i = 0U; i < n_programs; i++) if (programs[i] == NULL) return -1;
    if (!cabi_ensure_lean_thread()) return -10;
    lean_object *ps = lean_alloc_array(n_programs, n_programs);
    for (uint32_t i = 0U; i < n_programs; i++) {
        lean_inc((lean_object *)programs[i]);
        lean_array_set_core(ps, i, (lean_object *)programs[i]);
    }
    lean_object *r = trjitt_cabi_certify_delta_lens(
        ps,
        trjitt_mk_lean_byte_array((const uint8_t *)words, (size_t)n_words * 8U),
        trjitt_mk_lean_byte_array((const uint8_t *)run_words, (size_t)n_run_words * 8U));
    /* leading status word (0 refused, 1 accepted, 2 malformed), then payload words on 1 */
    const uint64_t n = (uint64_t)lean_sarray_size(r) / 8ULL;
    uint64_t ok = 2ULL;
    if (n != 0ULL) memcpy(&ok, lean_sarray_cptr(r), 8U);
    int64_t rc = (ok == 0ULL) ? 0 : -1;
    if (ok == 1ULL && n > 1ULL) {
        rc = (int64_t)(n - 1ULL);
        if (n - 1ULL <= cap) memcpy(out, lean_sarray_cptr(r) + 8U, (size_t)(n - 1ULL) * 8U);
    }
    lean_dec_ref(r);
    return rc;
}

extern lean_object *trjitt_cabi_keep_run(lean_obj_arg elf, lean_obj_arg job);

TRJITT_CABI_API int64_t trjitt_keep_run(
    const uint8_t *elf, uint64_t elf_len, const uint64_t *job, uint64_t n_job, uint64_t *out, uint64_t n_out
) {
    if (elf == NULL || job == NULL || out == NULL || n_out < 2ULL || n_job > (SIZE_MAX >> 4) || n_out > (uint64_t)(INT64_MAX >> 4)) return -1;
    if (!cabi_ensure_lean_thread()) return -10;
    lean_object *r = trjitt_cabi_keep_run(trjitt_mk_lean_byte_array(elf, (size_t)elf_len),
                                          trjitt_mk_lean_byte_array((const uint8_t *)job, (size_t)n_job * 8U));
    const uint64_t bytes = (uint64_t)lean_sarray_size(r);
    const uint8_t *p = lean_sarray_cptr(r);
    uint64_t tag = 0ULL;
    if (bytes >= 8ULL) memcpy(&tag, p, 8U);
    int64_t rc;
    if (tag == 1ULL) {
        rc = (int64_t)(bytes / 8ULL);
        if ((uint64_t)rc <= n_out) memcpy(out, p, (size_t)bytes);
    } else {
        /* why not, as text */
        const uint64_t room = n_out * 8ULL - 1ULL;
        const uint64_t len = (bytes > 8ULL) ? ((bytes - 8ULL < room) ? bytes - 8ULL : room) : 0ULL;
        memcpy(out, p + ((bytes > 8ULL) ? 8U : 0U), (size_t)len);
        ((char *)out)[len] = '\0';
        rc = 0;
    }
    lean_dec_ref(r);
    return rc;
}

#define TRJITT_KIND_API TRJITT_CABI_API
#include "kind_run.h"
#include "trjitt_kind_behind.h"
#include "kind_behind.h"
/* A run of the image, for `trjitt_host_exec_tracked` on the library's stack if that can be. */
static int64_t cabi_exec_image(const TrjittHostProgram *prog, TrjittNativeCtx *ctx, uint64_t *stack_end) {
    if (stack_end && cabi_exec_own_stack(prog, ctx, stack_end)) return (int64_t)ctx->exit_code;
    if (stack_end) *stack_end = TRJITT_KIND_STACK_LEN;
    return cabi_exec_plain(prog, ctx);
}
#define LIVE_PLAIN(prog, ctx, end) cabi_exec_image((prog), (ctx), (end))
#define LIVE_OF(prog) ((prog)->live)
#define LIVE_OF_ELF(prog) ((prog)->live)
#include "kind_live.h"

/* SPL Token transfers without the VM (`Trjitt/Decompile/TokenKernel.lean`) */
#define TRJITT_TOKEN_KERNEL_EXTERN
#include "../include/trjitt_token.h"

TRJITT_CABI_API uint64_t trjitt_token_transfer(
    const TrjittTokenAccount *accounts, uint32_t n_accounts, const uint8_t *ix_data, uint64_t ix_len
) {
    return trjitt_token_answer(accounts, n_accounts, ix_data, ix_len);
}
