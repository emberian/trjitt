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
#include "../include/trjitt_wx_internal.h"
#include "../include/trjitt_cache_internal.h"

#include <errno.h>
#include <limits.h>
#include <pthread.h>
#ifdef __linux__
#include <sched.h>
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

_Static_assert(sizeof(TrjittNativeCtx) == 0x118, "sizeof(TrjittNativeCtx) == 0x118");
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

extern uint64_t trjitt_cabi_abi_version(uint32_t unused);
extern lean_obj_res trjitt_cabi_parse_elf(lean_obj_arg elf);
extern uint64_t trjitt_cabi_verify_sbpf(lean_obj_arg code, uint32_t sbpf_ver);
extern lean_obj_res trjitt_cabi_compile_code_preset_workers(
    uint32_t workers, uint8_t quick,
    lean_obj_arg code, uint64_t start_pc, uint32_t sbpf_ver, uint32_t arch
);
extern lean_obj_res trjitt_cabi_compile_code_with_config_preset_workers(
    uint32_t workers, uint8_t quick,
    lean_obj_arg code, uint64_t start_pc, uint32_t sbpf_ver, uint32_t arch,
    uint64_t text_vaddr, uint32_t max_call_depth, uint32_t stack_frame_size,
    uint8_t enable_stack_frame_gaps
);
extern lean_obj_res trjitt_cabi_compile_code_with_registries_preset_workers(
    uint32_t workers, uint8_t quick,
    lean_obj_arg code, uint64_t start_pc, uint32_t sbpf_ver, uint32_t arch,
    uint64_t text_vaddr, uint32_t max_call_depth, uint32_t stack_frame_size,
    uint8_t enable_stack_frame_gaps,
    lean_obj_arg syscall_keys, lean_obj_arg func_keys_and_pcs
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
    lean_obj_arg syscall_keys, lean_obj_arg func_keys_and_pcs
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

static uint32_t cabi_effective_workers(void) {
    uint32_t env_t = cabi_env_threads();
    if (env_t >= 1U) return env_t;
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

static pthread_once_t g_cabi_lean_once = PTHREAD_ONCE_INIT;
static int g_cabi_lean_ok = 0;

static void cabi_init_lean_runtime_once(void) {
    lean_initialize_runtime_module();
    lean_object *res = initialize_trjitt_Trjitt_CAbiExports(1 /* builtin */);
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

/* ============================================================================
 * Fast 128-bit content hash (32-byte unrolled folding + fast zero-block skip)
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
    uint64_t entry_pc;
    uint32_t sbpf_ver, arch;
    int elf, configured;
    TrjittHostConfig cfg;
} CabiInput;

typedef struct {
    CabiInput input;
    uint32_t call_count;
    struct CabiCodeObj *full;
    unsigned readers;
    uint8_t *snapshot;
} CabiTier;

static uint32_t cabi_default_mode(void) {
    const char *value = getenv("TRJITT_OPT_PRESET");
    if (value && !strcmp(value, "quick")) return LEAN_SVM_MODE_QUICK;
    if (value && (!strcmp(value, "auto") || !strcmp(value, "tiered"))) return LEAN_SVM_MODE_TIERED;
    if (value && (!strcmp(value, "lazy") || !strcmp(value, "on-the-fly"))) return LEAN_SVM_MODE_ON_THE_FLY;
    if (value && !strcmp(value, "compact")) return LEAN_SVM_MODE_COMPACT;
    return LEAN_SVM_MODE_FULL;
}

static uint32_t cabi_host_mode(const TrjittHostConfig *cfg) {
    uint32_t flags = cfg ? cfg->flags : 0U;
    uint32_t mode_bits = flags & (TRJITT_HOST_FLAG_QUICK | TRJITT_HOST_FLAG_TIERED |
                                  TRJITT_HOST_FLAG_LAZY | TRJITT_HOST_FLAG_COMPACT);
    if ((mode_bits & (mode_bits - 1U)) != 0U) return UINT32_MAX;
    if (mode_bits == TRJITT_HOST_FLAG_QUICK) return LEAN_SVM_MODE_QUICK;
    if (mode_bits == TRJITT_HOST_FLAG_TIERED) return LEAN_SVM_MODE_TIERED;
    if (mode_bits == TRJITT_HOST_FLAG_LAZY) return LEAN_SVM_MODE_ON_THE_FLY;
    if (mode_bits == TRJITT_HOST_FLAG_COMPACT) return LEAN_SVM_MODE_COMPACT;
    return cabi_default_mode();
}

/* The root object owns the verified image, the immutable mappings and
 * a sparse two-level dispatch directory. The mutex protects publication
 * and entry/exit accounting. No lock spans native execution or callbacks.
 * Entry pointers remain stable until the program is destroyed. */
typedef struct LazyImage {
    struct LazyImage *next;
    void *base;
    size_t length;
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
    size_t slots, active, page_size, left, readers;
    int broken;
    uint8_t *next;
    void *runtime;
    const uint8_t *index;
} CabiLazy;

extern lean_obj_res trjitt_lazy_prepare(lean_obj_arg, uint8_t, uint64_t, uint32_t);
extern lean_obj_res trjitt_lazy_prepare_host(
    lean_obj_arg, uint64_t, uint32_t, uint64_t, uint32_t, uint32_t, uint8_t,
    lean_obj_arg, lean_obj_arg
);
extern lean_obj_res trjitt_compact_runtime_workers(uint32_t, lean_obj_arg, uint64_t, uint64_t, uint64_t);
extern lean_obj_res trjitt_lazy_runtime(lean_obj_arg, uint64_t, uint64_t, uint64_t);
extern lean_obj_res trjitt_lazy_function(lean_obj_arg, uint32_t, uint8_t, uint64_t,
                                         uint64_t, lean_obj_arg, lean_obj_arg);

static void lazy_destroy(CabiLazy *p) {
    for (size_t i = 0; i < (p->slots + 255) / 256; ++i) {
        if (p->pages[i]) free(p->pages[i]->slow);
        free(p->pages[i]);
    }
    free(p->pages);
    while (p->images) {
        LazyImage *im = p->images;
        p->images = im->next;
        trjitt_wx_unmap(im->base, im->length);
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
    im->next = p->images;
    p->images = im;
    __atomic_fetch_add(&p->active, n, __ATOMIC_RELEASE);
    return im->base;
}

/* Allocate writable pages in small batches. Knowing the address before
 * linking usually removes every absolute jump veneer from the fragment. */
static int lazy_reserve(CabiLazy *p, size_t need) {
    if (need <= p->left) return 1;
    size_t cap = 16 * p->page_size;
    if (need > cap && !trjitt_wx_round_up_checked(need, p->page_size, &cap)) return 0;
    LazyImage *im = malloc(sizeof(*im));
    if (!im) return 0;
    void *base = mmap(NULL, cap, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (base == MAP_FAILED || !trjitt_wx_ptr_below_la48(base, cap)) {
        if (base != MAP_FAILED) munmap(base, cap);
        free(im);
        return 0;
    }
    *im = (LazyImage){p->images, base, cap};
    p->images = im;
    p->next = base;
    p->left = cap;
    return 1;
}

static lean_object *lazy_link(CabiLazy *p, uint32_t pc, uint32_t slow) {
    lean_inc_ref(p->ir);
    lean_inc_ref(p->helpers);
    lean_inc_ref(p->published);
    return trjitt_lazy_function(p->ir, pc, slow, (uintptr_t)p->runtime,
                                 (uintptr_t)p->next, p->helpers, p->published);
}

/* Under p->lock, before publication, shorten branches and RIP-relative
 * call target loads to already published entries. Keep the local resolver
 * veneer whenever the two mappings are outside rel32 range. Neither
 * previously published code nor the shared runtime is modified. */
static void lazy_bind_links(CabiLazy *p, lean_object *code, lean_object *links) {
    const size_t n = lean_sarray_size(code);
    const uint8_t *data = lean_sarray_cptr(links);
    for (size_t i = 0; i + 8 <= lean_sarray_size(links); i += 8) {
        uint32_t pc, pos;
        memcpy(&pc, data + i, 4);
        memcpy(&pos, data + i + 4, 4);
        if (pc >= p->slots || n < 4 || pos > n - 4) continue;
        LazyPage *page = p->pages[pc >> 8];
        if (!page || !page->entry[pc & 255]) continue;
        /* Both addresses are in the lower LA48 arena. */
        int64_t delta = (int64_t)(uintptr_t)page->entry[pc & 255] -
                        (int64_t)(uintptr_t)(p->next + pos + 4);
        if (delta < INT32_MIN || delta > INT32_MAX) continue;
        int32_t rel = (int32_t)delta;
        memcpy(lean_sarray_cptr(code) + pos, &rel, sizeof(rel));
    }
}

static void *lazy_resolve(CabiLazy *p, uint32_t pc, uint32_t slow) {
    if (pc >= p->slots) return NULL;
    pthread_mutex_lock(&p->lock);
    if (p->broken) {
        pthread_mutex_unlock(&p->lock);
        return NULL;
    }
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
            unsigned rank = __builtin_popcountll(mask & (bit - 1));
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
    /* If another caller can be running code on the last page, seal its
     * tail and publish on fresh pages. Otherwise the only caller is here
     * in the resolver, which lives in a separate immutable runtime image.
     * Entry is serialized with this decision, including recursive calls. */
    if (!fn && p->readers > 1 && p->left) {
        size_t tail = p->left % p->page_size;
        p->left -= tail;
        p->next += tail;
    }
    if (!fn && lazy_reserve(p, 1)) {
        lean_object *r = lazy_link(p, pc, slow);
        size_t n = lean_sarray_size(lean_ctor_get(r, 0));
        if (n > p->left && lazy_reserve(p, n + 512)) {
            lean_dec_ref(r);
            r = lazy_link(p, pc, slow);
        }
        lean_object *code = lean_ctor_get(r, 0);
        lean_object *entries = lean_ctor_get(r, 1);
        n = lean_sarray_size(code);
        if (n && n <= p->left) {
            lazy_bind_links(p, code, lean_ctor_get(r, 2));
            if (trjitt_wx_arena_publish(p->next, lean_sarray_cptr(code), n, p->page_size)
                    == TRJITT_WX_OK) {
                fn = p->next;
                p->left -= n;
                p->next += n;
                __atomic_fetch_add(&p->active, n, __ATOMIC_RELEASE);
            } else {
                /* A failed RX transition may leave a partial page RW.
                 * Unwind through the standalone runtime and fail closed. */
                p->broken = 1;
            }
        }
        if (fn && slow) __atomic_store_n(slot, fn, __ATOMIC_RELEASE);
        if (fn && !slow) {
            for (size_t i = 0; i + 8 <= lean_sarray_size(entries); i += 8) {
                uint32_t key, off;
                memcpy(&key, lean_sarray_cptr(entries) + i, 4);
                memcpy(&off, lean_sarray_cptr(entries) + i + 4, 4);
                if (key >= p->slots || off >= lean_sarray_size(code)) continue;
                LazyPage *q = p->pages[key >> 8];
                if (!q) {
                    q = calloc(1, sizeof(*q));
                    if (!q) continue;
                    __atomic_store_n(&p->pages[key >> 8], q, __ATOMIC_RELEASE);
                }
                lean_sarray_cptr(p->published)[key >> 3] |= 1u << (key & 7);
                __atomic_store_n(&q->entry[key & 255], (uint8_t *)fn + off, __ATOMIC_RELEASE);
            }
        }
        lean_dec_ref(r);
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

static int64_t lazy_run(CabiLazy *p, TrjittNativeCtx *ctx) {
    void *fn = start_runtime(p, 0, 1U);
    if (!fn) return -10;
    pthread_mutex_lock(&p->lock);
    if (p->broken) {
        pthread_mutex_unlock(&p->lock);
        return -10;
    }
    ++p->readers;
    pthread_mutex_unlock(&p->lock);
    ((trjitt_fn_t)fn)(ctx);
    pthread_mutex_lock(&p->lock);
    --p->readers;
    pthread_mutex_unlock(&p->lock);
    return ctx->exit_code == UINT32_MAX ? -10 : (int64_t)ctx->exit_code;
}

typedef struct CabiCodeObj {
    CabiTier   *tier;
    CabiLazy   *lazy;
    uint8_t     quick;
    trjitt_fn_t fn;
    void       *map_base;
    size_t      map_len;
    size_t      code_len;
    uint8_t    *rodata_buf;
    uint64_t    rodata_len;
    uint32_t    refcnt; /* manipulated exclusively via __atomic_* */
} CabiCodeObj;

static pthread_rwlock_t g_cabi_rwlock = PTHREAD_RWLOCK_INITIALIZER;
static CabiCache g_code_cache, g_elf_cache;

static inline void cabi_code_obj_release(CabiCodeObj *obj);

static void cabi_drop_input(CabiInput in) {
    if (in.bytes) lean_dec_ref(in.bytes);
    if (in.syscalls) lean_dec_ref(in.syscalls);
    if (in.functions) lean_dec_ref(in.functions);
}

static void cabi_code_obj_destroy(CabiCodeObj *obj) {
    if (obj == NULL) return;
    trjitt_wx_unmap(obj->map_base, obj->map_len);
    if (obj->tier) {
        cabi_drop_input(obj->tier->input);
        cabi_code_obj_release(obj->tier->full);
        free(obj->tier->snapshot);
        free(obj->tier);
    }
    if (obj->lazy) lazy_destroy(obj->lazy);
    else free(obj->rodata_buf);
    free(obj);
}

static CabiCodeObj *cabi_code_obj_create(
    const uint8_t *bytes, size_t len, uint8_t *rodata_buf, uint64_t rodata_len
) {
    void *mem = NULL;
    size_t map_len = 0;
    if (trjitt_wx_map_code(bytes, len, &mem, &map_len, NULL) != TRJITT_WX_OK) {
        return NULL;
    }
    CabiCodeObj *obj = (CabiCodeObj *)malloc(sizeof(*obj));
    if (obj == NULL) {
        trjitt_wx_unmap(mem, map_len);
        return NULL;
    }
    obj->tier       = NULL;
    obj->lazy       = NULL;
    obj->quick      = 0;
    obj->fn         = (trjitt_fn_t)mem;
    obj->code_len   = len;
    obj->map_base   = mem;
    obj->map_len    = map_len;
    obj->rodata_buf = rodata_buf;
    obj->rodata_len = rodata_len;
    __atomic_store_n(&obj->refcnt, 1U, __ATOMIC_RELAXED);
    return obj;
}

static inline void cabi_code_obj_retain(CabiCodeObj *obj) {
    __atomic_fetch_add(&obj->refcnt, 1U, __ATOMIC_RELAXED);
}

static inline void cabi_code_obj_release(CabiCodeObj *obj) {
    if (obj == NULL) return;
    if (__atomic_sub_fetch(&obj->refcnt, 1U, __ATOMIC_ACQ_REL) == 0U) {
        cabi_code_obj_destroy(obj);
    }
}

#if defined(__GNUC__) || defined(__clang__)
__attribute__((destructor))
static void cabi_caches_teardown(void) {
    pthread_rwlock_wrlock(&g_cabi_rwlock);
    for (uint32_t i = 0; i < CABI_CACHE_SLOTS; ++i) {
        cabi_code_obj_release(g_code_cache.entries[i].obj);
        cabi_code_obj_release(g_elf_cache.entries[i].obj);
    }
    pthread_rwlock_unlock(&g_cabi_rwlock);
}
#endif

/* Invoke outside the cache lock, including on first use and promotion. */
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
        !trjitt_wx_ptr_below_la48(nctx.input_ptr,  (size_t)nctx.input_len)) {
        ctx->exit_code = LEAN_SVM_EXIT_MEM_VIOLATION;
        return -10;
    }
    if (cabi_invoke(obj, &nctx) < 0) return -10;
    trjitt_to_lean_svm_ctx(ctx, &nctx);
    return (int64_t)ctx->exit_code;
}

/* Consume one reference per input. A promotion uses the original ELF's
 * immutable read-only data, so it only needs the replacement machine code. */
typedef struct {
    uint32_t version;
    uint64_t entry_pc, rodata_vaddr;
} CabiElfMeta;

/* Consumes one owned result from either compiler entry point. */
static int64_t cabi_materialize(lean_object *res, int elf, uint8_t quick,
                                CabiCodeObj **out, CabiElfMeta *meta) {
    lean_object *status_obj = lean_ctor_get(res, 0);
    if (elf && lean_array_size(status_obj) < 4U) {
        lean_dec_ref(res);
        return -3;
    }
    int64_t status = (int64_t)lean_unbox_uint64(elf ? lean_array_get_core(status_obj, 0) : status_obj);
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
    CabiCodeObj *obj = cabi_code_obj_create(lean_sarray_cptr(native), len, ro_copy, ro_len);
    lean_dec_ref(res);
    if (!obj) {
        free(ro_copy);
        return -10;
    }
    obj->quick = quick;
    *out = obj;
    return 0;
}

static int64_t cabi_compile_once(CabiInput in, uint8_t quick, uint32_t workers,
                                 CabiCodeObj **out, CabiElfMeta *meta) {
    uint32_t w = (workers < 1U) ? 1U : workers;
    lean_object *res;
    if (in.elf) {
        res = trjitt_cabi_compile_elf_preset_workers(w, quick, in.bytes, in.arch);
    } else if (in.syscalls) {
        res = trjitt_cabi_compile_code_with_registries_preset_workers(
            w, quick, in.bytes, in.entry_pc, in.sbpf_ver, in.arch, in.cfg.text_vaddr,
            in.cfg.max_call_depth, in.cfg.stack_frame_size, !!in.cfg.enable_stack_frame_gaps,
            in.syscalls, in.functions);
    } else if (in.configured) {
        res = trjitt_cabi_compile_code_with_config_preset_workers(
            w, quick, in.bytes, in.entry_pc, in.sbpf_ver, in.arch, in.cfg.text_vaddr,
            in.cfg.max_call_depth, in.cfg.stack_frame_size, !!in.cfg.enable_stack_frame_gaps);
    } else {
        res = trjitt_cabi_compile_code_preset_workers(
            w, quick, in.bytes, in.entry_pc, in.sbpf_ver, in.arch);
    }

    return cabi_materialize(res, in.elf, quick, out, meta);
}

static void cabi_share_input(lean_object *bytes) {
    if (bytes) {
        lean_mark_mt(bytes);
        lean_inc_ref(bytes);
    }
}

static int64_t lazy_prepare(CabiInput in, CabiCodeObj **out, CabiElfMeta *meta) {
    lean_object *r;
    if (!in.elf && (in.syscalls != NULL || in.functions != NULL || in.configured)) {
        lean_object *sys_ba = in.syscalls ? in.syscalls : lean_alloc_sarray(1, 0, 0);
        lean_object *fn_ba  = in.functions ? in.functions : lean_alloc_sarray(1, 0, 0);
        r = trjitt_lazy_prepare_host(
            in.bytes, in.entry_pc, in.sbpf_ver,
            in.cfg.text_vaddr, in.cfg.max_call_depth, in.cfg.stack_frame_size,
            !!in.cfg.enable_stack_frame_gaps, sys_ba, fn_ba);
    } else {
        r = trjitt_lazy_prepare(in.bytes, in.elf, in.entry_pc, in.sbpf_ver);
    }
    lean_object *m = lean_ctor_get(r, 0);
    int64_t rc = (int64_t)lean_unbox_uint64(lean_array_get_core(m, 0));
    if (rc) {
        lean_dec_ref(r);
        return rc;
    }
    size_t slots = lean_unbox_uint64(lean_array_get_core(m, 4));
    CabiCodeObj *obj = calloc(1, sizeof(*obj));
    CabiLazy *p = calloc(1, sizeof(*p));
    LazyPage **pages = calloc((slots + 255) / 256, sizeof(*pages));
    lean_object *payload = lean_ctor_get(r, 1);
    lean_object *ro = lean_ctor_get(payload, 1);
    if (!p || !obj || !pages ||
        !trjitt_wx_ptr_below_la48(lean_sarray_cptr(ro), lean_sarray_size(ro)) ||
        pthread_mutex_init(&p->lock, NULL)) {
        free(obj);
        free(p);
        free(pages);
        lean_dec_ref(r);
        return -10;
    }
    if (meta) {
        meta->version = lean_unbox_uint64(lean_array_get_core(m, 1));
        meta->entry_pc = lean_unbox_uint64(lean_array_get_core(m, 2));
        meta->rodata_vaddr = lean_unbox_uint64(lean_array_get_core(m, 3));
    }
    p->pages = pages;
    p->slots = slots;
    p->page_size = trjitt_wx_page_size();
    size_t mask_size = (slots + 7) / 8;
    p->published = lean_alloc_sarray(1, mask_size, mask_size);
    memset(lean_sarray_cptr(p->published), 0, mask_size);
    lean_mark_mt(p->published);
    p->ir = lean_ctor_get(payload, 0);
    p->ro = ro;
    lean_inc_ref(p->ir);
    lean_inc_ref(ro);
    lean_mark_mt(p->ir);
    lean_mark_mt(ro);
    obj->lazy = p;
    obj->refcnt = 1;
    obj->rodata_buf = lean_sarray_cptr(ro);
    obj->rodata_len = lean_sarray_size(ro);
    lean_dec_ref(r);
    *out = obj;
    return 0;
}

static int64_t cabi_compile_workers(CabiInput in, uint32_t mode, uint32_t workers,
                                    CabiCodeObj **out, CabiElfMeta *meta) {
    if ((mode == LEAN_SVM_MODE_ON_THE_FLY || mode == LEAN_SVM_MODE_COMPACT) &&
        in.arch == TRJITT_ARCH_X86_64) {
        int64_t status = lazy_prepare(in, out, meta);
        if (!status && mode == LEAN_SVM_MODE_COMPACT &&
            !start_runtime((*out)->lazy, 1, workers)) {
            cabi_code_obj_release(*out);
            *out = NULL;
            return -10;
        }
        return status;
    }
    CabiTier *tier = NULL;
    if (mode == LEAN_SVM_MODE_TIERED) {
        tier = calloc(1, sizeof(*tier));
        if (!tier) {
            cabi_drop_input(in);
            return -10;
        }
        cabi_share_input(in.bytes);
        cabi_share_input(in.syscalls);
        cabi_share_input(in.functions);
        tier->input = in;
    }
    int64_t rc = cabi_compile_once(in, mode == LEAN_SVM_MODE_QUICK || tier, workers, out, meta);
    if (!rc) (*out)->tier = tier;
    else if (tier) {
        cabi_drop_input(in);
        free(tier);
    }
    return rc;
}

static int64_t cabi_compile(CabiInput in, uint32_t mode, CabiCodeObj **out, CabiElfMeta *meta) {
    return cabi_compile_workers(in, mode, cabi_effective_workers(), out, meta);
}

static CabiCodeObj *cabi_active(CabiCodeObj *obj) {
    if (!obj->tier) return obj;
    CabiCodeObj *full = __atomic_load_n(&obj->tier->full, __ATOMIC_ACQUIRE);
    return full ? full : obj;
}

/* Called after context validation, outside cache locks. Saturation elects
 * exactly one compiler, including when publication fails. No lock crosses
 * compilation, execution or a host callback. */
static pthread_mutex_t generation_lock = PTHREAD_MUTEX_INITIALIZER;

static void reclaim_quick(CabiCodeObj *obj) {
    if (obj->map_base && !obj->tier->readers &&
        cabi_active(obj) != obj) {
        trjitt_wx_unmap(obj->map_base, obj->map_len);
        obj->map_base = NULL;
        obj->map_len = 0;
    }
}

static int64_t cabi_invoke(CabiCodeObj *obj, TrjittNativeCtx *ctx) {
    if (obj->lazy) return lazy_run(obj->lazy, ctx);
    CabiTier *tier = obj->tier;
    CabiCodeObj *active = cabi_active(obj);
    if (!tier || active != obj) {
        active->fn(ctx);
        return ctx->exit_code;
    }
    uint32_t n = __atomic_load_n(&tier->call_count, __ATOMIC_RELAXED);
    while (n < LEAN_SVM_TIER_THRESHOLD) {
        if (!__atomic_compare_exchange_n(&tier->call_count, &n, n + 1, 1,
                                         __ATOMIC_RELAXED, __ATOMIC_RELAXED)) continue;
        if (n + 1 == LEAN_SVM_TIER_THRESHOLD) {
            uint32_t eff = cabi_effective_workers();
            uint32_t promo_workers = (eff / 2U >= 1U) ? (eff / 2U) : 1U;
            CabiCodeObj *full = NULL;
            int64_t rc = cabi_compile_once(tier->input, 0, promo_workers, &full, NULL);
            tier->input = (CabiInput){0};
            if (!rc) __atomic_store_n(&tier->full, full, __ATOMIC_RELEASE);
        }
        break;
    }
    pthread_mutex_lock(&generation_lock);
    active = cabi_active(obj);
    if (active == obj) ++tier->readers;
    else reclaim_quick(obj);
    pthread_mutex_unlock(&generation_lock);
    active->fn(ctx);
    if (active == obj) {
        pthread_mutex_lock(&generation_lock);
        --tier->readers;
        reclaim_quick(obj);
        pthread_mutex_unlock(&generation_lock);
    }
    return ctx->exit_code;
}

static int64_t cabi_compile_elf_to_obj_workers(
    const uint8_t *elf, uint64_t elf_len, uint32_t arch, uint32_t mode, uint32_t workers,
    CabiCodeObj **out_obj, uint32_t *out_ver, uint64_t *out_entry_pc, uint64_t *out_rodata_vaddr
) {
    if (!cabi_ensure_lean()) return -10;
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
    if (!cabi_ensure_lean()) {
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
    if (!cabi_ensure_lean()) return -10;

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
    if (!cabi_ensure_lean()) return -10;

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
    if (!cabi_ensure_lean()) return -10;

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
    const CabiCacheEntry *hit = cabi_cache_find(&g_code_cache, h1, h2, code_len, 1, entry_pc, sbpf_ver);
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
    if (!cabi_ensure_lean()) return -10;

    CabiInput in = { .bytes = trjitt_mk_lean_byte_array(code, (size_t)code_len),
                     .entry_pc = entry_pc, .sbpf_ver = sbpf_ver, .arch = arch };
    CabiCodeObj *fresh = NULL;
    int64_t status = cabi_compile(in, mode, &fresh, NULL);
    if (status) return status;

    pthread_rwlock_wrlock(&g_cabi_rwlock);
    const CabiCacheEntry *existing = cabi_cache_find(&g_code_cache, h1, h2, code_len, 1, entry_pc, sbpf_ver);
    if (existing != NULL) {
        obj = existing->obj;
        cabi_code_obj_retain(obj);
        pthread_rwlock_unlock(&g_cabi_rwlock);
        cabi_code_obj_destroy(fresh);
    } else {
        obj = fresh; /* caller retains fresh's initial refcnt == 1 */
        cabi_code_obj_retain(obj);
        CabiCodeObj *victim = cabi_cache_insert(&g_code_cache, (CabiCacheEntry){
            .h1 = h1, .h2 = h2, .len = code_len, .entry_pc = entry_pc,
            .sbpf_ver = sbpf_ver, .rodata_vaddr = rodata_vaddr, .obj = obj
        });
        pthread_rwlock_unlock(&g_cabi_rwlock);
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
    const CabiCacheEntry *hit = cabi_cache_find(&g_elf_cache, h1, h2, elf_len, 0, 0, 0);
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

    pthread_rwlock_wrlock(&g_cabi_rwlock);
    const CabiCacheEntry *existing = cabi_cache_find(&g_elf_cache, h1, h2, elf_len, 0, 0, 0);
    if (existing != NULL) {
        obj             = existing->obj;
        entry_pc_cached = existing->entry_pc;
        ro_vaddr_cached = existing->rodata_vaddr;
        cabi_code_obj_retain(obj);
        pthread_rwlock_unlock(&g_cabi_rwlock);
        cabi_code_obj_destroy(fresh);
    } else {
        obj             = fresh; /* caller retains fresh's initial refcnt == 1 */
        entry_pc_cached = entry_pc;
        ro_vaddr_cached = rodata_vaddr;
        cabi_code_obj_retain(obj);
        CabiCodeObj *victim = cabi_cache_insert(&g_elf_cache, (CabiCacheEntry){
            .h1 = h1, .h2 = h2, .len = elf_len, .entry_pc = entry_pc,
            .sbpf_ver = sbpf_ver, .rodata_vaddr = rodata_vaddr, .obj = obj
        });
        pthread_rwlock_unlock(&g_cabi_rwlock);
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
};

static int64_t cabi_make_program(CabiCodeObj *obj, CabiElfMeta meta, LeanSvmCompiledProgram **out_prog) {
    LeanSvmCompiledProgram *prog = (LeanSvmCompiledProgram *)malloc(sizeof(*prog));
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

static int uses_dispatch(uint32_t mode) {
    return mode == LEAN_SVM_MODE_ON_THE_FLY || mode == LEAN_SVM_MODE_COMPACT;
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
    lean_initialize_thread();
    cabi_dispatch_worker_drain((CabiDispatchPool *)arg);
    lean_finalize_thread();
    return NULL;
}

TRJITT_CABI_API int64_t lean_svm_jit_compile_batch_with_mode(
    const LeanSvmJitBatchItem *items, size_t count, LeanSvmJitBatchResult *results
) {
    if (!count) return 0;
    if (!items || !results || count > SIZE_MAX / sizeof(*items) ||
        count > SIZE_MAX / sizeof(*results)) return -1;
    uint32_t arch = trjitt_wx_host_arch();
    if (arch == TRJITT_ARCH_UNKNOWN || !cabi_ensure_lean()) return -10;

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
        if (uses_dispatch(item->mode)) {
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
            lean_object *res = lean_array_get_core(batch, k);
            lean_inc_ref(res);
            CabiCodeObj *obj = NULL;
            CabiElfMeta meta;
            int64_t status = cabi_materialize(res, 1, quick, &obj, &meta);
            if (!status && item->mode == LEAN_SVM_MODE_TIERED) {
                obj->tier = calloc(1, sizeof(*obj->tier));
                if (!obj->tier) {
                    cabi_code_obj_release(obj);
                    status = -10;
                } else {
                    lean_object *bytes = trjitt_mk_lean_byte_array(item->elf, item->elf_len);
                    lean_mark_mt(bytes);
                    obj->tier->input = (CabiInput){ .bytes = bytes, .arch = arch, .elf = 1 };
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

/* Take the snapshot before releasing the generation lock. The program
 * accessor always reports the active generation. The two separate host
 * accessors must keep reporting the same slice across promotion. Only
 * clients requesting quick bytes need a non-executable copy. */
static const uint8_t *borrow_code(CabiCodeObj *obj, uint64_t *len, int stable) {
    if (len) *len = 0;
    if (!obj) return NULL;
    if (obj->tier) {
        pthread_mutex_lock(&generation_lock);
        CabiCodeObj *active = cabi_active(obj);
        if (active == obj || (stable && obj->tier->snapshot)) {
            if (!obj->tier->snapshot) {
                obj->tier->snapshot = malloc(obj->code_len);
                if (obj->tier->snapshot)
                    memcpy(obj->tier->snapshot, obj->map_base, obj->code_len);
            }
            const uint8_t *p = obj->tier->snapshot;
            if (len && p) *len = obj->code_len;
            pthread_mutex_unlock(&generation_lock);
            return p;
        }
        pthread_mutex_unlock(&generation_lock);
        obj = active;
    }
    if (len) *len = obj->code_len;
    return obj->map_base;
}

TRJITT_CABI_API const uint8_t *lean_svm_jit_program_code(
    const LeanSvmCompiledProgram *prog, uint64_t *len
) {
    return borrow_code(prog ? prog->obj : NULL, len, 0);
}

TRJITT_CABI_API uint64_t lean_svm_jit_program_code_len(const LeanSvmCompiledProgram *prog) {
    if (!prog || !prog->obj) return 0;
    if (prog->obj->lazy) return __atomic_load_n(&prog->obj->lazy->active, __ATOMIC_ACQUIRE);
    return cabi_active(prog->obj)->code_len;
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
    *out = prog;
    return 0;
}

static int64_t cabi_finish_host_compile(CabiInput in, const TrjittHostConfig *cfg,
                                        TrjittHostProgram **out) {
    uint32_t mode = cabi_host_mode(cfg);
    if (mode == UINT32_MAX) {
        cabi_drop_input(in);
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

TRJITT_CABI_API int64_t trjitt_host_compile_with_config(
    const uint8_t *code,
    uint64_t code_len,
    uint64_t entry_pc,
    uint32_t sbpf_ver,
    const TrjittHostConfig *cfg,
    TrjittHostProgram **out
) {
    if (cfg != NULL && (cfg->flags & TRJITT_HOST_FLAG_EXEC_SEMANTICS) != 0U) {
        return trjitt_host_compile_with_registries(
            code, code_len, entry_pc, sbpf_ver, cfg, NULL, 0ULL, NULL, 0ULL, out
        );
    }
    if (out != NULL) *out = NULL;
    if (code == NULL || out == NULL || code_len == 0ULL ||
        (code_len & 7ULL) != 0ULL || sbpf_ver > 3U) {
        return -1;
    }
    uint32_t arch = trjitt_wx_host_arch();
    if (arch == TRJITT_ARCH_UNKNOWN) return -1;
    if (!cabi_ensure_lean()) return -10;

    CabiInput in = { .bytes = trjitt_mk_lean_byte_array(code, (size_t)code_len),
                     .entry_pc = entry_pc, .sbpf_ver = sbpf_ver, .arch = arch,
                     .configured = cfg != NULL };
    if (cfg) in.cfg = *cfg;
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
    uint32_t arch = trjitt_wx_host_arch();
    if (!is_sem && arch == TRJITT_ARCH_UNKNOWN) return -1;
    if (!cabi_ensure_lean()) return -10;

    uint64_t text_vaddr = (cfg != NULL) ? cfg->text_vaddr
                                        : ((sbpf_ver == 3U) ? 0ULL : 0x100000000ULL);
    uint32_t max_call_depth = (cfg != NULL) ? cfg->max_call_depth : 64U;
    uint32_t stack_frame_size = (cfg != NULL && cfg->stack_frame_size != 0U)
                                    ? cfg->stack_frame_size : 4096U;
    uint8_t  enable_gaps = (cfg != NULL && cfg->enable_stack_frame_gaps != 0U) ? 1U : 0U;

    lean_object *code_ba = trjitt_mk_lean_byte_array(code, (size_t)code_len);
    lean_object *sys_ba  = cabi_mk_u32_le_byte_array(syscall_keys, syscall_keys_count);
    lean_object *func_ba = cabi_mk_u32_le_byte_array(func_keys_and_pcs, func_pairs_count * 2ULL);
    if (is_sem) {
        lean_object *pair = trjitt_cabi_sem_prepare(
            code_ba, entry_pc, sbpf_ver,
            text_vaddr, max_call_depth, stack_frame_size, enable_gaps,
            sys_ba, func_ba
        ); /* consumes code_ba, sys_ba, func_ba */
        return cabi_finish_sem_prepare(pair, out);
    }
    CabiInput in = {
        .bytes = code_ba, .syscalls = sys_ba, .functions = func_ba,
        .entry_pc = entry_pc, .sbpf_ver = sbpf_ver, .arch = arch,
        .cfg = { .text_vaddr = text_vaddr, .max_call_depth = max_call_depth,
                 .stack_frame_size = stack_frame_size, .enable_stack_frame_gaps = enable_gaps }
    };
    return cabi_finish_host_compile(in, cfg, out);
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
    if (prog && prog->obj && prog->obj->lazy) {
        return __atomic_load_n(&prog->obj->lazy->active, __ATOMIC_ACQUIRE);
    }
    uint64_t len;
    borrow_code(prog ? prog->obj : NULL, &len, 1);
    return len;
}

TRJITT_CABI_API const uint8_t *trjitt_host_code_ptr(const TrjittHostProgram *prog) {
    return borrow_code(prog ? prog->obj : NULL, NULL, 1);
}

TRJITT_CABI_API trjitt_fn_t trjitt_host_fn_ptr(const TrjittHostProgram *prog) {
    return prog && prog->obj && !prog->obj->tier && !prog->obj->lazy ? prog->obj->fn : NULL;
}

TRJITT_CABI_API int32_t trjitt_host_active_preset(const TrjittHostProgram *prog) {
    if (!prog) return -1;
    if (prog->is_semantics) return TRJITT_HOST_FLAG_EXEC_SEMANTICS;
    if (prog->obj && prog->obj->lazy) {
        return prog->obj->lazy->index ? (int32_t)TRJITT_HOST_FLAG_COMPACT
                                      : (int32_t)TRJITT_HOST_FLAG_LAZY;
    }
    return cabi_active(prog->obj)->quick ? TRJITT_HOST_FLAG_QUICK : 0;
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

TRJITT_CABI_API int64_t trjitt_host_exec(const TrjittHostProgram *prog, TrjittNativeCtx *ctx) {
    if (prog == NULL || ctx == NULL) return -1;
    if (prog->is_semantics) {
        return trjitt_host_exec_semantics(prog, ctx);
    }
    if (!trjitt_wx_ptr_below_la48(ctx, sizeof(*ctx)) ||
        !trjitt_wx_ptr_below_la48(ctx->rodata_ptr, (size_t)ctx->rodata_len) ||
        !trjitt_wx_ptr_below_la48(ctx->stack_ptr,  (size_t)ctx->stack_len) ||
        !trjitt_wx_ptr_below_la48(ctx->heap_ptr,   (size_t)ctx->heap_len) ||
        !trjitt_wx_ptr_below_la48(ctx->input_ptr,  (size_t)ctx->input_len)) {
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
    }
    ctx->exit_code   = 0U;
    ctx->fault_vaddr = 0ULL;
    ctx->fault_len   = 0U;
    ctx->fault_kind  = TRJITT_FAULT_NONE;
    return cabi_invoke(prog->obj, ctx);
}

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
    const TrjittHostProgram view = { .obj = prog->obj };
    int64_t rc = trjitt_host_exec(&view, ctx);
    ctx->rodata_ptr = saved_ptr;
    ctx->rodata_len = saved_len;
    ctx->rodata_vaddr = saved_addr;
    return rc;
}

TRJITT_CABI_API void trjitt_host_free(TrjittHostProgram *prog) {
    if (prog == NULL) return;
    if (prog->is_semantics) {
        if (prog->sem_prog != NULL) {
            lean_dec_ref(prog->sem_prog);
        }
        free(prog);
        return;
    }
    cabi_code_obj_release(prog->obj);
    free(prog);
}
