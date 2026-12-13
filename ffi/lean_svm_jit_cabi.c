/*
 * lean_svm_jit_cabi.c
 * Drop-in implementation of all 10 `include/lean_svm_jit.h` C ABI entrypoints
 * backed by verified Lean 4 `Trjitt.CAbiExports` (`@[export trjitt_cabi_*]`)
 * and a persistent, thread-safe, zero-alloc W^X native code arena cache.
 */
#include "lean_svm_jit.h"
#include "trjitt_host.h"

#include <lean/lean.h>
#include <pthread.h>
#include <stddef.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>

#if defined(__APPLE__)
#include <libkern/OSCacheControl.h>
#endif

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
typedef void (*trjitt_fn_t)(TrjittNativeCtx *);

_Static_assert(sizeof(TrjittNativeCtx) == 0xF8, "sizeof(TrjittNativeCtx) == 0xF8");
_Static_assert(offsetof(TrjittNativeCtx, stack_wptr) == 0xC8, "TrjittNativeCtx.stack_wptr");
_Static_assert(offsetof(TrjittNativeCtx, halt_pc) == 0xC0, "TrjittNativeCtx.halt_pc");
_Static_assert(offsetof(TrjittNativeCtx, rodata_vaddr) == 0xA8, "TrjittNativeCtx.rodata_vaddr");
_Static_assert(offsetof(TrjittNativeCtx, syscall_trampoline) == 0xB0, "TrjittNativeCtx.syscall_trampoline");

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
extern lean_object *initialize_trjitt_Trjitt_CAbiExports(uint8_t builtin);

extern uint64_t trjitt_cabi_abi_version(uint32_t unused);
extern lean_obj_res trjitt_cabi_parse_elf(lean_obj_arg elf);
extern uint64_t trjitt_cabi_verify_sbpf(lean_obj_arg code, uint32_t sbpf_ver);
extern lean_obj_res trjitt_cabi_compile_code(
    lean_obj_arg code, uint64_t start_pc, uint32_t sbpf_ver, uint32_t arch
);
extern lean_obj_res trjitt_cabi_compile_elf(lean_obj_arg elf, uint32_t arch);

#define TRJITT_CABI_LA48_LIMIT (1ULL << 47)

#if defined(__GNUC__) || defined(__clang__)
#define TRJITT_CABI_API __attribute__((visibility("default")))
#else
#define TRJITT_CABI_API LEAN_EXPORT
#endif

static inline uint32_t cabi_host_arch(void) {
#if defined(__aarch64__) || defined(_M_ARM64)
    return 1U;
#elif defined(__x86_64__) || defined(_M_X64)
    return 2U;
#else
    return 0U;
#endif
}

static inline int cabi_ptr_below_la48(const void *ptr, size_t len) {
    if (len == 0) return 1;
    if (ptr == NULL) return 0;
    uint64_t start = (uint64_t)(uintptr_t)ptr;
    if (start >= TRJITT_CABI_LA48_LIMIT) return 0;
    if ((uint64_t)len >= (TRJITT_CABI_LA48_LIMIT - start)) return 0;
    return 1;
}

/* ============================================================================
 * Thread-safe one-time Lean 4 runtime initialization
 * ============================================================================ */

static pthread_once_t g_cabi_lean_once = PTHREAD_ONCE_INIT;
static int g_cabi_lean_ok = 0;

static void cabi_init_lean_runtime_once(void) {
    lean_initialize_runtime_module();
    lean_object *res = initialize_trjitt_Trjitt_CAbiExports(1 /* builtin */);
    if (lean_io_result_is_ok(res)) {
        lean_dec_ref(res);
        lean_io_mark_end_initialization();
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

static lean_object *cabi_mk_byte_array(const uint8_t *buf, size_t len) {
    lean_object *ba = lean_alloc_sarray(1, len, len);
    if (len > 0 && buf != NULL) {
        memcpy(lean_sarray_cptr(ba), buf, len);
    }
    return ba;
}

/* ============================================================================
 * Fast 128-bit content hash (64-bit word folding; >15 GB/s on ARM64/x86-64)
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
 * Persistent Zero-Alloc W^X Native Code Arena & Compiled Program Cache
 * ============================================================================ */

#define CABI_ARENA_CODE_CAP  (16U * 1024U * 1024U)
#define CABI_CACHE_SLOTS     256U
#define CABI_CACHE_MASK      (CABI_CACHE_SLOTS - 1U)
#define CABI_CACHE_MAX_LOAD  192U

typedef struct {
    int         occupied;
    uint64_t    h1;
    uint64_t    h2;
    uint64_t    code_len;
    uint64_t    entry_pc;
    uint32_t    sbpf_ver;
    trjitt_fn_t fn;
} CabiCodeCacheEntry;

typedef struct {
    int         occupied;
    uint64_t    h1;
    uint64_t    h2;
    uint64_t    elf_len;
    uint32_t    sbpf_ver;
    uint64_t    entry_pc;
    uint64_t    rodata_vaddr;
    uint8_t    *rodata_buf;
    uint64_t    rodata_len;
    trjitt_fn_t fn;
} CabiElfCacheEntry;

static pthread_mutex_t g_cabi_mu = PTHREAD_MUTEX_INITIALIZER;
static uint8_t *g_arena_base = NULL;
static size_t   g_arena_cap  = 0;
static size_t   g_arena_used = 0;
static size_t   g_page_sz    = 4096U;

static CabiCodeCacheEntry g_code_cache[CABI_CACHE_SLOTS];
static uint32_t           g_code_cache_count = 0;

static CabiElfCacheEntry  g_elf_cache[CABI_CACHE_SLOTS];
static uint32_t           g_elf_cache_count = 0;

#if defined(__linux__) && defined(__aarch64__)
static void cabi_arm64_linux_sync_icache(void *start, size_t len) {
    if (len == 0) return;
    uint64_t ctr_el0 = 0;
    __asm__ volatile("mrs %0, ctr_el0" : "=r"(ctr_el0));
    uintptr_t dline = (uintptr_t)4U << ((ctr_el0 >> 16) & 0xFU);
    uintptr_t iline = (uintptr_t)4U << (ctr_el0 & 0xFU);
    if (dline == 0) dline = 64;
    if (iline == 0) iline = 64;
    uintptr_t beg = (uintptr_t)start;
    uintptr_t end = beg + len;
    for (uintptr_t addr = beg & ~(dline - 1); addr < end; addr += dline) {
        __asm__ volatile("dc cvau, %0" :: "r"(addr) : "memory");
    }
    __asm__ volatile("dsb ish" ::: "memory");
    for (uintptr_t addr = beg & ~(iline - 1); addr < end; addr += iline) {
        __asm__ volatile("ic ivau, %0" :: "r"(addr) : "memory");
    }
    __asm__ volatile("dsb ish" ::: "memory");
    __asm__ volatile("isb" ::: "memory");
}
#endif

/* Allocate a fresh LA48-verified W^X arena chunk (caller holds `g_cabi_mu`). */
static int cabi_alloc_arena_locked(size_t min_cap) {
    long ps = sysconf(_SC_PAGESIZE);
    g_page_sz = (ps > 0) ? (size_t)ps : 4096U;
    size_t req = (min_cap > CABI_ARENA_CODE_CAP) ? min_cap : CABI_ARENA_CODE_CAP;
    size_t cap = ((req + g_page_sz - 1U) / g_page_sz) * g_page_sz;
#if defined(__APPLE__) && (defined(__aarch64__) || defined(_M_ARM64))
    void *mem = mmap(NULL, cap, PROT_READ | PROT_WRITE | PROT_EXEC,
                     MAP_PRIVATE | MAP_ANONYMOUS | MAP_JIT, -1, 0);
#else
    void *mem = mmap(NULL, cap, PROT_READ | PROT_EXEC,
                     MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
#endif
    if (mem == MAP_FAILED) return 0;
    if (!cabi_ptr_below_la48(mem, cap)) {
        munmap(mem, cap);
        return 0;
    }
    g_arena_base = (uint8_t *)mem;
    g_arena_cap  = cap;
    g_arena_used = 0;
    return 1;
}

/* Install compiled native machine code into persistent W^X arena (caller holds `g_cabi_mu`).
 * Returns executable function pointer; previously installed pointers remain permanently valid
 * so concurrent threads and re-entrant CPI syscalls never race or deadlock. */
static trjitt_fn_t cabi_arena_install_locked(const uint8_t *bytes, size_t len) {
    if (len == 0) return NULL;
    size_t aligned = (len + 15U) & ~(size_t)15U;
    if (g_arena_base == NULL || aligned > g_arena_cap - g_arena_used) {
        if (!cabi_alloc_arena_locked(aligned)) return NULL;
    }
    uint8_t *dst = g_arena_base + g_arena_used;

#if defined(__APPLE__) && (defined(__aarch64__) || defined(_M_ARM64))
    pthread_jit_write_protect_np(0);
    memcpy(dst, bytes, len);
    pthread_jit_write_protect_np(1);
    sys_icache_invalidate(dst, len);
#else
    uintptr_t p_mask = ~(uintptr_t)(g_page_sz - 1U);
    uintptr_t p_beg = ((uintptr_t)dst) & p_mask;
    uintptr_t p_end = (((uintptr_t)dst + len) + g_page_sz - 1U) & p_mask;
    size_t p_len = (size_t)(p_end - p_beg);
    if (mprotect((void *)p_beg, p_len, PROT_READ | PROT_WRITE) != 0) {
        return NULL;
    }
    memcpy(dst, bytes, len);
    if (mprotect((void *)p_beg, p_len, PROT_READ | PROT_EXEC) != 0) {
        return NULL;
    }
#if defined(__linux__) && defined(__aarch64__)
    cabi_arm64_linux_sync_icache(dst, len);
#else
    __builtin___clear_cache((char *)dst, (char *)dst + len);
#endif
#endif

    g_arena_used += aligned;
    return (trjitt_fn_t)dst;
}

static const CabiCodeCacheEntry *cabi_code_cache_find_locked(
    uint64_t h1, uint64_t h2, uint64_t code_len, uint64_t entry_pc, uint32_t sbpf_ver
) {
    uint32_t idx = (uint32_t)(h1 ^ entry_pc ^ sbpf_ver) & CABI_CACHE_MASK;
    for (uint32_t probe = 0; probe < CABI_CACHE_SLOTS; probe++) {
        const CabiCodeCacheEntry *e = &g_code_cache[(idx + probe) & CABI_CACHE_MASK];
        if (!e->occupied) return NULL;
        if (e->h1 == h1 && e->h2 == h2 && e->code_len == code_len &&
            e->entry_pc == entry_pc && e->sbpf_ver == sbpf_ver) {
            return e;
        }
    }
    return NULL;
}

static void cabi_code_cache_insert_locked(
    uint64_t h1, uint64_t h2, uint64_t code_len, uint64_t entry_pc, uint32_t sbpf_ver, trjitt_fn_t fn
) {
    if (g_code_cache_count >= CABI_CACHE_MAX_LOAD) {
        memset(g_code_cache, 0, sizeof(g_code_cache));
        g_code_cache_count = 0;
    }
    uint32_t idx = (uint32_t)(h1 ^ entry_pc ^ sbpf_ver) & CABI_CACHE_MASK;
    for (uint32_t probe = 0; probe < CABI_CACHE_SLOTS; probe++) {
        CabiCodeCacheEntry *e = &g_code_cache[(idx + probe) & CABI_CACHE_MASK];
        if (!e->occupied) {
            e->occupied = 1;
            e->h1       = h1;
            e->h2       = h2;
            e->code_len = code_len;
            e->entry_pc = entry_pc;
            e->sbpf_ver = sbpf_ver;
            e->fn       = fn;
            g_code_cache_count++;
            return;
        }
    }
}

static const CabiElfCacheEntry *cabi_elf_cache_find_locked(
    uint64_t h1, uint64_t h2, uint64_t elf_len
) {
    uint32_t idx = (uint32_t)h1 & CABI_CACHE_MASK;
    for (uint32_t probe = 0; probe < CABI_CACHE_SLOTS; probe++) {
        const CabiElfCacheEntry *e = &g_elf_cache[(idx + probe) & CABI_CACHE_MASK];
        if (!e->occupied) return NULL;
        if (e->h1 == h1 && e->h2 == h2 && e->elf_len == elf_len) {
            return e;
        }
    }
    return NULL;
}

static void cabi_elf_cache_insert_locked(
    uint64_t h1, uint64_t h2, uint64_t elf_len,
    uint32_t sbpf_ver, uint64_t entry_pc, uint64_t rodata_vaddr,
    uint8_t *rodata_buf, uint64_t rodata_len, trjitt_fn_t fn
) {
    if (g_elf_cache_count >= CABI_CACHE_MAX_LOAD) {
        /* Retain allocated rodata slabs alive so concurrent executions never dangle. */
        memset(g_elf_cache, 0, sizeof(g_elf_cache));
        g_elf_cache_count = 0;
    }
    uint32_t idx = (uint32_t)h1 & CABI_CACHE_MASK;
    for (uint32_t probe = 0; probe < CABI_CACHE_SLOTS; probe++) {
        CabiElfCacheEntry *e = &g_elf_cache[(idx + probe) & CABI_CACHE_MASK];
        if (!e->occupied) {
            e->occupied     = 1;
            e->h1           = h1;
            e->h2           = h2;
            e->elf_len      = elf_len;
            e->sbpf_ver     = sbpf_ver;
            e->entry_pc     = entry_pc;
            e->rodata_vaddr = rodata_vaddr;
            e->rodata_buf   = rodata_buf;
            e->rodata_len   = rodata_len;
            e->fn           = fn;
            g_elf_cache_count++;
            return;
        }
    }
}

/* Execute pre-installed arena function with exact `LeanSvmJitContext` sync (lock-free!). */
static int64_t cabi_exec_fn(
    trjitt_fn_t fn,
    uint64_t rodata_vaddr,
    LeanSvmJitContext *ctx
) {
    TrjittNativeCtx nctx;
    trjitt_from_lean_svm_ctx(&nctx, ctx, rodata_vaddr);
    if (!cabi_ptr_below_la48(&nctx, sizeof(nctx)) ||
        !cabi_ptr_below_la48(nctx.rodata_ptr, (size_t)nctx.rodata_len) ||
        !cabi_ptr_below_la48(nctx.stack_ptr,  (size_t)nctx.stack_len) ||
        !cabi_ptr_below_la48(nctx.heap_ptr,   (size_t)nctx.heap_len) ||
        !cabi_ptr_below_la48(nctx.input_ptr,  (size_t)nctx.input_len)) {
        ctx->exit_code = LEAN_SVM_EXIT_MEM_VIOLATION;
        return -10;
    }
    fn(&nctx);
    trjitt_to_lean_svm_ctx(ctx, &nctx);
    return (int64_t)ctx->exit_code;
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

    lean_object *elf_ba = cabi_mk_byte_array(elf, (size_t)elf_len);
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

    lean_object *code_ba = cabi_mk_byte_array(code, (size_t)code_len);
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
        (code_len & 7ULL) != 0ULL || sbpf_ver > 3U) {
        return -1;
    }
    uint32_t arch = cabi_host_arch();
    if (arch == 0U) return -1;
    if (!cabi_ensure_lean()) return -10;

    lean_object *code_ba = cabi_mk_byte_array(code, (size_t)code_len);
    lean_object *pair = trjitt_cabi_compile_code(code_ba, start_pc, sbpf_ver, arch); /* consumes code_ba */

    int64_t status = (int64_t)lean_unbox_uint64(lean_ctor_get(pair, 0));
    if (status != 0) {
        lean_dec_ref(pair);
        return -1;
    }
    lean_object *native_ba = lean_ctor_get(pair, 1);
    size_t n_len = lean_sarray_size(native_ba);
    if (n_len == 0) {
        lean_dec_ref(pair);
        return -1;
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
    (void)mode;
    if (code == NULL || ctx == NULL || code_len == 0ULL ||
        (code_len & 7ULL) != 0ULL || sbpf_ver > 3U) {
        return -1;
    }
    uint32_t arch = cabi_host_arch();
    if (arch == 0U) return -10;

    uint64_t entry_pc = ctx->next_pc;
    uint64_t rodata_vaddr = (sbpf_ver == 3U) ? 0ULL : LEAN_SVM_MM_RODATA_START;

    uint64_t h1 = 0, h2 = 0;
    cabi_hash128(code, (size_t)code_len, &h1, &h2);

    /* Fast path: persistent zero-alloc W^X native arena hit (ZERO Lean FFI, ZERO mmap). */
    pthread_mutex_lock(&g_cabi_mu);
    const CabiCodeCacheEntry *hit = cabi_code_cache_find_locked(h1, h2, code_len, entry_pc, sbpf_ver);
    trjitt_fn_t fn = hit ? hit->fn : NULL;
    pthread_mutex_unlock(&g_cabi_mu);
    if (fn != NULL) {
        return cabi_exec_fn(fn, rodata_vaddr, ctx);
    }

    /* Cold path: verify + optimize + compile in Lean, install into persistent W^X arena. */
    if (!cabi_ensure_lean()) return -10;

    lean_object *code_ba = cabi_mk_byte_array(code, (size_t)code_len);
    lean_object *pair = trjitt_cabi_compile_code(code_ba, entry_pc, sbpf_ver, arch); /* consumes code_ba */

    int64_t status = (int64_t)lean_unbox_uint64(lean_ctor_get(pair, 0));
    if (status != 0) {
        lean_dec_ref(pair);
        return status;
    }
    lean_object *native_ba = lean_ctor_get(pair, 1);
    const uint8_t *n_ptr = lean_sarray_cptr(native_ba);
    size_t n_len = lean_sarray_size(native_ba);

    pthread_mutex_lock(&g_cabi_mu);
    const CabiCodeCacheEntry *existing = cabi_code_cache_find_locked(h1, h2, code_len, entry_pc, sbpf_ver);
    if (existing != NULL) {
        fn = existing->fn;
    } else {
        fn = cabi_arena_install_locked(n_ptr, n_len);
        if (fn != NULL) {
            cabi_code_cache_insert_locked(h1, h2, code_len, entry_pc, sbpf_ver, fn);
        }
    }
    pthread_mutex_unlock(&g_cabi_mu);
    lean_dec_ref(pair);

    if (fn == NULL) return -10;
    return cabi_exec_fn(fn, rodata_vaddr, ctx);
}

TRJITT_CABI_API int64_t lean_svm_jit_run_elf(
    const uint8_t *elf,
    uint64_t elf_len,
    uint32_t mode,
    LeanSvmJitContext *ctx
) {
    (void)mode;
    if (elf == NULL || ctx == NULL || elf_len < 64ULL) {
        return -1;
    }
    uint32_t arch = cabi_host_arch();
    if (arch == 0U) return -10;

    uint64_t h1 = 0, h2 = 0;
    cabi_hash128(elf, (size_t)elf_len, &h1, &h2);

    /* Fast path: persistent ELF cache hit -> sub-microsecond native arena execution! */
    pthread_mutex_lock(&g_cabi_mu);
    const CabiElfCacheEntry *hit = cabi_elf_cache_find_locked(h1, h2, elf_len);
    trjitt_fn_t fn = NULL;
    uint8_t *ro_buf = NULL;
    uint64_t ro_len_cached = 0;
    uint64_t entry_pc_cached = 0;
    uint64_t ro_vaddr_cached = 0;
    if (hit != NULL) {
        fn              = hit->fn;
        ro_buf          = hit->rodata_buf;
        ro_len_cached   = hit->rodata_len;
        entry_pc_cached = hit->entry_pc;
        ro_vaddr_cached = hit->rodata_vaddr;
    }
    pthread_mutex_unlock(&g_cabi_mu);
    if (fn != NULL) {
        ctx->rodata_ptr = (uint64_t)(uintptr_t)ro_buf;
        ctx->rodata_len = ro_len_cached;
        ctx->next_pc    = entry_pc_cached;
        return cabi_exec_fn(fn, ro_vaddr_cached, ctx);
    }

    /* Cold path: parse + relocate + verify + optimize + compile via Lean `Trjitt.CAbiExports`. */
    if (!cabi_ensure_lean()) return -10;

    lean_object *elf_ba = cabi_mk_byte_array(elf, (size_t)elf_len);
    lean_object *res = trjitt_cabi_compile_elf(elf_ba, arch); /* consumes elf_ba */

    lean_object *meta_arr = lean_ctor_get(res, 0);
    if (lean_array_size(meta_arr) < 4U) {
        lean_dec_ref(res);
        return -3;
    }
    int64_t status = (int64_t)lean_unbox_uint64(lean_array_get_core(meta_arr, 0));
    if (status != 0) {
        lean_dec_ref(res);
        return status;
    }
    uint32_t sbpf_ver     = (uint32_t)lean_unbox_uint64(lean_array_get_core(meta_arr, 1));
    uint64_t entry_pc     = lean_unbox_uint64(lean_array_get_core(meta_arr, 2));
    uint64_t rodata_vaddr = lean_unbox_uint64(lean_array_get_core(meta_arr, 3));

    lean_object *inner     = lean_ctor_get(res, 1);
    lean_object *rodata_ba = lean_ctor_get(inner, 0);
    lean_object *native_ba = lean_ctor_get(inner, 1);

    size_t ro_len = lean_sarray_size(rodata_ba);
    uint8_t *ro_copy = NULL;
    if (ro_len > 0) {
        ro_copy = (uint8_t *)malloc(ro_len);
        if (ro_copy == NULL || !cabi_ptr_below_la48(ro_copy, ro_len)) {
            free(ro_copy);
            lean_dec_ref(res);
            return -10;
        }
        memcpy(ro_copy, lean_sarray_cptr(rodata_ba), ro_len);
    }

    const uint8_t *n_ptr = lean_sarray_cptr(native_ba);
    size_t n_len = lean_sarray_size(native_ba);

    pthread_mutex_lock(&g_cabi_mu);
    const CabiElfCacheEntry *existing = cabi_elf_cache_find_locked(h1, h2, elf_len);
    if (existing != NULL) {
        free(ro_copy);
        fn              = existing->fn;
        ro_buf          = existing->rodata_buf;
        ro_len_cached   = existing->rodata_len;
        entry_pc_cached = existing->entry_pc;
        ro_vaddr_cached = existing->rodata_vaddr;
    } else {
        fn = cabi_arena_install_locked(n_ptr, n_len);
        if (fn != NULL) {
            cabi_elf_cache_insert_locked(
                h1, h2, elf_len, sbpf_ver, entry_pc, rodata_vaddr,
                ro_copy, (uint64_t)ro_len, fn
            );
            ro_buf          = ro_copy;
            ro_len_cached   = (uint64_t)ro_len;
            entry_pc_cached = entry_pc;
            ro_vaddr_cached = rodata_vaddr;
        } else {
            free(ro_copy);
        }
    }
    pthread_mutex_unlock(&g_cabi_mu);
    lean_dec_ref(res);

    if (fn == NULL) return -10;
    ctx->rodata_ptr = (uint64_t)(uintptr_t)ro_buf;
    ctx->rodata_len = ro_len_cached;
    ctx->next_pc    = entry_pc_cached;
    return cabi_exec_fn(fn, ro_vaddr_cached, ctx);
}

/* ============================================================================
 * Exports 7..10: Drop-in `mmap`-backed LiteSVM Runtime C ABI
 * ============================================================================ */

#define LITESVM_STACK_OFF  0x01000ULL
#define LITESVM_STACK_LEN  0x10000ULL
#define LITESVM_HEAP_OFF   0x11000ULL
#define LITESVM_HEAP_LEN   0x08000ULL
#define LITESVM_INPUT_OFF  0x19000ULL
#define LITESVM_INPUT_LEN  0x10000ULL
#define LITESVM_MMAP_SIZE  0x29000ULL

struct LiteSvmInstance {
    LeanSvmJitContext ctx; /* offset 0: `litesvm_context(vm) == (LeanSvmJitContext *)vm` */
};

_Static_assert(offsetof(struct LiteSvmInstance, ctx) == 0, "LiteSvmInstance.ctx at offset 0");
_Static_assert(sizeof(struct LiteSvmInstance) <= LITESVM_STACK_OFF, "ctx fits in first page");

TRJITT_CABI_API LiteSvmInstance *litesvm_new(void) {
    void *mem = mmap(NULL, (size_t)LITESVM_MMAP_SIZE, PROT_READ | PROT_WRITE,
                     MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (mem == MAP_FAILED) return NULL;
    if (!cabi_ptr_below_la48(mem, (size_t)LITESVM_MMAP_SIZE)) {
        munmap(mem, (size_t)LITESVM_MMAP_SIZE);
        return NULL;
    }
    uint8_t *base = (uint8_t *)mem;
    LiteSvmInstance *vm = (LiteSvmInstance *)mem;
    memset(&vm->ctx, 0, sizeof(vm->ctx));
    vm->ctx.stack_ptr    = (uint64_t)(uintptr_t)(base + LITESVM_STACK_OFF);
    vm->ctx.stack_len    = LITESVM_STACK_LEN;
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

    LeanSvmJitContext *ctx = &vm->ctx;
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
    ctx->regs[10]     = LEAN_SVM_MM_STACK_START + 4096ULL;
    ctx->cu_remaining = cu_limit;
    ctx->exit_code    = 0U;
    ctx->syscall_id   = 0U;
    ctx->next_pc      = 0ULL;
    ctx->call_depth   = 0ULL;

    int64_t rc = lean_svm_jit_run_elf(elf, elf_len, LEAN_SVM_MODE_ON_THE_FLY, ctx);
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
    trjitt_fn_t fn;
    void       *map_base;
    size_t      map_len;
    uint64_t    code_len;
};

TRJITT_CABI_API uint64_t trjitt_host_ctx_size(void) {
    return (uint64_t)sizeof(TrjittNativeCtx);
}

/* Map `len` bytes of native code into a fresh LA48 W^X mapping; NULL on failure. */
static void *cabi_host_map_code(const uint8_t *bytes, size_t len, size_t *out_map_len) {
    long ps = sysconf(_SC_PAGESIZE);
    size_t page = (ps > 0) ? (size_t)ps : 4096U;
    size_t map_len = ((len + page - 1U) / page) * page;
#if defined(__APPLE__) && (defined(__aarch64__) || defined(_M_ARM64))
    void *mem = mmap(NULL, map_len, PROT_READ | PROT_WRITE | PROT_EXEC,
                     MAP_PRIVATE | MAP_ANONYMOUS | MAP_JIT, -1, 0);
    if (mem == MAP_FAILED) return NULL;
    if (!cabi_ptr_below_la48(mem, map_len)) { munmap(mem, map_len); return NULL; }
    pthread_jit_write_protect_np(0);
    memcpy(mem, bytes, len);
    pthread_jit_write_protect_np(1);
    sys_icache_invalidate(mem, len);
#else
    void *mem = mmap(NULL, map_len, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (mem == MAP_FAILED) return NULL;
    if (!cabi_ptr_below_la48(mem, map_len)) { munmap(mem, map_len); return NULL; }
    memcpy(mem, bytes, len);
    if (mprotect(mem, map_len, PROT_READ | PROT_EXEC) != 0) { munmap(mem, map_len); return NULL; }
#if defined(__linux__) && defined(__aarch64__)
    cabi_arm64_linux_sync_icache(mem, len);
#else
    __builtin___clear_cache((char *)mem, (char *)mem + len);
#endif
#endif
    *out_map_len = map_len;
    return mem;
}

TRJITT_CABI_API int64_t trjitt_host_compile(
    const uint8_t *code,
    uint64_t code_len,
    uint64_t entry_pc,
    uint32_t sbpf_ver,
    TrjittHostProgram **out
) {
    if (out != NULL) *out = NULL;
    if (code == NULL || out == NULL || code_len == 0ULL ||
        (code_len & 7ULL) != 0ULL || sbpf_ver > 3U) {
        return -1;
    }
    uint32_t arch = cabi_host_arch();
    if (arch == 0U) return -1;
    if (!cabi_ensure_lean()) return -10;

    lean_object *code_ba = cabi_mk_byte_array(code, (size_t)code_len);
    lean_object *pair = trjitt_cabi_compile_code(code_ba, entry_pc, sbpf_ver, arch); /* consumes code_ba */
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
    size_t map_len = 0;
    void *mem = cabi_host_map_code(lean_sarray_cptr(native_ba), n_len, &map_len);
    lean_dec_ref(pair);
    if (mem == NULL) return -10;

    TrjittHostProgram *prog = (TrjittHostProgram *)malloc(sizeof(*prog));
    if (prog == NULL) {
        munmap(mem, map_len);
        return -10;
    }
    prog->fn = (trjitt_fn_t)mem;
    prog->map_base = mem;
    prog->map_len = map_len;
    prog->code_len = (uint64_t)n_len;
    *out = prog;
    return 0;
}

TRJITT_CABI_API uint64_t trjitt_host_code_len(const TrjittHostProgram *prog) {
    return prog ? prog->code_len : 0ULL;
}

TRJITT_CABI_API int64_t trjitt_host_exec(const TrjittHostProgram *prog, TrjittNativeCtx *ctx) {
    if (prog == NULL || ctx == NULL) return -1;
    if (!cabi_ptr_below_la48(ctx, sizeof(*ctx)) ||
        !cabi_ptr_below_la48(ctx->rodata_ptr, (size_t)ctx->rodata_len) ||
        !cabi_ptr_below_la48(ctx->stack_ptr,  (size_t)ctx->stack_len) ||
        !cabi_ptr_below_la48(ctx->heap_ptr,   (size_t)ctx->heap_len) ||
        !cabi_ptr_below_la48(ctx->input_ptr,  (size_t)ctx->input_len)) {
        return -10;
    }
    ctx->exit_code = 0U;
    prog->fn(ctx);
    return (int64_t)ctx->exit_code;
}

TRJITT_CABI_API void trjitt_host_free(TrjittHostProgram *prog) {
    if (prog == NULL) return;
    munmap(prog->map_base, prog->map_len);
    free(prog);
}
