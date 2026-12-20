/*
 * trjitt_wx_internal.h
 * Internal single-source W^X code mapping, I-cache synchronization, canonical LA48
 * (`< 2^47`) user-VA validation, host-arch detection, and Lean `ByteArray` helper
 * primitives shared by `ffi/trjitt_ffi.c` and `ffi/lean_svm_jit_cabi.c`.
 *
 * Not part of the public embedding API (`include/trjitt_host.h`, `include/lean_svm_jit.h`).
 */
#ifndef TRJITT_WX_INTERNAL_H
#define TRJITT_WX_INTERNAL_H

#include <lean/lean.h>
#include <stddef.h>
#include <stdint.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>

#if defined(__APPLE__)
#include <libkern/OSCacheControl.h>
#include <pthread.h>
#endif

/*
 * Canonical 48-bit user virtual-address bound: every mapped code/context/guest buffer
 * `[ptr, ptr + len)` AND its one-past-end pointer `ptr + len` must lie strictly below `2^47`
 * (`0x0000800000000000ULL`), i.e. `ptr + len < 2^47`.
 *
 * Mirrors the mechanized `HostSpan.canonicalLa48` invariant in `Trjitt.Emit.MemAndCallSim.Arena`.
 */
#define TRJITT_LA48_USER_LIMIT (1ULL << 47)

/* Host ISA identifiers shared between C and Lean (`Trjitt.NativeExec.HostArch` / `CAbiExports`). */
#define TRJITT_ARCH_UNKNOWN 0U
#define TRJITT_ARCH_ARM64   1U
#define TRJITT_ARCH_X86_64  2U

/* Result codes returned by `trjitt_wx_map_code` and `trjitt_wx_alloc_arena`. */
#define TRJITT_WX_OK           0
#define TRJITT_WX_ERR_ARGS    -1
#define TRJITT_WX_ERR_MMAP    -2
#define TRJITT_WX_ERR_LA48    -3
#define TRJITT_WX_ERR_MPROTECT -4

static inline uint32_t trjitt_wx_host_arch(void) {
#if defined(__aarch64__) || defined(_M_ARM64)
    return TRJITT_ARCH_ARM64;
#elif defined(__x86_64__) || defined(_M_X64)
    return TRJITT_ARCH_X86_64;
#else
    return TRJITT_ARCH_UNKNOWN;
#endif
}

/*
 * Overflow-safe check of `ptr + len < 2^47` (bytes `[ptr, ptr + len)` AND the one-past-end
 * pointer are canonical). Never computes `ptr + len` itself.
 */
static inline int trjitt_wx_ptr_below_la48(const void *ptr, size_t len) {
    if (len == 0) return 1;
    if (ptr == NULL) return 0;
    uint64_t start = (uint64_t)(uintptr_t)ptr;
    if (start >= TRJITT_LA48_USER_LIMIT) return 0;
    if ((uint64_t)len >= (TRJITT_LA48_USER_LIMIT - start)) return 0;
    return 1;
}

static inline size_t trjitt_wx_page_size(void) {
    long ps = sysconf(_SC_PAGESIZE);
    return (ps > 0) ? (size_t)ps : 4096U;
}

static inline int trjitt_wx_round_up_checked(size_t val, size_t align, size_t *out) {
    if (align == 0 || out == NULL) return 0;
    if (val > SIZE_MAX - (align - 1U)) return 0;
    *out = ((val + align - 1U) / align) * align;
    return 1;
}

#if defined(__linux__) && defined(__aarch64__)
/*
 * Explicit ARMv8-A Linux I-cache coherency sequence (ARM ARM B2.4.4 / SafeJIT s8):
 * read `CTR_EL0` for minimum D-cache & I-cache line sizes, clean D-cache lines to PoU
 * (`dc cvau`), barrier (`dsb ish`), invalidate I-cache lines to PoU (`ic ivau`),
 * barrier (`dsb ish`), and synchronize instruction stream (`isb`).
 */
static inline void trjitt_wx_arm64_linux_sync_icache(void *start, size_t len) {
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

static inline void trjitt_wx_sync_icache(void *start, size_t len) {
    if (len == 0 || start == NULL) return;
#if defined(__APPLE__) && (defined(__aarch64__) || defined(_M_ARM64))
    sys_icache_invalidate(start, len);
#elif defined(__linux__) && defined(__aarch64__)
    trjitt_wx_arm64_linux_sync_icache(start, len);
#else
    __builtin___clear_cache((char *)start, (char *)start + len);
#endif
}

#if defined(__linux__) && defined(__x86_64__)
__attribute__((visibility("hidden")))
void *trjitt_wx_take_pages(size_t len, size_t page);
#endif

/*
 * Map `len` bytes of native code into a fresh page-aligned, LA48-checked dedicated W^X
 * mapping that transitions RW -> RX ONCE before publication. Live executable pages are
 * never re-`mprotect`ed back to RW, eliminating any Linux multi-threaded W^X `SIGSEGV` race.
 */
static inline int trjitt_wx_map_code(
    const uint8_t *bytes,
    size_t len,
    void **out_mem,
    size_t *out_map_len,
    uint64_t *out_bad_addr
) {
    if (out_mem != NULL) *out_mem = NULL;
    if (out_map_len != NULL) *out_map_len = 0;
    if (out_bad_addr != NULL) *out_bad_addr = 0;
    if (bytes == NULL || len == 0 || out_mem == NULL || out_map_len == NULL) {
        return TRJITT_WX_ERR_ARGS;
    }

    size_t page = trjitt_wx_page_size();
    size_t map_len = 0;
    if (!trjitt_wx_round_up_checked(len, page, &map_len) || map_len == 0) {
        return TRJITT_WX_ERR_ARGS;
    }

#if defined(__APPLE__) && (defined(__aarch64__) || defined(_M_ARM64))
    void *mem = mmap(NULL, map_len, PROT_READ | PROT_WRITE | PROT_EXEC,
                     MAP_PRIVATE | MAP_ANONYMOUS | MAP_JIT, -1, 0);
    if (mem == MAP_FAILED) return TRJITT_WX_ERR_MMAP;
    if (!trjitt_wx_ptr_below_la48(mem, map_len)) {
        if (out_bad_addr != NULL) *out_bad_addr = (uint64_t)(uintptr_t)mem;
        *out_map_len = map_len;
        munmap(mem, map_len);
        return TRJITT_WX_ERR_LA48;
    }
    pthread_jit_write_protect_np(0);
    memcpy(mem, bytes, len);
    pthread_jit_write_protect_np(1);
    trjitt_wx_sync_icache(mem, len);
#else
#if defined(__linux__) && defined(__x86_64__)
    void *mem = trjitt_wx_take_pages(map_len, page);
#else
    void *mem = mmap(NULL, map_len, PROT_READ | PROT_WRITE,
                     MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
#endif
    if (mem == MAP_FAILED) return TRJITT_WX_ERR_MMAP;
    if (!trjitt_wx_ptr_below_la48(mem, map_len)) {
        if (out_bad_addr != NULL) *out_bad_addr = (uint64_t)(uintptr_t)mem;
        *out_map_len = map_len;
        munmap(mem, map_len);
        return TRJITT_WX_ERR_LA48;
    }
#if defined(__linux__) && defined(__x86_64__) && defined(MADV_HUGEPAGE)
    /* Best effort before first touch. Ordinary pages remain valid. */
    if (map_len >= 256U * 1024U) (void)madvise(mem, map_len, MADV_HUGEPAGE);
#endif
    memcpy(mem, bytes, len);
    if (mprotect(mem, map_len, PROT_READ | PROT_EXEC) != 0) {
        munmap(mem, map_len);
        return TRJITT_WX_ERR_MPROTECT;
    }
    trjitt_wx_sync_icache(mem, len);
#endif
    *out_mem = mem;
    *out_map_len = map_len;
    return TRJITT_WX_OK;
}

static inline void trjitt_wx_unmap(void *mem, size_t map_len) {
    if (mem != NULL && map_len > 0) {
        munmap(mem, map_len);
    }
}

/*
 * Allocate a persistent W^X code arena mapping (`MAP_JIT` on Apple Silicon; RX on Linux)
 * verified strictly below LA48 (`< 2^47`). Caller passes a page-aligned `code_cap > 0`.
 */
static inline int trjitt_wx_alloc_arena(
    size_t code_cap,
    void **out_mem,
    uint64_t *out_bad_addr
) {
    if (out_mem != NULL) *out_mem = NULL;
    if (out_bad_addr != NULL) *out_bad_addr = 0;
    if (code_cap == 0 || out_mem == NULL) return TRJITT_WX_ERR_ARGS;

#if defined(__APPLE__) && (defined(__aarch64__) || defined(_M_ARM64))
    void *mem = mmap(NULL, code_cap, PROT_READ | PROT_WRITE | PROT_EXEC,
                     MAP_PRIVATE | MAP_ANONYMOUS | MAP_JIT, -1, 0);
#else
    void *mem = mmap(NULL, code_cap, PROT_READ | PROT_EXEC,
                     MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
#endif
    if (mem == MAP_FAILED) return TRJITT_WX_ERR_MMAP;
    if (!trjitt_wx_ptr_below_la48(mem, code_cap)) {
        if (out_bad_addr != NULL) *out_bad_addr = (uint64_t)(uintptr_t)mem;
        munmap(mem, code_cap);
        return TRJITT_WX_ERR_LA48;
    }
    *out_mem = mem;
    return TRJITT_WX_OK;
}

/*
 * Publish `len` code bytes into a serialized persistent W^X arena slot at `dst`
 * (caller holds the arena mutex so no thread concurrently executes on overlapping pages).
 */
static inline int trjitt_wx_arena_publish(
    void *dst,
    const uint8_t *bytes,
    size_t len,
    size_t page_sz
) {
    if (dst == NULL || bytes == NULL || len == 0 || page_sz == 0) {
        return TRJITT_WX_ERR_ARGS;
    }
#if defined(__APPLE__) && (defined(__aarch64__) || defined(_M_ARM64))
    (void)page_sz;
    pthread_jit_write_protect_np(0);
    memcpy(dst, bytes, len);
    pthread_jit_write_protect_np(1);
    trjitt_wx_sync_icache(dst, len);
    return TRJITT_WX_OK;
#else
    uintptr_t p_mask = ~(uintptr_t)(page_sz - 1U);
    uintptr_t p_beg = ((uintptr_t)dst) & p_mask;
    uintptr_t p_end = (((uintptr_t)dst + len) + page_sz - 1U) & p_mask;
    size_t p_len = (size_t)(p_end - p_beg);
    if (mprotect((void *)p_beg, p_len, PROT_READ | PROT_WRITE) != 0) {
        return TRJITT_WX_ERR_MPROTECT;
    }
    memcpy(dst, bytes, len);
    if (mprotect((void *)p_beg, p_len, PROT_READ | PROT_EXEC) != 0) {
        return TRJITT_WX_ERR_MPROTECT;
    }
    trjitt_wx_sync_icache(dst, len);
    return TRJITT_WX_OK;
#endif
}

/* Allocate a fresh Lean `ByteArray` populated with a copy of `[buf, buf + len)`. */
static inline lean_obj_res trjitt_mk_lean_byte_array(const uint8_t *buf, size_t len) {
    lean_object *ba = lean_alloc_sarray(1, len, len);
    if (len > 0 && buf != NULL) {
        memcpy(lean_sarray_cptr(ba), buf, len);
    }
    return ba;
}

#endif /* TRJITT_WX_INTERNAL_H */
