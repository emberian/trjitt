#include <lean/lean.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <time.h>
#include <unistd.h>

#if defined(__APPLE__)
#include <libkern/OSCacheControl.h>
#include <pthread.h>
#endif

/*
 * Canonical 48-bit user virtual-address bound (`LA48` / `Sv48` / ARMv8 48-bit user VA):
 * every mapped code/context/guest buffer `[ptr, ptr + len)` must lie strictly below `2^47`
 * (`0x0000800000000000ULL`), preventing 5-level paging (`LA57` / `Sv57`) high-address hazards.
 */
#define TRJITT_LA48_USER_LIMIT (1ULL << 47)

/*
 * Shared ABI context passed in x0 (AArch64) / rdi (SysV x86-64) to Lean-emitted
 * native machine code: `void (*jit_entry)(TrjittNativeCtx *ctx)`.
 *
 * Byte offsets:
 *   +0    : uint64_t regs[11]     (88 bytes: r0..r10 at +0..+80)
 *   +88   : int64_t  cu           (remaining compute units)
 *   +96   : uint32_t exit_code    (matches Trjitt.Sbpf.ExitCode.toUInt32)
 *   +100  : uint32_t _pad
 *   +104  : uint8_t *rodata_ptr
 *   +112  : uint64_t rodata_len
 *   +120  : uint8_t *stack_ptr
 *   +128  : uint64_t stack_len
 *   +136  : uint8_t *heap_ptr
 *   +144  : uint64_t heap_len
 *   +152  : uint8_t *input_ptr
 *   +160  : uint64_t input_len
 */
typedef struct {
    uint64_t regs[11];
    int64_t  cu;
    uint32_t exit_code;
    uint32_t _pad;
    uint8_t *rodata_ptr;
    uint64_t rodata_len;
    uint8_t *stack_ptr;
    uint64_t stack_len;
    uint8_t *heap_ptr;
    uint64_t heap_len;
    uint8_t *input_ptr;
    uint64_t input_len;
} TrjittNativeCtx;

typedef void (*trjitt_fn_t)(TrjittNativeCtx *);

LEAN_EXPORT uint32_t trjitt_host_arch(void) {
#if defined(__aarch64__) || defined(_M_ARM64)
    return 1;
#elif defined(__x86_64__) || defined(_M_X64)
    return 2;
#else
    return 0;
#endif
}

static uint64_t monotonic_ns(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
}

/* Overflow-safe check that `[ptr, ptr + len)` lies strictly below `2^47`. */
static int ptr_range_strictly_below_la48(const void *ptr, size_t len) {
    if (len == 0) return 1;
    if (ptr == NULL) return 0;
    uint64_t start = (uint64_t)(uintptr_t)ptr;
    if (start >= TRJITT_LA48_USER_LIMIT) return 0;
    if ((uint64_t)len >= (TRJITT_LA48_USER_LIMIT - start)) return 0;
    return 1;
}

static lean_obj_res mk_la48_error(const char *label, uint64_t addr, size_t len) {
    char msg[256];
    snprintf(msg, sizeof(msg),
             "trjitt_exec_native: %s buffer [0x%llx, +0x%zx) violates canonical LA48 (< 2^47) user-VA guard",
             label, (unsigned long long)addr, len);
    return lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string(msg)));
}

static lean_obj_res mk_byte_array_copy(const uint8_t *buf, size_t len) {
    lean_object *ba = lean_alloc_sarray(1, len, len);
    if (len > 0 && buf != NULL) {
        memcpy(lean_sarray_cptr(ba), buf, len);
    }
    return ba;
}

#if defined(__linux__) && defined(__aarch64__)
/*
 * Explicit ARMv8-A Linux I-cache coherency sequence (ARM ARM B2.4.4 / SafeJIT s8):
 * read `CTR_EL0` to discover minimum D-cache & I-cache line sizes, clean D-cache lines
 * to PoU (`dc cvau`), barrier (`dsb ish`), invalidate I-cache lines to PoU (`ic ivau`),
 * barrier (`dsb ish`), and synchronize instruction stream (`isb`).
 */
static void trjitt_arm64_linux_sync_icache(void *start, size_t len) {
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

static lean_obj_res trjitt_exec_core(
    b_lean_obj_arg code_ba,
    uint64_t entry_off,
    b_lean_obj_arg init_regs,
    uint64_t init_cu_bits,
    b_lean_obj_arg rodata_ba,
    b_lean_obj_arg stack_ba,
    b_lean_obj_arg heap_ba,
    b_lean_obj_arg input_ba,
    uint64_t iters,
    int return_mem
) {
    size_t code_len = lean_sarray_size(code_ba);
    if (code_len == 0 || entry_off >= (uint64_t)code_len) {
        return lean_io_result_mk_error(lean_mk_io_user_error(
            lean_mk_string("trjitt_exec_native: empty code buffer or out-of-bounds entry_off")));
    }
#if defined(__aarch64__) || defined(_M_ARM64)
    if ((entry_off & 3ULL) != 0) {
        return lean_io_result_mk_error(lean_mk_io_user_error(
            lean_mk_string("trjitt_exec_native: unaligned AArch64 entry_off (must be 4-byte aligned)")));
    }
#endif

    long page_sz = sysconf(_SC_PAGESIZE);
    if (page_sz <= 0) page_sz = 4096;
    if (code_len > SIZE_MAX - (size_t)page_sz) {
        return lean_io_result_mk_error(lean_mk_io_user_error(
            lean_mk_string("trjitt_exec_native: code buffer length overflow")));
    }
    size_t map_len = ((code_len + (size_t)page_sz - 1) / (size_t)page_sz) * (size_t)page_sz;

#if defined(__APPLE__) && (defined(__aarch64__) || defined(_M_ARM64))
    void *mem = mmap(NULL, map_len, PROT_READ | PROT_WRITE | PROT_EXEC,
                     MAP_PRIVATE | MAP_ANONYMOUS | MAP_JIT, -1, 0);
    if (mem == MAP_FAILED) {
        return lean_io_result_mk_error(lean_mk_io_user_error(
            lean_mk_string("trjitt_exec_native: Apple Silicon MAP_JIT mmap failed")));
    }
    if (!ptr_range_strictly_below_la48(mem, map_len)) {
        uint64_t bad = (uint64_t)(uintptr_t)mem;
        munmap(mem, map_len);
        return mk_la48_error("code", bad, map_len);
    }
    pthread_jit_write_protect_np(0);
    memcpy(mem, lean_sarray_cptr(code_ba), code_len);
    pthread_jit_write_protect_np(1);
    sys_icache_invalidate(mem, code_len);
#else
    void *mem = mmap(NULL, map_len, PROT_READ | PROT_WRITE,
                     MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (mem == MAP_FAILED) {
        return lean_io_result_mk_error(lean_mk_io_user_error(
            lean_mk_string("trjitt_exec_native: RW mmap failed")));
    }
    if (!ptr_range_strictly_below_la48(mem, map_len)) {
        uint64_t bad = (uint64_t)(uintptr_t)mem;
        munmap(mem, map_len);
        return mk_la48_error("code", bad, map_len);
    }
    memcpy(mem, lean_sarray_cptr(code_ba), code_len);
    if (mprotect(mem, map_len, PROT_READ | PROT_EXEC) != 0) {
        munmap(mem, map_len);
        return lean_io_result_mk_error(lean_mk_io_user_error(
            lean_mk_string("trjitt_exec_native: W^X mprotect(PROT_READ|PROT_EXEC) failed")));
    }
#if defined(__linux__) && defined(__aarch64__)
    trjitt_arm64_linux_sync_icache(mem, code_len);
#else
    __builtin___clear_cache((char *)mem, (char *)mem + code_len);
#endif
#endif

    size_t ro_len = lean_sarray_size(rodata_ba);
    size_t st_len = lean_sarray_size(stack_ba);
    size_t hp_len = lean_sarray_size(heap_ba);
    size_t in_len = lean_sarray_size(input_ba);

    const uint8_t *ro_src = ro_len ? lean_sarray_cptr(rodata_ba) : NULL;
    const uint8_t *st_src = st_len ? lean_sarray_cptr(stack_ba) : NULL;
    const uint8_t *hp_src = hp_len ? lean_sarray_cptr(heap_ba) : NULL;
    const uint8_t *in_src = in_len ? lean_sarray_cptr(input_ba) : NULL;

    uint8_t *st_buf = st_len ? (uint8_t *)malloc(st_len) : NULL;
    uint8_t *hp_buf = hp_len ? (uint8_t *)malloc(hp_len) : NULL;
    uint8_t *in_buf = in_len ? (uint8_t *)malloc(in_len) : NULL;

    if ((st_len && !st_buf) || (hp_len && !hp_buf) || (in_len && !in_buf)) {
        munmap(mem, map_len);
        free(st_buf);
        free(hp_buf);
        free(in_buf);
        return lean_io_result_mk_error(lean_mk_io_user_error(
            lean_mk_string("trjitt_exec_native: guest buffer allocation failed")));
    }

    TrjittNativeCtx ctx;
    memset(&ctx, 0, sizeof(ctx));

    if (!ptr_range_strictly_below_la48(&ctx, sizeof(ctx))) {
        uint64_t bad = (uint64_t)(uintptr_t)&ctx;
        munmap(mem, map_len);
        free(st_buf);
        free(hp_buf);
        free(in_buf);
        return mk_la48_error("ctx", bad, sizeof(ctx));
    }
    if (!ptr_range_strictly_below_la48(ro_src, ro_len)) {
        uint64_t bad = (uint64_t)(uintptr_t)ro_src;
        munmap(mem, map_len);
        free(st_buf);
        free(hp_buf);
        free(in_buf);
        return mk_la48_error("rodata", bad, ro_len);
    }
    if (!ptr_range_strictly_below_la48(st_buf, st_len)) {
        uint64_t bad = (uint64_t)(uintptr_t)st_buf;
        munmap(mem, map_len);
        free(st_buf);
        free(hp_buf);
        free(in_buf);
        return mk_la48_error("stack", bad, st_len);
    }
    if (!ptr_range_strictly_below_la48(hp_buf, hp_len)) {
        uint64_t bad = (uint64_t)(uintptr_t)hp_buf;
        munmap(mem, map_len);
        free(st_buf);
        free(hp_buf);
        free(in_buf);
        return mk_la48_error("heap", bad, hp_len);
    }
    if (!ptr_range_strictly_below_la48(in_buf, in_len)) {
        uint64_t bad = (uint64_t)(uintptr_t)in_buf;
        munmap(mem, map_len);
        free(st_buf);
        free(hp_buf);
        free(in_buf);
        return mk_la48_error("input", bad, in_len);
    }

    uint64_t seed_regs[11];
    memset(seed_regs, 0, sizeof(seed_regs));
    size_t n_regs = lean_array_size(init_regs);
    for (size_t i = 0; i < 11 && i < n_regs; i++) {
        seed_regs[i] = lean_unbox_uint64(lean_array_get_core(init_regs, i));
    }

    ctx.rodata_ptr = (uint8_t *)ro_src;
    ctx.rodata_len = (uint64_t)ro_len;
    ctx.stack_ptr  = st_buf;
    ctx.stack_len  = (uint64_t)st_len;
    ctx.heap_ptr   = hp_buf;
    ctx.heap_len   = (uint64_t)hp_len;
    ctx.input_ptr  = in_buf;
    ctx.input_len  = (uint64_t)in_len;

    trjitt_fn_t fn = (trjitt_fn_t)((uint8_t *)mem + entry_off);
    if (iters == 0) iters = 1;

    if (st_len) memcpy(st_buf, st_src, st_len);
    if (hp_len) memcpy(hp_buf, hp_src, hp_len);
    if (in_len) memcpy(in_buf, in_src, in_len);

    uint64_t t0 = monotonic_ns();
    for (uint64_t it = 0; it < iters; it++) {
        if (it > 0) {
            if (st_len) memcpy(st_buf, st_src, st_len);
            if (hp_len) memcpy(hp_buf, hp_src, hp_len);
            if (in_len) memcpy(in_buf, in_src, in_len);
        }
        memcpy(ctx.regs, seed_regs, sizeof(seed_regs));
        ctx.cu = (int64_t)init_cu_bits;
        ctx.exit_code = 0;
        fn(&ctx);
    }
    uint64_t elapsed = monotonic_ns() - t0;

    lean_object *out_stack = NULL;
    lean_object *out_heap  = NULL;
    lean_object *out_input = NULL;
    if (return_mem) {
        out_stack = mk_byte_array_copy(st_buf, st_len);
        out_heap  = mk_byte_array_copy(hp_buf, hp_len);
        out_input = mk_byte_array_copy(in_buf, in_len);
    }

    munmap(mem, map_len);
    free(st_buf);
    free(hp_buf);
    free(in_buf);

    lean_object *out_regs = lean_mk_empty_array_with_capacity(lean_box(11));
    for (size_t i = 0; i < 11; i++) {
        out_regs = lean_array_push(out_regs, lean_box_uint64(ctx.regs[i]));
    }

    if (!return_mem) {
        /* Build nested pair: (exit_code, (out_regs, (cu_bits, elapsed))) */
        lean_object *p3 = lean_alloc_ctor(0, 2, 0);
        lean_ctor_set(p3, 0, lean_box_uint64((uint64_t)ctx.cu));
        lean_ctor_set(p3, 1, lean_box_uint64(elapsed));

        lean_object *p2 = lean_alloc_ctor(0, 2, 0);
        lean_ctor_set(p2, 0, out_regs);
        lean_ctor_set(p2, 1, p3);

        lean_object *p1 = lean_alloc_ctor(0, 2, 0);
        lean_ctor_set(p1, 0, lean_box_uint32(ctx.exit_code));
        lean_ctor_set(p1, 1, p2);

        return lean_io_result_mk_ok(p1);
    }

    /* Build nested pair: (exit_code, (out_regs, (cu_bits, (elapsed, (out_stack, (out_heap, out_input)))))) */
    lean_object *pm2 = lean_alloc_ctor(0, 2, 0);
    lean_ctor_set(pm2, 0, out_heap);
    lean_ctor_set(pm2, 1, out_input);

    lean_object *pm1 = lean_alloc_ctor(0, 2, 0);
    lean_ctor_set(pm1, 0, out_stack);
    lean_ctor_set(pm1, 1, pm2);

    lean_object *p4 = lean_alloc_ctor(0, 2, 0);
    lean_ctor_set(p4, 0, lean_box_uint64(elapsed));
    lean_ctor_set(p4, 1, pm1);

    lean_object *p3 = lean_alloc_ctor(0, 2, 0);
    lean_ctor_set(p3, 0, lean_box_uint64((uint64_t)ctx.cu));
    lean_ctor_set(p3, 1, p4);

    lean_object *p2 = lean_alloc_ctor(0, 2, 0);
    lean_ctor_set(p2, 0, out_regs);
    lean_ctor_set(p2, 1, p3);

    lean_object *p1 = lean_alloc_ctor(0, 2, 0);
    lean_ctor_set(p1, 0, lean_box_uint32(ctx.exit_code));
    lean_ctor_set(p1, 1, p2);

    return lean_io_result_mk_ok(p1);
}

/*
 * Backwards-compatible FFI entry:
 * `IO (UInt32 × (Array UInt64 × (UInt64 × UInt64)))` = `(exitCode, finalRegs, finalCuBits, elapsedNs)`.
 */
LEAN_EXPORT lean_obj_res trjitt_exec_native(
    b_lean_obj_arg code_ba,
    uint64_t entry_off,
    b_lean_obj_arg init_regs,
    uint64_t init_cu_bits,
    b_lean_obj_arg rodata_ba,
    b_lean_obj_arg stack_ba,
    b_lean_obj_arg heap_ba,
    b_lean_obj_arg input_ba,
    uint64_t iters
) {
    return trjitt_exec_core(code_ba, entry_off, init_regs, init_cu_bits,
                            rodata_ba, stack_ba, heap_ba, input_ba, iters, 0);
}

/*
 * Full readback FFI entry: returns final writable guest memory buffers `(stack, heap, input)`
 * in addition to `(exitCode, finalRegs, finalCuBits, elapsedNs)`.
 */
LEAN_EXPORT lean_obj_res trjitt_exec_native_full(
    b_lean_obj_arg code_ba,
    uint64_t entry_off,
    b_lean_obj_arg init_regs,
    uint64_t init_cu_bits,
    b_lean_obj_arg rodata_ba,
    b_lean_obj_arg stack_ba,
    b_lean_obj_arg heap_ba,
    b_lean_obj_arg input_ba,
    uint64_t iters
) {
    return trjitt_exec_core(code_ba, entry_off, init_regs, init_cu_bits,
                            rodata_ba, stack_ba, heap_ba, input_ba, iters, 1);
}
