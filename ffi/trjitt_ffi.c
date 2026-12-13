#include <lean/lean.h>
#include <stdint.h>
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

LEAN_EXPORT uint32_t trjitt_host_arch(lean_obj_arg world) {
    (void)world;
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

/*
 * Map `code_ba` into a strict W^X executable page, flush I-cache, execute `iters`
 * iterations from `entry_off` with fresh copies of initial registers/CU, and return:
 * `IO (UInt32 × Array UInt64 × Int64 × UInt64)` = `(exitCode, finalRegs, finalCu, elapsedNs)`.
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
    size_t code_len = lean_sarray_size(code_ba);
    if (code_len == 0 || entry_off >= code_len) {
        return lean_io_result_mk_error(lean_mk_io_user_error(
            lean_mk_string("trjitt_exec_native: empty code buffer or out-of-bounds entry_off")));
    }
    long page_sz = sysconf(_SC_PAGESIZE);
    if (page_sz <= 0) page_sz = 4096;
    size_t map_len = ((code_len + (size_t)page_sz - 1) / (size_t)page_sz) * (size_t)page_sz;

#if defined(__APPLE__) && (defined(__aarch64__) || defined(_M_ARM64))
    void *mem = mmap(NULL, map_len, PROT_READ | PROT_WRITE | PROT_EXEC,
                     MAP_PRIVATE | MAP_ANONYMOUS | MAP_JIT, -1, 0);
    if (mem == MAP_FAILED) {
        return lean_io_result_mk_error(lean_mk_io_user_error(
            lean_mk_string("trjitt_exec_native: Apple Silicon MAP_JIT mmap failed")));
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
    memcpy(mem, lean_sarray_cptr(code_ba), code_len);
    if (mprotect(mem, map_len, PROT_READ | PROT_EXEC) != 0) {
        munmap(mem, map_len);
        return lean_io_result_mk_error(lean_mk_io_user_error(
            lean_mk_string("trjitt_exec_native: W^X mprotect(PROT_READ|PROT_EXEC) failed")));
    }
    __builtin___clear_cache((char *)mem, (char *)mem + code_len);
#endif

    size_t ro_len = lean_sarray_size(rodata_ba);
    size_t st_len = lean_sarray_size(stack_ba);
    size_t hp_len = lean_sarray_size(heap_ba);
    size_t in_len = lean_sarray_size(input_ba);

    uint8_t *st_buf = st_len ? (uint8_t *)malloc(st_len) : NULL;
    uint8_t *hp_buf = hp_len ? (uint8_t *)malloc(hp_len) : NULL;
    uint8_t *in_buf = in_len ? (uint8_t *)malloc(in_len) : NULL;

    uint64_t seed_regs[11];
    memset(seed_regs, 0, sizeof(seed_regs));
    size_t n_regs = lean_array_size(init_regs);
    for (size_t i = 0; i < 11 && i < n_regs; i++) {
        seed_regs[i] = lean_unbox_uint64(lean_array_get_core(init_regs, i));
    }

    TrjittNativeCtx ctx;
    memset(&ctx, 0, sizeof(ctx));
    ctx.rodata_ptr = (uint8_t *)lean_sarray_cptr(rodata_ba);
    ctx.rodata_len = (uint64_t)ro_len;
    ctx.stack_ptr  = st_buf;
    ctx.stack_len  = (uint64_t)st_len;
    ctx.heap_ptr   = hp_buf;
    ctx.heap_len   = (uint64_t)hp_len;
    ctx.input_ptr  = in_buf;
    ctx.input_len  = (uint64_t)in_len;

    trjitt_fn_t fn = (trjitt_fn_t)((uint8_t *)mem + entry_off);
    if (iters == 0) iters = 1;

    if (st_len) memcpy(st_buf, lean_sarray_cptr(stack_ba), st_len);
    if (hp_len) memcpy(hp_buf, lean_sarray_cptr(heap_ba), hp_len);
    if (in_len) memcpy(in_buf, lean_sarray_cptr(input_ba), in_len);

    uint64_t t0 = monotonic_ns();
    for (uint64_t it = 0; it < iters; it++) {
        memcpy(ctx.regs, seed_regs, sizeof(seed_regs));
        ctx.cu = (int64_t)init_cu_bits;
        ctx.exit_code = 0;
        fn(&ctx);
    }
    uint64_t elapsed = monotonic_ns() - t0;

    munmap(mem, map_len);
    free(st_buf);
    free(hp_buf);
    free(in_buf);

    lean_object *out_regs = lean_mk_empty_array_with_capacity(lean_box(11));
    for (size_t i = 0; i < 11; i++) {
        out_regs = lean_array_push(out_regs, lean_box_uint64(ctx.regs[i]));
    }

    /* Build nested pair: (exit_code : UInt32, (out_regs : Array UInt64, (cu_bits : UInt64, elapsed : UInt64))) */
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
