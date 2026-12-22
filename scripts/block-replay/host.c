#define _GNU_SOURCE
#include <dlfcn.h>
#include "lean_svm_jit.h"
#include "trjitt_host.h"
#include <linux/perf_event.h>
#include <sys/syscall.h>
#include <sys/ioctl.h>
#include <unistd.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static int leader = -1;

// Per-thread user counters. The fifth event is Zen 5 demand fills from DRAM or I/O.
void pmu_init(void) {
    const int events[] = {PERF_COUNT_HW_INSTRUCTIONS, PERF_COUNT_HW_CPU_CYCLES,
        PERF_COUNT_HW_BRANCH_INSTRUCTIONS, PERF_COUNT_HW_BRANCH_MISSES, 0x4843};
    for (int i = 0; i < 5; ++i) {
        struct perf_event_attr a = {
            .type = i == 4 ? PERF_TYPE_RAW : PERF_TYPE_HARDWARE, .size = sizeof(a),
            .config = events[i], .disabled = i == 0, .exclude_kernel = 1, .exclude_hv = 1,
            .read_format = PERF_FORMAT_GROUP | PERF_FORMAT_TOTAL_TIME_ENABLED | PERF_FORMAT_TOTAL_TIME_RUNNING
        };
        int fd = syscall(SYS_perf_event_open, &a, 0, -1, leader, 0);
        if (fd < 0) { perror("perf_event_open"); abort(); }
        if (i == 0) leader = fd;
    }
}

void pmu_start(void) {
    if (ioctl(leader, PERF_EVENT_IOC_RESET, PERF_IOC_FLAG_GROUP) ||
        ioctl(leader, PERF_EVENT_IOC_ENABLE, PERF_IOC_FLAG_GROUP)) abort();
}

void pmu_stop(uint64_t *v) {
    uint64_t r[8];
    if (ioctl(leader, PERF_EVENT_IOC_DISABLE, PERF_IOC_FLAG_GROUP) ||
        read(leader, r, sizeof r) != sizeof r || r[0] != 5 || r[1] != r[2]) {
        fprintf(stderr, "incomplete or multiplexed PMU group\n");
        abort();
    }
    memcpy(v, r + 3, 5 * sizeof(*v));
}

// A separate link namespace keeps the baseline's Lean modules, runtime
// initialization and code cache independent of the current compiler.
static __typeof__(lean_svm_jit_compile_program) *old_compile;
static __typeof__(lean_svm_jit_program_code_len) *old_size;
static __typeof__(lean_svm_jit_free_program) *old_free;
static __typeof__(trjitt_host_exec_program) *old_exec;
static int64_t (*compile_mode)(const uint8_t *, uint64_t, uint32_t, LeanSvmCompiledProgram **);
static int64_t (*compile_batch)(const LeanSvmJitBatchItem *, size_t, LeanSvmJitBatchResult *);

void native_init(int baseline, int presets) {
    if (baseline) {
        const char *path = getenv("BLOCK_BASELINE");
        if (!path || !*path) { fprintf(stderr, "set BLOCK_BASELINE to the Phase 1 library\n"); abort(); }
        void *h = dlmopen(LM_ID_NEWLM, path, RTLD_NOW | RTLD_LOCAL);
        if (!h) { fprintf(stderr, "%s\n", dlerror()); abort(); }
        old_compile = dlsym(h, "lean_svm_jit_compile_program");
        old_size = dlsym(h, "lean_svm_jit_program_code_len");
        old_free = dlsym(h, "lean_svm_jit_free_program");
        old_exec = dlsym(h, "trjitt_host_exec_program");
        if (!old_compile || !old_size || !old_free || !old_exec) abort();
    }
    compile_mode = dlsym(RTLD_DEFAULT, "lean_svm_jit_compile_program_with_mode");
    compile_batch = dlsym(RTLD_DEFAULT, "lean_svm_jit_compile_batch_with_mode");
    if (presets && !compile_mode) { fprintf(stderr, "%s\n", dlerror()); abort(); }
}

int64_t native_compile(const uint8_t *elf, uint64_t n, int mode, LeanSvmCompiledProgram **out) {
    if (mode < 0) return old_compile(elf, n, out);
    if (compile_mode) return compile_mode(elf, n, mode, out);
    return lean_svm_jit_compile_program(elf, n, out);
}

int64_t native_compile_batch(
    const uint8_t *const *elfs,
    const uint64_t *lens,
    size_t count,
    uint32_t mode,
    LeanSvmCompiledProgram **outs
) {
    if (count == 0) return 0;
    if (!compile_batch) {
        for (size_t i = 0; i < count; ++i) {
            int64_t rc = native_compile(elfs[i], lens[i], (int)mode, &outs[i]);
            if (rc != 0) return rc;
        }
        return 0;
    }
    LeanSvmJitBatchItem *items = calloc(count, sizeof(*items));
    LeanSvmJitBatchResult *res = calloc(count, sizeof(*res));
    if (!items || !res) {
        free(items);
        free(res);
        return -10;
    }
    for (size_t i = 0; i < count; ++i) {
        items[i] = (LeanSvmJitBatchItem){
            .elf = elfs[i],
            .elf_len = lens[i],
            .mode = mode,
        };
    }
    int64_t rc = compile_batch(items, count, res);
    if (rc == 0) {
        for (size_t i = 0; i < count; ++i) {
            outs[i] = res[i].program;
            if (res[i].status != 0 && rc == 0) {
                rc = res[i].status;
            }
        }
    }
    free(items);
    free(res);
    return rc;
}

uint64_t native_size(const LeanSvmCompiledProgram *p, int baseline) {
    return (baseline ? old_size : lean_svm_jit_program_code_len)(p);
}

// Wait for the background compiler to publish every promotion queued so far.
void native_flush(void) { lean_svm_jit_flush_promotions(); }

void native_free(LeanSvmCompiledProgram *p, int baseline) {
    (baseline ? old_free : lean_svm_jit_free_program)(p);
}

// Stack and heap precede the input regions. Keep the first input in the
// canonical slot, with the rest in the disjoint region table.
extern int apply_event(void *, uint32_t, uint64_t *, int64_t *);
typedef struct { void *state; TrjittExtRegion *regions; int baseline; } Replay;

static void input_view(TrjittNativeCtx *ctx, const TrjittExtRegion *r) {
    ctx->input_ptr = ctx->input_wptr = r->host_ptr;
    ctx->input_len = r->len;
    ctx->input_wlen = r->flags & TRJITT_EXT_REGION_WRITABLE ? r->len : 0;
}

static int64_t callback(TrjittNativeCtx *ctx) {
    Replay *replay = trjitt_host_ctx_data(ctx);
    int rc = apply_event(replay->state, ctx->syscall_id, ctx->regs, &ctx->cu);
    if (replay->baseline || (rc & 2)) input_view(ctx, replay->regions + 2);
#ifdef TRJITT_HOST_REGIONS_UNCHANGED
    if (!rc && !replay->baseline) trjitt_host_regions_unchanged(ctx);
#endif
    if (rc & 1) ctx->exit_code = TRJITT_HOST_EXIT_SYSCALL_ABORT;
    return ctx->exit_code;
}

// BLOCK_MEM=library: the library executes the memory calls it can resolve in the region table
// (10 CU or one per 250 bytes) instead of the callback applying their recorded effects.
static int library_mem;
int native_library_mem(void) {
    const char *mode = getenv("BLOCK_MEM");
    library_mem = mode && !strcmp(mode, "library");
    return library_mem;
}

int64_t execute(const LeanSvmCompiledProgram *prog, void *state,
                TrjittExtRegion *r, size_t n, uint64_t *regs, int64_t *cu, int baseline) {
    Replay replay = {state, r, baseline};
    TrjittHostCtx host = {.host_data = &replay};
    host.native = (TrjittNativeCtx){
        .cu = *cu, .syscall_trampoline = callback,
        .stack_ptr = r[0].host_ptr, .stack_wptr = r[0].host_ptr,
        .stack_len = r[0].len, .stack_wlen = r[0].len,
        .heap_ptr = r[1].host_ptr, .heap_wptr = r[1].host_ptr,
        .heap_len = r[1].len, .heap_wlen = r[1].len,
        .ext_regions_ptr = r + 3, .ext_regions_count = n - 3
    };
    input_view(&host.native, r + 2);
    if (library_mem && !baseline && !trjitt_host_enable_region_mem(&host, 10, 250)) abort();
    memcpy(host.native.regs, regs, sizeof host.native.regs);
    int64_t rc = (baseline ? old_exec : trjitt_host_exec_program)(prog, &host.native);
    *cu = host.native.cu;
    regs[0] = host.native.regs[0];
    return rc;
}
