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

// Stack and heap precede the input regions. Keep the first input in the
// canonical slot, with the rest in the disjoint region table.
extern int apply_event(void *, uint32_t, uint64_t *, int64_t *);
typedef struct { void *state; TrjittExtRegion *regions; } Replay;

static void input_view(TrjittNativeCtx *ctx, const TrjittExtRegion *r) {
    ctx->input_ptr = ctx->input_wptr = r->host_ptr;
    ctx->input_len = r->len;
    ctx->input_wlen = r->flags & TRJITT_EXT_REGION_WRITABLE ? r->len : 0;
}

static int64_t callback(TrjittNativeCtx *ctx) {
    Replay *replay = ctx->user_data;
    int rc = apply_event(replay->state, ctx->syscall_id, ctx->regs, &ctx->cu);
    input_view(ctx, replay->regions + 2);
    if (rc) ctx->exit_code = TRJITT_HOST_EXIT_SYSCALL_ABORT;
    return ctx->exit_code;
}

int64_t execute(const LeanSvmCompiledProgram *prog, void *state,
                TrjittExtRegion *r, size_t n, uint64_t *regs, int64_t *cu) {
    Replay replay = {state, r};
    TrjittNativeCtx ctx = {
        .cu = *cu, .syscall_trampoline = callback, .user_data = &replay,
        .stack_ptr = r[0].host_ptr, .stack_wptr = r[0].host_ptr,
        .stack_len = r[0].len, .stack_wlen = r[0].len,
        .heap_ptr = r[1].host_ptr, .heap_wptr = r[1].host_ptr,
        .heap_len = r[1].len, .heap_wlen = r[1].len,
        .ext_regions_ptr = r + 3, .ext_regions_count = n - 3
    };
    input_view(&ctx, r + 2);
    memcpy(ctx.regs, regs, sizeof ctx.regs);
    int64_t rc = trjitt_host_exec_program(prog, &ctx);
    *cu = ctx.cu;
    regs[0] = ctx.regs[0];
    return rc;
}
