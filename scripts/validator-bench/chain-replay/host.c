#define _GNU_SOURCE
#include <dlfcn.h>
#include "lean_svm_jit.h"
#include "trjitt_host.h"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static int64_t (*compile_mode_fn)(const uint8_t *, uint64_t, uint32_t, LeanSvmCompiledProgram **);

void native_init(int require_modes) {
    compile_mode_fn = dlsym(RTLD_DEFAULT, "lean_svm_jit_compile_program_with_mode");
    if (require_modes && !compile_mode_fn) {
        fprintf(stderr, "missing lean_svm_jit_compile_program_with_mode: %s\n", dlerror());
        abort();
    }
}

int64_t native_compile(const uint8_t *elf, uint64_t n, int mode, LeanSvmCompiledProgram **out) {
    if (compile_mode_fn) return compile_mode_fn(elf, n, (uint32_t)mode, out);
    return lean_svm_jit_compile_program(elf, n, out);
}

uint64_t native_size(const LeanSvmCompiledProgram *p) {
    return lean_svm_jit_program_code_len(p);
}

void native_free(LeanSvmCompiledProgram *p) {
    lean_svm_jit_free_program(p);
}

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
    if (rc & 2) input_view(ctx, replay->regions + 2);
#ifdef TRJITT_HOST_REGIONS_UNCHANGED
    if (!rc) trjitt_host_regions_unchanged(ctx);
#endif
    if (rc & 1) ctx->exit_code = TRJITT_HOST_EXIT_SYSCALL_ABORT;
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
