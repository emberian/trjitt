/*
 * runtime_bundle_churn.c
 *
 * Clean-environment verification gate for a packaged `trjitt-runtime/` bundle:
 *   1. Loads `<bundle>/lib/libleansvm_jit.{so,dylib}` via `dlopen(..., RTLD_NOW | RTLD_LOCAL)`
 *      with `LEAN_PATH`, `LD_LIBRARY_PATH`, and `DYLD_LIBRARY_PATH` unset.
 *   2. Verifies `lean_svm_jit_abi_version() == 0x000100000000000F` and
 *      `trjitt_host_ctx_size() == 0x918` (`2328` bytes).
 *   3. Spawns 256 churning foreign pthreads (in 4 rounds of 64 concurrent pthreads) where
 *      every ephemeral thread compiles sBPF programs across `Quick`, `Full`, `Lazy`,
 *      `Compact`, and `Tiered`, exercises `0`-byte `TRJITT_EXT_REGION_GROWABLE` account
 *      growth + `TRJITT_EXT_REGION_COW` callbacks, verifies dynamic `trjitt_host_live_code_len`,
 *      frees its handles, and exits (stress-testing automatic `pthread_key_create`
 *      `lean_initialize_thread` / `lean_finalize_thread` foreign-thread attachment & teardown).
 */
#include "lean_svm_jit.h"
#include "trjitt_host.h"

#include <dlfcn.h>
#include <inttypes.h>
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef uint64_t (*fn_abi_version_t)(void);
typedef uint64_t (*fn_ctx_size_t)(void);
typedef int64_t (*fn_compile_cfg_t)(const uint8_t *, uint64_t, uint64_t, uint32_t,
                                    const TrjittHostConfig *, TrjittHostProgram **);
typedef int64_t (*fn_exec_t)(const TrjittHostProgram *, TrjittNativeCtx *);
typedef uint64_t (*fn_live_len_t)(const TrjittHostProgram *);
typedef void (*fn_flush_t)(void);
typedef void (*fn_free_t)(TrjittHostProgram *);

typedef struct {
    fn_compile_cfg_t compile_cfg;
    fn_exec_t        exec;
    fn_live_len_t    live_len;
    fn_flush_t       flush;
    fn_free_t        free_prog;
} BundleApi;

typedef struct {
    uint8_t        backing[64];
    TrjittExtRegion ext[2];
    uint32_t       av_calls;
} GrowFixture;

static int64_t grow_trampoline(TrjittNativeCtx *ctx) {
    GrowFixture *fx = (GrowFixture *)ctx->user_data;
    if (ctx->fault_kind == TRJITT_FAULT_STORE_AV && fx != NULL) {
        fx->av_calls++;
        for (size_t i = 0; i < 2; ++i) {
            uint64_t base = fx->ext[i].vm_addr;
            if (ctx->fault_vaddr >= base && ctx->fault_vaddr + ctx->fault_len <= base + 32ULL) {
                fx->ext[i].len = 32ULL;
                fx->ext[i].flags = TRJITT_EXT_REGION_WRITABLE | TRJITT_EXT_REGION_GROWABLE;
                ctx->fault_vaddr = 0;
                ctx->fault_len = 0;
                ctx->fault_kind = TRJITT_FAULT_NONE;
                ctx->exit_code = TRJITT_HOST_EXIT_OK;
                return 0;
            }
        }
        ctx->exit_code = TRJITT_HOST_EXIT_ACCESS_VIOL;
        return TRJITT_HOST_EXIT_ACCESS_VIOL;
    }
    ctx->exit_code = TRJITT_HOST_EXIT_SYSCALL_ABORT;
    return TRJITT_HOST_EXIT_SYSCALL_ABORT;
}

typedef struct {
    const BundleApi *api;
    uint32_t         tid_index;
    int              failed;
} ThreadArg;

static void *churn_worker(void *raw) {
    ThreadArg *arg = (ThreadArg *)raw;
    const BundleApi *api = arg->api;
    const uint32_t idx = arg->tid_index;

    /* Program stores into an initially 0-byte growable region at `r1 + 0` (`0x4_0000_0000`)
     * and an initially 0-byte COW region at `r1 + 0x1000` (`0x4_0000_1000`), loads both back,
     * adds them, and exits. */
    const int32_t v1 = (int32_t)(0x1000U + idx);
    const int32_t v2 = (int32_t)(0x2000U + idx * 3U);
    uint8_t code[8 * 8] = {
        0xb7, 0x02, 0x00, 0x00, 0, 0, 0, 0,          /* mov64 r2, v1 */
        0x7b, 0x21, 0x00, 0x00, 0, 0, 0, 0,          /* stxdw [r1 + 0], r2 */
        0xb7, 0x03, 0x00, 0x00, 0, 0, 0, 0,          /* mov64 r3, v2 */
        0x7b, 0x31, 0x00, 0x10, 0, 0, 0, 0,          /* stxdw [r1 + 0x1000], r3 */
        0x79, 0x10, 0x00, 0x00, 0, 0, 0, 0,          /* ldxdw r0, [r1 + 0] */
        0x79, 0x14, 0x00, 0x10, 0, 0, 0, 0,          /* ldxdw r4, [r1 + 0x1000] */
        0x0f, 0x40, 0x00, 0x00, 0, 0, 0, 0,          /* add64 r0, r4 */
        0x95, 0x00, 0x00, 0x00, 0, 0, 0, 0,          /* exit */
    };
    memcpy(&code[0 * 8 + 4], &v1, 4);
    memcpy(&code[2 * 8 + 4], &v2, 4);

    static const uint32_t mode_flags[5] = {
        TRJITT_HOST_FLAG_QUICK,
        0U, /* Full */
        TRJITT_HOST_FLAG_LAZY,
        TRJITT_HOST_FLAG_COMPACT,
        TRJITT_HOST_FLAG_TIERED,
    };
    uint32_t flags = mode_flags[idx % 5U];
    TrjittHostConfig cfg = {
        .text_vaddr = 0x100000000ULL,
        .max_call_depth = 64U,
        .stack_frame_size = 4096U,
        .enable_stack_frame_gaps = 0U,
        .flags = flags,
        .reserved = 0ULL,
    };

    TrjittHostProgram *prog = NULL;
    int64_t rc = api->compile_cfg(code, sizeof(code), 0ULL, 3U, &cfg, &prog);
    if (rc != 0 || prog == NULL) {
        fprintf(stderr, "[thread %u] compile_cfg(flags=%u) failed rc=%" PRId64 "\n", idx, flags, rc);
        arg->failed = 1;
        return NULL;
    }

    uint8_t *stack = (uint8_t *)calloc(1, 4096U * 4U);
    if (!stack) {
        api->free_prog(prog);
        arg->failed = 1;
        return NULL;
    }

    for (unsigned call = 0; call < 4U; ++call) {
        GrowFixture fx;
        memset(&fx, 0, sizeof(fx));
        fx.ext[0] = (TrjittExtRegion){
            .vm_addr = 0x400000000ULL,
            .len = 0ULL, /* initially 0-byte writable growable account! */
            .host_ptr = &fx.backing[0],
            .flags = TRJITT_EXT_REGION_WRITABLE | TRJITT_EXT_REGION_GROWABLE,
            .region_index = 0U,
        };
        fx.ext[1] = (TrjittExtRegion){
            .vm_addr = 0x400001000ULL,
            .len = 0ULL, /* initially 0-byte pending-COW account! */
            .host_ptr = &fx.backing[32],
            .flags = TRJITT_EXT_REGION_COW,
            .region_index = 1U,
        };

        TrjittNativeCtx ctx;
        memset(&ctx, 0, sizeof(ctx));
        ctx.regs[1] = 0x400000000ULL;
        ctx.regs[10] = 0x200001000ULL;
        ctx.cu = 500;
        ctx.stack_ptr = stack;
        ctx.stack_len = 4096U * 4U;
        ctx.stack_wptr = stack;
        ctx.stack_wlen = 4096U * 4U;
        ctx.syscall_trampoline = grow_trampoline;
        ctx.user_data = &fx;
        ctx.ext_regions_ptr = fx.ext;
        ctx.ext_regions_count = 2ULL;

        int64_t exec_rc = api->exec(prog, &ctx);
        uint64_t expected = (uint64_t)(uint32_t)v1 + (uint64_t)(uint32_t)v2;
        if (exec_rc != 0 || ctx.exit_code != 0U || ctx.regs[0] != expected || fx.av_calls != 2U) {
            fprintf(stderr,
                    "[thread %u call %u] exec mismatch: rc=%" PRId64 " exit=%u r0=%" PRIu64
                    " expected=%" PRIu64 " av_calls=%u\n",
                    idx, call, exec_rc, ctx.exit_code, ctx.regs[0], expected, fx.av_calls);
            arg->failed = 1;
            break;
        }
        if (api->live_len && api->live_len(prog) == 0ULL) {
            fprintf(stderr, "[thread %u] live_code_len remained 0 after execution\n", idx);
            arg->failed = 1;
            break;
        }
    }

    free(stack);
    api->free_prog(prog);
    return NULL;
}

int main(int argc, char **argv) {
    if (argc < 2) {
        fprintf(stderr, "usage: %s </path/to/trjitt-runtime/lib/libleansvm_jit.{so,dylib}>\n", argv[0]);
        return 2;
    }
    if (getenv("LEAN_PATH") != NULL || getenv("LD_LIBRARY_PATH") != NULL) {
        fprintf(stderr, "error: LEAN_PATH and LD_LIBRARY_PATH must be unset for portable bundle test\n");
        return 2;
    }

    void *h = dlopen(argv[1], RTLD_NOW | RTLD_LOCAL);
    if (!h) {
        fprintf(stderr, "dlopen(%s) failed: %s\n", argv[1], dlerror());
        return 1;
    }

    fn_abi_version_t abi_fn = (fn_abi_version_t)dlsym(h, "lean_svm_jit_abi_version");
    fn_ctx_size_t ctx_fn = (fn_ctx_size_t)dlsym(h, "trjitt_host_ctx_size");
    BundleApi api = {
        .compile_cfg = (fn_compile_cfg_t)dlsym(h, "trjitt_host_compile_with_config"),
        .exec        = (fn_exec_t)dlsym(h, "trjitt_host_exec"),
        .live_len    = (fn_live_len_t)dlsym(h, "trjitt_host_live_code_len"),
        .flush       = (fn_flush_t)dlsym(h, "trjitt_host_flush_promotions"),
        .free_prog   = (fn_free_t)dlsym(h, "trjitt_host_free"),
    };
    if (!abi_fn || !ctx_fn || !api.compile_cfg || !api.exec || !api.free_prog) {
        fprintf(stderr, "missing required symbol(s) in %s\n", argv[1]);
        return 1;
    }
    uint64_t ver = abi_fn();
    uint64_t csz = ctx_fn();
    if (ver != 0x000100000000000FULL || csz != 0x918ULL) {
        fprintf(stderr, "ABI mismatch: ver=0x%016" PRIx64 " ctx_size=%" PRIu64 "\n", ver, csz);
        return 1;
    }

    /* 256 churning foreign pthreads (4 rounds of 64 concurrent threads). */
    enum { ROUNDS = 4, PER_ROUND = 64, TOTAL_THREADS = ROUNDS * PER_ROUND };
    ThreadArg args[TOTAL_THREADS];
    memset(args, 0, sizeof(args));

    for (unsigned r = 0; r < ROUNDS; ++r) {
        pthread_t tids[PER_ROUND];
        for (unsigned i = 0; i < PER_ROUND; ++i) {
            unsigned idx = r * PER_ROUND + i;
            args[idx].api = &api;
            args[idx].tid_index = idx;
            if (pthread_create(&tids[i], NULL, churn_worker, &args[idx]) != 0) {
                fprintf(stderr, "pthread_create failed at idx=%u\n", idx);
                return 1;
            }
        }
        for (unsigned i = 0; i < PER_ROUND; ++i) {
            pthread_join(tids[i], NULL);
            if (args[r * PER_ROUND + i].failed) {
                return 1;
            }
        }
    }
    if (api.flush) api.flush();

    printf("[portable-bundle] dlopen(%s) with unset LEAN_PATH/LD_LIBRARY_PATH + %d-thread foreign TLS churn + 0-byte growable/COW PASS\n",
           argv[1], TOTAL_THREADS);
    return 0;
}
