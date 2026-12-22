/*
 * sim/bench_simd8.c
 * Eight simulations of one program per round, on four engines in the shared library:
 *
 *   scalar-quick   8 x trjitt Quick native JIT, one lane after another
 *   scalar-full    8 x trjitt Full native JIT
 *   interp-simd8   the 8-lane C AVX-512 lockstep interpreter (ffi/trjitt_simd_batch.c)
 *   native-simd8   the 8-lane native AVX-512 JIT (Trjitt.Backend.X64Simd8Emit)
 *
 * Workloads: SPL Token `TransferChecked`, Token-2022 `TransferChecked` with a transfer fee
 * (eight amounts), and two synthetic kernels (64-bit mixing over the stack; a multiply-shift
 * quote loop with a lane-dependent trip count).
 *
 * Each round restores the lanes' buffers (not timed) and times only the execution call. The
 * engines are interleaved round by round, and every round's results are compared with
 * scalar-quick. Output: ns per simulation (median over rounds of the 8-lane time / 8), compute
 * units per simulation, and GCU/s.
 *
 *   cc -O2 -Iinclude sim/bench_simd8.c -L.lake/build/lib -lleansvm_jit -lpthread \
 *      -Wl,-rpath,$PWD/.lake/build/lib -o bench_simd8
 *   [BENCH_CPUS=1,2,3] ./bench_simd8 [rounds] [threads]
 */
#ifndef _GNU_SOURCE
#define _GNU_SOURCE
#endif
#include <sched.h>
#undef _POSIX_C_SOURCE
#define main static __attribute__((unused)) simd_batch_conformance_main
#include "../tests/simd_batch_conformance.c"
#undef main

#include <pthread.h>

#define ENGINES 4
static const char *ENGINE_NAME[ENGINES] = {"scalar-quick", "scalar-full", "interp-simd8", "native-simd8"};

typedef struct Work {
    const char *name;
    LeanSvmCompiledProgram *elf_quick, *elf_full;
    TrjittHostProgram *raw_quick, *raw_full;
    TrjittSimdProgram *interp;
    TrjittSimd8Program *native;
    size_t in_len, stk_len, hp_len;
    uint8_t *in0[8];                 /* pristine input per lane */
    uint64_t regs0[8][11];
    int64_t cu0;
} Work;

typedef struct LaneBufs {
    TrjittNativeCtx ctx[8];
    TestHostEnv env[8];
    uint8_t *in[8], *stk[8], *hp[8];
    size_t stk_dirty;                /* bytes of stack below the top to clear each round */
} LaneBufs;

static uint64_t now_ns(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
}

static void bufs_init(LaneBufs *b, const Work *w) {
    memset(b, 0, sizeof(*b));
    for (int i = 0; i < 8; i++) {
        b->in[i] = (uint8_t *)aligned_alloc(64, (w->in_len + 63) & ~(size_t)63);
        b->stk[i] = (uint8_t *)aligned_alloc(64, w->stk_len);
        b->hp[i] = (uint8_t *)aligned_alloc(64, w->hp_len);
        memset(b->stk[i], 0, w->stk_len);
        memset(b->hp[i], 0, w->hp_len);
    }
}

static void bufs_reset(LaneBufs *b, const Work *w) {
    for (int i = 0; i < 8; i++) {
        memcpy(b->in[i], w->in0[i], w->in_len);
        memset(b->stk[i], 0, 16384);
        memset(b->hp[i], 0, 4096);
        TrjittNativeCtx *c = &b->ctx[i];
        memset(c, 0, sizeof(*c));
        memset(&b->env[i], 0, sizeof(b->env[i]));
        memcpy(c->regs, w->regs0[i], sizeof c->regs);
        c->cu = w->cu0;
        c->stack_ptr = c->stack_wptr = b->stk[i];
        c->stack_len = c->stack_wlen = w->stk_len;
        c->heap_ptr = c->heap_wptr = b->hp[i];
        c->heap_len = c->heap_wlen = w->hp_len;
        c->input_ptr = c->input_wptr = b->in[i];
        c->input_len = c->input_wlen = w->in_len;
        c->syscall_trampoline = test_host_syscall_cb;
        c->user_data = &b->env[i];
    }
}

static void run_engine(const Work *w, int engine, LaneBufs *b) {
    TrjittNativeCtx *ptrs[8];
    for (int i = 0; i < 8; i++) ptrs[i] = &b->ctx[i];
    switch (engine) {
        case 0:
        case 1:
            for (int i = 0; i < 8; i++) {
                if (w->elf_quick) (void)trjitt_host_exec_program(engine ? w->elf_full : w->elf_quick, ptrs[i]);
                else (void)trjitt_host_exec(engine ? w->raw_full : w->raw_quick, ptrs[i]);
            }
            break;
        case 2:
            (void)trjitt_simd_exec_batch(w->interp, ptrs, 8, TRJITT_SIMD_BACKEND_AUTO, NULL);
            break;
        default:
            (void)trjitt_host_exec_simd8(w->native, ptrs, 8, NULL);
            break;
    }
}

static int cmp_u64p(const void *a, const void *b) {
    uint64_t x = *(const uint64_t *)a, y = *(const uint64_t *)b;
    return (x > y) - (x < y);
}

typedef struct Result {
    double ns_per_sim[ENGINES];
    double cu_per_sim;
    unsigned mismatched_rounds[ENGINES];
} Result;

static void bench_work(const Work *w, unsigned rounds, Result *out) {
    LaneBufs b, ref;
    bufs_init(&b, w);
    bufs_init(&ref, w);
    uint64_t *t[ENGINES];
    for (int e = 0; e < ENGINES; e++) t[e] = (uint64_t *)malloc(sizeof(uint64_t) * rounds);
    memset(out, 0, sizeof(*out));
    for (unsigned r = 0; r < rounds + 8; r++) {
        bufs_reset(&ref, w);
        run_engine(w, 0, &ref);
        for (int k = 0; k < ENGINES; k++) {
            int e = (int)((k + r) % ENGINES);
            bufs_reset(&b, w);
            uint64_t t0 = now_ns();
            run_engine(w, e, &b);
            uint64_t dt = now_ns() - t0;
            if (r >= 8) t[e][r - 8] = dt;
            int bad = 0;
            for (int i = 0; i < 8; i++) {
                bad |= b.ctx[i].exit_code != ref.ctx[i].exit_code || b.ctx[i].cu != ref.ctx[i].cu ||
                       b.ctx[i].regs[0] != ref.ctx[i].regs[0] || b.ctx[i].halt_pc != ref.ctx[i].halt_pc ||
                       memcmp(b.in[i], ref.in[i], w->in_len) != 0;
            }
            if (r >= 8) out->mismatched_rounds[e] += (unsigned)bad;
        }
        if (r == 8) {
            double cu = 0;
            for (int i = 0; i < 8; i++) cu += (double)(w->cu0 - ref.ctx[i].cu);
            out->cu_per_sim = cu / 8.0;
        }
    }
    for (int e = 0; e < ENGINES; e++) {
        qsort(t[e], rounds, sizeof(uint64_t), cmp_u64p);
        out->ns_per_sim[e] = (double)t[e][rounds / 2] / 8.0;
        free(t[e]);
    }
    for (int i = 0; i < 8; i++) {
        free(b.in[i]); free(b.stk[i]); free(b.hp[i]);
        free(ref.in[i]); free(ref.stk[i]); free(ref.hp[i]);
    }
}

/* ---------------------------------------------------------------------------------------- */

static void work_defaults(Work *w, const char *name, size_t in_len) {
    memset(w, 0, sizeof(*w));
    w->name = name;
    w->in_len = in_len;
    w->stk_len = 262144;
    w->hp_len = 32768;
    w->cu0 = 200000;
    for (int i = 0; i < 8; i++) {
        w->in0[i] = (uint8_t *)calloc(1, in_len ? in_len : 8);
        w->regs0[i][1] = 0x400000000ULL;
        w->regs0[i][10] = 0x200000000ULL + 4096ULL;
    }
}

static int work_token(Work *w, const char *path, const char *name, int fee) {
    uint64_t elf_len = 0;
    uint8_t *elf = read_entire_file(path, &elf_len);
    if (!elf) return 0;
    work_defaults(w, name, 65536);
    const uint64_t amounts[8] = {100, 12345, 50000, 199999, 250000, 500000, 777777, 2500000};
    size_t so = 0, d_o = 0, len = 0;
    for (int i = 0; i < 8; i++) len = build_token_transfer_checked_input(w->in0[i], fee, amounts[i], 6, &so, &d_o);
    w->in_len = len;
    int ok = lean_svm_jit_compile_program_with_mode(elf, elf_len, LEAN_SVM_MODE_QUICK, &w->elf_quick) == 0 &&
             lean_svm_jit_compile_program(elf, elf_len, &w->elf_full) == 0 &&
             trjitt_simd_compile_elf(elf, elf_len, NULL, &w->interp) == 0 &&
             trjitt_host_compile_simd8_elf(elf, elf_len, &w->native) == 0;
    free(elf);
    return ok;
}

static void emit(uint8_t *code, size_t *n, uint8_t opc, unsigned dst, unsigned src, int off, int64_t imm) {
    uint8_t *p = code + 8 * (*n)++;
    p[0] = opc;
    p[1] = (uint8_t)((src << 4) | dst);
    wr_u16(p + 2, (uint16_t)(int16_t)off);
    wr_u32(p + 4, (uint32_t)(int32_t)imm);
}

static int work_raw(Work *w, const char *name, const uint8_t *code, size_t slots) {
    TrjittHostConfig q;
    memset(&q, 0, sizeof q);
    q.text_vaddr = 0x100000000ULL;
    q.max_call_depth = 64;
    q.stack_frame_size = 4096;
    TrjittHostConfig f = q;
    q.flags = TRJITT_HOST_FLAG_QUICK;
    (void)name;
    return trjitt_host_compile_with_config(code, 8 * slots, 0, 0, &q, &w->raw_quick) == 0 &&
           trjitt_host_compile_with_config(code, 8 * slots, 0, 0, &f, &w->raw_full) == 0 &&
           trjitt_simd_compile_code(code, 8 * slots, 0, 0, NULL, NULL, 0, &w->interp) == 0 &&
           trjitt_host_compile_simd8(code, 8 * slots, 0, 0, &f, NULL, 0, NULL, 0, &w->native) == 0;
}

/* 64-bit mixing over eight stack words, `r2` rounds. */
static int work_mix(Work *w) {
    uint8_t code[8 * 128];
    size_t n = 0;
    work_defaults(w, "mix64 (stack, 1500 rounds)", 64);
    for (int k = 0; k < 8; k++) emit(code, &n, 0x7b, 10, 3, -8 * (k + 1), 0);   /* seed the stack */
    size_t head = n;
    for (int k = 0; k < 8; k++) {
        emit(code, &n, 0x79, 4, 10, -8 * (k + 1), 0);          /* r4 = [r10 - 8(k+1)] */
        emit(code, &n, 0x0f, 0, 4, 0, 0);                      /* r0 += r4 */
        emit(code, &n, 0xbf, 5, 0, 0, 0);                      /* r5 = r0 */
        emit(code, &n, 0x67, 5, 0, 0, 13);                     /* r5 <<= 13 */
        emit(code, &n, 0xaf, 0, 5, 0, 0);                      /* r0 ^= r5 */
        emit(code, &n, 0xbf, 5, 0, 0, 0);
        emit(code, &n, 0x77, 5, 0, 0, 7);                      /* r5 >>= 7 */
        emit(code, &n, 0xaf, 0, 5, 0, 0);
        emit(code, &n, 0x27, 0, 0, 0, 0x2545F491);             /* r0 *= c */
        emit(code, &n, 0x7b, 10, 0, -8 * (((k + 3) & 7) + 1), 0);
    }
    emit(code, &n, 0x17, 2, 0, 0, 1);                          /* r2 -= 1 */
    emit(code, &n, 0x55, 2, 0, (int)head - (int)n - 1, 0);     /* if r2 != 0 loop */
    emit(code, &n, 0x95, 0, 0, 0, 0);
    for (int i = 0; i < 8; i++) {
        w->regs0[i][2] = 1500;
        w->regs0[i][3] = 0x9E3779B97F4A7C15ULL * (uint64_t)(i + 1);
    }
    w->cu0 = 1000000;
    return work_raw(w, w->name, code, n);
}

/* Constant-product style quote loop: a multiply, shift and compare per step, with a branch
 * taken by some lanes only and a trip count that differs per lane. */
static int work_quote(Work *w) {
    uint8_t code[8 * 128];
    size_t n = 0;
    work_defaults(w, "quote loop (divergent trips)", 64);
    emit(code, &n, 0xb7, 0, 0, 0, 0);
    size_t head = n;
    emit(code, &n, 0xbf, 4, 3, 0, 0);            /* r4 = reserve */
    emit(code, &n, 0x2f, 4, 2, 0, 0);            /* r4 *= amount */
    emit(code, &n, 0x77, 4, 0, 0, 17);           /* r4 >>= 17 */
    emit(code, &n, 0x0f, 3, 4, 0, 0);            /* reserve += r4 */
    emit(code, &n, 0xbf, 5, 4, 0, 0);
    emit(code, &n, 0x57, 5, 0, 0, 1);            /* r5 = r4 & 1 */
    emit(code, &n, 0x15, 5, 0, 2, 0);            /* even lanes skip the fee */
    emit(code, &n, 0x17, 4, 0, 0, 3);
    emit(code, &n, 0x07, 0, 0, 0, 1);
    emit(code, &n, 0x0f, 0, 4, 0, 0);            /* out += r4 */
    emit(code, &n, 0x17, 6, 0, 0, 1);            /* steps -= 1 */
    emit(code, &n, 0x55, 6, 0, (int)head - (int)n - 1, 0);
    emit(code, &n, 0x95, 0, 0, 0, 0);
    for (int i = 0; i < 8; i++) {
        w->regs0[i][2] = 1000003ULL * (uint64_t)(i + 1);
        w->regs0[i][3] = 0x1000000000ULL + 77777ULL * (uint64_t)i;
        w->regs0[i][6] = 900 + 25 * (uint64_t)i;
    }
    w->cu0 = 1000000;
    return work_raw(w, w->name, code, n);
}

typedef struct ThreadArg {
    const Work *w;
    int engine;
    unsigned rounds;
    int cpu;                         /* -1: not pinned */
    uint64_t elapsed_ns;
} ThreadArg;

static void *thread_main(void *v) {
    ThreadArg *a = (ThreadArg *)v;
    if (a->cpu >= 0) {
        cpu_set_t set;
        CPU_ZERO(&set);
        CPU_SET(a->cpu, &set);
        (void)pthread_setaffinity_np(pthread_self(), sizeof(set), &set);
    }
    LaneBufs b;
    bufs_init(&b, a->w);
    (void)trjitt_host_attach_thread();
    uint64_t total = 0;
    for (unsigned r = 0; r < a->rounds; r++) {
        bufs_reset(&b, a->w);
        uint64_t t0 = now_ns();
        run_engine(a->w, a->engine, &b);
        total += now_ns() - t0;
    }
    a->elapsed_ns = total;
    return NULL;
}

int main(int argc, char **argv) {
    unsigned rounds = argc > 1 ? (unsigned)strtoul(argv[1], NULL, 10) : 2000;
    unsigned threads = argc > 2 ? (unsigned)strtoul(argv[2], NULL, 10) : 1;
    if (!trjitt_host_simd8_available()) {
        printf("bench_simd8: this CPU lacks AVX-512 F/DQ/BW/VL\n");
        return 77;
    }
    Work works[4];
    int nw = 0;
    if (work_token(&works[nw], "corpus/mainnet/spl_token.so", "spl_token TransferChecked", 0)) nw++;
    if (work_token(&works[nw], "corpus/mainnet/spl_token_2022.so", "token-2022 TransferChecked+fee", 1)) nw++;
    if (work_mix(&works[nw])) nw++;
    if (work_quote(&works[nw])) nw++;

    if (argc > 4) {
        /* profiling aid: one workload on one engine, nothing else */
        int k = atoi(argv[3]), e = atoi(argv[4]);
        if (k < 0 || k >= nw || e < 0 || e >= ENGINES) return 2;
        LaneBufs b;
        bufs_init(&b, &works[k]);
        uint64_t total = 0;
        for (unsigned r = 0; r < rounds; r++) {
            bufs_reset(&b, &works[k]);
            uint64_t t0 = now_ns();
            run_engine(&works[k], e, &b);
            total += now_ns() - t0;
        }
        printf("%s on %s: %.1f ns/sim (mean)\n", works[k].name, ENGINE_NAME[e], (double)total / rounds / 8.0);
        return 0;
    }
    printf("bench_simd8: %u rounds of 8 simulations per engine, engines interleaved\n", rounds);
    printf("%-32s %10s | %-13s %10s %8s %9s\n", "workload", "CU/sim", "engine", "ns/sim", "GCU/s", "vs quick");
    for (int k = 0; k < nw; k++) {
        Result r;
        bench_work(&works[k], rounds, &r);
        {
            /* what one native batch asks of the runtime */
            LaneBufs b;
            TrjittNativeCtx *ptrs[8];
            TrjittSimd8Stats st;
            bufs_init(&b, &works[k]);
            bufs_reset(&b, &works[k]);
            for (int i = 0; i < 8; i++) ptrs[i] = &b.ctx[i];
            (void)trjitt_host_exec_simd8(works[k].native, ptrs, 8, &st);
            printf("%-32s native batch: %" PRIu64 " runtime steps, %" PRIu64 " control calls, %" PRIu64
                   " scalar lane-insns, %" PRIu64 " tile fills, %" PRIu64 " host callbacks, %" PRIu64
                   " split-mode dispatches\n",
                   works[k].name, st.runtime_steps, st.runtime_terms, st.scalar_insns, st.tile_fills,
                   st.host_callbacks, st.dispatches);
            for (int i = 0; i < 8; i++) { free(b.in[i]); free(b.stk[i]); free(b.hp[i]); }
        }
        for (int e = 0; e < ENGINES; e++) {
            printf("%-32s %10.0f | %-13s %10.1f %8.3f %8.2fx%s\n", e == 0 ? works[k].name : "",
                   r.cu_per_sim, ENGINE_NAME[e], r.ns_per_sim[e], r.cu_per_sim / r.ns_per_sim[e],
                   r.ns_per_sim[0] / r.ns_per_sim[e], r.mismatched_rounds[e] ? "  RESULTS DIFFER" : "");
        }
    }
    if (threads > 1) {
        /* BENCH_CPUS="1,2,3" pins thread i to the i-th listed CPU (round-robin). */
        int cpus[64], ncpus = 0;
        const char *list = getenv("BENCH_CPUS");
        while (list && *list && ncpus < 64) {
            cpus[ncpus++] = (int)strtol(list, (char **)&list, 10);
            if (*list == ',') list++;
        }
        printf("\n%u threads, %u rounds each: simulations per second (all threads)\n", threads, rounds);
        for (int k = 0; k < nw; k++) {
            for (int e = 0; e < ENGINES; e++) {
                pthread_t th[64];
                ThreadArg arg[64];
                if (threads > 64) threads = 64;
                uint64_t t0 = now_ns();
                for (unsigned i = 0; i < threads; i++) {
                    arg[i] = (ThreadArg){&works[k], e, rounds, ncpus ? cpus[i % ncpus] : -1, 0};
                    pthread_create(&th[i], NULL, thread_main, &arg[i]);
                }
                for (unsigned i = 0; i < threads; i++) pthread_join(th[i], NULL);
                double wall = (double)(now_ns() - t0);
                double busy = 0;
                for (unsigned i = 0; i < threads; i++) busy += (double)arg[i].elapsed_ns;
                printf("%-32s | %-13s %12.0f sims/s (execution time only: %.0f sims/s)\n",
                       e == 0 ? works[k].name : "", ENGINE_NAME[e],
                       8.0 * rounds * threads / (wall / 1e9),
                       8.0 * rounds * threads * threads / (busy / 1e9));
            }
        }
    }
    return 0;
}
