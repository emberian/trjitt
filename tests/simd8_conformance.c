/*
 * tests/simd8_conformance.c
 * Differential test of the native 8-lane AVX-512 backend (`trjitt_host_exec_simd8`) against
 * scalar trjitt, one lane at a time.
 *
 * Two references:
 *   - the formal semantics (`Trjitt.Sbpf.runFuel`, through `TRJITT_HOST_FLAG_EXEC_SEMANTICS`),
 *     for programs given as raw code: every lane must match it in r0..r10, the compute meter,
 *     exit code, halt pc, the three fault fields and every byte of its stack, heap and input;
 *   - the scalar trjitt JIT, for everything: every lane must match it in what that backend
 *     defines on a halt (`OutcomeObsEq`): exit code, halt pc, compute meter, the fault fields,
 *     memory, and r0 when the program exits normally.
 *
 *   1. real programs: SPL Token `TransferChecked` and Token-2022 with a transfer fee, eight
 *      amounts; lanes that fail for different reasons (wrong decimals, insufficient funds,
 *      too few compute units) mixed with lanes that succeed; Anchor programs entered with
 *      eight different discriminators;
 *   2. hand-written programs for the cases the emitter treats specially (see `micro_*`);
 *   3. random programs over the classic opcode set with random lane states (`fuzz`).
 *
 * Full build (reference = scalar trjitt JIT from the shared library):
 *   cc -O2 -Iinclude tests/simd8_conformance.c -L.lake/build/lib -lleansvm_jit \
 *      -Wl,-rpath,$PWD/.lake/build/lib -o simd8_conformance
 *   ./simd8_conformance [fuzz-programs] [seed]
 *
 * Image build (no shared library; real programs only; reference = the portable lockstep
 * interpreter of ffi/trjitt_simd_batch.c). Images come from `lake exe trjitt-simd8-image`:
 *   cc -O2 -DS8_IMAGE_DIR='"scratch"' -Iinclude -I"$(lean --print-prefix)/include" \
 *      tests/simd8_conformance.c ffi/trjitt_simd8.c ffi/trjitt_simd_batch.c -o simd8_conformance_img
 */
#define main static __attribute__((unused)) simd_batch_conformance_main
#include "simd_batch_conformance.c"
#undef main

#include <signal.h>
#include <sys/mman.h>
#include <unistd.h>

#ifdef S8_IMAGE_DIR
#include "../ffi/trjitt_simd8.h"
void *trjitt_wx_take_pages(size_t len, size_t page) {
    (void)page;
    return mmap(NULL, len, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
}
#endif

static unsigned g_failures;
static unsigned g_cases;
static TrjittSimd8Stats g_total;

/* ---------------------------------------------------------------------------------------- */
/* Lane sets                                                                                 */
/* ---------------------------------------------------------------------------------------- */

typedef struct Lanes {
    unsigned n;
    size_t in_len, stk_len, hp_len;
    TrjittNativeCtx ctx[8];
    TestHostEnv env[8];
    uint8_t *in[8], *stk[8], *hp[8];
} Lanes;

/* The stack is at least `max_call_depth` frames (64 x 4096 bytes), as the scalar JIT assumes
 * for frame-relative accesses. */
static void lanes_init(Lanes *l, unsigned n, size_t in_len, size_t stk_len, size_t hp_len) {
    memset(l, 0, sizeof(*l));
    l->n = n;
    l->in_len = in_len;
    l->stk_len = stk_len;
    l->hp_len = hp_len;
    for (unsigned i = 0; i < n; i++) {
        l->in[i] = (uint8_t *)calloc(1, in_len ? in_len : 1);
        l->stk[i] = (uint8_t *)calloc(1, stk_len);
        l->hp[i] = (uint8_t *)calloc(1, hp_len ? hp_len : 1);
        TrjittNativeCtx *c = &l->ctx[i];
        c->regs[1] = 0x400000000ULL;
        c->regs[10] = 0x200000000ULL + 4096ULL;
        c->cu = 200000;
        c->stack_ptr = c->stack_wptr = l->stk[i];
        c->stack_len = c->stack_wlen = stk_len;
        c->heap_ptr = c->heap_wptr = l->hp[i];
        c->heap_len = c->heap_wlen = hp_len;
        c->input_ptr = c->input_wptr = l->in[i];
        c->input_len = c->input_wlen = in_len;
        c->syscall_trampoline = test_host_syscall_cb;
        c->user_data = &l->env[i];
    }
}

/* Deep copy: the copy's contexts point at the copy's buffers and environments. */
static void lanes_clone(Lanes *dst, const Lanes *src) {
    *dst = *src;
    for (unsigned i = 0; i < src->n; i++) {
        dst->in[i] = (uint8_t *)malloc(src->in_len ? src->in_len : 1);
        dst->stk[i] = (uint8_t *)malloc(src->stk_len);
        dst->hp[i] = (uint8_t *)malloc(src->hp_len ? src->hp_len : 1);
        memcpy(dst->in[i], src->in[i], src->in_len);
        memcpy(dst->stk[i], src->stk[i], src->stk_len);
        memcpy(dst->hp[i], src->hp[i], src->hp_len);
        TrjittNativeCtx *c = &dst->ctx[i];
        const TrjittNativeCtx *s = &src->ctx[i];
#define REBASE(f, w, buf) \
        if (s->f) c->f = dst->buf[i] + (s->f - src->buf[i]); \
        if (s->w) c->w = dst->buf[i] + (s->w - src->buf[i]);
        REBASE(stack_ptr, stack_wptr, stk)
        REBASE(heap_ptr, heap_wptr, hp)
        REBASE(input_ptr, input_wptr, in)
#undef REBASE
        c->user_data = &dst->env[i];
    }
}

static void lanes_free(Lanes *l) {
    for (unsigned i = 0; i < l->n; i++) {
        free(l->in[i]);
        free(l->stk[i]);
        free(l->hp[i]);
    }
}

static size_t first_diff(const uint8_t *a, const uint8_t *b, size_t n) {
    for (size_t i = 0; i < n; i++) if (a[i] != b[i]) return i;
    return n;
}

/* Returns the number of lanes that differ; prints the first difference of each. With
 * `contract_only`, registers are compared as far as the scalar backend defines them on a halt:
 * r0, and only after a normal exit. */
static unsigned lanes_diff(const char *what, const char *ref_name, const Lanes *ref, const Lanes *got,
                           int contract_only) {
    unsigned bad = 0;
    for (unsigned i = 0; i < ref->n; i++) {
        const TrjittNativeCtx *a = &ref->ctx[i], *b = &got->ctx[i];
        const char *field = NULL;
        uint64_t va = 0, vb = 0;
#define CHK(name, x, y) if (!field && (uint64_t)(x) != (uint64_t)(y)) { field = name; va = (uint64_t)(x); vb = (uint64_t)(y); }
        CHK("exit_code", a->exit_code, b->exit_code)
        CHK("halt_pc", a->halt_pc, b->halt_pc)
        CHK("cu", a->cu, b->cu)
        CHK("fault_kind", a->fault_kind, b->fault_kind)
        CHK("fault_vaddr", a->fault_vaddr, b->fault_vaddr)
        CHK("fault_len", a->fault_len, b->fault_len)
        static const char *rn[11] = {"r0", "r1", "r2", "r3", "r4", "r5", "r6", "r7", "r8", "r9", "r10"};
        if (!contract_only) {
            for (int r = 0; r < 11; r++) CHK(rn[r], a->regs[r], b->regs[r])
        } else if (a->exit_code == 0) {
            CHK("r0", a->regs[0], b->regs[0])
        }
        size_t d;
        if (!field && (d = first_diff(ref->in[i], got->in[i], ref->in_len)) != ref->in_len) {
            field = "input byte"; va = d; vb = got->in[i][d];
        }
        if (!field && (d = first_diff(ref->stk[i], got->stk[i], ref->stk_len)) != ref->stk_len) {
            field = "stack byte"; va = d; vb = got->stk[i][d];
        }
        if (!field && (d = first_diff(ref->hp[i], got->hp[i], ref->hp_len)) != ref->hp_len) {
            field = "heap byte"; va = d; vb = got->hp[i][d];
        }
        CHK("host log calls", ref->env[i].log_calls, got->env[i].log_calls)
        CHK("host heap bump", ref->env[i].heap_bump, got->env[i].heap_bump)
#undef CHK
        if (field) {
            if (bad < 3) {
                fprintf(stderr, "  MISMATCH %s lane %u: %s %s=0x%" PRIx64 " simd8=0x%" PRIx64
                        " (%s exit=%u pc=%" PRIu64 " cu=%" PRId64 "; simd8 exit=%u pc=%" PRIu64
                        " cu=%" PRId64 ")\n",
                        what, i, field, ref_name, va, vb, ref_name, a->exit_code, a->halt_pc, a->cu,
                        b->exit_code, b->halt_pc, b->cu);
            }
            bad++;
        }
    }
    return bad;
}

/* ---------------------------------------------------------------------------------------- */
/* Programs                                                                                  */
/* ---------------------------------------------------------------------------------------- */

typedef struct Progs {
    TrjittSimd8Program *s8;
#ifdef S8_IMAGE_DIR
    TrjittSimdProgram *ref_interp;
#else
    LeanSvmCompiledProgram *ref_elf;
    TrjittHostProgram *ref_raw;   /* scalar Quick JIT */
    TrjittHostProgram *ref_sem;   /* formal semantics */
#endif
} Progs;

static void progs_free(Progs *p) {
    trjitt_host_free_simd8(p->s8);
#ifdef S8_IMAGE_DIR
    trjitt_simd_free(p->ref_interp);
#else
    if (p->ref_elf) lean_svm_jit_free_program(p->ref_elf);
    if (p->ref_raw) trjitt_host_free(p->ref_raw);
    if (p->ref_sem) trjitt_host_free(p->ref_sem);
#endif
    memset(p, 0, sizeof(*p));
}

/* `stem` names the image files in image mode (`S8_IMAGE_DIR/<stem>.img`, `.rodata`). */
static int progs_from_elf(const char *path, const char *stem, Progs *p) {
    memset(p, 0, sizeof(*p));
    uint64_t elf_len = 0;
    uint8_t *elf = read_entire_file(path, &elf_len);
    if (!elf) {
        fprintf(stderr, "  skipped: %s is not present\n", path);
        return 0;
    }
    int ok = 0;
#ifdef S8_IMAGE_DIR
    char img_path[512], ro_path[512], meta_path[512];
    snprintf(img_path, sizeof img_path, "%s/%s.img", S8_IMAGE_DIR, stem);
    snprintf(ro_path, sizeof ro_path, "%s/%s.rodata", S8_IMAGE_DIR, stem);
    snprintf(meta_path, sizeof meta_path, "%s/%s.meta", S8_IMAGE_DIR, stem);
    uint64_t img_len = 0, ro_len = 0, ro_vaddr = 0;
    uint8_t *img = read_entire_file(img_path, &img_len);
    uint8_t *ro = read_entire_file(ro_path, &ro_len);
    FILE *mf = fopen(meta_path, "r");
    if (mf) {
        unsigned long long ver = 0, entry = 0, rv = 0;
        if (fscanf(mf, "version=%llu entry_pc=%llu rodata_vaddr=%llu", &ver, &entry, &rv) == 3) ro_vaddr = rv;
        fclose(mf);
    }
    if (img && trjitti_simd8_load_image(img, img_len, ro, ro_len, ro_vaddr, &p->s8) == 0 &&
        trjitt_simd_compile_elf(elf, elf_len, NULL, &p->ref_interp) == 0) {
        ok = 1;
    } else {
        fprintf(stderr, "  skipped: no usable image for %s in %s\n", stem, S8_IMAGE_DIR);
    }
    free(img);
    free(ro);
#else
    (void)stem;
    int64_t rc_ref = lean_svm_jit_compile_program_with_mode(elf, elf_len, LEAN_SVM_MODE_QUICK, &p->ref_elf);
    int64_t rc_s8 = trjitt_host_compile_simd8_elf(elf, elf_len, &p->s8);
    if (rc_ref != 0 || rc_s8 != 0) {
        fprintf(stderr, "  FAIL compile %s: scalar rc=%" PRId64 " simd8 rc=%" PRId64 "\n", path, rc_ref, rc_s8);
        g_failures++;
    } else {
        ok = 1;
    }
#endif
    free(elf);
    if (!ok) progs_free(p);
    return ok;
}

#ifndef S8_IMAGE_DIR
/* 1 when the compilers accept the code, 0 when they reject it; a disagreement is a failure.
 * `with_sem` adds the formal-semantics reference; its host aborts every syscall and does no
 * copy-on-write, so it is used for programs that need neither. */
static int progs_from_code(const uint8_t *code, size_t len, uint32_t ver, const TrjittHostConfig *cfg,
                           int with_sem, Progs *p) {
    memset(p, 0, sizeof(*p));
    TrjittHostConfig ref_cfg;
    memset(&ref_cfg, 0, sizeof(ref_cfg));
    if (cfg) ref_cfg = *cfg;
    else {
        ref_cfg.text_vaddr = (ver == 3U) ? 0ULL : 0x100000000ULL;
        ref_cfg.max_call_depth = 64;
        ref_cfg.stack_frame_size = 4096;
    }
    TrjittHostConfig s8_cfg = ref_cfg, sem_cfg = ref_cfg;
    ref_cfg.flags = TRJITT_HOST_FLAG_QUICK;
    sem_cfg.flags = TRJITT_HOST_FLAG_EXEC_SEMANTICS;
    int64_t rc_ref = trjitt_host_compile_with_config(code, len, 0, ver, &ref_cfg, &p->ref_raw);
    int64_t rc_sem = with_sem ? trjitt_host_compile_with_config(code, len, 0, ver, &sem_cfg, &p->ref_sem)
                              : rc_ref;
    int64_t rc_s8 = trjitt_host_compile_simd8(code, len, 0, ver, &s8_cfg, NULL, 0, NULL, 0, &p->s8);
    if ((rc_ref == 0) != (rc_s8 == 0) || (rc_sem == 0) != (rc_s8 == 0)) {
        fprintf(stderr, "  FAIL compilers disagree: scalar rc=%" PRId64 " semantics rc=%" PRId64
                " simd8 rc=%" PRId64 "\n", rc_ref, rc_sem, rc_s8);
        g_failures++;
        progs_free(p);
        return 0;
    }
    if (rc_ref != 0) {
        progs_free(p);
        return 0;
    }
    return 1;
}
#endif

/* The scalar reference: the JIT (or, in image mode, the portable lockstep interpreter). */
static void ref_exec(const Progs *p, TrjittNativeCtx *c) {
#ifdef S8_IMAGE_DIR
    TrjittNativeCtx *one = c;
    (void)trjitt_simd_exec_batch(p->ref_interp, &one, 1, TRJITT_SIMD_BACKEND_PORTABLE, NULL);
#else
    if (p->ref_elf) (void)trjitt_host_exec_program(p->ref_elf, c);
    else (void)trjitt_host_exec(p->ref_raw, c);
#endif
}

static const char *g_what = "";
static unsigned g_fuzz_ver, g_fuzz_index;

/* Run `init` on the references lane by lane and on the 8-lane backend, and compare. `init` is
 * left untouched. Returns the number of differing lanes. `out_ref` receives the scalar JIT's
 * lanes. */
static unsigned run_case(const char *what, const Progs *p, const Lanes *init, Lanes *out_ref) {
    Lanes ref, got;
    g_what = what;
    lanes_clone(&ref, init);
    lanes_clone(&got, init);
    for (unsigned i = 0; i < ref.n; i++) ref_exec(p, &ref.ctx[i]);
    TrjittNativeCtx *ptrs[8];
    for (unsigned i = 0; i < got.n; i++) ptrs[i] = &got.ctx[i];
    TrjittSimd8Stats st;
    alarm(60);
    int64_t rc = trjitt_host_exec_simd8(p->s8, ptrs, got.n, &st);
    alarm(0);
    unsigned bad = lanes_diff(what, "scalar", &ref, &got, 1);
#ifndef S8_IMAGE_DIR
    if (p->ref_sem) {
        Lanes sem;
        lanes_clone(&sem, init);
        for (unsigned i = 0; i < sem.n; i++) (void)trjitt_host_exec(p->ref_sem, &sem.ctx[i]);
        unsigned bad_sem = lanes_diff(what, "semantics", &sem, &got, 0);
        if (bad_sem > bad) bad = bad_sem;
        lanes_free(&sem);
    }
#endif
    if (rc != 0 || st.stranded_lanes != 0) {
        fprintf(stderr, "  FAIL %s: exec rc=%" PRId64 " stranded=%" PRIu64 "\n", what, rc, st.stranded_lanes);
        bad = bad ? bad : 1;
    }
    g_total.runtime_steps += st.runtime_steps;
    g_total.runtime_terms += st.runtime_terms;
    g_total.scalar_insns += st.scalar_insns;
    g_total.tile_fills += st.tile_fills;
    g_total.host_callbacks += st.host_callbacks;
    g_total.syscalls += st.syscalls;
    g_cases++;
    if (bad) g_failures++;
    if (out_ref) *out_ref = ref; else lanes_free(&ref);
    lanes_free(&got);
    return bad;
}

/* ---------------------------------------------------------------------------------------- */
/* 1. Real programs                                                                          */
/* ---------------------------------------------------------------------------------------- */

static void token_case(const char *path, const char *stem, int fee) {
    Progs p;
    if (!progs_from_elf(path, stem, &p)) return;
    const uint64_t amounts[8] = {100, 12345, 50000, 199999, 250000, 500000, 777777, 2500000};
    size_t src_off = 0, dst_off = 0;

    /* (a) eight successful transfers of different amounts */
    Lanes l;
    lanes_init(&l, 8, 65536, 262144, 65536);
    size_t in_len = 0;
    for (unsigned i = 0; i < 8; i++) {
        in_len = build_token_transfer_checked_input(l.in[i], fee, amounts[i], 6, &src_off, &dst_off);
    }
    l.in_len = in_len;
    for (unsigned i = 0; i < 8; i++) l.ctx[i].input_len = l.ctx[i].input_wlen = in_len;
    Lanes ref;
    unsigned bad = run_case(stem, &p, &l, &ref);
    unsigned ok_lanes = 0;
    for (unsigned i = 0; i < 8; i++) {
        ok_lanes += (ref.ctx[i].exit_code == 0 && ref.ctx[i].regs[0] == 0 &&
                     rd_u64(ref.in[i] + src_off + 64) == 1000000000ULL - amounts[i]);
    }
    printf("  [%s] %-18s 8 transfers: %u/8 lanes identical to scalar; %u/8 debit the source; "
           "cu lane0=%" PRId64 "\n", bad ? "FAIL" : "ok", stem, 8 - bad, ok_lanes, 200000 - ref.ctx[0].cu);
    if (ok_lanes != 8) g_failures++;
    lanes_free(&ref);

    /* (b) lanes that leave the common path at different points */
    Lanes d;
    lanes_clone(&d, &l);
    /* lane 1: wrong decimals; lane 2: more than the balance; lane 3: zero amount */
    (void)build_token_transfer_checked_input(d.in[1], fee, amounts[1], 9, &src_off, &dst_off);
    (void)build_token_transfer_checked_input(d.in[2], fee, 5000000000ULL, 6, &src_off, &dst_off);
    (void)build_token_transfer_checked_input(d.in[3], fee, 0, 6, &src_off, &dst_off);
    /* lanes 4..7: run out of compute units at different depths */
    d.ctx[4].cu = 1;
    d.ctx[5].cu = 137;
    d.ctx[6].cu = 1500;
    d.ctx[7].cu = 0;
    bad = run_case(stem, &p, &d, &ref);
    unsigned kinds = 0, seen = 0;
    for (unsigned i = 0; i < 8; i++) {
        unsigned key = ref.ctx[i].exit_code * 2 + (ref.ctx[i].regs[0] != 0);
        if (!((seen >> key) & 1)) { seen |= 1U << key; kinds++; }
    }
    printf("  [%s] %-18s divergent lanes: %u/8 identical to scalar; %u distinct outcomes\n",
           bad ? "FAIL" : "ok", stem, 8 - bad, kinds);
    lanes_free(&ref);

    /* (c) fewer than eight lanes */
    for (unsigned n = 1; n <= 7; n += 2) {
        Lanes s;
        lanes_clone(&s, &l);
        s.n = n;
        bad = run_case(stem, &p, &s, NULL);
        if (bad) printf("  [FAIL] %-18s %u lanes\n", stem, n);
        s.n = 8;
        lanes_free(&s);
    }
    lanes_free(&d);
    lanes_free(&l);
    progs_free(&p);
}

/* An Anchor program entered with eight different 8-byte instruction discriminators: the lanes
 * separate in the dispatch table and fail in different handlers. */
static void anchor_case(const char *path, const char *stem) {
    Progs p;
    if (!progs_from_elf(path, stem, &p)) return;
    Lanes l;
    lanes_init(&l, 8, 16384, 262144, 65536);
    for (unsigned i = 0; i < 8; i++) {
        uint8_t *b = l.in[i];
        size_t o = 0;
        wr_u64(b + o, 1); o += 8;                      /* one account */
        b[o] = 0xFF; b[o + 1] = 1; b[o + 2] = 1; b[o + 3] = 0; o += 8;
        for (int k = 0; k < 32; k++) b[o + k] = (uint8_t)(0x11 + k);             /* key */
        o += 32;
        for (int k = 0; k < 32; k++) b[o + k] = (uint8_t)(0x40 + k);             /* owner */
        o += 32;
        wr_u64(b + o, 1000000000ULL); o += 8;          /* lamports */
        wr_u64(b + o, 64); o += 8;                     /* data length */
        for (int k = 0; k < 64; k++) b[o + k] = (uint8_t)(k * 7 + i);
        o += 64 + 10240;
        o = (o + 7) & ~(size_t)7;
        wr_u64(b + o, 0); o += 8;                      /* rent epoch */
        wr_u64(b + o, 16); o += 8;                     /* instruction data length */
        for (int k = 0; k < 16; k++) b[o + k] = (uint8_t)(0x9E + 37 * i + 11 * k);
        o += 16;
        for (int k = 0; k < 32; k++) b[o + k] = (uint8_t)(0x40 + k);            /* program id */
    }
    Lanes ref;
    unsigned bad = run_case(stem, &p, &l, &ref);
    unsigned pcs = 0;
    for (unsigned i = 0; i < 8; i++) {
        unsigned fresh = 1;
        for (unsigned j = 0; j < i; j++) fresh &= (ref.ctx[j].halt_pc != ref.ctx[i].halt_pc || ref.ctx[j].cu != ref.ctx[i].cu);
        pcs += fresh;
    }
    printf("  [%s] %-18s 8 discriminators: %u/8 lanes identical to scalar; %u distinct (halt pc, cu)\n",
           bad ? "FAIL" : "ok", stem, 8 - bad, pcs);
    lanes_free(&ref);
    lanes_free(&l);
    progs_free(&p);
}

#ifndef S8_IMAGE_DIR
/* ---------------------------------------------------------------------------------------- */
/* 2. Hand-written programs                                                                  */
/* ---------------------------------------------------------------------------------------- */

typedef struct Asm {
    uint8_t code[8 * 512];
    size_t n;
} Asm;

static void ins(Asm *a, uint8_t opc, unsigned dst, unsigned src, int off, int64_t imm) {
    uint8_t *p = a->code + 8 * a->n++;
    p[0] = opc;
    p[1] = (uint8_t)((src << 4) | dst);
    wr_u16(p + 2, (uint16_t)(int16_t)off);
    wr_u32(p + 4, (uint32_t)(int32_t)imm);
}

static void lddw(Asm *a, unsigned dst, uint64_t v) {
    ins(a, 0x18, dst, 0, 0, (int32_t)(uint32_t)v);
    ins(a, 0x00, 0, 0, 0, (int32_t)(uint32_t)(v >> 32));
}

static unsigned micro_run(const char *what, const Asm *a, uint32_t ver, const TrjittHostConfig *cfg,
                          const Lanes *l) {
    int has_syscall = 0;
    for (size_t i = 0; i < a->n; i++) {
        has_syscall |= (a->code[8 * i] == 0x85 && (ver != 3 || (a->code[8 * i + 1] >> 4) == 0));
    }
    Progs p;
    if (!progs_from_code(a->code, 8 * a->n, ver, cfg, !has_syscall, &p)) {
        printf("  [FAIL] %-40s rejected by a compiler\n", what);
        g_failures++;
        return 1;
    }
    Lanes ref;
    unsigned bad = run_case(what, &p, l, &ref);
    unsigned exits = 0, seen = 0;
    for (unsigned i = 0; i < l->n; i++) {
        if (!((seen >> ref.ctx[i].exit_code) & 1)) { seen |= 1U << ref.ctx[i].exit_code; exits++; }
    }
    printf("  [%s] %-40s %u/%u lanes identical to scalar; %u distinct exit codes\n",
           bad ? "FAIL" : "ok", what, l->n - bad, l->n, exits);
    lanes_free(&ref);
    progs_free(&p);
    return bad;
}

static const uint64_t EDGE[8] = {
    0, 1, 0x7FFFFFFFULL, 0x80000000ULL, 0xFFFFFFFFULL, 0x8000000000000000ULL,
    0xFFFFFFFFFFFFFFFFULL, 0x123456789ABCDEF0ULL
};

/* Every ALU opcode, register and immediate form, both widths, on edge values. The results are
 * folded into r0 so a single wrong lane of a single operation shows. */
static void micro_alu(uint32_t ver) {
    static const uint8_t ops[] = {0x00, 0x10, 0x20, 0x40, 0x50, 0x60, 0x70, 0xa0, 0xb0, 0xc0};
    static const int32_t imms[] = {0, 1, -1, 31, 0x7FFFFFFF, (int32_t)0x80000000, 5, 63};
    Lanes l;
    lanes_init(&l, 8, 4096, 262144, 4096);
    for (unsigned i = 0; i < 8; i++) {
        l.ctx[i].regs[2] = EDGE[i];
        l.ctx[i].regs[3] = EDGE[(i * 3 + 1) & 7];
        l.ctx[i].regs[4] = 1000003ULL * (i + 1);
    }
    for (int w = 0; w < 2; w++) {
        Asm a = {.n = 0};
        ins(&a, 0xb7, 0, 0, 0, 0);
        for (size_t o = 0; o < sizeof ops; o++) {
            uint8_t cls = w ? 0x07 : 0x04;
            for (size_t k = 0; k < sizeof imms / sizeof imms[0]; k++) {
                int32_t imm = imms[k];
                if ((ops[o] == 0x60 || ops[o] == 0x70 || ops[o] == 0xc0)) {
                    imm = (int32_t)((uint32_t)imm & (w ? 63U : 31U));
                }
                ins(&a, 0xbf, 5, 2, 0, 0);                       /* r5 = r2 */
                ins(&a, (uint8_t)(ops[o] | cls), 5, 0, 0, imm);  /* r5 op= imm */
                ins(&a, 0xaf, 0, 5, 0, 0);                       /* r0 ^= r5 */
                ins(&a, 0x27, 0, 0, 0, 31);                      /* r0 *= 31 */
            }
            ins(&a, 0xbf, 5, 2, 0, 0);
            ins(&a, (uint8_t)(ops[o] | cls | 0x08), 5, 3, 0, 0); /* r5 op= r3 */
            ins(&a, 0xaf, 0, 5, 0, 0);
            ins(&a, 0x27, 0, 0, 0, 31);
            ins(&a, 0xbf, 5, 3, 0, 0);
            ins(&a, (uint8_t)(ops[o] | cls | 0x08), 5, 4, 0, 0); /* r5 = r3 op r4 */
            ins(&a, 0xaf, 0, 5, 0, 0);
        }
        if (ver != 2) {
            ins(&a, 0xbf, 5, 2, 0, 0);
            ins(&a, (uint8_t)(0x80 | (w ? 0x07 : 0x04)), 5, 0, 0, 0);   /* neg */
            ins(&a, 0xaf, 0, 5, 0, 0);
            for (int k = 16; k <= 64; k *= 2) {
                ins(&a, 0xbf, 5, 2, 0, 0);
                ins(&a, w ? 0xdc : 0xd4, 5, 0, 0, k);                    /* be / le */
                ins(&a, 0xaf, 0, 5, 0, 0);
                ins(&a, 0x27, 0, 0, 0, 31);
            }
        }
        lddw(&a, 5, 0xFEDCBA9876543210ULL);
        ins(&a, 0xaf, 0, 5, 0, 0);
        ins(&a, 0x95, 0, 0, 0, 0);
        char what[64];
        snprintf(what, sizeof what, "v%u alu%s, endian, lddw", ver, w ? "64" : "32");
        micro_run(what, &a, ver, NULL, &l);
    }
    lanes_free(&l);
}

/* Division and remainder (runtime step): by zero in some lanes, signed overflow in others. */
static void micro_div(uint32_t ver) {
    Lanes l;
    lanes_init(&l, 8, 4096, 262144, 4096);
    const uint64_t num[8] = {100, 7, 0x8000000000000000ULL, 0x80000000ULL, 99, 0xFFFFFFFFFFFFFFFFULL, 12345678901ULL, 1};
    const uint64_t den[8] = {7, 0, 0xFFFFFFFFFFFFFFFFULL, 0xFFFFFFFFULL, 3, 2, 0x100000000ULL, 1};
    for (unsigned i = 0; i < 8; i++) { l.ctx[i].regs[2] = num[i]; l.ctx[i].regs[3] = den[i]; }
    static const uint8_t opcs[] = {0x3f, 0x9f, 0x3c, 0x9c};   /* div64, mod64, div32, mod32 (reg) */
    for (size_t o = 0; o < sizeof opcs; o++) {
        Asm a = {.n = 0};
        ins(&a, 0xbf, 0, 2, 0, 0);
        ins(&a, 0x07, 0, 0, 0, 1);
        ins(&a, 0xbf, 5, 2, 0, 0);
        ins(&a, opcs[o], 5, 3, 0, 0);
        ins(&a, 0x0f, 0, 5, 0, 0);
        ins(&a, (uint8_t)(opcs[o] & ~0x08), 0, 0, 0, 7);      /* immediate form */
        ins(&a, 0x95, 0, 0, 0, 0);
        char what[64];
        snprintf(what, sizeof what, "v%u div/mod opcode 0x%02x, zero divisors", ver, opcs[o]);
        micro_run(what, &a, ver, NULL, &l);
    }
    lanes_free(&l);
}

/* All eleven conditions, register and immediate, with lanes on both sides of each. */
static void micro_branches(uint32_t ver) {
    static const uint8_t jops[] = {0x10, 0x20, 0x30, 0x40, 0x50, 0x60, 0x70, 0xa0, 0xb0, 0xc0, 0xd0};
    Lanes l;
    lanes_init(&l, 8, 4096, 262144, 4096);
    for (unsigned i = 0; i < 8; i++) {
        l.ctx[i].regs[2] = EDGE[i];
        l.ctx[i].regs[3] = EDGE[(i + 3) & 7];
    }
    for (int cls = 0; cls < (ver == 3 ? 2 : 1); cls++) {
        Asm a = {.n = 0};
        ins(&a, 0xb7, 0, 0, 0, 0);
        for (size_t o = 0; o < sizeof jops; o++) {
            uint8_t c = (uint8_t)(jops[o] | (cls ? 0x06 : 0x05));
            ins(&a, 0x27, 0, 0, 0, 3);
            ins(&a, (uint8_t)(c | 0x08), 2, 3, 1, 0);            /* if r2 ? r3 skip */
            ins(&a, 0x07, 0, 0, 0, 1);
            ins(&a, 0x27, 0, 0, 0, 3);
            ins(&a, c, 2, 0, 1, (int32_t)0x80000000);            /* if r2 ? imm skip */
            ins(&a, 0x07, 0, 0, 0, 1);
            ins(&a, 0x27, 0, 0, 0, 3);
            ins(&a, c, 3, 0, 1, 1);
            ins(&a, 0x07, 0, 0, 0, 2);
        }
        ins(&a, 0x95, 0, 0, 0, 0);
        char what[64];
        snprintf(what, sizeof what, "v%u jmp%s, 11 conditions", ver, cls ? "32" : "64");
        micro_run(what, &a, ver, NULL, &l);
    }
    lanes_free(&l);
}

/* A loop with a different trip count per lane, then compute budgets that end each lane at a
 * different instruction of the same blocks. */
static void micro_loops_and_cu(uint32_t ver) {
    Asm a = {.n = 0};
    ins(&a, 0xb7, 0, 0, 0, 0);          /* 0: r0 = 0 */
    ins(&a, 0x0f, 0, 2, 0, 0);          /* 1: r0 += r2            <- loop head */
    ins(&a, 0x27, 0, 0, 0, 5);          /* 2: r0 *= 5 */
    ins(&a, 0x7b, 10, 0, -8, 0);        /* 3: [r10-8] = r0 */
    ins(&a, 0x79, 4, 10, -8, 0);        /* 4: r4 = [r10-8] */
    ins(&a, 0xaf, 0, 4, 0, 0);          /* 5: r0 ^= r4 */
    ins(&a, 0x07, 0, 0, 0, 3);          /* 6: r0 += 3 */
    ins(&a, 0x17, 2, 0, 0, 1);          /* 7: r2 -= 1 */
    ins(&a, 0x55, 2, 0, -8, 0);         /* 8: if r2 != 0 goto 1 */
    ins(&a, 0x95, 0, 0, 0, 0);          /* 9: exit */
    Lanes l;
    lanes_init(&l, 8, 4096, 262144, 4096);
    for (unsigned i = 0; i < 8; i++) l.ctx[i].regs[2] = (i * 5 + 1) % 23 + 1;
    char what[64];
    snprintf(what, sizeof what, "v%u loop, 8 trip counts", ver);
    micro_run(what, &a, ver, NULL, &l);
    unsigned bad = 0;
    Progs p;
    if (progs_from_code(a.code, 8 * a.n, ver, NULL, 1, &p)) {
        for (int base = 0; base < 40; base++) {
            for (unsigned i = 0; i < 8; i++) {
                l.ctx[i].regs[2] = 3;
                l.ctx[i].cu = base + (int64_t)i - 2;
            }
            bad += run_case("cu sweep", &p, &l, NULL);
        }
        progs_free(&p);
    }
    printf("  [%s] v%u budgets -2..46 over a 3-trip loop       %u/320 lane runs differ\n",
           bad ? "FAIL" : "ok", ver, bad);
    lanes_free(&l);
}

/* Loads and stores of every width at every byte offset of a word, through r10 and through a
 * computed pointer, into stack, heap and input; some lanes point out of bounds. */
static void micro_memory(uint32_t ver, int gaps) {
    static const uint8_t ldx[4] = {0x71, 0x69, 0x61, 0x79}, stx[4] = {0x73, 0x6b, 0x63, 0x7b};
    static const uint8_t sti[4] = {0x72, 0x6a, 0x62, 0x7a};
    TrjittHostConfig cfg;
    memset(&cfg, 0, sizeof cfg);
    cfg.text_vaddr = (ver == 3U) ? 0ULL : 0x100000000ULL;
    cfg.max_call_depth = 64;
    cfg.stack_frame_size = 4096;
    cfg.enable_stack_frame_gaps = (uint32_t)gaps;
    unsigned bad = 0, runs = 0;
    for (int region = 0; region < 4; region++) {
        Lanes l;
        lanes_init(&l, 8, 4096, 262144, 4096);
        for (unsigned i = 0; i < 8; i++) {
            l.env[i].gapped_stack = gaps;
            for (size_t k = 0; k < 4096; k++) {
                l.in[i][k] = (uint8_t)(k * 31 + i * 7 + 1);
                l.hp[i][k] = (uint8_t)(k * 17 + i * 3 + 5);
                l.stk[i][k] = (uint8_t)(k * 13 + i + 9);
            }
            uint64_t ptr = region == 1 ? 0x300000000ULL + 512 : region == 2 ? 0x400000000ULL + 1024
                         : 0x200000000ULL + 2048;
            l.ctx[i].regs[6] = ptr;
            l.ctx[i].regs[3] = 0x1111111111111111ULL * (i + 1) + 0x0F0E0D0C0B0A0908ULL;
        }
        if (region == 3) {
            /* lanes disagree on the pointer; two are just outside a region */
            for (unsigned i = 0; i < 8; i++) l.ctx[i].regs[6] = 0x300000000ULL + 64 * i;
            l.ctx[5].regs[6] = 0x300000000ULL + 4096 - 4;
            l.ctx[6].regs[6] = 0x400000000ULL + 4096 - 8;
            l.ctx[7].regs[6] = 0x500000000ULL;
        }
        for (int byte = 0; byte < 8; byte++) {
            Asm a = {.n = 0};
            ins(&a, 0xb7, 0, 0, 0, 0);
            for (int w = 0; w < 4; w++) {
                unsigned base = region == 0 ? 10 : 6;
                int off = region == 0 ? -64 + byte : byte;
                ins(&a, ldx[w], 4, base, off + 16, 0);
                ins(&a, 0xaf, 0, 4, 0, 0);
                ins(&a, 0x27, 0, 0, 0, 7);
                ins(&a, stx[w], base, 3, off, 0);
                ins(&a, sti[w], base, 0, off + 32, 0x5A6B7C8D);
                ins(&a, 0x79, 4, base, (off & ~7), 0);
                ins(&a, 0xaf, 0, 4, 0, 0);
                ins(&a, 0x79, 4, base, (off & ~7) + 8, 0);
                ins(&a, 0xaf, 0, 4, 0, 0);
                ins(&a, 0x79, 4, base, (off & ~7) + 32, 0);
                ins(&a, 0xaf, 0, 4, 0, 0);
            }
            ins(&a, 0x95, 0, 0, 0, 0);
            Progs p;
            if (!progs_from_code(a.code, 8 * a.n, ver, &cfg, 1, &p)) { bad++; continue; }
            bad += run_case("memory", &p, &l, NULL) != 0;
            runs++;
            progs_free(&p);
        }
        lanes_free(&l);
    }
    printf("  [%s] v%u memory widths x offsets x regions%s  %u/%u programs differ\n",
           bad ? "FAIL" : "ok", ver, gaps ? " (stack gaps)" : "             ", bad, runs);
}

/* Nested and recursive calls with a different depth per lane (some exceed the limit), callee-
 * saved registers, an indirect call, and frame-relative stores in every frame. */
static void micro_calls(void) {
    Asm a = {.n = 0};
    ins(&a, 0xb7, 6, 0, 0, 77);         /* 0: r6 = 77 */
    ins(&a, 0x7b, 10, 2, -16, 0);       /* 1: [r10-16] = r2 */
    ins(&a, 0x85, 0, 1, 0, 5);          /* 2: call 8 (rec) */
    ins(&a, 0x79, 4, 10, -16, 0);       /* 3: r4 = [r10-16] */
    ins(&a, 0x0f, 0, 4, 0, 0);          /* 4: r0 += r4 */
    ins(&a, 0x0f, 0, 6, 0, 0);          /* 5: r0 += r6 */
    ins(&a, 0x8d, 3, 0, 0, 0);          /* 6: callx r3 (v3: register in dst) */
    ins(&a, 0x95, 0, 0, 0, 0);          /* 7: exit */
    ins(&a, 0xbf, 6, 2, 0, 0);          /* 8: rec: r6 = r2 */
    ins(&a, 0x7b, 10, 6, -8, 0);        /* 9: [r10-8] = r6 */
    ins(&a, 0x15, 2, 0, 3, 0);          /* 10: if r2 == 0 goto 14 */
    ins(&a, 0x17, 2, 0, 0, 1);          /* 11: r2 -= 1 */
    ins(&a, 0x85, 0, 1, 0, -5);         /* 12: call 8 */
    ins(&a, 0x0f, 0, 6, 0, 0);          /* 13: r0 += r6 */
    ins(&a, 0x79, 4, 10, -8, 0);        /* 14: r4 = [r10-8] */
    ins(&a, 0x0f, 0, 4, 0, 0);          /* 15: r0 += r4 */
    ins(&a, 0x95, 0, 0, 0, 0);          /* 16: return */
    ins(&a, 0x07, 0, 0, 0, 1000);       /* 17: leaf: r0 += 1000 */
    ins(&a, 0x95, 0, 0, 0, 0);          /* 18: return */
    Lanes l;
    lanes_init(&l, 8, 4096, 1 << 20, 4096);
    const uint64_t depth[8] = {0, 1, 2, 5, 17, 61, 62, 200};
    for (unsigned i = 0; i < 8; i++) {
        l.ctx[i].regs[2] = depth[i];
        l.ctx[i].regs[3] = 17 * 8;      /* v3 text is at 0 */
    }
    l.ctx[4].regs[3] = 18 * 8;          /* enters at the callee's last instruction */
    l.ctx[5].regs[3] = 15 * 8;          /* enters in the middle of a block */
    l.ctx[6].regs[3] = 4096 * 8;        /* outside the text */
    micro_run("v3 recursion, callx, depth limit", &a, 3, NULL, &l);
    lanes_free(&l);
}

/* Syscalls that read and write guest memory the arena has cached, between frame-relative and
 * pointer accesses to the same bytes. */
static void micro_syscalls(uint32_t ver) {
    Asm a = {.n = 0};
    lddw(&a, 6, 0x300000000ULL + 256);                  /* r6 = heap pointer */
    ins(&a, 0x7b, 10, 2, -32, 0);                       /* [r10-32] = r2 */
    ins(&a, 0x7b, 10, 3, -24, 0);                       /* [r10-24] = r3 */
    ins(&a, 0x7b, 6, 2, 0, 0);                          /* [r6] = r2 */
    ins(&a, 0xbf, 1, 6, 0, 0);                          /* r1 = dst = heap */
    ins(&a, 0xbf, 2, 10, 0, 0);
    ins(&a, 0x07, 2, 0, 0, -32);                        /* r2 = src = r10-32 */
    ins(&a, 0xb7, 3, 0, 0, 16);
    ins(&a, 0x85, 0, 0, 0, (int32_t)HASH_SOL_MEMCPY);   /* memcpy(heap, stack, 16) */
    ins(&a, 0x79, 7, 6, 8, 0);                          /* r7 = [r6+8] (written by the host) */
    ins(&a, 0xbf, 1, 10, 0, 0);
    ins(&a, 0x07, 1, 0, 0, -32);
    ins(&a, 0xb7, 2, 0, 0, 0xAB);
    ins(&a, 0xb7, 3, 0, 0, 12);
    ins(&a, 0x85, 0, 0, 0, (int32_t)HASH_SOL_MEMSET);   /* memset(r10-32, 0xAB, 12) */
    ins(&a, 0x79, 8, 10, -32, 0);                       /* r8 = [r10-32] (written by the host) */
    ins(&a, 0x79, 9, 10, -24, 0);
    ins(&a, 0xbf, 0, 7, 0, 0);
    ins(&a, 0xaf, 0, 8, 0, 0);
    ins(&a, 0xaf, 0, 9, 0, 0);
    ins(&a, 0x85, 0, 0, 0, 0x12345678);                 /* unknown syscall: the host aborts */
    ins(&a, 0x95, 0, 0, 0, 0);
    Lanes l;
    lanes_init(&l, 8, 4096, 262144, 4096);
    for (unsigned i = 0; i < 8; i++) {
        l.ctx[i].regs[2] = 0x0101010101010101ULL * (i + 1);
        l.ctx[i].regs[3] = 0xA5A5A5A500000000ULL + i;
    }
    l.ctx[3].cu = 15;     /* runs out inside the first syscall's charge */
    l.ctx[6].cu = 9;
    char what[64];
    snprintf(what, sizeof what, "v%u syscalls over cached memory", ver);
    micro_run(what, &a, ver, NULL, &l);
    lanes_free(&l);
}

/* A store into a copy-on-write external region (the host remaps on the first store) from some
 * lanes, with the others reading the same address. */
static void micro_cow(void) {
    Asm a = {.n = 0};
    ins(&a, 0x79, 0, 4, 0, 0);          /* r0 = [r4] */
    ins(&a, 0x15, 1, 0, 2, 0);          /* if r1 == 0 skip the store */
    ins(&a, 0x7b, 4, 2, 0, 0);          /* [r4] = r2 */
    ins(&a, 0x7b, 4, 2, 72, 0);         /* [r4+72] = r2 */
    ins(&a, 0x79, 5, 4, 0, 0);          /* r5 = [r4] */
    ins(&a, 0x0f, 0, 5, 0, 0);
    ins(&a, 0x79, 5, 4, 72, 0);
    ins(&a, 0x0f, 0, 5, 0, 0);
    ins(&a, 0x95, 0, 0, 0, 0);
    const uint64_t len = 1ULL << 20;
    uint8_t *shared = (uint8_t *)malloc((size_t)len);
    for (uint64_t k = 0; k < len; k++) shared[k] = (uint8_t)(k * 131 + 7);
    Lanes l;
    lanes_init(&l, 8, 0, 262144, 4096);
    for (unsigned i = 0; i < 8; i++) {
        TrjittNativeCtx *c = &l.ctx[i];
        TestHostEnv *e = &l.env[i];
        c->input_ptr = c->input_wptr = NULL;
        c->input_len = c->input_wlen = 0;
        e->immutable_10mb = shared;
        e->immutable_len = len;
        e->regions[0] = (TrjittExtRegion){.vm_addr = 0x400000000ULL, .len = len,
                                          .host_ptr = shared, .flags = TRJITT_EXT_REGION_COW};
        e->region_cnt = 1;
        c->ext_regions_ptr = e->regions;
        c->ext_regions_count = 1;
        c->regs[1] = i & 1;
        c->regs[2] = 0xC0FFEE0000ULL + i;
        c->regs[4] = 0x400000000ULL + 4096 + 512 * (i / 2);
    }
    /* The contexts' region tables live in the environments: clone rebases `user_data` only. */
    Progs p;
    unsigned bad = 1;
    if (progs_from_code(a.code, 8 * a.n, 3, NULL, 0, &p)) {
        Lanes ref, got;
        lanes_clone(&ref, &l);
        lanes_clone(&got, &l);
        for (unsigned i = 0; i < 8; i++) {
            ref.ctx[i].ext_regions_ptr = ref.env[i].regions;
            got.ctx[i].ext_regions_ptr = got.env[i].regions;
            ref_exec(&p, &ref.ctx[i]);
        }
        TrjittNativeCtx *ptrs[8];
        for (unsigned i = 0; i < 8; i++) ptrs[i] = &got.ctx[i];
        TrjittSimd8Stats st;
        int64_t rc = trjitt_host_exec_simd8(p.s8, ptrs, 8, &st);
        bad = lanes_diff("cow", "scalar", &ref, &got, 1) + (rc != 0) + (st.stranded_lanes != 0);
        unsigned faults = 0, line_diff = 0;
        for (unsigned i = 0; i < 8; i++) {
            faults += (ref.env[i].cow_faults != got.env[i].cow_faults);
            line_diff += memcmp(ref.env[i].cow_line, got.env[i].cow_line, 64) != 0;
        }
        bad += faults + line_diff;
        g_cases++;
        if (bad) g_failures++;
        lanes_free(&ref);
        lanes_free(&got);
        progs_free(&p);
    }
    unsigned untouched = 1;
    for (uint64_t k = 0; k < len; k++) untouched &= (shared[k] == (uint8_t)(k * 131 + 7));
    if (!untouched) { bad++; g_failures++; }
    printf("  [%s] v3 copy-on-write external region          %s; shared image %s\n",
           bad ? "FAIL" : "ok", bad ? "lanes differ" : "8/8 lanes identical to scalar",
           untouched ? "untouched" : "MODIFIED");
    lanes_free(&l);
    free(shared);
}

/* ---------------------------------------------------------------------------------------- */
/* 3. Random programs                                                                        */
/* ---------------------------------------------------------------------------------------- */

static uint64_t g_rng = 0x9E3779B97F4A7C15ULL;
static uint64_t rnd(void) {
    g_rng ^= g_rng << 13;
    g_rng ^= g_rng >> 7;
    g_rng ^= g_rng << 17;
    return g_rng;
}
static unsigned rn(unsigned n) { return (unsigned)(rnd() % n); }

static uint64_t rnd_value(void) {
    switch (rn(8)) {
        case 0: return EDGE[rn(8)];
        case 1: return rn(64);
        case 2: return 0x200000000ULL + 4096 - 8 * rn(64);
        case 3: return 0x300000000ULL + rn(4096);
        case 4: return 0x400000000ULL + rn(2048);
        case 5: return (uint64_t)(int64_t)(int32_t)rnd();
        default: return rnd();
    }
}

/* One random program: `len` instructions, branch and call targets resolved to instruction
 * starts afterwards. Register 10 is never a destination; immediate divisors are non-zero and
 * immediate shift counts in range, as the verifier requires. */
static size_t fuzz_program(Asm *a, uint32_t ver, unsigned len) {
    static const uint8_t alu[] = {0x00, 0x10, 0x20, 0x30, 0x40, 0x50, 0x60, 0x70, 0x90, 0xa0, 0xb0, 0xc0};
    static const uint8_t jcc[] = {0x10, 0x20, 0x30, 0x40, 0x50, 0x60, 0x70, 0xa0, 0xb0, 0xc0, 0xd0};
    static const uint8_t ldx[4] = {0x71, 0x69, 0x61, 0x79}, stx[4] = {0x73, 0x6b, 0x63, 0x7b};
    static const uint8_t sti[4] = {0x72, 0x6a, 0x62, 0x7a};
    static const uint32_t sys[] = {HASH_SOL_MEMCPY, HASH_SOL_MEMSET, HASH_SOL_MEMCMP, HASH_SOL_LOG_64,
                                   HASH_SOL_ALLOC_FREE, HASH_SOL_GET_CLOCK, 0xDEADBEEFU};
    size_t start[160];      /* slot of each instruction */
    int target[160];        /* instruction index a branch or call refers to, or -1 */
    a->n = 0;
    for (unsigned i = 0; i < len; i++) {
        start[i] = a->n;
        target[i] = -1;
        unsigned dst = rn(10), src = rn(11), k = rn(100);
        if (k < 46) {
            uint8_t op = alu[rn(sizeof alu)];
            int w64 = rn(2);
            uint8_t cls = w64 ? 0x07 : 0x04;
            if (rn(2)) {
                ins(a, (uint8_t)(op | cls | 0x08), dst, src, 0, 0);
            } else {
                int32_t imm = (int32_t)rnd_value();
                if (op == 0x30 || op == 0x90) { if (imm == 0) imm = 3; }
                if (op == 0x60 || op == 0x70 || op == 0xc0) imm = (int32_t)rn(w64 ? 64 : 32);
                ins(a, (uint8_t)(op | cls), dst, 0, 0, imm);
            }
        } else if (k < 50) {
            ins(a, (uint8_t)(0x80 | (rn(2) ? 0x07 : 0x04)), dst, 0, 0, 0);
        } else if (k < 53) {
            ins(a, rn(2) ? 0xdc : 0xd4, dst, 0, 0, 16 << rn(3));
        } else if (k < 57) {
            lddw(a, dst, rnd_value());
        } else if (k < 76) {
            int w = (int)rn(4);
            unsigned base = rn(3) ? 10 : rn(10);
            int off = base == 10 ? -(int)rn(72) - 1 : (int)rn(40) - 4;
            unsigned kind = rn(3);
            if (kind == 0) ins(a, ldx[w], dst, base, off, 0);
            else if (kind == 1) ins(a, stx[w], base, src, off, 0);
            else ins(a, sti[w], base, 0, off, (int32_t)rnd());
        } else if (k < 90) {
            uint8_t c = (uint8_t)(jcc[rn(sizeof jcc)] | ((ver == 3 && rn(4) == 0) ? 0x06 : 0x05));
            if (rn(2)) ins(a, (uint8_t)(c | 0x08), dst, src, 0, 0);
            else ins(a, c, dst, 0, 0, (int32_t)rnd_value());
            target[i] = (int)rn(len);
        } else if (k < 92) {
            ins(a, 0x05, 0, 0, 0, 0);
            target[i] = (int)rn(len);
        } else if (k < 95) {
            ins(a, 0x85, 0, 1, 0, 0);
            target[i] = (int)rn(len);
        } else if (k < 98) {
            ins(a, 0x85, 0, 0, 0, (int32_t)sys[rn(sizeof sys / sizeof sys[0])]);
        } else {
            ins(a, 0x95, 0, 0, 0, 0);
        }
    }
    ins(a, 0x95, 0, 0, 0, 0);
    for (unsigned i = 0; i < len; i++) {
        if (target[i] < 0) continue;
        uint8_t *p = a->code + 8 * start[i];
        int rel = (int)start[target[i]] - (int)start[i] - 1;
        if (p[0] == 0x85) wr_u32(p + 4, (uint32_t)rel);
        else wr_u16(p + 2, (uint16_t)(int16_t)rel);
    }
    return a->n;
}

static void fuzz(uint32_t ver, unsigned programs) {
    unsigned compiled = 0, bad_programs = 0, with_sem = 0;
    uint64_t exits[8] = {0}, lanes_run = 0;
    const char *only = getenv("S8_FUZZ_ONLY");    /* "<version>:<program index>" */
    unsigned only_ver = 0, only_idx = 0;
    int have_only = only && sscanf(only, "%u:%u", &only_ver, &only_idx) == 2;
    for (unsigned it = 0; it < programs; it++) {
        Asm a;
        fuzz_program(&a, ver, 4 + rn(60));
        g_fuzz_ver = ver;
        g_fuzz_index = it;
        Lanes l;
        lanes_init(&l, 8, 4096, 262144, 4096);
        for (unsigned i = 0; i < 8; i++) {
            /* lanes 0..3 usually share a state so that blocks run with several lanes */
            unsigned share = (i < 4 && rn(3)) ? 1 : 0;
            if (share && i > 0) {
                memcpy(l.ctx[i].regs, l.ctx[0].regs, sizeof l.ctx[0].regs);
                memcpy(l.in[i], l.in[0], 4096);
            } else {
                for (int r = 0; r < 10; r++) l.ctx[i].regs[r] = rnd_value();
                for (size_t k = 0; k < 4096; k += 8) wr_u64(l.in[i] + k, rnd());
            }
            if (rn(4) == 0) l.ctx[i].regs[rn(10)] = rnd_value();
            l.ctx[i].cu = rn(5) == 0 ? (int64_t)rn(12) : (int64_t)rn(400);
        }
        if (have_only && (only_ver != ver || only_idx != it)) {
            lanes_free(&l);
            continue;
        }
        Progs p;
        unsigned before = g_failures;
        /* The semantics host aborts syscalls, and for v0..v2 resolves every `call` through the
         * (empty) registries: use it for programs without them. */
        int has_syscall = 0;
        for (size_t k = 0; k < a.n; k++) {
            has_syscall |= (a.code[8 * k] == 0x85 && (ver != 3 || (a.code[8 * k + 1] >> 4) == 0));
        }
        if (!progs_from_code(a.code, 8 * a.n, ver, NULL, !has_syscall, &p)) {
            bad_programs += (g_failures != before);
            lanes_free(&l);
            continue;
        }
        with_sem += !has_syscall;
        compiled++;
        if (have_only) {
            FILE *df = fopen("simd8_fuzz_program.bin", "wb");
            if (df) { fwrite(a.code, 8, a.n, df); fclose(df); }
            for (unsigned i = 0; i < 8; i++) {
                fprintf(stderr, "  lane %u cu=%" PRId64 " regs:", i, l.ctx[i].cu);
                for (int r = 0; r < 11; r++) fprintf(stderr, " %" PRIx64, l.ctx[i].regs[r]);
                fprintf(stderr, "\n");
            }
        }
        Lanes ref;
        unsigned bad = run_case("fuzz", &p, &l, &ref);
        if (bad) {
            bad_programs++;
            if (bad_programs <= 3) fprintf(stderr, "  fuzz v%u program %u (%zu slots) differs\n", ver, it, a.n);
        }
        for (unsigned i = 0; i < 8; i++) exits[ref.ctx[i].exit_code & 7]++;
        lanes_run += 8;
        lanes_free(&ref);
        lanes_free(&l);
        progs_free(&p);
    }
    printf("  [%s] v%u random programs: %u/%u accepted by the compilers (%u also checked against the "
           "formal semantics), %u differ; %" PRIu64 " lane runs: ok %" PRIu64 ", ooc %" PRIu64 ", div %" PRIu64 ", av %" PRIu64
           ", depth %" PRIu64 ", call %" PRIu64 ", overrun %" PRIu64 ", syscall %" PRIu64 "\n",
           bad_programs ? "FAIL" : "ok", ver, compiled, programs, with_sem, bad_programs, lanes_run,
           exits[0], exits[1], exits[2], exits[3], exits[4], exits[5], exits[6], exits[7]);
}
#endif /* !S8_IMAGE_DIR */

static void on_alarm(int sig) {
    (void)sig;
    static const char msg[] = "simd8_conformance: an 8-lane execution did not finish in 60 s\n";
    if (write(2, msg, sizeof msg - 1) < 0) _exit(3);
    fprintf(stderr, "  case: %s (fuzz v%u program %u)\n", g_what, g_fuzz_ver, g_fuzz_index);
    _exit(3);
}

int main(int argc, char **argv) {
    signal(SIGALRM, on_alarm);
    unsigned fuzz_programs = argc > 1 ? (unsigned)strtoul(argv[1], NULL, 10) : 2000;
#ifndef S8_IMAGE_DIR
    if (argc > 2) g_rng = strtoull(argv[2], NULL, 0) | 1;
#endif
    if (!trjitt_host_simd8_available()) {
        printf("simd8_conformance: this CPU lacks AVX-512 F/DQ/BW/VL; nothing run\n");
        return 77;
    }
    printf("simd8_conformance: native 8-lane AVX-512 backend vs scalar trjitt\n");
    token_case("corpus/mainnet/spl_token.so", "spl_token", 0);
    token_case("corpus/mainnet/spl_token_2022.so", "spl_token_2022", 1);
    anchor_case("corpus/mainnet/orca_whirlpool.so", "orca_whirlpool");
    anchor_case("corpus/mainnet/meteora_dlmm.so", "meteora_dlmm");
    anchor_case("corpus/mainnet/jupiter_v6.so", "jupiter_v6");
    anchor_case("corpus/mainnet/raydium_cpmm.so", "raydium_cpmm");
#ifndef S8_IMAGE_DIR
    for (uint32_t ver = 0; ver <= 3; ver += 3) {
        micro_alu(ver);
        micro_div(ver);
        micro_branches(ver);
        micro_loops_and_cu(ver);
        micro_memory(ver, 0);
        micro_syscalls(ver);
    }
    micro_memory(0, 1);
    micro_calls();
    micro_cow();
    fuzz(0, fuzz_programs);
    fuzz(3, fuzz_programs);
#else
    (void)fuzz_programs;
#endif
    printf("simd8_conformance: %u cases, %u failed; runtime steps %" PRIu64 ", control calls %" PRIu64
           ", scalar lane-instructions %" PRIu64 ", tile fills %" PRIu64 ", host callbacks %" PRIu64 "\n",
           g_cases, g_failures, g_total.runtime_steps, g_total.runtime_terms, g_total.scalar_insns,
           g_total.tile_fills, g_total.host_callbacks);
    return g_failures ? 1 : 0;
}
