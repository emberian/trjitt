// SPDX-License-Identifier: Apache-2.0
// The activation gate must fail if every call falls back. Test the actual stack
// word left by the stub as well as the guest state and both stack bounds.
#define main diff_fuzz_main
#define WRAPPER_DEPTH 64
#include "diff_fuzz_gate.c"
#undef main
#include "div_bodies.h"

typedef unsigned __int128 Wide;
#define HIGH ((Wide)1 << 127)
#define WORD ((Wide)1 << 64)
#define MAX128 (~(Wide)0)
#define LENGTH(a) (sizeof(a) / sizeof((a)[0]))

static const struct {
    const char *name;
    Wide n, d;
} edges[] = {
    {"small", 3, 7}, {"equal", 7, 7}, {"prologue", 13, 7}, {"double", 14, 7},
    {"div", UINT64_MAX, 3}, {"unit", UINT64_MAX, 1}, {"zero-n", 0, 3},
    {"zero-d", 7, 0}, {"zero-zero", 0, 0}, {"high-zero-d", HIGH + 5, 0},
    {"wide", WORD * 0x1234567 + 0x9e3779b97f4a7c15ULL, 0xfedcba9876543210ULL},
    {"shift32-", WORD + 1, (WORD >> 31) - 1}, {"shift32", WORD + 1, WORD >> 31},
    {"norm-", HIGH - 1, UINT64_MAX}, {"norm", HIGH, UINT64_MAX}, {"norm+", HIGH + 1, 3},
    {"two-small", HIGH - 1, HIGH}, {"two-equal", HIGH, HIGH}, {"two-prologue", MAX128, HIGH},
    {"two-double", HIGH, HIGH / 2}, {"two-large", MAX128, WORD + 1}, {"max", MAX128, MAX128},
};
static const struct { const uint64_t *words; size_t len; int reg; } bodies[] = {
    {DIV_PAIR, LENGTH(DIV_PAIR), 0}, {DIV_CROSS, LENGTH(DIV_CROSS), 0},
    {DIV_COMPACT, LENGTH(DIV_COMPACT), 0}, {DIV_BOTTOM, LENGTH(DIV_BOTTOM), 1},
    {NULL, 0, 0}, {NULL, 0, 0}, // one-frame leaves with two different zero policies
};

static uint64_t seed = UINT64_C(0x602df31e179abc05);
static uint64_t word(void) {
    seed ^= seed << 13;
    seed ^= seed >> 7;
    seed ^= seed << 17;
    return seed;
}

static WrapperGateWorld ref, got;
static uint64_t checked, exhausted, tracked, probed, zero_div[2], marks[2][4], dirt[5];
static uint8_t *js;
static uint64_t wrong_path;
static unsigned expected_depth(unsigned b, Wide n, Wide d) {
    if (!n || !d || d >= WORD) return 0;
    if (n < WORD) {
        if (d <= n && n < 2 * d) return 0;
        return bodies[b].words ? 2 : 1;
    }
    // COMPACT needs a fourth guest frame. The other wide walks test
    // the normalized divisor and fall back when the estimate overshoots.
    if (b == 2 || n >= HIGH) return 0;
    unsigned shift = 64 - __builtin_clzll((uint64_t)(n >> 64));
    Wide y = d >> shift;
    if (y < ((Wide)1 << 32)) return 0;
    return ((n >> shift) / y) * d > n ? 0 : 3;
}

static void init_case(WrapperGateWorld *w, unsigned ver, int64_t cu, const uint64_t args[10]) {
    init_wrapper_gate_world(w, ver, cu, 0);
    memcpy(w->hctx.native.regs, args, sizeof(uint64_t) * 10);
}

// Exactly one external call to the stub, with no intervening host callback.
// At entry rsp is 272 bytes below top, and the shared call pushes another 8.
// Ordinary calls save a context pointer here, never the stub's own rsp.
static int marker(TrjittHostProgram *p, unsigned ver, const uint64_t args[10], int mode, unsigned expected) {
    trjitt_fn_t fn = trjitt_host_fn_ptr(p);
    if (!fn) return 0;
    uint8_t *top = js + DIV_PROBE_JSTACK_SZ;
    init_case(&got, ver, 5000, args);
    div_probe_on_stack(fn, &got.hctx.native, top);
    unsigned marked = 0;
    for (int k = 1; k <= 3; k++) {
        uint64_t v;
        memcpy(&v, top - DIV_PROBE_FRAME_BASE - k * DIV_PROBE_FRAME_SZ, sizeof v);
        if (v == (uintptr_t)(top - 280)) marked = k;
    }
    memset(top - DIV_PROBE_WINDOW, 0, DIV_PROBE_WINDOW);
    if (compare_wrapper_worlds(&ref, &got) != DIFF_NONE) return 0;
    size_t dirty = div_dirty_end(got.stack, sizeof got.stack);
    unsigned depth = dirty ? (unsigned)((dirty - 1) / FRAME_SIZE) : 0;
    if (depth < LENGTH(dirt)) dirt[depth]++;
    if (marked && depth > (unsigned)marked) return 0;
    if (expected != marked) {
        if (wrong_path < 8) fprintf(stderr, "div_live %s expected mark %u, found %u\n",
                                    ALL_MODES[mode].name, expected, marked);
        wrong_path++;
    }
    marks[mode - 1][marked]++;
    return 1;
}

static int exercise(unsigned b, TrjittHostProgram **prog, Wide n, Wide d, int sweep, const char *name) {
    const unsigned ver = bodies[b].reg ? 3 : 0;
    uint64_t args[10];
    for (int r = 0; r < 10; r++) args[r] = word();
    uint64_t *a = args + (bodies[b].reg ? 1 : 2);
    a[0] = (uint64_t)n; a[1] = (uint64_t)(n >> 64);
    a[2] = (uint64_t)d; a[3] = (uint64_t)(d >> 64);
    int64_t last = 0, cu = 5000;
    int m = 0;
    for (;;) {
        init_case(&ref, ver, cu, args);
        m = 0;
        if (!exec_checked(prog[0], &ref.hctx.native, NULL)) goto fail;
        uint32_t exit_code = ref.hctx.native.exit_code;
        if (cu == 5000) {
            // Measure the charge independently per path. A leaf's guard can
            // require more than its actual charge, so also test well-funded.
            if (exit_code == TRJITT_HOST_EXIT_OOC || ref.hctx.native.cu < 0 || ref.hctx.native.cu > cu) goto fail;
            last = cu - ref.hctx.native.cu + 1;
            if (last >= 5000) goto fail;
            if (!d) zero_div[exit_code == TRJITT_HOST_EXIT_OK]++;
            if (d && exit_code != TRJITT_HOST_EXIT_OK) goto fail;
            if (!bodies[b].words) {
                if (exit_code != (!d && b == 5 ? TRJITT_HOST_EXIT_DIV_ZERO : TRJITT_HOST_EXIT_OK)) goto fail;
                if (exit_code == TRJITT_HOST_EXIT_OK && ref.hctx.native.regs[0] != (d ? (uint64_t)(n / d) : 0)) goto fail;
            }
        }
        for (m = 1; m <= 2; m++) {
            init_case(&got, ver, cu, args);
            if (!exec_checked(prog[m], &got.hctx.native, NULL) || compare_wrapper_worlds(&ref, &got) != DIFF_NONE) goto fail;
            checked++;
            exhausted += exit_code == TRJITT_HOST_EXIT_OOC;
            if (cu == 5000 && !marker(prog[m], ver, args, m, expected_depth(b, n, d))) goto fail;
            // Even if OOC makes guest memory unobservable, it still has to
            // be cleared for the next invocation on this same scratch stack.
            if (sweep || cu == 5000) {
                if (div_check_stack_tracking(prog[m], &ref, ver, cu, args, js, &tracked, &probed)) goto fail;
            }
        }
        if (cu == 5000) {
            if (!sweep) break;
            printf("body=%u %s exit=%u max_cu=%" PRId64 "\n", b, name, exit_code, last);
            cu = 0;
        } else if (++cu > last) break;
    }
    return 1;
fail:
    fprintf(stderr, "div_live body=%u %s mode=%d cu=%" PRId64 " n=%016" PRIx64 ":%016" PRIx64
            " d=%016" PRIx64 ":%016" PRIx64 " exit=%u/%u left=%" PRId64 "/%" PRId64 "\n",
            b, name, m, cu, a[1], a[0], a[3], a[2], ref.hctx.native.exit_code, got.hctx.native.exit_code,
            ref.hctx.native.cu, got.hctx.native.cu);
    return 0;
}

static int run_helper(unsigned b) {
    FuzzProg p = { .max_depth = 64, .sbpf_ver = bodies[b].reg ? 3U : 0U, .text_vaddr = MM_RODATA_LEGACY };
    if (!bodies[b].reg) {
        emit_raw(&p, 0xbf, 1, 10, 0, 0);
        emit_raw(&p, 0x07, 1, 0, 0, -16);
    }
    emit_raw(&p, 0x85, 0, 1, 0, 11);
    // All ten registers become observable without disturbing the result.
    for (int r = 0; r < 10; r++) emit_raw(&p, 0x7b, 10, r, -128 - 8 * r, 0);
    emit_raw(&p, 0x95, 0, 0, 0, 0);
    if (p.n_slots + bodies[b].len > MAX_SLOTS) return 0;
    if (bodies[b].words) {
        memcpy(p.code + 8 * p.n_slots, bodies[b].words, bodies[b].len * 8);
        p.n_slots += bodies[b].len;
    } else {
        // The planner needs a real one-frame walk costing >= 40 CU.
        // Distinct stores also make the exact caller/callee boundary visible.
        emit_raw(&p, 0xbf, 6, 1, 0, 0);
        emit_raw(&p, 0xbf, 1, 10, 0, 0);
        // As in the real wrappers, keep the frame-relative pointer live.
        // Otherwise Full optimizes the prefix away and takes an ordinary call.
        emit_raw(&p, 0x07, 1, 0, 0, -16);
        for (int i = 1; i <= 40; i++) emit_raw(&p, 0x7b, 10, 2, -16 * i, 0);
        emit_raw(&p, 0x7b, 10, 1, -8, 0);
        emit_raw(&p, 0xbf, 1, 6, 0, 0);
        emit_raw(&p, 0xb7, 0, 0, 0, 0);
        if (b == 4) emit_raw(&p, 0x15, 4, 0, 3, 0); // zero denominator returns zero
        emit_raw(&p, 0xad, 2, 4, 2, 0);             // n < d
        emit_raw(&p, 0xbf, 0, 2, 0, 0);
        emit_raw(&p, 0x3f, 0, 4, 0, 0);             // div64 r0,r4
        emit_raw(&p, 0x95, 0, 0, 0, 0);
    }
    TrjittHostProgram *prog[3] = {0};
    int ok = 0;
    for (int m = 0; m < 3; m++) {
        TrjittHostConfig cfg = { .text_vaddr = p.text_vaddr, .max_call_depth = 64,
            .stack_frame_size = FRAME_SIZE, .flags = ALL_MODES[m].flag };
        if (trjitt_host_compile_with_config(p.code, 8ULL * p.n_slots, 0, p.sbpf_ver, &cfg, &prog[m]) || !prog[m]) goto out;
    }
    for (unsigned i = 0; i < (bodies[b].words ? LENGTH(edges) : 9); i++)
        if (!exercise(b, prog, edges[i].n, edges[i].d, 1, edges[i].name)) goto out;
    for (unsigned i = 0; bodies[b].words && i < 512; i++) {
        Wide n = word(), d = word();
        n |= (Wide)word() << 64;
        if (i % 2) d |= (Wide)word() << 64;
        if (i % 4 >= 2) {
            d = ((Wide)1 << (i % 128)) + (int)(i % 3) - 1;
            n = (i % 8 >= 4 ? 2 * d : d) + (int)(i % 5) - 2;
        }
        if (!exercise(b, prog, n, d, 0, "random")) goto out;
    }
    ok = 1;
out:
    for (int m = 0; m < 3; m++) if (prog[m]) trjitt_host_free(prog[m]);
    return ok;
}

int main(void) {
    js = div_probe_jstack_map();
    if (!js) return 2;
    int ok = 1;
    for (unsigned b = 0; b < LENGTH(bodies) && ok; b++) ok = run_helper(b);
    div_probe_jstack_free(js);
    printf("div_live checked=%lu OOC=%lu tracked=%lu probed=%lu zero-d fault/ok=%lu/%lu dirty 1/2/3=%lu/%lu/%lu\n",
           checked, exhausted, tracked, probed, zero_div[0], zero_div[1], dirt[1], dirt[2], dirt[3]);
    for (int m = 0; m < 2; m++) {
        const uint64_t *k = marks[m];
        printf("%s ordinary/marks 1/2/3=%lu/%lu/%lu/%lu\n", ALL_MODES[m + 1].name, k[0], k[1], k[2], k[3]);
        if (!k[0] || !k[1] || !k[2] || !k[3]) ok = 0;
    }
    printf("div_live wrong_path=%lu\n", wrong_path);
    return ok && !wrong_path && zero_div[0] && zero_div[1] && checked && exhausted && tracked == checked && probed == checked && dirt[1] && dirt[2] && dirt[3] ? 0 : 1;
}
