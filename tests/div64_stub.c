// SPDX-License-Identifier: Apache-2.0
// The shared x86-64 stub for 128-bit division against the formal semantics: four real helpers, both presets,
// operands on every side of the stub's guards, budgets around every charge, and depths 60 to 63.
#define main diff_fuzz_main
#define WRAPPER_DEPTH 64
#include "diff_fuzz_gate.c"
#undef main
#include "div_bodies.h"

static uint64_t rng = UINT64_C(9987348923345);
static uint64_t next_word(void) {
    rng ^= rng << 13; rng ^= rng >> 7;
    return rng ^= rng << 17;
}
static uint64_t bits(void) { return next_word() >> (next_word() & 63); }

static const struct { const uint64_t *code; uint32_t len; int reg; } BODY[4] = {
    {DIV_PAIR, sizeof(DIV_PAIR) / 8, 0}, {DIV_CROSS, sizeof(DIV_CROSS) / 8, 0},
    {DIV_COMPACT, sizeof(DIV_COMPACT) / 8, 0}, {DIV_BOTTOM, sizeof(DIV_BOTTOM) / 8, 1},
};

// n, d, and the two upper words
static void operands(uint64_t *a, unsigned k) {
    uint64_t d = bits(), n = bits();
    a[1] = a[3] = 0;
    switch (k % 16) {
    case 0: break;
    case 1: n = d * 2; break;
    case 2: n = d * 2 - 1; break;
    case 3: n = d; break;
    case 4: n = d - 1; break;
    case 5: n = 0; break;
    case 6: d = 0; break;
    case 7: a[1] = 1; break;
    case 8: a[3] = 1; break;
    case 9: n = UINT64_MAX; break;
    case 10: d = 1; break;
    case 11: d = UINT64_C(1) << 63; n = UINT64_MAX; break;
    case 12: d = UINT64_C(1) << (next_word() & 63); n = d * 2; break;
    case 13: d = UINT64_C(1) << (next_word() & 63); n = d | 1; break;
    case 14: n = d * 2 + (next_word() & 1); break;
    case 15: a[1] = d ? d - 1 : 0; break;
    }
    a[0] = n; a[2] = d;
}

int main(void) {
    static WrapperGateWorld ref, got;
    uint8_t *jstack = div_probe_jstack_map();
    unsigned checked = 0, ok = 0, ooc = 0, depth_faults = 0;
    uint64_t tracked = 0, probed = 0;
    static const int depths[] = {0, 1, 58, 59, 60, 61, 62, 63};
    for (int b = 0; b < 4; b++) {
        const int reg = BODY[b].reg, ver = reg ? 3 : 0;
        for (unsigned z = 0; z < sizeof depths / sizeof *depths; z++) {
            const int depth = depths[z];
            for (int disp = 0; disp < (reg ? 1 : 3); disp++) {
                static FuzzProg p;
                memset(&p, 0, sizeof p);
                p.sbpf_ver = ver; p.max_depth = 64; p.text_vaddr = MM_RODATA_LEGACY;
                for (int j = 0; j < depth; j++) {
                    emit_raw(&p, 0x85, 0, 1, 0, 1);
                    emit_raw(&p, 0x95, 0, 0, 0, 0);
                }
                if (!reg) {
                    emit_raw(&p, 0xbf, 1, 10, 0, 0);
                    emit_raw(&p, 0x07, 1, 0, 0, (int[]){-16, -4096, -8}[disp]);
                }
                emit_raw(&p, 0x85, 0, 1, 0, 1);
                emit_raw(&p, 0x95, 0, 0, 0, 0);
                if (p.n_slots + BODY[b].len > sizeof(p.code) / 8) { fprintf(stderr, "no room\n"); div_probe_jstack_free(jstack); return 2; }
                memcpy(p.code + 8 * p.n_slots, BODY[b].code, 8 * BODY[b].len);
                p.n_slots += BODY[b].len;
                TrjittHostProgram *progs[3] = {0};
                for (int m = 0; m < 3; m++) {
                    TrjittHostConfig cfg = {.text_vaddr = p.text_vaddr, .max_call_depth = 64, .stack_frame_size = FRAME_SIZE, .flags = ALL_MODES[m].flag};
                    int rc = trjitt_host_compile_with_config(p.code, p.n_slots * 8ULL, 0, ver, &cfg, &progs[m]);
                    if (rc) { fprintf(stderr, "compile %d body=%d mode=%d\n", rc, b, m); div_probe_jstack_free(jstack); return 3; }
                }
                const int entry = depth + (reg ? 0 : 2) + 1;
                static const int left[] = {-1, 0, 1, 60, 113, 114, 115, 116, 120, 121, 122, 123, 148, 149, 150, 151,
                    186, 187, 188, 189, 190, 191, 200, 1200, 5000, 5000, 5000, 5000};
                const unsigned rounds = depth ? 16 : 64;
                unsigned tracked_here = 0;
                for (unsigned j = 0; j < rounds * (sizeof left / sizeof *left); j++) {
                    uint64_t args[10];
                    for (int y = 0; y < 10; y++) args[y] = next_word();
                    operands(args + (reg ? 1 : 2), j % rounds);
                    const int cu = entry + left[j / rounds];
                    init_wrapper_gate_world(&ref, ver, cu, 0);
                    memcpy(ref.hctx.native.regs, args, sizeof args);
                    int64_t rc = 0;
                    if (!exec_checked(progs[0], &ref.hctx.native, &rc)) { fprintf(stderr, "reference rc=%ld\n", (long)rc); div_probe_jstack_free(jstack); return 4; }
                    const int check_track = (left[j / rounds] == 5000 && tracked_here < 16);
                    for (int m = 1; m < 3; m++) {
                        init_wrapper_gate_world(&got, ver, cu, 0);
                        memcpy(got.hctx.native.regs, args, sizeof args);
                        DiffKind dif = exec_checked(progs[m], &got.hctx.native, &rc) ? compare_wrapper_worlds(&ref, &got) : DIFF_HOST;
                        if (dif != DIFF_NONE) {
                            fprintf(stderr, "body=%d depth=%d disp=%d mode=%d left=%d case=%u diff=%x exit=%u/%u cu=%ld/%ld n=%lx d=%lx\n", b, depth, disp, m,
                                left[j / rounds], j % rounds, dif, ref.hctx.native.exit_code, got.hctx.native.exit_code, (long)ref.hctx.native.cu,
                                (long)got.hctx.native.cu, (unsigned long)args[reg ? 1 : 2], (unsigned long)args[reg ? 3 : 4]);
                            div_probe_jstack_free(jstack);
                            return 5;
                        }
                        if (check_track) {
                            int trc = div_check_stack_tracking(progs[m], &ref, ver, cu, args, jstack, &tracked, &probed);
                            if (trc) {
                                fprintf(stderr, "div64_stub stack tracking failed rc=%d body=%d depth=%d disp=%d mode=%d case=%u n=%lx d=%lx\n",
                                    trc, b, depth, disp, m, j % rounds, (unsigned long)args[reg ? 1 : 2], (unsigned long)args[reg ? 3 : 4]);
                                div_probe_jstack_free(jstack);
                                return 7;
                            }
                        }
                        checked++;
                        ok += got.hctx.native.exit_code == TRJITT_HOST_EXIT_OK;
                        ooc += got.hctx.native.exit_code == TRJITT_HOST_EXIT_OOC;
                        depth_faults += got.hctx.native.exit_code == TRJITT_HOST_EXIT_CALL_DEPTH;
                    }
                    if (check_track) tracked_here++;
                }
                for (int m = 0; m < 3; m++) trjitt_host_free(progs[m]);
            }
        }
    }
    div_probe_jstack_free(jstack);
    printf("div64_stub: %u runs agree with the formal semantics (ok=%u ooc=%u depth=%u tracked=%lu probed=%lu)\n",
        checked, ok, ooc, depth_faults, (unsigned long)tracked, (unsigned long)probed);
    return ok && ooc && depth_faults ? 0 : 6;
}
