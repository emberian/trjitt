// SPDX-License-Identifier: Apache-2.0
// The x86-64 stub for a dividend of two words and a divisor of one, against the formal semantics: four real helpers, both presets.
// Behind the call the program stores r1 to r5, so a wrong volatile register shows. Every leaf of the stub must be reached,
// with operands on both sides of each of its tests and budgets around each charge. One process per helper.
#define main diff_fuzz_main
#define WRAPPER_DEPTH 64
#include "diff_fuzz_gate.c"
#undef main
#include <sys/wait.h>
#include <unistd.h>
#include "div_bodies.h"

typedef unsigned __int128 u128;
static uint64_t rng;
static uint64_t next_word(void) {
    rng ^= rng << 13; rng ^= rng >> 7;
    return rng ^= rng << 17;
}
static uint64_t bits(unsigned n) { return n ? next_word() >> (64 - n) : 0; }
static unsigned below(unsigned n) { return (unsigned)(next_word() % n); }

static const struct { const uint64_t *code; uint32_t len; int reg; } BODY[4] = {
    {DIV_PAIR, sizeof(DIV_PAIR) / 8, 0}, {DIV_CROSS, sizeof(DIV_CROSS) / 8, 0},
    {DIV_COMPACT, sizeof(DIV_COMPACT) / 8, 0}, {DIV_BOTTOM, sizeof(DIV_BOTTOM) / 8, 1},
};

// Which way the stub goes, computed here on its own: 0 to 3 a leaf (2 * borrow + carry), 4 the estimate is one too high, 5 not in the domain.
static int leaf_of(const uint64_t a[4]) {
    if (!a[1] || a[1] >> 63 || a[3]) return 5;
    unsigned s = 64 - __builtin_clzll(a[1]);
    uint64_t y = a[2] >> s;
    if (!(y >> 32)) return 5;
    uint64_t x = a[1] << (64 - s) | a[0] >> s, q = x / y, low = (uint32_t)a[2] * q;
    u128 p = (u128)q * a[2], n = (u128)a[1] << 64 | a[0];
    if (p > n) return 4;
    return 2 * ((uint64_t)n < (uint64_t)p) + ((uint64_t)p < low);
}

// n = a[1]:a[0], d = a[3]:a[2]
static void operands(uint64_t *a, unsigned k) {
    unsigned nb = 1 + below(31), db = nb + 33 + below(32 - nb);
    uint64_t d = bits(db) | UINT64_C(1) << (db - 1), n1 = bits(nb) | UINT64_C(1) << (nb - 1), n0 = next_word();
    uint64_t d1 = 0;
    u128 n;
    switch (k % 16) {
    case 0: case 1: break;
    case 2: case 3: case 4: case 5: // around a multiple of d
        n = (u128)(bits(32) | UINT64_C(1) << 31) * d;
        n += k % 16 == 2 ? 0 : k % 16 == 3 ? -(u128)1 : k % 16 == 4 ? next_word() % d : d - 1;
        n1 = (uint64_t)(n >> 64); n0 = (uint64_t)n; break;
    case 6: d |= 0xFFFFFFFF; n = (u128)(0xFFFFFFFF - below(4)) * d + next_word() % d; n1 = (uint64_t)(n >> 64); n0 = (uint64_t)n; break;
    case 7: { // the borrow with the carry is rare: look for it
        for (int i = 0; i < 4000; i++) {
            d = next_word() | UINT64_C(3) << 62;
            n = (u128)(bits(31) | 1 << 30) * d + next_word() % d;
            uint64_t t[4] = {(uint64_t)n, (uint64_t)(n >> 64), d, 0};
            n1 = t[1]; n0 = t[0];
            if (leaf_of(t) == 3) break;
        }
        break;
    }
    case 8: d = bits(33) | UINT64_C(1) << 32; n1 = 1 + below(2); break;                // Y next to 2^32
    case 9: { // db can be 64. Keep the actual power of two in the two-word divisor.
        u128 power = (u128)1 << db;
        d = (uint64_t)power;
        d1 = (uint64_t)(power >> 64);
        n0 = below(2) ? 0 : UINT64_MAX;
        break;
    }
    case 10: d = UINT64_MAX; n1 = (UINT64_C(1) << below(33)) - below(2); break;
    case 11: n1 = UINT64_C(1) << 63 | next_word(); d = next_word() | 1; break;           // too long for the stub
    case 12: n1 = next_word() >> 1; d = UINT64_MAX - below(1000); break;
    case 13: d1 = 1 + below(3); break;
    case 14: d = bits(below(33)) | 1; n1 = next_word() % d; break;
    case 15: n1 = 0; if (below(2)) d = bits(20) | 1; break;
    }
    a[0] = n0; a[1] = n1; a[2] = d; a[3] = d1;
}

static int run_body(int b, unsigned vectors) {
    static WrapperGateWorld ref, got;
    uint8_t *jstack = div_probe_jstack_map();
    const int reg = BODY[b].reg, ver = reg ? 3 : 0;
    unsigned checked = 0, ok = 0, ooc = 0, deep = 0, leaves[6] = {0}, tracked_leaves[6] = {0};
    uint64_t tracked = 0, probed = 0;
    rng = UINT64_C(0x9E3779B97F4A7C15) * (b + 1);
    static const int depths[] = {0, 1, 58, 59, 60, 61, 62, 63};
    for (unsigned z = 0; z < 8; z++) {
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
            emit_raw(&p, 0x85, 0, 1, 0, 6);
            for (int r = 1; r <= 5; r++) emit_raw(&p, 0x7b, 10, r, -200 - 8 * r, 0);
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
            const unsigned rounds = depth ? vectors / 40 : vectors / (reg ? 1 : 3);
            unsigned leaf_tracked_here[6] = {0};
            for (unsigned j = 0; j < rounds; j++) {
                uint64_t args[10], *a = args + (reg ? 1 : 2);
                for (int y = 0; y < 10; y++) args[y] = next_word();
                operands(a, j);
                const int lf = leaf_of(a);
                leaves[lf]++;
                // the charges of the four leaves are 294 to 372
                const unsigned way = below(8);
                const int left = way < 4 ? 5000 : way < 7 ? 290 + (int)below(90) : (int)below(300) - 1;
                init_wrapper_gate_world(&ref, ver, entry + left, 0);
                memcpy(ref.hctx.native.regs, args, sizeof args);
                int64_t rc = 0;
                if (!exec_checked(progs[0], &ref.hctx.native, &rc)) { fprintf(stderr, "reference rc=%ld\n", (long)rc); div_probe_jstack_free(jstack); return 4; }
                const int check_track = (left == 5000 && leaf_tracked_here[lf] < 4);
                for (int m = 1; m < 3; m++) {
                    init_wrapper_gate_world(&got, ver, entry + left, 0);
                    memcpy(got.hctx.native.regs, args, sizeof args);
                    DiffKind dif = exec_checked(progs[m], &got.hctx.native, &rc) ? compare_wrapper_worlds(&ref, &got) : DIFF_HOST;
                    if (dif != DIFF_NONE) {
                        fprintf(stderr, "body=%d depth=%d disp=%d mode=%d left=%d case=%u leaf=%d diff=%x exit=%u/%u cu=%ld/%ld n=%lx:%lx d=%lx:%lx\n", b, depth,
                            disp, m, left, j % 16, lf, dif, ref.hctx.native.exit_code, got.hctx.native.exit_code, (long)ref.hctx.native.cu,
                            (long)got.hctx.native.cu, a[1], a[0], a[3], a[2]);
                        div_probe_jstack_free(jstack);
                        return 5;
                    }
                    if (check_track) {
                        int trc = div_check_stack_tracking(progs[m], &ref, ver, entry + left, args, jstack, &tracked, &probed);
                        if (trc) {
                            fprintf(stderr, "wide_div_stub stack tracking failed rc=%d body=%d depth=%d disp=%d mode=%d leaf=%d n=%lx:%lx d=%lx:%lx\n",
                                trc, b, depth, disp, m, lf, a[1], a[0], a[3], a[2]);
                            div_probe_jstack_free(jstack);
                            return 7;
                        }
                    }
                    checked++;
                    ok += got.hctx.native.exit_code == TRJITT_HOST_EXIT_OK;
                    ooc += got.hctx.native.exit_code == TRJITT_HOST_EXIT_OOC;
                    deep += got.hctx.native.exit_code == TRJITT_HOST_EXIT_CALL_DEPTH;
                }
                if (check_track) {
                    leaf_tracked_here[lf]++;
                    tracked_leaves[lf]++;
                }
            }
            for (int m = 0; m < 3; m++) trjitt_host_free(progs[m]);
        }
    }
    div_probe_jstack_free(jstack);
    printf("wide_div_stub %d: %u runs agree (ok=%u ooc=%u depth=%u tracked=%lu probed=%lu), operands by leaf %u %u %u %u, estimate too high %u, outside %u\n",
        b, checked, ok, ooc, deep, (unsigned long)tracked, (unsigned long)probed,
        leaves[0], leaves[1], leaves[2], leaves[3], leaves[4], leaves[5]);
    for (int i = 0; i < 6; i++) if (!leaves[i] || !tracked_leaves[i]) { fprintf(stderr, "case %d never met (leaves=%u tracked=%u)\n", i, leaves[i], tracked_leaves[i]); return 6; }
    return ok && ooc && deep ? 0 : 6;
}

int main(int argc, char **argv) {
    const unsigned vectors = argc > 1 ? (unsigned)atoi(argv[1]) : 16000;
    pid_t pid[4];
    int bad = 0;
    for (int b = 0; b < 4; b++) if (!(pid[b] = fork())) { int rc = run_body(b, vectors); fflush(stdout); _exit(rc); }
    for (int b = 0; b < 4; b++) {
        int st = 0;
        if (waitpid(pid[b], &st, 0) != pid[b] || !WIFEXITED(st) || WEXITSTATUS(st)) { fprintf(stderr, "helper %d failed (%x)\n", b, st); bad = 1; }
    }
    if (!bad) printf("wide_div_stub: all agree with the formal semantics\n");
    return bad;
}
