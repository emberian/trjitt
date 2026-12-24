// SPDX-License-Identifier: Apache-2.0
/* Direct calls save only what their callee writes. Random programs whose functions write different registers of r6..r9, share
 * tails, call each other, are entered by callx at any slot, and make a syscall that changes r6..r9 (a handler may), against an interpreter. */
#include "trjitt_host.h"
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define TEXT  UINT64_C(0x100000000)
#define STACK UINT64_C(0x200000000)
#define DEPTH 12
enum { MAXN = 400, FUNCS = 7, FRAME = 4096 };

static uint64_t rng;
static uint32_t rnd(uint32_t n) { rng ^= rng << 13; rng ^= rng >> 7; rng ^= rng << 17; return (uint32_t)((rng * UINT64_C(0x2545F4914F6CDD1D)) >> 33) % n; }

static uint8_t text[8 * MAXN];
static unsigned n;
static void op(uint8_t code, unsigned dst, unsigned src, int16_t off, int32_t imm) {
    uint8_t *p = text + 8 * n++;
    p[0] = code; p[1] = (uint8_t)(src << 4 | dst); memcpy(p + 2, &off, 2); memcpy(p + 4, &imm, 4);
}

static uint64_t mix(uint64_t x) { x ^= x >> 31; x *= UINT64_C(0x9E3779B97F4A7C15); return x ^ x >> 29; }
static void sys(uint64_t r[11]) {
    const uint64_t k = r[0] ^ r[1] ^ r[6] ^ r[9];
    r[0] = mix(k);
    if (k & 1) r[6] = mix(k + 6);
    if (k & 2) r[8] = mix(k + 8);
}
static int64_t callback(TrjittNativeCtx *s) { sys(s->regs); return 0; }

struct end { int code; uint64_t r[11], cu; uint8_t stack[DEPTH * FRAME]; };

static int interpret(unsigned version, uint64_t cu, struct end *e) {
    struct { uint64_t r[5]; unsigned pc; } f[DEPTH]; unsigned d = 0, pc = 0; uint64_t *r = e->r;
    memset(e, 0, sizeof *e); r[10] = STACK + FRAME;
    for (int i = 1; i < 10; i++) r[i] = mix(i);
    for (;;) {
        if (!cu) { e->code = 1; break; }
        if (pc >= n) { e->code = -1; break; }
        const uint8_t *p = text + 8 * pc; const unsigned a = p[1] & 15, b = p[1] >> 4; int16_t off; int32_t imm; memcpy(&off, p + 2, 2); memcpy(&imm, p + 4, 4);
        cu--; pc++;
        switch (p[0]) {
        case 0xb7: r[a] = (uint64_t)(int64_t)imm; break;
        case 0xbf: r[a] = r[b]; break;
        case 0x0f: r[a] += r[b]; break;
        case 0x07: r[a] += (uint64_t)(int64_t)imm; break;
        case 0xa7: r[a] ^= (uint64_t)(int64_t)imm; break;
        case 0xaf: r[a] ^= r[b]; break;
        case 0x67: r[a] <<= imm; break;
        case 0x05: pc += off; break;
        case 0x45: if (r[a] & (uint64_t)(int64_t)imm) pc += off; break;
        case 0x7b: memcpy(e->stack + (r[a] + (int64_t)off - STACK), &r[b], 8); break;
        case 0x79: memcpy(&r[a], e->stack + (r[b] + (int64_t)off - STACK), 8); break;
        case 0x85:
            if (b == 0) { sys(r); break; } /* fall through */
        case 0x8d: {
            unsigned t = pc + imm;
            if (d + 1 >= DEPTH) { e->code = 4; goto out; }
            if (p[0] == 0x8d) t = (unsigned)((r[version >= 3 ? a : (unsigned)imm] - TEXT) / 8);
            memcpy(f[d].r, r + 6, 40); f[d++].pc = pc; r[10] += FRAME; pc = t; break;
        }
        case 0x95: if (!d) { e->code = 0; goto out; } d--; memcpy(r + 6, f[d].r, 40); pc = f[d].pc; break;
        default: fprintf(stderr, "opcode %02x\n", p[0]); exit(2);
        }
    }
out:
    e->cu = cu; return e->code;
}

/* FUNCS functions. Function i writes the registers in `may[i]`; the branches of a function may go into the next one. */
static void generate(unsigned version, int callx) {
    unsigned start[FUNCS + 1], fix[MAXN], nf = 0; n = 0;
    for (unsigned i = 0; i < FUNCS; i++) {
        const unsigned may = rnd(3) ? rnd(16) & rnd(16) : rnd(16);
        start[i] = n;
        for (unsigned k = 4 + rnd(14); k--;) {
            unsigned dst = rnd(5); const unsigned hi = rnd(4);
            if (may >> hi & 1 && rnd(2)) dst = 6 + hi;
            switch (rnd(i + 1 == FUNCS ? 9 : callx ? 13 : 12)) {
            case 0: op(0xb7, dst, 0, 0, (int32_t)rnd(1000) - 500); break;
            case 1: op(0xbf, dst, rnd(10), 0, 0); break;
            case 2: op(0x0f, dst, rnd(10), 0, 0); break;
            case 3: op(0xa7, dst, 0, 0, (int32_t)rnd(100000)); break;
            case 4: op(0xaf, dst, 6 + rnd(4), 0, 0); break;
            case 5: op(0x45, rnd(10), 0, (int16_t)(1 + rnd(6)), 1 << rnd(8)); break;
            case 6: op(0x7b, 10, rnd(10), (int16_t)(-8 * (int)(1 + rnd(4))), 0); break;
            case 7: op(0x79, dst, 10, (int16_t)(-8 * (int)(1 + rnd(4))), 0); break;
            case 8: if (!rnd(4)) op(0x85, 0, 0, 0, 0x1234); break;
            case 12: /* r5 = the address of some slot, filled in below */
                op(0xb7, 5, 0, 0, 1); op(0x67, 5, 0, 0, 32); fix[nf++] = n; op(0x07, 5, 0, 0, -1);
                if (version >= 3) op(0x8d, 5, 0, 0, 0); else op(0x8d, 0, 0, 0, 5);
                op(0xaf, 0, 6 + rnd(4), 0, 0); break;
            default: fix[nf++] = n; op(0x85, 0, 1, 0, 0); op(0xaf, 0, 6 + rnd(4), 0, 0); op(0x0f, 0, 6 + rnd(4), 0, 0); break;
            }
        }
        op(0xaf, 0, 6 + rnd(4), 0, 0); op(0x95, 0, 0, 0, 0);
    }
    start[FUNCS] = n; for (int k = 0; k < 8; k++) op(k < 7 ? 0x07 : 0x95, 0, 0, 0, k < 7 ? k : 0); /* room for the last branches */
    for (unsigned k = 0; k < nf; k++) {
        unsigned from = 0; while (start[from + 1] <= fix[k]) from++;
        unsigned t = start[rnd(40) && from + 1 < FUNCS ? from + 1 + rnd(FUNCS - from - 1) : rnd(FUNCS)]; int32_t v;
        if (text[8 * fix[k]] == 0x07) { if (rnd(2)) t += rnd(n - t); v = (int32_t)(8 * t); } else v = (int32_t)t - (int32_t)fix[k] - 1;
        memcpy(text + 8 * fix[k] + 4, &v, 4);
    }
}

int main(int argc, char **argv) {
    const unsigned programs = argc > 1 ? (unsigned)atoi(argv[1]) : 400, seed = argc > 2 ? (unsigned)atoi(argv[2]) : 1;
    static const uint32_t modes[] = {0, TRJITT_HOST_FLAG_QUICK, TRJITT_HOST_FLAG_LAZY};
#if defined(__x86_64__)
    const int lazy = 1;
#else
    const int lazy = 0;
#endif
    static struct end want; static uint8_t stack[DEPTH * FRAME]; unsigned refused = 0, runs = 0, ends[8] = {0}, bad = 0, wrong[3] = {0};
    for (unsigned i = 0; i < programs; i++) {
        const unsigned version = i & 1 ? 3 : 0; rng = mix(seed * 100003u + i) | 1;
        generate(version, i & 2);
        /* LAZY reads a v0 call without a registry as a syscall, the others as a relative call. */
        for (unsigned m = 0; m < (lazy && version >= 3 ? 3u : 2u); m++) {
            TrjittHostConfig cfg = {.text_vaddr = TEXT, .max_call_depth = DEPTH, .stack_frame_size = FRAME, .flags = modes[m]};
            TrjittHostProgram *p; const int64_t rc = trjitt_host_compile_with_config(text, 8 * n, 0, version, &cfg, &p);
            if (rc) { if (refused++ < 3) fprintf(stderr, "program %u version %u mode %u refused: %" PRId64 "\n", i, version, modes[m], rc); continue; }
            for (int c = 0; c < 3; c++) {
                const uint64_t cu = c == 0 ? 20000 : 1 + rnd(400);
                interpret(version, cu, &want);
                TrjittNativeCtx s = {.cu = (int64_t)cu, .syscall_trampoline = callback, .stack_ptr = stack, .stack_len = sizeof stack, .stack_wptr = stack, .stack_wlen = sizeof stack};
                memset(stack, 0, sizeof stack); for (int k = 1; k < 10; k++) s.regs[k] = mix(k);
                s.regs[10] = STACK + FRAME;
                trjitt_host_exec(p, &s); runs++;
                const int e = want.code; if (e < 0) continue;
                ends[e]++;
                int ok = (e == 0) == (s.exit_code == 0) && s.cu == (int64_t)want.cu && !memcmp(stack, want.stack, sizeof stack);
                if (e == 0) ok = ok && s.regs[0] == want.r[0];
                if (!ok) wrong[m]++;
                if (!ok && bad++ < 5) fprintf(stderr, "program %u version %u mode %u cu %" PRIu64 ": exit %d/%d cu %" PRId64 "/%" PRIu64 " r0 %" PRIx64 "/%" PRIx64 "\n",
                    i, version, modes[m], cu, (int)s.exit_code, e, (int64_t)s.cu, want.cu, s.regs[0], want.r[0]);
            }
            trjitt_host_free(p);
        }
    }
    if (bad) fprintf(stderr, "wrong by mode: %u %u %u\n", wrong[0], wrong[1], wrong[2]);
    printf("callee saves: %u runs, %u wrong; ended ok %u, out of units %u, too deep %u; %u images refused\n", runs, bad, ends[0], ends[1], ends[4], refused);
    return bad || refused || !ends[0] || !ends[1];
}
