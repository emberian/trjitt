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
enum { MAXN = 400, FUNCS = 7, FRAME = 4096, TRACKED_DEPTH = 64, DEEP_CHAIN = 32, TRACKED_SLACK = 14 };

static const uint64_t CANARY_R[4] = {
    UINT64_C(0x660123456789abcd),
    UINT64_C(0x77123456789abcde),
    UINT64_C(0x8823456789abcdef),
    UINT64_C(0x993456789abcdef0),
};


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

struct end { int code; uint64_t r[11], cu, pc; uint8_t stack[DEPTH * FRAME]; };   /* code: a TRJITT_HOST_EXIT_*, or -1 when the run leaves the text */

static int interpret(unsigned version, uint64_t cu, struct end *e) {
    struct { uint64_t r[5]; unsigned pc; } f[DEPTH]; unsigned d = 0, pc = 0; uint64_t *r = e->r;
    memset(e, 0, sizeof *e); r[10] = STACK + FRAME;
    for (int i = 1; i < 10; i++) r[i] = mix(i);
    for (;;) {
        e->pc = pc;
        if (!cu) { e->code = TRJITT_HOST_EXIT_OOC; break; }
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
            if (d + 1 >= DEPTH) { e->code = TRJITT_HOST_EXIT_CALL_DEPTH; goto out; }
            if (p[0] == 0x8d) t = (unsigned)((r[version >= 3 ? a : (unsigned)imm] - TEXT) / 8);
            memcpy(f[d].r, r + 6, 40); f[d++].pc = pc; r[10] += FRAME; pc = t; break;
        }
        case 0x95: if (!d) { e->code = TRJITT_HOST_EXIT_OK; goto out; } d--; memcpy(r + 6, f[d].r, 40); pc = f[d].pc; break;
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

/* The run ended as the interpreter's did: the same kind of end at the same place, units, stack, and r0 where it ended well. */
/* Out of units, an image answers for the code and the meter: place and memory mean nothing then. */
static int same_end(const struct end *want, int64_t rc, const TrjittNativeCtx *s, const uint8_t *stack) {
    return rc >= 0 && rc == (int64_t)s->exit_code && s->exit_code == (uint32_t)want->code && s->cu == (int64_t)want->cu &&
           (want->code == TRJITT_HOST_EXIT_OOC || (s->halt_pc == want->pc && !memcmp(stack, want->stack, sizeof want->stack))) && (want->code != TRJITT_HOST_EXIT_OK || s->regs[0] == want->r[0]);
}

/* `same_end` tells each part of an end from the others: above all, one failure from another. */
static int check_same_end(void) {
    static struct end want; static uint8_t stack[DEPTH * FRAME];
    want.code = TRJITT_HOST_EXIT_OOC; want.pc = 7;
    TrjittNativeCtx s = {.exit_code = TRJITT_HOST_EXIT_OOC, .halt_pc = 7};
    int ok = same_end(&want, 1, &s, stack) && !same_end(&want, -10, &s, stack) && !same_end(&want, 0, &s, stack);
    s.exit_code = TRJITT_HOST_EXIT_CALL_DEPTH; ok = ok && !same_end(&want, 4, &s, stack); s.exit_code = TRJITT_HOST_EXIT_OOC;
    s.halt_pc = 8; ok = ok && same_end(&want, 1, &s, stack); s.halt_pc = 7;
    s.cu = 1; ok = ok && !same_end(&want, 1, &s, stack); s.cu = 0;
    want.code = 4; s.exit_code = 4; ok = ok && same_end(&want, 4, &s, stack);
    s.halt_pc = 8; ok = ok && !same_end(&want, 4, &s, stack); s.halt_pc = 7;
    stack[sizeof stack - 1] = 1; ok = ok && !same_end(&want, 4, &s, stack); stack[sizeof stack - 1] = 0;
    want.code = 0; s.exit_code = 0; s.regs[0] = 1; return ok && !same_end(&want, 0, &s, stack);
}

/* Helpers for targeted deterministic programs. */
typedef struct {
    uint8_t *buf;
    unsigned len;
    unsigned cap;
} ProgBuf;

static void emit(ProgBuf *b, uint8_t code, unsigned dst, unsigned src, int16_t off, int32_t imm) {
    if (b->len >= b->cap) { fprintf(stderr, "program buffer overflow\n"); exit(2); }
    uint8_t *p = b->buf + 8U * b->len++;
    p[0] = code;
    p[1] = (uint8_t)(src << 4 | dst);
    memcpy(p + 2, &off, 2);
    memcpy(p + 4, &imm, 4);
}

static void emit_callx(ProgBuf *b, unsigned version, unsigned reg) {
    if (version >= 3) emit(b, 0x8d, reg, 0, 0, 0);
    else if (version == 2) emit(b, 0x8d, 0, reg, 0, 0);
    else emit(b, 0x8d, 0, 0, 0, (int32_t)reg);
}

static void patch_call(ProgBuf *b, unsigned site, unsigned target) {
    const int32_t rel = (int32_t)target - (int32_t)site - 1;
    memcpy(b->buf + 8U * site + 4U, &rel, 4);
}

static uint64_t read_u64_le(const uint8_t *p) {
    uint64_t v;
    memcpy(&v, p, sizeof v);
    return v;
}

static int check_canaries(const TrjittNativeCtx *s, const uint64_t expected[4]) {
    for (int i = 0; i < 4; i++) {
        if (s->regs[6 + i] != expected[i]) return 0;
    }
    return 1;
}

static int check_frame_canaries(const uint8_t *stack, size_t frame_top, const uint64_t expected[4]) {
    for (int i = 0; i < 4; i++) {
        if (read_u64_le(stack + frame_top - 8U * (size_t)(i + 1)) != expected[i]) return 0;
    }
    return 1;
}

/* Shared callx stub size: 1 callx + 8 ja +0 vs 9 callx over identical block counts and slot counts. */
static unsigned build_callx_count(uint8_t *buf, unsigned cap, unsigned version, unsigned callx_sites) {
    enum { TOTAL_CALL_SLOTS = 9, HELPER_PC = 13, HELPER_ADDS = 16 };
    ProgBuf b = { buf, 0, cap };
    emit(&b, 0xb7, 1, 0, 0, 1);
    emit(&b, 0x67, 1, 0, 0, 32);
    emit(&b, 0x07, 1, 0, 0, (int32_t)(8 * HELPER_PC));
    for (unsigned i = 0; i < TOTAL_CALL_SLOTS; i++) {
        if (i < callx_sites) emit_callx(&b, version, 1);
        else emit(&b, 0x05, 0, 0, 0, 0);
    }
    emit(&b, 0x95, 0, 0, 0, 0);
    for (unsigned i = 0; i < HELPER_ADDS; i++) emit(&b, 0x07, 0, 0, 0, 1);
    emit(&b, 0x95, 0, 0, 0, 0);
    return b.len;
}

static int test_callx_stub_size(uint8_t *stack, size_t stack_len) {
    static const uint32_t modes[] = { 0, TRJITT_HOST_FLAG_QUICK };
    static const unsigned versions[] = { 0, 3 };
    uint8_t code1[8 * 48], code9[8 * 48];
    int bad = 0;
    for (unsigned vi = 0; vi < 2; vi++) {
        const unsigned version = versions[vi];
        const unsigned len1_slots = build_callx_count(code1, 48, version, 1);
        const unsigned len9_slots = build_callx_count(code9, 48, version, 9);
        for (unsigned mi = 0; mi < 2; mi++) {
            TrjittHostConfig cfg = { .text_vaddr = TEXT, .max_call_depth = 8, .stack_frame_size = FRAME, .flags = modes[mi] };
            TrjittHostProgram *p1 = NULL, *p9 = NULL;
            const int64_t rc1 = trjitt_host_compile_with_config(code1, 8ULL * len1_slots, 0, version, &cfg, &p1);
            const int64_t rc9 = trjitt_host_compile_with_config(code9, 8ULL * len9_slots, 0, version, &cfg, &p9);
            if (rc1 || rc9 || !p1 || !p9) {
                fprintf(stderr, "callx size compile failed v%u mode %u: %" PRId64 " / %" PRId64 "\n", version, modes[mi], rc1, rc9);
                trjitt_host_free(p1); trjitt_host_free(p9);
                return 1;
            }
#if defined(__x86_64__)
            const uint64_t bytes1 = trjitt_host_code_len(p1);
            const uint64_t bytes9 = trjitt_host_code_len(p9);
            if (bytes1 == 0 || bytes9 <= bytes1 || (bytes9 - bytes1) > 8ULL * 24ULL) {
                fprintf(stderr, "callx size delta failed v%u mode %u: 1-site=%" PRIu64 " B 9-site=%" PRIu64 " B delta=%" PRId64 " B (limit %u B)\n",
                        version, modes[mi], bytes1, bytes9, (int64_t)(bytes9 - bytes1), 8U * 24U);
                bad++;
            }
#endif
            for (int which = 0; which < 2; which++) {
                const uint64_t want_r0 = which ? 144ULL : 16ULL;
                const int64_t want_cu = which ? (1000 - 166) : (1000 - 30);
                memset(stack, 0, 8U * FRAME);
                TrjittNativeCtx s = { .cu = 1000, .syscall_trampoline = callback,
                    .stack_ptr = stack, .stack_len = stack_len, .stack_wptr = stack, .stack_wlen = stack_len };
                for (int k = 0; k < 4; k++) s.regs[6 + k] = CANARY_R[k];
                s.regs[10] = STACK + FRAME;
                const int64_t rc = trjitt_host_exec(which ? p9 : p1, &s);
                if (rc != 0 || s.exit_code != TRJITT_HOST_EXIT_OK || s.halt_pc != 12ULL ||
                    s.regs[0] != want_r0 || s.cu != want_cu || s.regs[10] != STACK + FRAME ||
                    !check_canaries(&s, CANARY_R)) {
                    fprintf(stderr, "callx size exec failed v%u mode %u which %d: rc=%" PRId64 " exit=%u pc=%" PRIu64 " r0=%" PRIu64 " cu=%" PRId64 "\n",
                            version, modes[mi], which, rc, s.exit_code, s.halt_pc, s.regs[0], s.cu);
                    bad++;
                }
            }
            trjitt_host_free(p1);
            trjitt_host_free(p9);
        }
    }
    return bad;
}

/* Indirect callx dispatch: hot leader, mid-block interior slots, invalid targets, and recursive depth exhaustion. */
static int test_callx_targets_and_faults(uint8_t *stack, size_t stack_len) {
    static const uint32_t modes[] = { 0, TRJITT_HOST_FLAG_QUICK, TRJITT_HOST_FLAG_LAZY };
    static const unsigned versions[] = { 0, 3 };
#if defined(__x86_64__)
    const int lazy = 1;
#else
    const int lazy = 0;
#endif
    enum { CALLX_DEPTH = 8 };
    uint8_t code[8 * 16];
    int bad = 0;
    for (unsigned vi = 0; vi < 2; vi++) {
        const unsigned version = versions[vi];
        ProgBuf b = { code, 0, 16 };
        emit_callx(&b, version, 1);           /* 0: callx r1 */
        emit(&b, 0x95, 0, 0, 0, 0);           /* 1: exit */
        emit(&b, 0x07, 0, 0, 0, 100);         /* 2: hot leader: r0 += 100 */
        emit(&b, 0x07, 6, 0, 0, 0x111);       /* 3: mid-block 1: r6 += 0x111 */
        emit(&b, 0xaf, 0, 6, 0, 0);           /* 4: mid-block 2: r0 ^= r6 */
        emit(&b, 0x07, 9, 0, 0, 0x222);       /* 5: r9 += 0x222 */
        emit(&b, 0xaf, 0, 9, 0, 0);           /* 6: r0 ^= r9 */
        emit(&b, 0x95, 0, 0, 0, 0);           /* 7: exit */
        emit(&b, 0x07, 0, 0, 0, 1);           /* 8: rec leader: r0 += 1 */
        emit_callx(&b, version, 1);           /* 9: callx r1 (recursive) */
        emit(&b, 0x95, 0, 0, 0, 0);           /* 10: exit */
        const unsigned num_slots = b.len;

        for (unsigned mi = 0; mi < (lazy && version >= 3 ? 3U : 2U); mi++) {
            TrjittHostConfig cfg = { .text_vaddr = TEXT, .max_call_depth = CALLX_DEPTH, .stack_frame_size = FRAME, .flags = modes[mi] };
            TrjittHostProgram *p = NULL;
            const int64_t crc = trjitt_host_compile_with_config(code, 8ULL * num_slots, 0, version, &cfg, &p);
            if (crc || !p) {
                fprintf(stderr, "callx target compile failed v%u mode %u: %" PRId64 "\n", version, modes[mi], crc);
                return 1;
            }

            /* (a) Valid hot leader + (b) mid-block interior slots (aligned and low-bit truncated). */
            struct { uint64_t target; uint64_t want_r0; int64_t want_cu; const char *name; } ok_cases[] = {
                { TEXT + 8ULL * 2ULL, (100ULL ^ (CANARY_R[0] + 0x111ULL)) ^ (CANARY_R[3] + 0x222ULL), 1000 - 8, "hot-leader" },
                { TEXT + 8ULL * 3ULL, (0ULL   ^ (CANARY_R[0] + 0x111ULL)) ^ (CANARY_R[3] + 0x222ULL), 1000 - 7, "mid-slot-3" },
                { TEXT + 8ULL * 4ULL + 5ULL, (0ULL ^ CANARY_R[0])         ^ (CANARY_R[3] + 0x222ULL), 1000 - 6, "mid-slot-4" },
            };
            for (unsigned ci = 0; ci < sizeof ok_cases / sizeof ok_cases[0]; ci++) {
                memset(stack, 0, CALLX_DEPTH * FRAME);
                TrjittNativeCtx s = { .cu = 1000, .syscall_trampoline = callback,
                    .stack_ptr = stack, .stack_len = stack_len, .stack_wptr = stack, .stack_wlen = stack_len };
                s.regs[1] = ok_cases[ci].target;
                for (int k = 0; k < 4; k++) s.regs[6 + k] = CANARY_R[k];
                s.regs[10] = STACK + FRAME;
                const int64_t rc = trjitt_host_exec(p, &s);
                if (rc != 0 || s.exit_code != TRJITT_HOST_EXIT_OK || s.halt_pc != 1ULL ||
                    s.regs[0] != ok_cases[ci].want_r0 || s.cu != ok_cases[ci].want_cu ||
                    s.regs[10] != STACK + FRAME || !check_canaries(&s, CANARY_R)) {
                    fprintf(stderr, "callx %s failed v%u mode %u: rc=%" PRId64 " exit=%u pc=%" PRIu64 " r0=%" PRIx64 "/%" PRIx64 " cu=%" PRId64 "/%" PRId64 "\n",
                            ok_cases[ci].name, version, modes[mi], rc, s.exit_code, s.halt_pc,
                            s.regs[0], ok_cases[ci].want_r0, s.cu, ok_cases[ci].want_cu);
                    bad++;
                }
            }

            /* (c) Invalid target virtual addresses: INVALID_CALL_TARGET with fault_len == 0 and fault_kind == 0. */
            const uint64_t bad_targets[] = { 0ULL, TEXT - 8ULL, TEXT + 8ULL * num_slots, UINT64_MAX };
            for (unsigned bi = 0; bi < sizeof bad_targets / sizeof bad_targets[0]; bi++) {
                TrjittNativeCtx s = { .cu = 1000, .syscall_trampoline = callback,
                    .stack_ptr = stack, .stack_len = stack_len, .stack_wptr = stack, .stack_wlen = stack_len,
                    .fault_len = 0x55U, .fault_kind = 0x66U };
                s.regs[1] = bad_targets[bi];
                for (int k = 0; k < 4; k++) s.regs[6 + k] = CANARY_R[k];
                s.regs[10] = STACK + FRAME;
                const int64_t rc = trjitt_host_exec(p, &s);
                if (rc != (int64_t)TRJITT_HOST_EXIT_INVALID_CALL || s.exit_code != TRJITT_HOST_EXIT_INVALID_CALL ||
                    s.fault_len != 0U || s.fault_kind != TRJITT_FAULT_NONE ||
                    s.halt_pc != 0ULL || s.cu != 999 || s.regs[10] != STACK + FRAME ||
                    !check_canaries(&s, CANARY_R)) {
                    fprintf(stderr, "callx invalid target[%u] failed v%u mode %u: rc=%" PRId64 " exit=%u flen=%u fkind=%u pc=%" PRIu64 " cu=%" PRId64 "\n",
                            bi, version, modes[mi], rc, s.exit_code, s.fault_len, s.fault_kind, s.halt_pc, s.cu);
                    bad++;
                }
            }

            /* (d) Recursive callx depth exhaustion: CALL_DEPTH_EXCEEDED at slot 9. */
            {
                memset(stack, 0, CALLX_DEPTH * FRAME);
                TrjittNativeCtx s = { .cu = 1000, .syscall_trampoline = callback,
                    .stack_ptr = stack, .stack_len = stack_len, .stack_wptr = stack, .stack_wlen = stack_len,
                    .fault_len = 0x55U, .fault_kind = 0x66U };
                s.regs[1] = TEXT + 8ULL * 8ULL;
                for (int k = 0; k < 4; k++) s.regs[6 + k] = CANARY_R[k];
                s.regs[10] = STACK + FRAME;
                const int64_t rc = trjitt_host_exec(p, &s);
                const uint64_t want_r0 = CALLX_DEPTH - 1U;
                const int64_t want_cu = 1000 - (1 + 2 * (CALLX_DEPTH - 1));
                if (rc != (int64_t)TRJITT_HOST_EXIT_CALL_DEPTH || s.exit_code != TRJITT_HOST_EXIT_CALL_DEPTH ||
                    s.fault_len != 0U || s.fault_kind != TRJITT_FAULT_NONE ||
                    s.halt_pc != 9ULL || s.regs[0] != want_r0 || s.cu != want_cu ||
                    s.regs[10] != STACK + (uint64_t)CALLX_DEPTH * FRAME ||
                    !check_canaries(&s, CANARY_R)) {
                    fprintf(stderr, "callx depth exhaustion failed v%u mode %u: rc=%" PRId64 " exit=%u flen=%u fkind=%u pc=%" PRIu64 " r0=%" PRIu64 " cu=%" PRId64 "\n",
                            version, modes[mi], rc, s.exit_code, s.fault_len, s.fault_kind, s.halt_pc, s.regs[0], s.cu);
                    bad++;
                }
            }

            trjitt_host_free(p);
        }
    }
    return bad;
}

/* Direct calls spanning n = 0..4 saved callee registers plus an n = 0 wrapper calling nested n = 4..0 helpers. */
static int test_frame_saves_0_to_4(uint8_t *stack, size_t stack_len) {
    static const uint32_t modes[] = { 0, TRJITT_HOST_FLAG_QUICK, TRJITT_HOST_FLAG_LAZY };
    static const struct { unsigned version; uint32_t gaps; } cfgs[] = { { 0, 0 }, { 0, 1 }, { 3, 0 } };
#if defined(__x86_64__)
    const int lazy = 1;
#else
    const int lazy = 0;
#endif
    uint8_t code[8 * 160];
    ProgBuf b = { code, 0, 160 };

    /* entry: store r6..r9 in frame 0, invoke f0..f4 and f0_wrap, then verify frame 0 words against r6..r9. */
    emit(&b, 0x7b, 10, 6, -8, 0);
    emit(&b, 0x7b, 10, 7, -16, 0);
    emit(&b, 0x7b, 10, 8, -24, 0);
    emit(&b, 0x7b, 10, 9, -32, 0);
    const unsigned call_f0 = b.len;      emit(&b, 0x85, 0, 1, 0, 0);
    const unsigned call_f1 = b.len;      emit(&b, 0x85, 0, 1, 0, 0);
    const unsigned call_f2 = b.len;      emit(&b, 0x85, 0, 1, 0, 0);
    const unsigned call_f3 = b.len;      emit(&b, 0x85, 0, 1, 0, 0);
    const unsigned call_f4 = b.len;      emit(&b, 0x85, 0, 1, 0, 0);
    const unsigned call_wrap = b.len;    emit(&b, 0x85, 0, 1, 0, 0);
    emit(&b, 0xb7, 5, 0, 0, 0);
    emit(&b, 0x79, 2, 10, -8, 0);  emit(&b, 0xaf, 2, 6, 0, 0); emit(&b, 0x4f, 5, 2, 0, 0);
    emit(&b, 0x79, 2, 10, -16, 0); emit(&b, 0xaf, 2, 7, 0, 0); emit(&b, 0x4f, 5, 2, 0, 0);
    emit(&b, 0x79, 2, 10, -24, 0); emit(&b, 0xaf, 2, 8, 0, 0); emit(&b, 0x4f, 5, 2, 0, 0);
    emit(&b, 0x79, 2, 10, -32, 0); emit(&b, 0xaf, 2, 9, 0, 0); emit(&b, 0x4f, 5, 2, 0, 0);
    emit(&b, 0x67, 5, 0, 0, 32);
    emit(&b, 0x4f, 0, 5, 0, 0);
    const unsigned entry_exit = b.len;
    emit(&b, 0x95, 0, 0, 0, 0);

    /* f0 (n = 0): touches only r0..r3 and its own stack frame. */
    const unsigned L_f0 = b.len;
    emit(&b, 0xb7, 2, 0, 0, 0x10);
    emit(&b, 0x7b, 10, 2, -8, 0);
    emit(&b, 0x79, 3, 10, -8, 0);
    emit(&b, 0x0f, 0, 3, 0, 0);
    emit(&b, 0x95, 0, 0, 0, 0);

    /* f1 (n = 1): writes r6, nests call to f0, verifies r6 and its frame word survive. */
    const unsigned L_f1 = b.len;
    emit(&b, 0xb7, 6, 0, 0, 0x11);
    emit(&b, 0x7b, 10, 6, -8, 0);
    const unsigned f1_call = b.len; emit(&b, 0x85, 0, 1, 0, 0);
    emit(&b, 0x79, 2, 10, -8, 0);
    emit(&b, 0xaf, 2, 6, 0, 0);
    emit(&b, 0x67, 2, 0, 0, 32);
    emit(&b, 0x4f, 0, 2, 0, 0);
    emit(&b, 0x0f, 0, 6, 0, 0);
    emit(&b, 0x95, 0, 0, 0, 0);

    /* f2 (n = 2): writes r6..r7, nests call to f1, verifies r6..r7 and frame words survive. */
    const unsigned L_f2 = b.len;
    emit(&b, 0xb7, 6, 0, 0, 0x21);
    emit(&b, 0xb7, 7, 0, 0, 0x22);
    emit(&b, 0x7b, 10, 6, -8, 0);
    emit(&b, 0x7b, 10, 7, -16, 0);
    const unsigned f2_call = b.len; emit(&b, 0x85, 0, 1, 0, 0);
    emit(&b, 0x79, 2, 10, -8, 0);  emit(&b, 0xaf, 2, 6, 0, 0);
    emit(&b, 0x79, 3, 10, -16, 0); emit(&b, 0xaf, 3, 7, 0, 0); emit(&b, 0x4f, 2, 3, 0, 0);
    emit(&b, 0x67, 2, 0, 0, 32);   emit(&b, 0x4f, 0, 2, 0, 0);
    emit(&b, 0x0f, 0, 6, 0, 0);    emit(&b, 0x0f, 0, 7, 0, 0);
    emit(&b, 0x95, 0, 0, 0, 0);

    /* f3 (n = 3): writes r6..r8, nests call to f2, verifies r6..r8 and frame words survive. */
    const unsigned L_f3 = b.len;
    emit(&b, 0xb7, 6, 0, 0, 0x31);
    emit(&b, 0xb7, 7, 0, 0, 0x32);
    emit(&b, 0xb7, 8, 0, 0, 0x33);
    emit(&b, 0x7b, 10, 6, -8, 0);
    emit(&b, 0x7b, 10, 7, -16, 0);
    emit(&b, 0x7b, 10, 8, -24, 0);
    const unsigned f3_call = b.len; emit(&b, 0x85, 0, 1, 0, 0);
    emit(&b, 0x79, 2, 10, -8, 0);  emit(&b, 0xaf, 2, 6, 0, 0);
    emit(&b, 0x79, 3, 10, -16, 0); emit(&b, 0xaf, 3, 7, 0, 0); emit(&b, 0x4f, 2, 3, 0, 0);
    emit(&b, 0x79, 3, 10, -24, 0); emit(&b, 0xaf, 3, 8, 0, 0); emit(&b, 0x4f, 2, 3, 0, 0);
    emit(&b, 0x67, 2, 0, 0, 32);   emit(&b, 0x4f, 0, 2, 0, 0);
    emit(&b, 0x0f, 0, 6, 0, 0);    emit(&b, 0x0f, 0, 7, 0, 0); emit(&b, 0x0f, 0, 8, 0, 0);
    emit(&b, 0x95, 0, 0, 0, 0);

    /* f4 (n = 4): writes r6..r9, nests call to f3, verifies r6..r9 and frame words survive. */
    const unsigned L_f4 = b.len;
    emit(&b, 0xb7, 6, 0, 0, 0x41);
    emit(&b, 0xb7, 7, 0, 0, 0x42);
    emit(&b, 0xb7, 8, 0, 0, 0x43);
    emit(&b, 0xb7, 9, 0, 0, 0x44);
    emit(&b, 0x7b, 10, 6, -8, 0);
    emit(&b, 0x7b, 10, 7, -16, 0);
    emit(&b, 0x7b, 10, 8, -24, 0);
    emit(&b, 0x7b, 10, 9, -32, 0);
    const unsigned f4_call = b.len; emit(&b, 0x85, 0, 1, 0, 0);
    emit(&b, 0x79, 2, 10, -8, 0);  emit(&b, 0xaf, 2, 6, 0, 0);
    emit(&b, 0x79, 3, 10, -16, 0); emit(&b, 0xaf, 3, 7, 0, 0); emit(&b, 0x4f, 2, 3, 0, 0);
    emit(&b, 0x79, 3, 10, -24, 0); emit(&b, 0xaf, 3, 8, 0, 0); emit(&b, 0x4f, 2, 3, 0, 0);
    emit(&b, 0x79, 3, 10, -32, 0); emit(&b, 0xaf, 3, 9, 0, 0); emit(&b, 0x4f, 2, 3, 0, 0);
    emit(&b, 0x67, 2, 0, 0, 32);   emit(&b, 0x4f, 0, 2, 0, 0);
    emit(&b, 0x0f, 0, 6, 0, 0);    emit(&b, 0x0f, 0, 7, 0, 0); emit(&b, 0x0f, 0, 8, 0, 0); emit(&b, 0x0f, 0, 9, 0, 0);
    emit(&b, 0x95, 0, 0, 0, 0);

    /* f0_wrap (n = 0): touches only r0..r3 while calling f4 -> f3 -> f2 -> f1 -> f0 (6 frames deep). */
    const unsigned L_wrap = b.len;
    emit(&b, 0xb7, 2, 0, 0, 0x50);
    emit(&b, 0x7b, 10, 2, -8, 0);
    const unsigned wrap_call = b.len; emit(&b, 0x85, 0, 1, 0, 0);
    emit(&b, 0x79, 3, 10, -8, 0);
    emit(&b, 0xa7, 3, 0, 0, 0x50);
    emit(&b, 0x67, 3, 0, 0, 32);
    emit(&b, 0x4f, 0, 3, 0, 0);
    emit(&b, 0x07, 0, 0, 0, 0x50);
    emit(&b, 0x95, 0, 0, 0, 0);

    patch_call(&b, call_f0, L_f0);
    patch_call(&b, call_f1, L_f1);
    patch_call(&b, call_f2, L_f2);
    patch_call(&b, call_f3, L_f3);
    patch_call(&b, call_f4, L_f4);
    patch_call(&b, call_wrap, L_wrap);
    patch_call(&b, f1_call, L_f0);
    patch_call(&b, f2_call, L_f1);
    patch_call(&b, f3_call, L_f2);
    patch_call(&b, f4_call, L_f3);
    patch_call(&b, wrap_call, L_f4);

    int bad = 0;
    for (unsigned ci = 0; ci < sizeof cfgs / sizeof cfgs[0]; ci++) {
        const unsigned version = cfgs[ci].version;
        const uint32_t gaps = cfgs[ci].gaps;
        for (unsigned mi = 0; mi < (lazy && version >= 3 ? 3U : 2U); mi++) {
            TrjittHostConfig cfg = { .text_vaddr = TEXT, .max_call_depth = DEPTH, .stack_frame_size = FRAME,
                .enable_stack_frame_gaps = gaps, .flags = modes[mi] };
            TrjittHostProgram *p = NULL;
            const int64_t crc = trjitt_host_compile_with_config(code, 8ULL * b.len, 0, version, &cfg, &p);
            if (crc || !p) {
                fprintf(stderr, "frame saves 0..4 compile failed v%u gaps %u mode %u: %" PRId64 "\n", version, gaps, modes[mi], crc);
                return 1;
            }
            memset(stack, 0, stack_len);
            TrjittNativeCtx s = { .cu = 10000, .syscall_trampoline = callback,
                .stack_ptr = stack, .stack_len = stack_len, .stack_wptr = stack, .stack_wlen = stack_len };
            for (int k = 0; k < 4; k++) s.regs[6 + k] = CANARY_R[k];
            s.regs[10] = STACK + FRAME;
            const int64_t rc = trjitt_host_exec(p, &s);
            if (rc != 0 || s.exit_code != TRJITT_HOST_EXIT_OK || s.halt_pc != (uint64_t)entry_exit ||
                s.regs[0] != UINT64_C(0x5e7) || s.regs[10] != STACK + FRAME ||
                !check_canaries(&s, CANARY_R) || !check_frame_canaries(stack, FRAME, CANARY_R)) {
                fprintf(stderr, "frame saves 0..4 exec failed v%u gaps %u mode %u: rc=%" PRId64 " exit=%u pc=%" PRIu64 " r0=%" PRIx64 " r10=%" PRIx64 "\n",
                        version, gaps, modes[mi], rc, s.exit_code, s.halt_pc, s.regs[0], s.regs[10]);
                bad++;
            }
            trjitt_host_free(p);
        }
    }
    return bad;
}

/* Direct calls with n = 5 (sBPF v1/v2 dynamic `add64 r10, -64` frame bumps and stack store/load). */
static int test_frame_saves_5_dynamic(uint8_t *stack) {
    static const uint32_t modes[] = { 0, TRJITT_HOST_FLAG_QUICK };
    uint8_t code[8 * 96];
    int bad = 0;
    for (unsigned version = 1; version <= 2; version++) {
        const uint8_t stx8 = (version == 2) ? 0x9f : 0x7b;
        const uint8_t ldx8 = (version == 2) ? 0x9c : 0x79;
        ProgBuf b = { code, 0, 96 };

        /* entry: store frame canaries, call r10-only and nested r10+r6..r9 dynamic-frame callees. */
        emit(&b, stx8, 10, 6, -8, 0);
        emit(&b, stx8, 10, 7, -16, 0);
        emit(&b, stx8, 10, 8, -24, 0);
        emit(&b, stx8, 10, 9, -32, 0);
        const unsigned call_r10_only = b.len; emit(&b, 0x85, 0, 1, 0, 0);
        const unsigned call_outer = b.len;    emit(&b, 0x85, 0, 1, 0, 0);
        emit(&b, 0xb7, 5, 0, 0, 0);
        emit(&b, ldx8, 2, 10, -8, 0);  emit(&b, 0xaf, 2, 6, 0, 0); emit(&b, 0x4f, 5, 2, 0, 0);
        emit(&b, ldx8, 2, 10, -16, 0); emit(&b, 0xaf, 2, 7, 0, 0); emit(&b, 0x4f, 5, 2, 0, 0);
        emit(&b, ldx8, 2, 10, -24, 0); emit(&b, 0xaf, 2, 8, 0, 0); emit(&b, 0x4f, 5, 2, 0, 0);
        emit(&b, ldx8, 2, 10, -32, 0); emit(&b, 0xaf, 2, 9, 0, 0); emit(&b, 0x4f, 5, 2, 0, 0);
        emit(&b, 0x67, 5, 0, 0, 32);
        emit(&b, 0x4f, 0, 5, 0, 0);
        const unsigned entry_exit = b.len;
        emit(&b, 0x95, 0, 0, 0, 0);

        /* f5_r10_only (n = 5 from frame bump alone; writes none of r6..r9, exits without restoring r10). */
        const unsigned L_r10_only = b.len;
        emit(&b, 0x07, 10, 0, 0, -64);
        emit(&b, 0xb7, 2, 0, 0, 0x501);
        emit(&b, stx8, 10, 2, -8, 0);
        emit(&b, ldx8, 3, 10, -8, 0);
        emit(&b, 0x0f, 0, 3, 0, 0);
        emit(&b, 0x95, 0, 0, 0, 0);

        /* f5_outer (n = 5): bumps r10 by -64, writes r6..r9 + stack, calls f5_inner, verifies state, exits unbumped. */
        const unsigned L_outer = b.len;
        emit(&b, 0x07, 10, 0, 0, -64);
        emit(&b, 0xb7, 6, 0, 0, 0x511);
        emit(&b, 0xb7, 7, 0, 0, 0x512);
        emit(&b, 0xb7, 8, 0, 0, 0x513);
        emit(&b, 0xb7, 9, 0, 0, 0x514);
        emit(&b, stx8, 10, 6, -8, 0);
        emit(&b, stx8, 10, 7, -16, 0);
        emit(&b, stx8, 10, 8, -24, 0);
        emit(&b, stx8, 10, 9, -32, 0);
        const unsigned call_inner = b.len; emit(&b, 0x85, 0, 1, 0, 0);
        emit(&b, ldx8, 2, 10, -8, 0);  emit(&b, 0xaf, 2, 6, 0, 0);
        emit(&b, ldx8, 3, 10, -16, 0); emit(&b, 0xaf, 3, 7, 0, 0); emit(&b, 0x4f, 2, 3, 0, 0);
        emit(&b, ldx8, 3, 10, -24, 0); emit(&b, 0xaf, 3, 8, 0, 0); emit(&b, 0x4f, 2, 3, 0, 0);
        emit(&b, ldx8, 3, 10, -32, 0); emit(&b, 0xaf, 3, 9, 0, 0); emit(&b, 0x4f, 2, 3, 0, 0);
        emit(&b, 0x67, 2, 0, 0, 32);   emit(&b, 0x4f, 0, 2, 0, 0);
        emit(&b, 0x0f, 0, 6, 0, 0);    emit(&b, 0x0f, 0, 7, 0, 0); emit(&b, 0x0f, 0, 8, 0, 0); emit(&b, 0x0f, 0, 9, 0, 0);
        emit(&b, 0x95, 0, 0, 0, 0);

        /* f5_inner (n = 5): bumps r10 by another -64, writes r6..r9 + stack, loads back, exits unbumped. */
        const unsigned L_inner = b.len;
        emit(&b, 0x07, 10, 0, 0, -64);
        emit(&b, 0xb7, 6, 0, 0, 0x521);
        emit(&b, 0xb7, 7, 0, 0, 0x522);
        emit(&b, 0xb7, 8, 0, 0, 0x523);
        emit(&b, 0xb7, 9, 0, 0, 0x524);
        emit(&b, stx8, 10, 6, -8, 0);
        emit(&b, stx8, 10, 7, -16, 0);
        emit(&b, stx8, 10, 8, -24, 0);
        emit(&b, stx8, 10, 9, -32, 0);
        emit(&b, ldx8, 2, 10, -8, 0);  emit(&b, 0x0f, 0, 2, 0, 0);
        emit(&b, ldx8, 2, 10, -16, 0); emit(&b, 0x0f, 0, 2, 0, 0);
        emit(&b, ldx8, 2, 10, -24, 0); emit(&b, 0x0f, 0, 2, 0, 0);
        emit(&b, ldx8, 2, 10, -32, 0); emit(&b, 0x0f, 0, 2, 0, 0);
        emit(&b, 0x95, 0, 0, 0, 0);

        patch_call(&b, call_r10_only, L_r10_only);
        patch_call(&b, call_outer, L_outer);
        patch_call(&b, call_inner, L_inner);

        for (unsigned mi = 0; mi < 2; mi++) {
            TrjittHostConfig cfg = { .text_vaddr = TEXT, .max_call_depth = DEPTH, .stack_frame_size = FRAME, .flags = modes[mi] };
            TrjittHostProgram *p = NULL;
            const int64_t crc = trjitt_host_compile_with_config(code, 8ULL * b.len, 0, version, &cfg, &p);
            if (crc || !p) {
                fprintf(stderr, "frame saves 5 compile failed v%u mode %u: %" PRId64 "\n", version, modes[mi], crc);
                return 1;
            }
            const size_t slen = 4U * FRAME;
            memset(stack, 0, slen);
            TrjittNativeCtx s = { .cu = 10000, .syscall_trampoline = callback,
                .stack_ptr = stack, .stack_len = slen, .stack_wptr = stack, .stack_wlen = slen };
            for (int k = 0; k < 4; k++) s.regs[6 + k] = CANARY_R[k];
            s.regs[10] = STACK + FRAME;
            const int64_t rc = trjitt_host_exec(p, &s);
            if (rc != 0 || s.exit_code != TRJITT_HOST_EXIT_OK || s.halt_pc != (uint64_t)entry_exit ||
                s.regs[0] != UINT64_C(0x2dd5) || s.regs[10] != STACK + FRAME ||
                !check_canaries(&s, CANARY_R) || !check_frame_canaries(stack, FRAME, CANARY_R) ||
                read_u64_le(stack + FRAME - 64 - 8) != UINT64_C(0x511) ||
                read_u64_le(stack + FRAME - 128 - 8) != UINT64_C(0x521)) {
                fprintf(stderr, "frame saves 5 exec failed v%u mode %u: rc=%" PRId64 " exit=%u pc=%" PRIu64 " r0=%" PRIx64 " r10=%" PRIx64 "\n",
                        version, modes[mi], rc, s.exit_code, s.halt_pc, s.regs[0], s.regs[10]);
                bad++;
            }
            trjitt_host_free(p);
        }
    }
    return bad;
}

/* Depth-32 chain of pure r0..r5 (n = 0) helpers via trjitt_host_exec_tracked and trjitt_host_exec. */
static int test_deep_n0_tracked(uint8_t *stack_plain, uint8_t *stack_tracked, size_t stack_len) {
    static const uint32_t modes[] = { 0, TRJITT_HOST_FLAG_QUICK };
    static const unsigned versions[] = { 0, 3 };
    uint8_t code[8 * 32];
    ProgBuf b = { code, 0, 32 };

    /* entry (frame 0): mark frame, invoke depth-32 chain, verify frame 0 marker after unwind. */
    emit(&b, 0xb7, 2, 0, 0, 0x7a00);
    emit(&b, 0x7b, 10, 2, -8, 0);
    emit(&b, 0x7b, 10, 2, -FRAME, 0);
    emit(&b, 0xb7, 1, 0, 0, DEEP_CHAIN);
    const unsigned call_rec = b.len; emit(&b, 0x85, 0, 1, 0, 0);
    emit(&b, 0x79, 3, 10, -8, 0);
    emit(&b, 0xa7, 3, 0, 0, 0x7a00);
    emit(&b, 0x67, 3, 0, 0, 32);
    emit(&b, 0x4f, 0, 3, 0, 0);
    const unsigned entry_exit = b.len;
    emit(&b, 0x95, 0, 0, 0, 0);

    /* rec (n = 0, touches only r0..r4): marks frame top/bottom, recurses until r1 == 1, verifies unwind. */
    const unsigned L_rec = b.len;
    emit(&b, 0xbf, 2, 1, 0, 0);           /* +0: r2 = r1 */
    emit(&b, 0x07, 2, 0, 0, 0x7a00);      /* +1: r2 += 0x7a00 */
    emit(&b, 0x7b, 10, 2, -8, 0);         /* +2: [r10 - 8] = r2 */
    emit(&b, 0x7b, 10, 2, -FRAME, 0);     /* +3: [r10 - FRAME] = r2 */
    emit(&b, 0x15, 1, 0, 3, 1);           /* +4: if r1 == 1 goto +8 */
    emit(&b, 0x07, 1, 0, 0, -1);          /* +5: r1 -= 1 */
    const unsigned self_call = b.len;
    emit(&b, 0x85, 0, 1, 0, 0);           /* +6: call rec */
    emit(&b, 0x07, 1, 0, 0, 1);           /* +7: r1 += 1 */
    emit(&b, 0x79, 3, 10, -8, 0);         /* +8: r3 = [r10 - 8] */
    emit(&b, 0xbf, 4, 1, 0, 0);           /* +9: r4 = r1 */
    emit(&b, 0x07, 4, 0, 0, 0x7a00);      /* +10: r4 += 0x7a00 */
    emit(&b, 0xaf, 3, 4, 0, 0);           /* +11: r3 ^= r4 (must be 0) */
    emit(&b, 0x67, 3, 0, 0, 32);          /* +12: r3 <<= 32 */
    emit(&b, 0x4f, 0, 3, 0, 0);           /* +13: r0 |= r3 */
    emit(&b, 0x07, 0, 0, 0, 1);           /* +14: r0 += 1 */
    emit(&b, 0x95, 0, 0, 0, 0);           /* +15: exit */

    patch_call(&b, call_rec, L_rec);
    patch_call(&b, self_call, L_rec);

    static const uint64_t ZERO_R[4] = { 0, 0, 0, 0 };
    int bad = 0;
    for (unsigned vi = 0; vi < 2; vi++) {
        const unsigned version = versions[vi];
        for (unsigned mi = 0; mi < 2; mi++) {
            TrjittHostConfig cfg = { .text_vaddr = TEXT, .max_call_depth = TRACKED_DEPTH, .stack_frame_size = FRAME, .flags = modes[mi] };
            TrjittHostProgram *p = NULL;
            const int64_t crc = trjitt_host_compile_with_config(code, 8ULL * b.len, 0, version, &cfg, &p);
            if (crc || !p) {
                fprintf(stderr, "deep n=0 compile failed v%u mode %u: %" PRId64 "\n", version, modes[mi], crc);
                return 1;
            }
            for (int zero_canaries = 0; zero_canaries < 2; zero_canaries++) {
                const uint64_t *want_r = zero_canaries ? ZERO_R : CANARY_R;
                memset(stack_plain, 0, stack_len);
                memset(stack_tracked, 0, stack_len);
                TrjittNativeCtx plain = { .cu = 10000, .syscall_trampoline = callback,
                    .stack_ptr = stack_plain, .stack_len = stack_len, .stack_wptr = stack_plain, .stack_wlen = stack_len };
                TrjittNativeCtx tracked = { .cu = 10000, .syscall_trampoline = callback,
                    .stack_ptr = stack_tracked, .stack_len = stack_len, .stack_wptr = stack_tracked, .stack_wlen = stack_len };
                for (int k = 0; k < 4; k++) plain.regs[6 + k] = tracked.regs[6 + k] = want_r[k];
                plain.regs[10] = tracked.regs[10] = STACK + FRAME;

                const int64_t rc = trjitt_host_exec(p, &plain);
                if (rc != 0 || plain.exit_code != TRJITT_HOST_EXIT_OK || plain.halt_pc != (uint64_t)entry_exit ||
                    plain.regs[0] != (uint64_t)DEEP_CHAIN || plain.regs[10] != STACK + FRAME ||
                    !check_canaries(&plain, want_r)) {
                    fprintf(stderr, "deep n=0 plain exec failed v%u mode %u zero %d: rc=%" PRId64 " exit=%u r0=%" PRIx64 " r10=%" PRIx64 "\n",
                            version, modes[mi], zero_canaries, rc, plain.exit_code, plain.regs[0], plain.regs[10]);
                    bad++;
                }
                for (unsigned d = 0; d <= DEEP_CHAIN; d++) {
                    const uint64_t want_mark = UINT64_C(0x7a00) + (d == 0 ? 0ULL : (uint64_t)(DEEP_CHAIN + 1U - d));
                    const uint64_t got_top = read_u64_le(stack_plain + (size_t)(d + 1U) * FRAME - 8U);
                    const uint64_t got_bot = read_u64_le(stack_plain + (size_t)d * FRAME);
                    if (got_top != want_mark || got_bot != want_mark) {
                        fprintf(stderr, "deep n=0 frame %u marker mismatch v%u mode %u: top=%" PRIx64 " bot=%" PRIx64 " want=%" PRIx64 "\n",
                                d, version, modes[mi], got_top, got_bot, want_mark);
                        bad++;
                        break;
                    }
                }

                uint64_t stack_end = 7ULL;
                const int ran = trjitt_host_exec_tracked(p, &tracked, &stack_end);
#if defined(__x86_64__) && defined(__linux__)
                if (ran != 1) {
                    fprintf(stderr, "deep n=0 tracked refused v%u mode %u zero %d\n", version, modes[mi], zero_canaries);
                    bad++;
                } else {
                    const uint64_t used_frames = DEEP_CHAIN + 1ULL;
                    int zero_tail = 1;
                    for (uint64_t off = stack_end; off < stack_len; off++) {
                        if (stack_tracked[off] != 0) { zero_tail = 0; break; }
                    }
                    if (memcmp(tracked.regs, plain.regs, sizeof tracked.regs) != 0 ||
                        tracked.cu != plain.cu || tracked.exit_code != plain.exit_code ||
                        tracked.halt_pc != plain.halt_pc || memcmp(stack_tracked, stack_plain, stack_len) != 0 ||
                        stack_end < used_frames * FRAME || stack_end >= (uint64_t)TRACKED_DEPTH * FRAME ||
                        (stack_end % FRAME) != 0 || (stack_end / FRAME - used_frames) > TRACKED_SLACK ||
                        !zero_tail) {
                        fprintf(stderr, "deep n=0 tracked mismatch v%u mode %u zero %d: end=%" PRIu64 " (%" PRIu64 " frames) zero_tail=%d\n",
                                version, modes[mi], zero_canaries, stack_end, stack_end / FRAME, zero_tail);
                        bad++;
                    }
                }
#else
                if (ran != 0 || stack_end != 7ULL) {
                    fprintf(stderr, "deep n=0 unexpected tracked result on non-x86-64-linux: ran=%d end=%" PRIu64 "\n", ran, stack_end);
                    bad++;
                }
#endif
            }
            trjitt_host_free(p);
        }
    }
    return bad;
}

/* Live binary code-size check: multi-helper n = 0 (r3) vs equivalent n = 4 (r9) direct-call program. */
static unsigned build_multi_helper(uint8_t *buf, unsigned cap, unsigned reg) {
    enum { HELPERS = 8 };
    ProgBuf b = { buf, 0, cap };
    unsigned calls[HELPERS];
    for (unsigned i = 0; i < HELPERS; i++) {
        calls[i] = b.len;
        emit(&b, 0x85, 0, 1, 0, 0);
    }
    emit(&b, 0x95, 0, 0, 0, 0);
    for (unsigned i = 0; i < HELPERS; i++) {
        patch_call(&b, calls[i], b.len);
        emit(&b, 0x07, reg, 0, 0, (int32_t)(i + 1U));
        emit(&b, 0x0f, 0, reg, 0, 0);
        emit(&b, 0x95, 0, 0, 0, 0);
    }
    return b.len;
}

static int test_n0_vs_n4_code_size(uint8_t *stack, size_t stack_len) {
    static const uint32_t modes[] = { 0, TRJITT_HOST_FLAG_QUICK };
    static const unsigned versions[] = { 0, 3 };
    uint8_t code0[8 * 40], code4[8 * 40];
    const unsigned len0_slots = build_multi_helper(code0, 40, 3);
    const unsigned len4_slots = build_multi_helper(code4, 40, 9);
    int bad = 0;
    for (unsigned vi = 0; vi < 2; vi++) {
        const unsigned version = versions[vi];
        for (unsigned mi = 0; mi < 2; mi++) {
            TrjittHostConfig cfg = { .text_vaddr = TEXT, .max_call_depth = 8, .stack_frame_size = FRAME, .flags = modes[mi] };
            TrjittHostProgram *p0 = NULL, *p4 = NULL;
            const int64_t rc0 = trjitt_host_compile_with_config(code0, 8ULL * len0_slots, 0, version, &cfg, &p0);
            const int64_t rc4 = trjitt_host_compile_with_config(code4, 8ULL * len4_slots, 0, version, &cfg, &p4);
            if (rc0 || rc4 || !p0 || !p4) {
                fprintf(stderr, "n0 vs n4 compile failed v%u mode %u: %" PRId64 " / %" PRId64 "\n", version, modes[mi], rc0, rc4);
                trjitt_host_free(p0); trjitt_host_free(p4);
                return 1;
            }
#if defined(__x86_64__)
            const uint64_t bytes0 = trjitt_host_code_len(p0);
            const uint64_t bytes4 = trjitt_host_code_len(p4);
            if (bytes0 == 0 || bytes0 >= bytes4) {
                fprintf(stderr, "n0 vs n4 code size failed v%u mode %u: n0=%" PRIu64 " B >= n4=%" PRIu64 " B\n",
                        version, modes[mi], bytes0, bytes4);
                bad++;
            }
#endif
            /* Execute both images to confirm exact register semantics alongside binary size elision. */
            const uint64_t seed_r3 = UINT64_C(0x1000);
            const uint64_t want_r0_0 = 8ULL * seed_r3 + 120ULL;
            const uint64_t want_r0_4 = 8ULL * CANARY_R[3] + 36ULL;
            for (int which = 0; which < 2; which++) {
                memset(stack, 0, 8U * FRAME);
                TrjittNativeCtx s = { .cu = 1000, .syscall_trampoline = callback,
                    .stack_ptr = stack, .stack_len = stack_len, .stack_wptr = stack, .stack_wlen = stack_len };
                s.regs[3] = seed_r3;
                for (int k = 0; k < 4; k++) s.regs[6 + k] = CANARY_R[k];
                s.regs[10] = STACK + FRAME;
                const int64_t rc = trjitt_host_exec(which ? p4 : p0, &s);
                const uint64_t want_r0 = which ? want_r0_4 : want_r0_0;
                const uint64_t want_r3 = which ? seed_r3 : (seed_r3 + 36ULL);
                if (rc != 0 || s.exit_code != TRJITT_HOST_EXIT_OK || s.halt_pc != 8ULL ||
                    s.regs[0] != want_r0 || s.regs[3] != want_r3 || s.cu != 1000 - 33 ||
                    s.regs[10] != STACK + FRAME || !check_canaries(&s, CANARY_R)) {
                    fprintf(stderr, "n0 vs n4 exec failed v%u mode %u which %d: rc=%" PRId64 " exit=%u r0=%" PRIx64 "/%" PRIx64 " r3=%" PRIx64 " cu=%" PRId64 "\n",
                            version, modes[mi], which, rc, s.exit_code, s.regs[0], want_r0, s.regs[3], s.cu);
                    bad++;
                }
            }
            trjitt_host_free(p0);
            trjitt_host_free(p4);
        }
    }
    return bad;
}

/* Mixed callx + direct-call program with a dead non-leader r9 write eliminated by FULL-mode DCE:
 * verifies FrameSaves reconciles rawText on callx programs so slim n = 0 direct helpers still shrink vs n = 4. */
static unsigned build_mixed_callx_helpers(uint8_t *buf, unsigned cap, unsigned version, unsigned helper_reg) {
    enum { HELPERS = 8 };
    ProgBuf b = { buf, 0, cap };
    unsigned calls[HELPERS];
    /* Block 0: leader at 0, non-leader dead write to r9 at slot 1 (eliminated by DCE in FULL mode),
     * live r1 target setup, one callx to callx_target, then 8 direct calls to helpers. */
    emit(&b, 0xb7, 0, 0, 0, 0);
    emit(&b, 0xb7, 9, 0, 0, 42);
    emit(&b, 0xb7, 9, 0, 0, 99);
    emit(&b, 0x0f, 0, 9, 0, 0);
    emit(&b, 0xb7, 1, 0, 0, 1);
    emit(&b, 0x67, 1, 0, 0, 32);
    const unsigned patch_cx = b.len;
    emit(&b, 0x07, 1, 0, 0, 0);
    emit_callx(&b, version, 1);
    for (unsigned i = 0; i < HELPERS; i++) {
        calls[i] = b.len;
        emit(&b, 0x85, 0, 1, 0, 0);
    }
    emit(&b, 0x95, 0, 0, 0, 0);

    const int32_t cx_byte_off = (int32_t)(8U * b.len);
    memcpy(b.buf + 8U * patch_cx + 4U, &cx_byte_off, 4);
    emit(&b, 0x07, 0, 0, 0, 7);
    emit(&b, 0x95, 0, 0, 0, 0);

    for (unsigned i = 0; i < HELPERS; i++) {
        patch_call(&b, calls[i], b.len);
        emit(&b, 0x07, helper_reg, 0, 0, (int32_t)(i + 1U));
        emit(&b, 0x0f, 0, helper_reg, 0, 0);
        emit(&b, 0x95, 0, 0, 0, 0);
    }
    return b.len;
}

/* Runs what is in `text` in one mode and compares it with `want`; after an exit r6..r10 are the entry function's own. */
static int text_ends_as(unsigned version, uint32_t mode, uint64_t cu, const struct end *want, uint8_t *stack, uint64_t *code_len) {
    TrjittHostConfig cfg = { .text_vaddr = TEXT, .max_call_depth = DEPTH, .stack_frame_size = FRAME, .flags = mode };
    TrjittHostProgram *p = NULL;
    const int64_t crc = trjitt_host_compile_with_config(text, 8ULL * n, 0, version, &cfg, &p);
    if (crc || !p) { fprintf(stderr, "mixed callx slim compile failed v%u mode %u: %" PRId64 "\n", version, mode, crc); return 0; }
    *code_len = trjitt_host_code_len(p);
    memset(stack, 0, DEPTH * FRAME);
    TrjittNativeCtx s = { .cu = (int64_t)cu, .syscall_trampoline = callback,
        .stack_ptr = stack, .stack_len = DEPTH * FRAME, .stack_wptr = stack, .stack_wlen = DEPTH * FRAME };
    for (int k = 1; k < 10; k++) s.regs[k] = mix(k);
    s.regs[10] = STACK + FRAME;
    const int64_t rc = trjitt_host_exec(p, &s);
    trjitt_host_free(p);
    const int ok = same_end(want, rc, &s, stack) && (want->code != TRJITT_HOST_EXIT_OK || !memcmp(s.regs + 6, want->r + 6, 5 * sizeof s.regs[0]));
    if (!ok) fprintf(stderr, "mixed callx slim exec failed v%u mode %u cu %" PRIu64 ": returned %" PRId64 ", exit %u/%d at %" PRIu64 "/%" PRIu64 " cu %" PRId64 "/%" PRIu64 " r0 %" PRIx64 "/%" PRIx64 " r9 %" PRIx64 "/%" PRIx64 "\n",
                     version, mode, cu, rc, s.exit_code, want->code, s.halt_pc, want->pc, (int64_t)s.cu, want->cu, s.regs[0], want->r[0], s.regs[9], want->r[9]);
    return ok;
}

/* What each run must give is asked of the interpreter above, and of the library's own (EXEC_SEMANTICS), at every number of units. */
static int test_mixed_callx_slim_helpers(uint8_t *stack) {
    static const uint32_t modes[] = { TRJITT_HOST_FLAG_EXEC_SEMANTICS, 0, TRJITT_HOST_FLAG_QUICK, TRJITT_HOST_FLAG_LAZY };
    static const unsigned versions[] = { 0, 3 };
    static struct end want;
#if defined(__x86_64__)
    const int lazy = 1;
#else
    const int lazy = 0;
#endif
    int bad = 0;
    for (unsigned vi = 0; vi < 2; vi++) {
        const unsigned version = versions[vi];
        for (unsigned mi = 0; mi < (lazy && version >= 3 ? 4U : 3U); mi++) {
            uint64_t bytes[2] = { 0, 0 };
            for (int which = 0; which < 2; which++) {
                n = build_mixed_callx_helpers(text, MAXN, version, which ? 9 : 3);
                if (interpret(version, 1000, &want) != TRJITT_HOST_EXIT_OK) { fprintf(stderr, "mixed callx slim: the program does not end\n"); return 1; }
                const uint64_t whole = 1000 - want.cu;
                for (uint64_t cu = 1; cu <= whole + 1; cu++) {
                    interpret(version, cu, &want);
                    if (!text_ends_as(version, modes[mi], cu, &want, stack, &bytes[which])) { bad++; break; }
                }
            }
#if defined(__x86_64__)
            if ((modes[mi] == 0 || modes[mi] == TRJITT_HOST_FLAG_QUICK) && (bytes[0] == 0 || bytes[0] >= bytes[1])) {
                fprintf(stderr, "mixed callx slim size failed v%u mode %u: n0=%" PRIu64 " B >= n4=%" PRIu64 " B\n", version, modes[mi], bytes[0], bytes[1]);
                bad++;
            }
#endif
        }
    }
    return bad;
}

int main(int argc, char **argv) {
    if (!check_same_end()) { fprintf(stderr, "callee saves: the comparison misses a difference\n"); return 1; }
    const unsigned programs = argc > 1 ? (unsigned)atoi(argv[1]) : 400, seed = argc > 2 ? (unsigned)atoi(argv[2]) : 1;
    static const uint32_t modes[] = {0, TRJITT_HOST_FLAG_QUICK, TRJITT_HOST_FLAG_LAZY};
#if defined(__x86_64__)
    const int lazy = 1;
#else
    const int lazy = 0;
#endif
    static struct end want[3]; static uint8_t stack[DEPTH * FRAME]; unsigned refused = 0, runs = 0, left = 0, ends[3][8] = {{0}}, bad = 0, wrong[3] = {0};
    for (unsigned i = 0; i < programs; i++) {
        const unsigned version = i & 1 ? 3 : 0; rng = mix(seed * 100003u + i) | 1;
        generate(version, i & 2);
        uint64_t units[3]; for (int c = 0; c < 3; c++) { units[c] = c == 0 ? 20000 : 1 + rnd(400); interpret(version, units[c], &want[c]); }   /* the same for every mode */
        /* LAZY reads a v0 call without a registry as a syscall, the others as a relative call. */
        for (unsigned m = 0; m < (lazy && version >= 3 ? 3u : 2u); m++) {
            TrjittHostConfig cfg = {.text_vaddr = TEXT, .max_call_depth = DEPTH, .stack_frame_size = FRAME, .flags = modes[m]};
            TrjittHostProgram *p; const int64_t rc = trjitt_host_compile_with_config(text, 8 * n, 0, version, &cfg, &p);
            if (rc) { if (refused++ < 3) fprintf(stderr, "program %u version %u mode %u refused: %" PRId64 "\n", i, version, modes[m], rc); continue; }
            for (int c = 0; c < 3; c++) {
                const uint64_t cu = units[c]; const struct end *w = &want[c];
                if (w->code < 0) { left++; continue; }              /* the interpreter has no answer: nothing to compare */
                TrjittNativeCtx s = {.cu = (int64_t)cu, .syscall_trampoline = callback, .stack_ptr = stack, .stack_len = sizeof stack, .stack_wptr = stack, .stack_wlen = sizeof stack};
                memset(stack, 0, sizeof stack); for (int k = 1; k < 10; k++) s.regs[k] = mix(k);
                s.regs[10] = STACK + FRAME;
                const int64_t ran = trjitt_host_exec(p, &s); runs++;
                ends[m][w->code]++;
                const int ok = same_end(w, ran, &s, stack);
                if (!ok) wrong[m]++;
                if (!ok && bad++ < 5) fprintf(stderr, "program %u version %u mode %u cu %" PRIu64 ": returned %" PRId64 ", exit %d/%d at %" PRIu64 "/%" PRIu64 " cu %" PRId64 "/%" PRIu64 " r0 %" PRIx64 "/%" PRIx64 "\n",
                    i, version, modes[m], cu, ran, (int)s.exit_code, w->code, s.halt_pc, w->pc, (int64_t)s.cu, w->cu, s.regs[0], w->r[0]);
            }
            trjitt_host_free(p);
        }
    }
    if (bad) fprintf(stderr, "wrong by mode: %u %u %u\n", wrong[0], wrong[1], wrong[2]);
    unsigned sum[8] = {0}, unseen = 0;
    static const unsigned need[] = {TRJITT_HOST_EXIT_OK, TRJITT_HOST_EXIT_OOC, TRJITT_HOST_EXIT_CALL_DEPTH};
    for (unsigned m = 0; m < (lazy ? 3u : 2u); m++) for (unsigned k = 0; k < 3; k++) {
        sum[need[k]] += ends[m][need[k]];
        if (!ends[m][need[k]] && programs >= 100) { fprintf(stderr, "mode %u never ended with %u\n", modes[m], need[k]); unseen++; }
    }
    static uint8_t big_stack[TRACKED_DEPTH * FRAME];
    static uint8_t tracked_stack[TRACKED_DEPTH * FRAME];
    unsigned targeted_bad = 0;
    targeted_bad += (unsigned)test_callx_stub_size(big_stack, sizeof big_stack);
    targeted_bad += (unsigned)test_callx_targets_and_faults(big_stack, sizeof big_stack);
    targeted_bad += (unsigned)test_frame_saves_0_to_4(big_stack, sizeof big_stack);
    targeted_bad += (unsigned)test_frame_saves_5_dynamic(big_stack);
    targeted_bad += (unsigned)test_deep_n0_tracked(big_stack, tracked_stack, sizeof big_stack);
    targeted_bad += (unsigned)test_n0_vs_n4_code_size(big_stack, sizeof big_stack);
    targeted_bad += (unsigned)test_mixed_callx_slim_helpers(big_stack);

    printf("callee saves: %u runs, %u wrong, %u targeted bad; ended ok %u, out of units %u, too deep %u; %u left the text, %u images refused\n",
           runs, bad, targeted_bad, sum[TRJITT_HOST_EXIT_OK], sum[TRJITT_HOST_EXIT_OOC], sum[TRJITT_HOST_EXIT_CALL_DEPTH], left, refused);
    return bad || targeted_bad || refused || unseen || !runs;
}
