/* SPDX-License-Identifier: Apache-2.0 */
/* pool_fission_asm.h: the x86-64 assembler of the code generators for tapes, callees and counts. */
#ifndef TRJITT_POOL_FISSION_ASM_H
#define TRJITT_POOL_FISSION_ASM_H

#include "pool_fission_internal.h"

#include <stdlib.h>
#include <string.h>

/* Each of the files that write code uses some of these. */
#pragma GCC diagnostic push
#pragma GCC diagnostic ignored "-Wunused-function"
#pragma GCC diagnostic ignored "-Wunused-const-variable"

enum { RAX, RCX, RDX, RBX, RSP, RBP, RSI, RDI, R8, R9, R10, R11, R12, R13, R14, R15 };
enum { CC_B = 2, CC_AE = 3, CC_E = 4, CC_NE = 5, CC_BE = 6, CC_A = 7, CC_S = 8, CC_L = 12, CC_GE = 13, CC_LE = 14, CC_G = 15 };
enum { X_ADD = 0, X_OR = 1, X_ADC = 2, X_SBB = 3, X_AND = 4, X_SUB = 5, X_XOR = 6, X_CMP = 7 };

typedef struct FxAsm { uint8_t *p; size_t n, cap; int bad; } FxAsm;

/* An operand: a register, memory at a register plus displacement, or a constant. */
typedef struct FxX { uint8_t kind, r; int32_t disp; uint64_t c; } FxX;
enum { X_REG, X_MEM, X_IMM };

static void a_b(FxAsm *a, uint8_t b) {
    if (a->n == a->cap) {
        const size_t cap = a->cap ? a->cap * 2U : 8192U;
        uint8_t *p = (uint8_t *)realloc(a->p, cap);
        if (!p) { a->bad = 1; return; }
        a->p = p; a->cap = cap;
    }
    a->p[a->n++] = b;
}
static void a_32(FxAsm *a, uint32_t x) { for (int i = 0; i < 4; i++) a_b(a, (uint8_t)(x >> (8 * i))); }
static void a_64(FxAsm *a, uint64_t x) { for (int i = 0; i < 8; i++) a_b(a, (uint8_t)(x >> (8 * i))); }
static inline FxX x_reg(uint8_t r) { FxX x = { X_REG, r, 0, 0ULL }; return x; }
static inline FxX x_mem(uint8_t r, int32_t d) { FxX x = { X_MEM, r, d, 0ULL }; return x; }
static inline FxX x_imm(uint64_t c) { FxX x = { X_IMM, 0U, 0, c }; return x; }
static inline int x_s32(uint64_t c) { return (int64_t)c == (int64_t)(int32_t)(uint32_t)c; }

/* ModRM (and SIB, displacement) of `reg` with register or memory `m`. */
static void a_modrm(FxAsm *a, uint8_t reg, FxX m) {
    if (m.kind == X_REG) { a_b(a, (uint8_t)(0xC0U | ((reg & 7U) << 3) | (m.r & 7U))); return; }
    const int d8 = m.disp >= -128 && m.disp <= 127;
    a_b(a, (uint8_t)((d8 ? 0x40U : 0x80U) | ((reg & 7U) << 3) | (m.r & 7U)));
    if ((m.r & 7U) == 4U) a_b(a, 0x24U);
    if (d8) a_b(a, (uint8_t)m.disp); else a_32(a, (uint32_t)m.disp);
}
/* [pre] REX [0F] op /r. `w`: 64-bit; `force`: a REX even when it says nothing (byte registers). */
static void a_op(FxAsm *a, int pre, int w, int force, int esc, uint8_t op, uint8_t reg, FxX m) {
    if (pre) a_b(a, (uint8_t)pre);
    const uint8_t rex = (uint8_t)(0x40U | (w ? 8U : 0U) | ((reg >> 3) << 2) | (m.r >> 3));
    if (rex != 0x40U || force) a_b(a, rex);
    if (esc) a_b(a, 0x0FU);
    a_b(a, op);
    a_modrm(a, reg, m);
}
static void a_movi(FxAsm *a, uint8_t r, uint64_t c) {
    if (c == 0ULL) { a_op(a, 0, 0, 0, 0, 0x31U, r, x_reg(r)); return; }     /* clobbers the flags */
    if (c <= 0xFFFFFFFFULL) { if (r >> 3) a_b(a, 0x41U); a_b(a, (uint8_t)(0xB8U | (r & 7U))); a_32(a, (uint32_t)c); return; }
    if (x_s32(c)) { a_op(a, 0, 1, 0, 0, 0xC7U, 0U, x_reg(r)); a_32(a, (uint32_t)c); return; }
    a_b(a, (uint8_t)(0x48U | (r >> 3))); a_b(a, (uint8_t)(0xB8U | (r & 7U))); a_64(a, c);
}
static void a_mov(FxAsm *a, uint8_t r, FxX s) {
    if (s.kind == X_IMM) a_movi(a, r, s.c);
    else if (s.kind == X_MEM || s.r != r) a_op(a, 0, 1, 0, 0, 0x8BU, r, s);
}
static void a_mov32(FxAsm *a, uint8_t r, FxX s) {
    if (s.kind == X_IMM) a_movi(a, r, (uint32_t)s.c); else a_op(a, 0, 0, 0, 0, 0x8BU, r, s);
}
static void a_store(FxAsm *a, FxX m, uint8_t r) { a_op(a, 0, 1, 0, 0, 0x89U, r, m); }
static void a_alui(FxAsm *a, int w, uint8_t ext, FxX d, int32_t c) {
    const int s8 = c >= -128 && c <= 127;
    a_op(a, 0, w, 0, 0, s8 ? 0x83U : 0x81U, ext, d);
    if (s8) a_b(a, (uint8_t)c); else a_32(a, (uint32_t)c);
}
/* `d op= s`; a constant that does not fit goes through `tmp`. */
static void a_alu(FxAsm *a, int w, uint8_t ext, uint8_t d, FxX s, uint8_t tmp) {
    if (s.kind == X_IMM) {
        if (!w) { a_alui(a, 0, ext, x_reg(d), (int32_t)(uint32_t)s.c); return; }
        if (x_s32(s.c)) { a_alui(a, 1, ext, x_reg(d), (int32_t)(uint32_t)s.c); return; }
        a_movi(a, tmp, s.c);
        s = x_reg(tmp);
    }
    a_op(a, 0, w, 0, 0, (uint8_t)(ext * 8U + 3U), d, s);
}
static void a_shifti(FxAsm *a, int w, uint8_t ext, uint8_t d, uint8_t n) { a_op(a, 0, w, 0, 0, 0xC1U, ext, x_reg(d)); a_b(a, n); }
static void a_shiftcl(FxAsm *a, int w, uint8_t ext, uint8_t d) { a_op(a, 0, w, 0, 0, 0xD3U, ext, x_reg(d)); }
static void a_test(FxAsm *a, int w, uint8_t r, uint8_t s) { a_op(a, 0, w, 0, 0, 0x85U, s, x_reg(r)); }
static size_t a_jcc(FxAsm *a, int cc) { a_b(a, 0x0FU); a_b(a, (uint8_t)(0x80 | cc)); a_32(a, 0U); return a->n; }
static size_t a_jmp(FxAsm *a) { a_b(a, 0xE9U); a_32(a, 0U); return a->n; }
static void a_link(FxAsm *a, size_t from, size_t to) {
    const uint32_t d = (uint32_t)(int32_t)((int64_t)to - (int64_t)from);
    if (!a->bad) memcpy(a->p + from - 4U, &d, 4U);
}
static void a_here(FxAsm *a, size_t from) { a_link(a, from, a->n); }
static void a_setcc(FxAsm *a, int cc, uint8_t d) {      /* d = cc ? 1 : 0, through cl */
    a_b(a, 0x0FU); a_b(a, (uint8_t)(0x90 | cc)); a_b(a, 0xC1U);
    a_op(a, 0, 0, 0, 1, 0xB6U, d, x_reg(RCX));
}

static const uint8_t FX_SAVED[6] = { RBX, RBP, R12, R13, R14, R15 };
static void a_enter(FxAsm *a, size_t *frame_at) {
    for (int i = 0; i < 6; i++) { if (FX_SAVED[i] >> 3) a_b(a, 0x41U); a_b(a, (uint8_t)(0x50U | (FX_SAVED[i] & 7U))); }
    a_op(a, 0, 1, 0, 0, 0x81U, X_SUB, x_reg(RSP)); a_32(a, 0U);
    *frame_at = a->n;
}
static void a_leave(FxAsm *a, size_t *frame_at) {
    a_op(a, 0, 1, 0, 0, 0x81U, X_ADD, x_reg(RSP)); a_32(a, 0U);
    *frame_at = a->n;
    for (int i = 5; i >= 0; i--) { if (FX_SAVED[i] >> 3) a_b(a, 0x41U); a_b(a, (uint8_t)(0x58U | (FX_SAVED[i] & 7U))); }
    a_b(a, 0xC3U);
}

#pragma GCC diagnostic pop

#endif
