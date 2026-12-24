/*
 * pool_fission_jit.c
 * Tapes and the callees they re-run, interpreted (`fx_tape_run`) and as x86-64 code.
 *
 * A tape is straight-line code on 64-bit values, each defined once. The generator allocates nine
 * registers by next use, folds a comparison into the guard that follows it, and divides 128-bit
 * numbers with the hardware divider when the divisor fits 64 bits. A callee is sBPF with branches
 * and calls of its own; its code keeps the ten registers in ten registers, adds each basic
 * block's instruction count on entry, and reaches memory only at addresses that a dataflow pass
 * has shown to be constants naming initialized bytes. Anything else is left to the interpreter.
 */
#define _GNU_SOURCE
#include "pool_fission_internal.h"

#include <pthread.h>
#include <stdio.h>
#include <sys/mman.h>
#include <unistd.h>

#define FX_MM_STACK 0x200000000ULL
#define FX_MM_HEAP  0x300000000ULL
#define FX_CALLEE_LIMIT 24000U          /* instructions, as `fx_call_replay` */

/* ---- the interpreter ----------------------------------------------------------------------------- */

static inline __attribute__((always_inline)) int64_t fx_tape_step(const FxTapeX *t, void *mem, const uint64_t *params, uint64_t *out, uint64_t *v, uint32_t *where) {
    uint64_t *const r = v + t->n_params + t->n_consts;
    struct { uint8_t *at; uint32_t w; uint64_t val; } st[FX_MAX_STORES];
    uint32_t n_st = 0U;
    /* only the environment, which is the caller's own, is written through a slot */
    #define PLACE(o_) ((t->kind == FX_TAPE_PATH) ? (uint8_t *)(uintptr_t)fx_slot_at((const FxSlots *)mem, (o_)->imm >> 24, (o_)->imm & 0xFFFFFFU) : (uint8_t *)mem + (o_)->imm)
    FxLogAt log;
    memset(&log, 0, sizeof(log));
    uint8_t *const log_at = (uint8_t *)out + FX_LOG_AT;
    __uint128_t acca = 0, accb = 0;
    if (t->n_params) memcpy(v, params, (size_t)t->n_params * 8U);
    if (t->n_consts) memcpy(v + t->n_params, t->consts, (size_t)t->n_consts * 8U);
    FxCallBlk blk;
    int64_t steps = 0;
    for (uint32_t i = 0U; i < t->n_ops; i++) {
        const TrjittFissionOp *o = &t->ops[i];
        switch (o->op) {
            case TRJITT_FX_LOAD:
                if (t->kind == FX_TAPE_POST) r[i] = ((const uint64_t *)mem)[o->d];
                else if (t->kind == FX_TAPE_PATH) { uint64_t x = 0ULL; memcpy(&x, PLACE(o), o->aux); r[i] = x; }
                else { uint64_t x = 0ULL; memcpy(&x, (const uint8_t *)mem + o->imm, o->aux); r[i] = x; out[o->d] = x; }
                break;
            case TRJITT_FX_ADD: r[i] = v[o->a] + v[o->b]; break;
            case TRJITT_FX_SUB: r[i] = v[o->a] - v[o->b]; break;
            case TRJITT_FX_MUL: r[i] = v[o->a] * v[o->b]; break;
            case TRJITT_FX_OR:  r[i] = v[o->a] | v[o->b]; break;
            case TRJITT_FX_AND: r[i] = v[o->a] & v[o->b]; break;
            case TRJITT_FX_SHL: r[i] = v[o->a] << (v[o->b] & 63ULL); break;
            case TRJITT_FX_SHR: r[i] = v[o->a] >> (v[o->b] & 63ULL); break;
            case TRJITT_FX_EQ:  r[i] = v[o->a] == v[o->b]; break;
            case TRJITT_FX_NE:  r[i] = v[o->a] != v[o->b]; break;
            case TRJITT_FX_LTU: r[i] = v[o->a] < v[o->b]; break;
            case TRJITT_FX_LEU: r[i] = v[o->a] <= v[o->b]; break;
            case TRJITT_FX_GUARD: if ((v[o->a] != 0ULL) != (o->aux != 0U)) { *where = i; return 0; } break;
            case TRJITT_FX_RANGE: if (v[o->a] - v[o->b] > v[o->c]) { *where = i; return 0; } r[i] = v[o->a]; break;
            case TRJITT_FX_LOADX: { uint64_t x = 0ULL; memcpy(&x, PLACE(o) + (int64_t)v[o->b], o->aux); r[i] = x; break; }
            case TRJITT_FX_STORE: case TRJITT_FX_STOREX:
                if (t->kind == FX_TAPE_PATH && fx_is_logged(o)) {
                    const uint32_t at = fx_log_step(&log, o);
                    if (log.fresh && log.run.moves) memcpy(log_at + at - 8U, &v[o->b], 8U);
                    memcpy(log_at + at, &v[o->a], o->aux);
                    break;
                }
                st[n_st].at = PLACE(o) + (o->op == TRJITT_FX_STOREX ? (int64_t)v[o->b] : 0); st[n_st].w = o->aux; st[n_st].val = v[o->a]; n_st++;
                break;
            case TRJITT_FX_OUT: out[o->imm] = v[o->a]; break;
            case TRJITT_FX_UDIVMOD128:
                if ((v[o->c] | v[o->d]) == 0ULL) { *where = i; return 0; }
                fx_udivmod128(v[o->a], v[o->b], v[o->c], v[o->d], &r[i]);
                break;
            case TRJITT_FX_CALLF: {
                const FxTapeCall *c = &t->calls[o->imm];
                for (uint32_t j = 0U; j < 5U; j++) blk.reg[j] = v[c->reg[j]];
                for (uint32_t j = 0U; j < c->n_in; j++) blk.in[j] = v[c->in[j]];
                steps = t->call(c->ctx, &blk);
                if (steps < 0) { *where = i; return 0; }
                r[i] = blk.r0;
                break;
            }
            case TRJITT_FX_CALLOUT: r[i] = (o->aux < t->calls[o->imm].n_out) ? blk.out[o->aux] : (uint64_t)steps; break;
            case TRJITT_FX_PART: case TRJITT_FX_NOP: break;
            case TRJITT_FX_ROLOAD: {
                const TrjittSimdProgram *p = t->ro[o->imm];
                const uint64_t base = (p->sbpf_ver == 3U) ? 0ULL : p->rodata_vaddr, a = v[o->a] - base;
                if (v[o->a] < base || a > p->rodata_len || p->rodata_len - a < o->aux || !p->rodata_owned) { *where = i; return 0; }
                r[i] = 0ULL;
                memcpy(&r[i], p->rodata_owned + a, o->aux);
                break;
            }
            case TRJITT_FX_ACCZ: acca = 0; accb = 0; break;
            case TRJITT_FX_ACCA: acca += v[o->a]; break;
            case TRJITT_FX_ACCB: accb += v[o->a]; break;
            case TRJITT_FX_ACCEQ: r[i] = (acca == accb); break;
            default: r[i] = fx_eval_op(o->op, v[o->a], fx_op_is_binary(o->op) ? v[o->b] : 0ULL); break;
        }
    }
    #undef PLACE
    for (uint32_t k = 0U; k < n_st; k++) memcpy(st[k].at, &st[k].val, st[k].w);
    return 1;
}
int64_t fx_tape_run(const FxTapeX *t, void *mem, const uint64_t *params, uint64_t *out, uint64_t *v) {
    uint32_t where = 0U;
    return fx_tape_step(t, mem, params, out, v, &where);
}
uint32_t fx_tape_where(const FxTapeX *t, void *mem, const uint64_t *params, uint64_t *out, uint64_t *v) {
    uint32_t where = 0U;
    return fx_tape_step(t, mem, params, out, v, &where) ? UINT32_MAX : where;
}

const FxLog *fx_log_of(const TrjittFissionOp *ops, uint32_t n_ops, uint32_t n_leaf, void *(*take)(void *user, size_t n), void *user) {
    uint32_t n = 0U;
    for (uint32_t i = 0U; i < n_ops; i++) {
        const TrjittFissionOp *o = &ops[i];
        const uint32_t slot = o->imm >> 24, off = o->imm & 0xFFFFFFU;
        n += (uint32_t)fx_is_logged(o);
        /* lamports and data are not next to each other, and only data is ever reached through a window */
        if ((o->op == TRJITT_FX_LOAD || o->op == TRJITT_FX_STORE) && fx_is_lamports(slot, off) && off + o->aux > 8U) return NULL;
        if ((o->op == TRJITT_FX_LOADX || o->op == TRJITT_FX_STOREX) && fx_is_lamports(slot, off)) return NULL;
        if (o->op == TRJITT_FX_STOREX && !fx_is_logged(o)) return NULL;
    }
    if (n_leaf > 8U) return NULL;
    FxLog *l = (FxLog *)take(user, sizeof(FxLog) + ((size_t)n + 1U) * sizeof(FxLogRun));
    if (!l) return NULL;
    memset(l, 0, sizeof(*l));
    FxLogAt at;
    memset(&at, 0, sizeof(at));
    uint32_t nr = 0U, first = 0U, most = 0U;
    for (uint32_t i = 0U; i < n_ops; i++) {
        const TrjittFissionOp *o = &ops[i];
        if (o->op == FX_OP_END) {
            if (o->imm >= n_leaf) return NULL;
            l->first[o->imm] = (uint16_t)first; l->n[o->imm] = (uint16_t)(nr - first);
            first = nr;
            memset(&at, 0, sizeof(at));
        }
        if (!fx_is_logged(o)) continue;
        (void)fx_log_step(&at, o);
        if (at.fresh) nr++;
        if (at.end > FX_LOG_BYTES) return NULL;
        if (at.end > most) most = at.end;
        l->run[nr - 1U] = at.run;
    }
    if (n_leaf == 0U) l->n[0] = (uint16_t)nr;
    l->words = (FX_LOG_AT + most + 7U) / 8U;
    return l;
}

/* ---- memory for code -------------------------------------------------------------------------------- */

#define FX_CODE_ARENA (64U << 20)

typedef struct FxCodeMap { void *p; size_t len; struct FxCodeMap *next; } FxCodeMap;
struct FxCode {
    pthread_mutex_t mu;
    uint8_t   *w, *x;           /* one memory seen twice: writable here, executable there */
    size_t     used;
    FxCodeMap *maps;            /* without that: a mapping per function, made executable once written */
    size_t     cap;
    /* shared between processes (`fx_code_new_shared`) */
    const void *const *calls;
    FxArena   *data;
    struct { const TrjittSimdProgram *p; const uint8_t *at; } ro[64];
    uint32_t   n_ro;
};

FxCode *fx_code_new(void) {
    FxCode *c = (FxCode *)calloc(1U, sizeof(*c));
    if (!c) return NULL;
    pthread_mutex_init(&c->mu, NULL);
#if defined(__linux__)
    const int fd = memfd_create("trjitt-fission", MFD_CLOEXEC);
    if (fd >= 0) {
        if (ftruncate(fd, (off_t)FX_CODE_ARENA) == 0) {
            void *w = mmap(NULL, FX_CODE_ARENA, PROT_READ | PROT_WRITE, MAP_SHARED, fd, 0);
            void *x = mmap(NULL, FX_CODE_ARENA, PROT_READ | PROT_EXEC, MAP_SHARED, fd, 0);
            if (w != MAP_FAILED && x != MAP_FAILED) { c->w = (uint8_t *)w; c->x = (uint8_t *)x; c->cap = FX_CODE_ARENA; }
            else {
                if (w != MAP_FAILED) munmap(w, FX_CODE_ARENA);
                if (x != MAP_FAILED) munmap(x, FX_CODE_ARENA);
            }
        }
        close(fd);
    }
#endif
    return c;
}
void fx_code_free(FxCode *c) {
    if (!c) return;
    if (c->w && !c->calls) { munmap(c->w, FX_CODE_ARENA); munmap(c->x, FX_CODE_ARENA); }
    while (c->maps) { FxCodeMap *n = c->maps->next; munmap(c->maps->p, c->maps->len); free(c->maps); c->maps = n; }
    pthread_mutex_destroy(&c->mu);
    free(c);
}
void fx_code_reset(FxCode *c) {
    if (!c) return;
    while (c->maps) { FxCodeMap *n = c->maps->next; munmap(c->maps->p, c->maps->len); free(c->maps); c->maps = n; }
    c->used = 0U;
}
size_t fx_code_bytes(const FxCode *c) { return c ? c->used : 0U; }
size_t fx_code_room(const FxCode *c) { return c && c->w ? c->cap - c->used : 0U; }
int fx_code_runs(const FxCode *c) { return c && !(c->calls && c->w == c->x); }

FxCode *fx_code_new_shared(void *w, void *x, size_t size, const void *const *calls, FxArena *data) {
    FxCode *c = (FxCode *)calloc(1U, sizeof(*c));
    if (!c) return NULL;
    pthread_mutex_init(&c->mu, NULL);
    c->w = (uint8_t *)w; c->x = (uint8_t *)x; c->cap = size;
    c->calls = calls; c->data = data;
    return c;
}

#if defined(__x86_64__)
/* The read-only data of `p` where generated code finds it, or NULL. */
static const uint8_t *fx_code_rodata(FxCode *c, const TrjittSimdProgram *p) {
    if (!c->calls || !p->rodata_owned) return p->rodata_owned;
    for (uint32_t i = 0U; i < c->n_ro; i++) if (c->ro[i].p == p) return c->ro[i].at;
    if (c->n_ro == sizeof(c->ro) / sizeof(c->ro[0])) return NULL;
    uint8_t *at = (uint8_t *)fx_arena_take(c->data, (size_t)p->rodata_len + 8U, 64U);
    if (!at) return NULL;
    memcpy(at, p->rodata_owned, (size_t)p->rodata_len);
    c->ro[c->n_ro].p = p; c->ro[c->n_ro++].at = at;
    return at;
}

#endif

void *fx_code_publish(FxCode *c, const uint8_t *code, size_t n) {
    if (!c || !n) return NULL;
    void *at = NULL;
    pthread_mutex_lock(&c->mu);
    if (c->w && c->used + n + 64U <= c->cap) {
        memcpy(c->w + c->used, code, n);
        at = c->x + c->used;
        c->used += (n + 63U) & ~(size_t)63U;
    } else if (!c->calls) {
        const size_t page = (size_t)sysconf(_SC_PAGESIZE), len = (n + page - 1U) & ~(page - 1U);
#if defined(__APPLE__) && defined(__aarch64__)
        void *p = mmap(NULL, len, PROT_READ | PROT_WRITE | PROT_EXEC, MAP_PRIVATE | MAP_ANONYMOUS | MAP_JIT, -1, 0);
#else
        void *p = mmap(NULL, len, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
#endif
        FxCodeMap *m = (FxCodeMap *)malloc(sizeof(*m));
        if (p != MAP_FAILED && m) {
#if defined(__APPLE__) && defined(__aarch64__)
            pthread_jit_write_protect_np(0);
            memcpy(p, code, n);
            pthread_jit_write_protect_np(1);
            if (1) {
#else
            memcpy(p, code, n);
            if (mprotect(p, len, PROT_READ | PROT_EXEC) == 0) {
#endif
                m->p = p; m->len = len; m->next = c->maps; c->maps = m;
                c->used += len;
                at = p; m = NULL; p = MAP_FAILED;
            }
        }
        if (p != MAP_FAILED) munmap(p, len);
        free(m);
    }
    pthread_mutex_unlock(&c->mu);
    if (at) __builtin___clear_cache((char *)at, (char *)at + n);
    return at;
}

#if defined(__x86_64__)

/* ---- an assembler ------------------------------------------------------------------------------------- */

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
/* Calls entry `i` of the table, or `f` itself in code that stays in this process. */
static void a_callp(FxAsm *a, const FxCode *c, uint32_t i, const void *f) {
    a_movi(a, RAX, (uint64_t)(uintptr_t)(c->calls ? (const void *)&c->calls[i] : f));
    a_b(a, 0xFFU); a_b(a, c->calls ? 0x10U : 0xD0U);        /* call [rax] : call rax */
}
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

/* ---- tapes ----------------------------------------------------------------------------------------------- */

/* mem in rdi, parameters in rsi, out in r8; rax, rcx, rdx are scratch. */
static const uint8_t FX_POOL[9] = { RBX, RBP, R12, R13, R14, R15, R9, R10, R11 };
#define FX_CALLER_SAVED ((1U << R9) | (1U << R10) | (1U << R11))
#define FRAME_BLK  0
#define FRAME_TMP  ((int32_t)sizeof(FxCallBlk))     /* 8 words: a division out of line */
#define FRAME_SAVE (FRAME_TMP + 64)                 /* 8 words: registers a call may change */
#define FRAME_SLOT (FRAME_SAVE + 64)

typedef struct FxGen {
    FxAsm     a;
    FxCode   *code;
    const FxTapeX *t;
    uint32_t  base, nv;
    int8_t   *reg;              /* per value: its register, or -1 */
    int32_t  *slot;             /* per value: its stack slot, or -1 */
    uint32_t *use, *use_at, *use_end;   /* positions of its uses, ascending */
    int32_t   holds[16];        /* per register: value + 1 */
    uint32_t  n_slots;
    size_t   *fail; uint32_t n_fail;
    size_t   *slow_from; uint32_t *slow_op; uint32_t n_slow;
    /* a FORK: where its other side is jumped to from, and what was where */
    struct { size_t from; int8_t *reg; int32_t *slot; uint32_t *use_at; int32_t holds[16]; } fork[FX_TREE_FORKS];
    size_t    end[FX_TREE_FORKS + 1U]; uint32_t n_end;
    size_t    skip;             /* where the block being written is jumped over from */
    FxLogAt   log;
} FxGen;

static inline uint32_t g_left(const FxGen *g, uint32_t v) { return g->use_end[v] - g->use_at[v]; }
static inline int g_const(const FxGen *g, uint32_t v) { return v >= g->t->n_params && v < g->base; }
static inline uint64_t g_cval(const FxGen *g, uint32_t v) { return g->t->consts[v - g->t->n_params]; }

static FxX g_x(FxGen *g, uint32_t v) {
    if (g_const(g, v)) return x_imm(g_cval(g, v));
    if (g->reg[v] >= 0) return x_reg((uint8_t)g->reg[v]);
    if (v < g->t->n_params) return x_mem(RSI, (int32_t)(v * 8U));
    if (g->slot[v] < 0) { g->a.bad = 1; return x_reg(RAX); }
    return x_mem(RSP, FRAME_SLOT + 8 * g->slot[v]);
}
/* As `g_x`, but never a constant that needs 64 bits. */
static FxX g_x32(FxGen *g, uint32_t v, uint8_t tmp) {
    FxX x = g_x(g, v);
    if (x.kind == X_IMM && !x_s32(x.c)) { a_movi(&g->a, tmp, x.c); return x_reg(tmp); }
    return x;
}
static void g_spill(FxGen *g, uint8_t r) {
    const int32_t v = g->holds[r] - 1;
    if (v < 0) return;
    if (g_left(g, (uint32_t)v) != 0U && (uint32_t)v >= g->t->n_params && g->slot[v] < 0) {
        g->slot[v] = (int32_t)g->n_slots++;
        a_store(&g->a, x_mem(RSP, FRAME_SLOT + 8 * g->slot[v]), r);
    }
    g->reg[v] = -1; g->holds[r] = 0;
}
/* A register for a new value; those in `keep` stay as they are. */
static uint8_t g_take(FxGen *g, uint32_t keep) {
    uint8_t best = 0xFFU;
    uint32_t far = 0U;
    for (uint32_t i = 0U; i < 9U; i++) {
        const uint8_t r = FX_POOL[i];
        if ((keep >> r) & 1U) continue;
        if (!g->holds[r]) return r;
        const uint32_t v = (uint32_t)(g->holds[r] - 1);
        const uint32_t next = g_left(g, v) ? g->use[g->use_at[v]] : UINT32_MAX;
        if (best == 0xFFU || next > far) { best = r; far = next; }
    }
    if (best == 0xFFU) { g->a.bad = 1; return RBX; }
    g_spill(g, best);
    return best;
}
static void g_bind(FxGen *g, uint32_t v, uint8_t r) { g->holds[r] = (int32_t)v + 1; g->reg[v] = (int8_t)r; }
static inline uint32_t g_bit(const FxGen *g, uint32_t v) { return (!g_const(g, v) && g->reg[v] >= 0) ? 1U << g->reg[v] : 0U; }
/* One use of `v` is behind us. */
static void g_used(FxGen *g, uint32_t v) {
    if (g_const(g, v)) return;
    if (g->use_at[v] < g->use_end[v]) g->use_at[v]++;
    if (g_left(g, v) == 0U && g->reg[v] >= 0) { g->holds[(uint8_t)g->reg[v]] = 0; g->reg[v] = -1; }
}
static void g_fail(FxGen *g, int cc) { g->fail[g->n_fail++] = a_jcc(&g->a, cc); }

/* The destination register of `self = v op ...`, already holding `v`. Consumes the use of `v`. */
static uint8_t g_dst_from(FxGen *g, uint32_t self, uint32_t v, uint32_t other) {
    uint8_t d;
    if (!g_const(g, v) && g->reg[v] >= 0 && g_left(g, v) == 1U && v != other) {
        d = (uint8_t)g->reg[v];
        g_used(g, v);
    } else {
        d = g_take(g, g_bit(g, v) | (other != UINT32_MAX ? g_bit(g, other) : 0U));
        a_mov(&g->a, d, g_x(g, v));
        g_used(g, v);
    }
    g_bind(g, self, d);
    return d;
}

/* Flags of `x op y`; returns the condition under which the comparison is true. */
static int g_compare(FxGen *g, uint8_t op, uint32_t x, uint32_t y) {
    static const uint8_t cc[6]  = { CC_E, CC_NE, CC_B, CC_BE, CC_L, CC_LE };
    static const uint8_t ccs[6] = { CC_E, CC_NE, CC_A, CC_AE, CC_G, CC_GE };
    FxAsm *a = &g->a;
    if (op == TRJITT_FX_SET) {
        a_mov(a, RAX, g_x(g, x));
        a_alu(a, 1, X_AND, RAX, g_x(g, y), RCX);
        return CC_NE;
    }
    int c = cc[op - TRJITT_FX_EQ];
    if (g_const(g, x)) { const uint32_t t = x; x = y; y = t; c = ccs[op - TRJITT_FX_EQ]; }
    FxX l = g_x(g, x), r = g_x32(g, y, RCX);
    if (l.kind == X_IMM) { a_movi(a, RAX, l.c); l = x_reg(RAX); }
    if (r.kind == X_IMM && r.c == 0ULL && l.kind == X_REG) a_test(a, 1, l.r, l.r);
    else if (r.kind == X_IMM) a_alui(a, 1, X_CMP, l, (int32_t)(uint32_t)r.c);
    else if (l.kind == X_REG) a_op(a, 0, 1, 0, 0, 0x3BU, l.r, r);
    else if (r.kind == X_REG) a_op(a, 0, 1, 0, 0, 0x39U, r.r, l);
    else { a_mov(a, RAX, l); a_op(a, 0, 1, 0, 0, 0x3BU, RAX, r); }
    return c;
}

__attribute__((noinline)) static void fx_div_slow(uint64_t t[8]) { fx_udivmod128(t[0], t[1], t[2], t[3], &t[4]); }
__attribute__((noinline)) static uint64_t fx_op_slow(uint64_t op, uint64_t a, uint64_t b) { return fx_eval_op((uint8_t)op, a, b); }
void fx_code_calls(const void **table) {
    table[FX_FN_OP_SLOW]  = (const void *)(uintptr_t)fx_op_slow;
    table[FX_FN_DIV_SLOW] = (const void *)(uintptr_t)fx_div_slow;
}

static void g_save_regs(FxGen *g, int restore) {
    static const uint8_t r[6] = { RDI, RSI, R8, R9, R10, R11 };
    for (int i = 0; i < 6; i++) {
        const FxX m = x_mem(RSP, FRAME_SAVE + 8 * i);
        if (restore) a_mov(&g->a, r[i], m); else a_store(&g->a, m, r[i]);
    }
}

static int g_operands(const FxTapeX *t, const TrjittFissionOp *o, uint32_t u[5U + FX_CALL_MAX_IN]) {
    int n = 0;
    switch (o->op) {
        case TRJITT_FX_LOAD: case TRJITT_FX_NOP: case TRJITT_FX_PART: case TRJITT_FX_CALLOUT:
        case TRJITT_FX_ACCZ: case TRJITT_FX_ACCEQ: case FX_OP_ELSE: case FX_OP_END:
        case FX_OP_SAME: case FX_OP_SEG: case FX_OP_SKIP: case FX_OP_JOIN: case FX_OP_SAVED: return 0;
        case TRJITT_FX_UDIVMOD128: u[n++] = o->a; u[n++] = o->b; u[n++] = o->c; u[n++] = o->d; return n;
        case TRJITT_FX_RANGE: u[n++] = o->a; u[n++] = o->b; u[n++] = o->c; return n;
        case TRJITT_FX_LOADX: u[n++] = o->b; return n;
        case TRJITT_FX_STOREX: u[n++] = o->a; u[n++] = o->b; return n;
        case TRJITT_FX_CALLF: {
            const FxTapeCall *c = &t->calls[o->imm];
            for (uint32_t j = 0U; j < 5U; j++) u[n++] = c->reg[j];
            for (uint32_t j = 0U; j < c->n_in; j++) u[n++] = c->in[j];
            return n;
        }
        default: break;
    }
    u[n++] = o->a;
    if (fx_op_is_binary(o->op)) u[n++] = o->b;
    return n;
}

/* Memory operand of a LOAD, LOADX or a STORE that is not logged; clobbers `tmp` where the address takes work. */
static FxX g_place(FxGen *g, const TrjittFissionOp *o, uint8_t tmp) {
    const int moves = (o->op == TRJITT_FX_LOADX || o->op == TRJITT_FX_STOREX);
    if (g->t->kind != FX_TAPE_PATH) return x_mem(RDI, (int32_t)o->imm);
    if (fx_is_lamports(o->imm >> 24, o->imm & 0xFFFFFFU)) return x_mem(RDI, (int32_t)(offsetof(FxSlots, lamports) + (o->imm >> 24) * 8U + (o->imm & 0xFFFFFFU)));
    a_mov(&g->a, tmp, x_mem(RDI, (int32_t)((o->imm >> 24) * 8U)));
    if (moves) { const FxX x = g_x(g, o->b); if (x.kind == X_IMM) { g->a.bad = 1; return x; } a_op(&g->a, 0, 1, 0, 0, 0x03U, tmp, x); }
    return x_mem(tmp, (int32_t)(o->imm & 0xFFFFFFU));
}

/* The ways part. Both sides start with every value where it is now; what the first side moves or spills is
 * undone for the second. The uses that the first side has are counted as still to come there: a value is
 * then kept for longer than it is needed, never for less. */
static void g_fork(FxGen *g, const TrjittFissionOp *o) {
    FxAsm *a = &g->a;
    if (o->imm >= FX_TREE_FORKS) { a->bad = 1; return; }
    const FxX x = g_x(g, o->a);
    if (x.kind == X_IMM) { a->bad = 1; return; }
    if (x.kind == X_REG) a_test(a, 1, x.r, x.r); else a_alui(a, 1, X_CMP, x, 0);
    g_used(g, o->a);
    const size_t nv = (size_t)g->nv + 8U;
    int8_t *reg = (int8_t *)malloc(nv); int32_t *slot = (int32_t *)malloc(nv * 4U); uint32_t *use_at = (uint32_t *)malloc(nv * 4U);
    g->fork[o->imm].reg = reg; g->fork[o->imm].slot = slot; g->fork[o->imm].use_at = use_at;
    if (!reg || !slot || !use_at) { a->bad = 1; return; }
    memcpy(reg, g->reg, nv); memcpy(slot, g->slot, nv * 4U); memcpy(use_at, g->use_at, nv * 4U);
    memcpy(g->fork[o->imm].holds, g->holds, sizeof(g->holds));
    g->fork[o->imm].from = a_jcc(a, o->aux ? CC_E : CC_NE);
}
static void g_else(FxGen *g, const TrjittFissionOp *o) {
    if (o->imm >= FX_TREE_FORKS || !g->fork[o->imm].reg) { g->a.bad = 1; return; }
    const size_t nv = (size_t)g->nv + 8U;
    a_here(&g->a, g->fork[o->imm].from);
    memcpy(g->reg, g->fork[o->imm].reg, nv); memcpy(g->slot, g->fork[o->imm].slot, nv * 4U); memcpy(g->use_at, g->fork[o->imm].use_at, nv * 4U);
    memcpy(g->holds, g->fork[o->imm].holds, sizeof(g->holds));
}
static void g_end(FxGen *g, const TrjittFissionOp *o) {
    if (g->n_end > FX_TREE_FORKS) { g->a.bad = 1; return; }
    a_movi(&g->a, RAX, o->imm);
    a_store(&g->a, x_mem(R8, 8), RAX);
    a_movi(&g->a, RAX, 1ULL);
    memset(&g->log, 0, sizeof(g->log));
    g->end[g->n_end++] = a_jmp(&g->a);
}

/* ---- a tape with a memo: the entry is in rsi ---- */

#define ENTRY(field) ((int32_t)offsetof(FxMemoEntry, field))
/* test dword [rsi + at + 4 * high], mask */
static void g_test_units(FxGen *g, int32_t at, uint32_t mask) { a_op(&g->a, 0, 0, 0, 0, 0xF7U, 0U, x_mem(RSI, at)); a_32(&g->a, mask); }
static void g_same(FxGen *g) {
    FxAsm *a = &g->a;
    const FxMemoPlan *p = g->t->memo;
    for (uint32_t u = 0U; u < p->n_units; u++) {
        const FxMemoUnit *q = &p->unit[u];
        const int32_t half = (int32_t)(4U * (u >> 5));
        g_test_units(g, ENTRY(compare) + half, 1U << (u & 31U));
        const size_t next = a_jcc(a, CC_E);
        uint32_t slot = UINT32_MAX;
        a_movi(a, RDX, 0ULL);
        for (uint32_t i = q->piece, end = i + q->n_pieces; i < end; i++) {
            const FxMemoPiece *c = &p->piece[i];
            const int lam = fx_is_lamports(c->slot, c->off);
            if (!lam && c->slot != slot) { slot = c->slot; a_mov(a, RAX, x_mem(RDI, (int32_t)(slot * 8U))); }
            const FxX m = lam ? x_mem(RDI, (int32_t)(offsetof(FxSlots, lamports) + c->slot * 8U + c->off)) : x_mem(RAX, (int32_t)c->off);
            if (c->w == 8U) a_mov(a, RCX, m);
            else if (c->w == 4U) a_mov32(a, RCX, m);
            else a_op(a, 0, 0, 0, 1, c->w == 2U ? 0xB7U : 0xB6U, RCX, m);
            a_op(a, 0, 1, 0, 0, 0x33U, RCX, x_mem(RSI, ENTRY(data) + 8 * (int32_t)i));
            a_op(a, 0, 1, 0, 0, 0x0BU, RDX, x_reg(RCX));
        }
        a_test(a, 1, RDX, RDX);
        const size_t differs = a_jcc(a, CC_NE);
        a_op(a, 0, 0, 0, 0, 0x81U, X_AND, x_mem(RSI, ENTRY(unknown) + half)); a_32(a, ~(1U << (u & 31U)));
        a_here(a, next); a_here(a, differs);
    }
    a_mov(a, RAX, x_mem(RSI, ENTRY(unknown)));
    a_store(a, x_mem(RSI, ENTRY(stale)), RAX);
}
static void g_seg(FxGen *g, uint32_t s) {
    g_test_units(g, ENTRY(held) + (int32_t)(4U * (s >> 5)), 1U << (s & 31U));
    const size_t held = a_jcc(&g->a, CC_NE);
    a_op(&g->a, 0, 1, 0, 0, 0xC7U, 0U, x_mem(RSI, ENTRY(unknown))); a_32(&g->a, 0xFFFFFFFFU);
    a_here(&g->a, held);
}
/* Whether a block runs or not, every value of the rest is in its stack slot after it, and none in a register. */
static void g_skip(FxGen *g, uint32_t s) {
    for (uint32_t i = 0U; i < 9U; i++) g_spill(g, FX_POOL[i]);
    const uint64_t set = g->t->memo->set[s];
    const uint32_t lo = (uint32_t)set, hi = (uint32_t)(set >> 32);
    size_t runs = 0U;
    if (lo) g_test_units(g, ENTRY(unknown), lo);
    if (lo && hi) runs = a_jcc(&g->a, CC_NE);
    if (hi) g_test_units(g, ENTRY(unknown) + 4, hi);
    g->skip = a_jcc(&g->a, CC_E);
    if (runs) a_here(&g->a, runs);
}
static void g_join(FxGen *g) {
    for (uint32_t i = 0U; i < 9U; i++) if (g->holds[FX_POOL[i]]) { g->a.bad = 1; return; }      /* a value of the block that somebody still wants */
    a_here(&g->a, g->skip);
}

static void g_op(FxGen *g, uint32_t i) {
    FxAsm *a = &g->a;
    const FxTapeX *t = g->t;
    const TrjittFissionOp *o = &t->ops[i];
    const uint32_t self = g->base + i;
    const int dead = (g_left(g, self) == 0U);
    switch (o->op) {
        case TRJITT_FX_NOP: case TRJITT_FX_PART: return;
        case FX_OP_FORK: g_fork(g, o); return;
        case FX_OP_ELSE: g_else(g, o); return;
        case FX_OP_END:  g_end(g, o); return;
        case FX_OP_SAME: g_same(g); return;
        case FX_OP_SEG:  g_seg(g, o->imm); return;
        case FX_OP_SKIP: g_skip(g, o->imm); return;
        case FX_OP_JOIN: g_join(g); return;
        case FX_OP_SAVE: {
            FxX x = g_x(g, o->a);
            if (x.kind != X_REG) { a_mov(a, RAX, x); x = x_reg(RAX); }
            a_store(a, x_mem(RSI, ENTRY(data) + 8 * (int32_t)(t->memo->n_pieces + o->imm)), x.r);
            g_used(g, o->a);
            return;
        }
        case FX_OP_SAVED: {
            if (dead) return;
            const uint8_t d = g_take(g, 0U);
            a_mov(a, d, x_mem(RSI, ENTRY(data) + 8 * (int32_t)(t->memo->n_pieces + o->imm)));
            g_bind(g, self, d);
            return;
        }

        case TRJITT_FX_LOAD: {
            if (t->kind == FX_TAPE_POST) {
                if (dead) return;
                const uint8_t d = g_take(g, 0U);
                a_mov(a, d, x_mem(RDI, (int32_t)(o->d * 8U)));
                g_bind(g, self, d);
                return;
            }
            if (dead && t->kind == FX_TAPE_PATH) return;
            const uint8_t d = dead ? RAX : g_take(g, 0U);
            const FxX m = g_place(g, o, RAX);
            if (o->aux == 8U) a_mov(a, d, m);
            else if (o->aux == 4U) a_mov32(a, d, m);
            else a_op(a, 0, 0, 0, 1, o->aux == 2U ? 0xB7U : 0xB6U, d, m);
            if (t->kind != FX_TAPE_PATH) a_store(a, x_mem(R8, (int32_t)(o->d * 8U)), d);
            if (!dead) g_bind(g, self, d);
            return;
        }
        case TRJITT_FX_LOADX: {
            if (dead) { g_used(g, o->b); return; }
            const FxX m = g_place(g, o, RAX);
            g_used(g, o->b);
            const uint8_t d = g_take(g, 0U);
            if (o->aux == 8U) a_mov(a, d, m);
            else if (o->aux == 4U) a_mov32(a, d, m);
            else a_op(a, 0, 0, 0, 1, o->aux == 2U ? 0xB7U : 0xB6U, d, m);
            g_bind(g, self, d);
            return;
        }
        case TRJITT_FX_RANGE: {
            a_mov(a, RAX, g_x(g, o->a));
            if (!(g_const(g, o->b) && g_cval(g, o->b) == 0ULL)) a_alu(a, 1, X_SUB, RAX, g_x(g, o->b), RCX);
            a_alu(a, 1, X_CMP, RAX, g_x(g, o->c), RCX);
            g_fail(g, CC_A);
            g_used(g, o->b); g_used(g, o->c);
            if (dead) { g_used(g, o->a); return; }
            (void)g_dst_from(g, self, o->a, UINT32_MAX);
            return;
        }

        case TRJITT_FX_GUARD: {
            const FxX x = g_x(g, o->a);
            if (x.kind == X_IMM) { if ((x.c != 0ULL) != (o->aux != 0U)) g->fail[g->n_fail++] = a_jmp(a); return; }
            if (x.kind == X_REG) a_test(a, 1, x.r, x.r); else a_alui(a, 1, X_CMP, x, 0);
            g_fail(g, o->aux ? CC_E : CC_NE);
            g_used(g, o->a);
            return;
        }
        case TRJITT_FX_STORE: case TRJITT_FX_STOREX: case TRJITT_FX_OUT: {
            const int st = (o->op != TRJITT_FX_OUT);
            FxX m;
            if (st && t->kind == FX_TAPE_PATH && fx_is_logged(o)) {
                const int32_t at = (int32_t)(FX_LOG_AT + fx_log_step(&g->log, o));
                if (g->log.fresh && g->log.run.moves) { a_mov(a, RCX, g_x(g, o->b)); a_store(a, x_mem(R8, at - 8), RCX); }
                m = x_mem(R8, at);
            } else m = st ? g_place(g, o, RCX) : x_mem(R8, (int32_t)(o->imm * 8U));
            if (o->op == TRJITT_FX_STOREX) g_used(g, o->b);
            FxX x = g_x(g, o->a);
            const uint32_t w = st ? o->aux : 8U;
            if (x.kind == X_IMM && x_s32(x.c) && w == 8U) { a_op(a, 0, 1, 0, 0, 0xC7U, 0U, m); a_32(a, (uint32_t)x.c); return; }
            if (x.kind != X_REG) { a_mov(a, RAX, x); x = x_reg(RAX); }
            if (w == 8U) a_store(a, m, x.r);
            else if (w == 4U) a_op(a, 0, 0, 0, 0, 0x89U, x.r, m);
            else if (w == 2U) a_op(a, 0x66, 0, 0, 0, 0x89U, x.r, m);
            else a_op(a, 0, 0, 1, 0, 0x88U, x.r, m);
            g_used(g, o->a);
            return;
        }

        case TRJITT_FX_ADD: case TRJITT_FX_SUB: case TRJITT_FX_MUL: case TRJITT_FX_OR: case TRJITT_FX_AND: case TRJITT_FX_XOR: {
            uint32_t x = o->a, y = o->b;
            if (dead) { g_used(g, x); g_used(g, y); return; }
            const int comm = (o->op != TRJITT_FX_SUB);
            if (comm && (g_const(g, x) || (!g_const(g, y) && g->reg[y] >= 0 && g_left(g, y) == 1U && !(g->reg[x] >= 0 && g_left(g, x) == 1U)))) {
                const uint32_t z = x; x = y; y = z;
            }
            if (o->op == TRJITT_FX_AND && g_const(g, y) && g_cval(g, y) == 0xFFFFFFFFULL) {
                const FxX s = g_x(g, x);
                const uint8_t d = (s.kind == X_REG && g_left(g, x) == 1U) ? s.r : g_take(g, g_bit(g, x));
                a_mov32(a, d, s);
                g_used(g, x);
                g_bind(g, self, d);
                return;
            }
            if (o->op == TRJITT_FX_MUL && g_const(g, y) && x_s32(g_cval(g, y)) && !g_const(g, x)) {
                const FxX s = g_x(g, x);
                const uint8_t d = (s.kind == X_REG && g_left(g, x) == 1U) ? s.r : g_take(g, g_bit(g, x));
                a_op(a, 0, 1, 0, 0, 0x69U, d, s); a_32(a, (uint32_t)g_cval(g, y));
                g_used(g, x);
                g_bind(g, self, d);
                return;
            }
            /* `y` stays where it is until the operation has read it */
            const uint8_t d = g_dst_from(g, self, x, y);
            if (o->op == TRJITT_FX_MUL) {
                FxX s = g_x(g, y);
                if (s.kind == X_IMM) { a_movi(a, RAX, s.c); s = x_reg(RAX); }
                a_op(a, 0, 1, 0, 1, 0xAFU, d, s);
            } else {
                static const uint8_t ext[7] = { X_ADD, X_SUB, 0, 0, 0, 0, 0 };
                const uint8_t e = (o->op == TRJITT_FX_OR) ? X_OR : (o->op == TRJITT_FX_AND) ? X_AND : (o->op == TRJITT_FX_XOR) ? X_XOR : ext[o->op - TRJITT_FX_ADD];
                a_alu(a, 1, e, d, g_x(g, y), RAX);
            }
            g_used(g, y);
            return;
        }

        case TRJITT_FX_SHL: case TRJITT_FX_SHR: case TRJITT_FX_SAR:
        case TRJITT_FX_SHL32: case TRJITT_FX_SHR32: case TRJITT_FX_SAR32: {
            const int w = (o->op <= TRJITT_FX_SAR);
            const uint8_t k = (uint8_t)(w ? o->op - TRJITT_FX_SHL : o->op - TRJITT_FX_SHL32);
            static const uint8_t ext[3] = { 4U, 5U, 7U };
            if (dead) { g_used(g, o->a); g_used(g, o->b); return; }
            const uint8_t d = g_dst_from(g, self, o->a, o->b);
            if (!w) a_op(a, 0, 0, 0, 0, 0x8BU, d, x_reg(d));
            if (g_const(g, o->b)) {
                const uint8_t n = (uint8_t)(g_cval(g, o->b) & (w ? 63ULL : 31ULL));
                if (n) a_shifti(a, w, ext[k], d, n);
            } else {
                a_mov(a, RCX, g_x(g, o->b));
                a_shiftcl(a, w, ext[k], d);
            }
            g_used(g, o->b);
            return;
        }

        case TRJITT_FX_UMULH: case TRJITT_FX_SMULH: {
            if (dead) { g_used(g, o->a); g_used(g, o->b); return; }
            FxX y = g_x(g, o->b);
            if (y.kind == X_IMM) { a_movi(a, RCX, y.c); y = x_reg(RCX); }
            a_mov(a, RAX, g_x(g, o->a));
            a_op(a, 0, 1, 0, 0, 0xF7U, (o->op == TRJITT_FX_UMULH) ? 4U : 5U, y);
            g_used(g, o->a); g_used(g, o->b);
            const uint8_t d = g_take(g, 0U);
            a_mov(a, d, x_reg(RDX));
            g_bind(g, self, d);
            return;
        }

        case TRJITT_FX_DIV: case TRJITT_FX_MOD: case TRJITT_FX_DIV32: case TRJITT_FX_MOD32: {
            const int w = (o->op == TRJITT_FX_DIV || o->op == TRJITT_FX_MOD);
            const int mod = (o->op == TRJITT_FX_MOD || o->op == TRJITT_FX_MOD32);
            if (dead) { g_used(g, o->a); g_used(g, o->b); return; }
            if (w) { a_mov(a, RCX, g_x(g, o->b)); a_mov(a, RAX, g_x(g, o->a)); }
            else   { a_mov32(a, RCX, g_x(g, o->b)); a_mov32(a, RAX, g_x(g, o->a)); }
            a_movi(a, RDX, 0ULL);
            a_test(a, w, RCX, RCX);
            const size_t z = a_jcc(a, CC_E);
            a_op(a, 0, w, 0, 0, 0xF7U, 6U, x_reg(RCX));
            const size_t e = a_jmp(a);
            a_here(a, z);
            a_movi(a, RAX, 0ULL);
            a_here(a, e);
            g_used(g, o->a); g_used(g, o->b);
            const uint8_t d = g_take(g, 0U);
            a_mov(a, d, x_reg(mod ? RDX : RAX));
            g_bind(g, self, d);
            return;
        }

        case TRJITT_FX_EQ: case TRJITT_FX_NE: case TRJITT_FX_LTU: case TRJITT_FX_LEU: case TRJITT_FX_LTS: case TRJITT_FX_LES: case TRJITT_FX_SET: {
            if (dead) { g_used(g, o->a); g_used(g, o->b); return; }
            const int cc = g_compare(g, o->op, o->a, o->b);
            g_used(g, o->a); g_used(g, o->b);
            const TrjittFissionOp *n = (i + 1U < t->n_ops) ? &t->ops[i + 1U] : NULL;
            if (n && n->op == TRJITT_FX_GUARD && n->a == self && g_left(g, self) == 1U) {
                g_fail(g, n->aux ? (cc ^ 1) : cc);
                g_used(g, self);        /* the guard finds nothing left to do */
                return;
            }
            /* a store of a spilled value does not touch the flags */
            const uint8_t d = g_take(g, 0U);
            a_setcc(a, cc, d);
            g_bind(g, self, d);
            return;
        }

        case TRJITT_FX_NEG: {
            if (dead) { g_used(g, o->a); return; }
            const uint8_t d = g_dst_from(g, self, o->a, UINT32_MAX);
            a_op(a, 0, 1, 0, 0, 0xF7U, 3U, x_reg(d));
            return;
        }
        case TRJITT_FX_ZEXT32: case TRJITT_FX_SEXT32: case TRJITT_FX_BSWAP16: case TRJITT_FX_BSWAP32: case TRJITT_FX_BSWAP64: {
            if (dead) { g_used(g, o->a); return; }
            const uint8_t d = g_dst_from(g, self, o->a, UINT32_MAX);
            if (o->op == TRJITT_FX_ZEXT32) a_op(a, 0, 0, 0, 0, 0x8BU, d, x_reg(d));
            else if (o->op == TRJITT_FX_SEXT32) a_op(a, 0, 1, 0, 0, 0x63U, d, x_reg(d));
            else {
                const int w = (o->op == TRJITT_FX_BSWAP64);
                a_b(a, (uint8_t)(0x40U | (w ? 8U : 0U) | (d >> 3))); a_b(a, 0x0FU); a_b(a, (uint8_t)(0xC8U | (d & 7U)));
                if (o->op == TRJITT_FX_BSWAP16) a_shifti(a, 0, 5U, d, 16U);
            }
            return;
        }

        case TRJITT_FX_CMP8: {
            if (dead) { g_used(g, o->a); g_used(g, o->b); return; }
            a_mov(a, RAX, g_x(g, o->a));
            a_mov(a, RDX, g_x(g, o->b));
            const uint8_t d = g_take(g, g_bit(g, o->a) | g_bit(g, o->b));
            a_mov(a, d, x_reg(RAX));
            a_op(a, 0, 1, 0, 0, 0x33U, d, x_reg(RDX));          /* d = a ^ b, zero when equal */
            const size_t z = a_jcc(a, CC_E);
            a_op(a, 0, 1, 0, 1, 0xBCU, RCX, x_reg(d));          /* bsf */
            a_alui(a, 0, X_AND, x_reg(RCX), 56);
            a_shiftcl(a, 1, 5U, RAX); a_shiftcl(a, 1, 5U, RDX);
            a_op(a, 0, 0, 0, 1, 0xB6U, d, x_reg(RAX));
            a_op(a, 0, 0, 0, 1, 0xB6U, RDX, x_reg(RDX));
            a_op(a, 0, 1, 0, 0, 0x2BU, d, x_reg(RDX));
            a_here(a, z);
            g_used(g, o->a); g_used(g, o->b);
            g_bind(g, self, d);
            return;
        }

        case TRJITT_FX_SDIV: case TRJITT_FX_SMOD: case TRJITT_FX_SDIV32: case TRJITT_FX_SMOD32: {
            const FxX x = g_x(g, o->a), y = g_x(g, o->b);
            g_save_regs(g, 0);
            a_mov(a, RAX, x); a_mov(a, RDX, y);
            a_mov(a, RSI, x_reg(RAX));
            a_movi(a, RDI, o->op);
            a_callp(a, g->code, FX_FN_OP_SLOW, (const void *)(uintptr_t)fx_op_slow);
            g_save_regs(g, 1);
            g_used(g, o->a); g_used(g, o->b);
            if (dead) return;
            /* rax survives a spill */
            const uint8_t d = g_take(g, 0U);
            a_mov(a, d, x_reg(RAX));
            g_bind(g, self, d);
            return;
        }

        case TRJITT_FX_ACCZ: a_movi(a, RAX, 0ULL); a_movi(a, RDX, 0ULL); return;
        case TRJITT_FX_ACCA: case TRJITT_FX_ACCB: {
            FxX x = g_x(g, o->a);
            if (x.kind == X_IMM && x.c >= 0x80000000ULL) { a_movi(a, RCX, x.c); x = x_reg(RCX); }
            const int sub = (o->op == TRJITT_FX_ACCB);
            a_alu(a, 1, sub ? X_SUB : X_ADD, RAX, x, RCX);
            a_alui(a, 1, sub ? X_SBB : X_ADC, x_reg(RDX), 0);
            g_used(g, o->a);
            return;
        }
        case TRJITT_FX_ACCEQ: {
            a_op(a, 0, 1, 0, 0, 0x0BU, RAX, x_reg(RDX));
            const TrjittFissionOp *n = (i + 1U < t->n_ops) ? &t->ops[i + 1U] : NULL;
            if (dead) return;
            if (n && n->op == TRJITT_FX_GUARD && n->a == self && g_left(g, self) == 1U) {
                g_fail(g, n->aux ? CC_NE : CC_E);
                g_used(g, self);
                return;
            }
            const uint8_t d = g_take(g, 0U);
            a_setcc(a, CC_E, d);
            g_bind(g, self, d);
            return;
        }

        case TRJITT_FX_ROLOAD: {
            const TrjittSimdProgram *p = t->ro[o->imm];
            const uint64_t base = (p->sbpf_ver == 3U) ? 0ULL : p->rodata_vaddr;
            const uint8_t *data = p->rodata_len < o->aux ? NULL : fx_code_rodata(g->code, p);
            if (!data) { g->a.bad = 1; return; }
            a_mov(a, RAX, g_x(g, o->a));
            if (base) a_alu(a, 1, X_SUB, RAX, x_imm(base), RCX);
            a_alu(a, 1, X_CMP, RAX, x_imm(p->rodata_len - o->aux), RCX);
            g_fail(g, CC_A);
            a_alu(a, 1, X_ADD, RAX, x_imm((uint64_t)(uintptr_t)data), RCX);
            g_used(g, o->a);
            if (dead) return;
            const uint8_t d = g_take(g, 0U);
            const FxX m = x_mem(RAX, 0);
            if (o->aux == 8U) a_mov(a, d, m);
            else if (o->aux == 4U) a_mov32(a, d, m);
            else a_op(a, 0, 0, 0, 1, o->aux == 2U ? 0xB7U : 0xB6U, d, m);
            g_bind(g, self, d);
            return;
        }

        case TRJITT_FX_CALLF: {
            const FxTapeCall *c = &t->calls[o->imm];
            uint32_t u[5U + FX_CALL_MAX_IN];
            const int n = g_operands(t, o, u);
            for (int j = 0; j < n; j++) {
                FxX x = g_x(g, u[j]);
                const FxX m = x_mem(RSP, FRAME_BLK + 8 * j);
                if (x.kind == X_IMM && x_s32(x.c)) { a_op(a, 0, 1, 0, 0, 0xC7U, 0U, m); a_32(a, (uint32_t)x.c); }
                else { if (x.kind != X_REG) { a_mov(a, RAX, x); x = x_reg(RAX); } a_store(a, m, x.r); }
            }
            for (int j = 0; j < n; j++) g_used(g, u[j]);
            for (uint8_t r = R9; r <= R11; r++) g_spill(g, r);
            for (int j = 0; j < 3; j++) { static const uint8_t b[3] = { RDI, RSI, R8 }; a_store(a, x_mem(RSP, FRAME_SAVE + 8 * j), b[j]); }
            a_op(a, 0, 1, 0, 0, 0x8DU, RSI, x_mem(RSP, FRAME_BLK));
            a_movi(a, RDI, (uint64_t)(uintptr_t)c->ctx);
            a_callp(a, g->code, FX_FN_CALL, (const void *)(uintptr_t)t->call);
            for (int j = 0; j < 3; j++) { static const uint8_t b[3] = { RDI, RSI, R8 }; a_mov(a, b[j], x_mem(RSP, FRAME_SAVE + 8 * j)); }
            a_test(a, 1, RAX, RAX);
            g_fail(g, CC_S);
            a_store(a, x_mem(RSP, FRAME_TMP), RAX);
            if (dead) return;
            const uint8_t d = g_take(g, 0U);
            a_mov(a, d, x_mem(RSP, (int32_t)offsetof(FxCallBlk, r0)));
            g_bind(g, self, d);
            return;
        }
        case TRJITT_FX_CALLOUT: {
            if (dead) return;
            const uint8_t d = g_take(g, 0U);
            a_mov(a, d, (o->aux < t->calls[o->imm].n_out) ? x_mem(RSP, (int32_t)offsetof(FxCallBlk, out) + 8 * o->aux) : x_mem(RSP, FRAME_TMP));
            g_bind(g, self, d);
            return;
        }

        case TRJITT_FX_UDIVMOD128: {
            const int d0 = g_const(g, o->d) && g_cval(g, o->d) == 0ULL;
            const uint32_t keep = g_bit(g, o->a) | g_bit(g, o->b) | g_bit(g, o->c) | g_bit(g, o->d);
            const int hi = g_left(g, self + 1U) != 0U, rh = g_left(g, self + 3U) != 0U;
            uint8_t qh = 0U, rr = 0U;
            uint32_t busy = keep;
            if (hi) { qh = g_take(g, busy); busy |= 1U << qh; }
            if (rh) { rr = g_take(g, busy); busy |= 1U << rr; }
            a_mov(a, RCX, g_x(g, o->c));
            if (!d0) {
                const FxX x = g_x(g, o->d);
                if (x.kind == X_IMM) { g->slow_from[g->n_slow] = a_jmp(a); }
                else {
                    if (x.kind == X_REG) a_test(a, 1, x.r, x.r); else a_alui(a, 1, X_CMP, x, 0);
                    g->slow_from[g->n_slow] = a_jcc(a, CC_NE);
                }
            }
            if (!g_const(g, o->c) || g_cval(g, o->c) == 0ULL) { a_test(a, 1, RCX, RCX); g_fail(g, CC_E); }
            if (g_const(g, o->b) && g_cval(g, o->b) == 0ULL) {
                a_movi(a, RDX, 0ULL);
                if (hi) a_movi(a, qh, 0ULL);
            } else {
                a_mov(a, RDX, g_x(g, o->b));
                if (hi) a_movi(a, qh, 0ULL);
                a_op(a, 0, 1, 0, 0, 0x3BU, RDX, x_reg(RCX));
                const size_t small = a_jcc(a, CC_B);
                a_mov(a, RAX, x_reg(RDX));
                a_movi(a, RDX, 0ULL);
                a_op(a, 0, 1, 0, 0, 0xF7U, 6U, x_reg(RCX));
                if (hi) a_mov(a, qh, x_reg(RAX));
                a_here(a, small);
            }
            a_mov(a, RAX, g_x(g, o->a));
            a_op(a, 0, 1, 0, 0, 0xF7U, 6U, x_reg(RCX));
            if (rh) a_movi(a, rr, 0ULL);
            if (!d0) {
                /* a divisor of more than 64 bits */
                const size_t over = a_jmp(a);
                a_here(a, g->slow_from[g->n_slow]);
                const uint32_t v[4] = { o->a, o->b, o->c, o->d };
                for (int j = 0; j < 4; j++) { a_mov(a, RAX, g_x(g, v[j])); a_store(a, x_mem(RSP, FRAME_TMP + 8 * j), RAX); }
                g_save_regs(g, 0);
                a_op(a, 0, 1, 0, 0, 0x8DU, RDI, x_mem(RSP, FRAME_TMP));
                a_callp(a, g->code, FX_FN_DIV_SLOW, (const void *)(uintptr_t)fx_div_slow);
                g_save_regs(g, 1);
                a_mov(a, RAX, x_mem(RSP, FRAME_TMP + 32));
                a_mov(a, RDX, x_mem(RSP, FRAME_TMP + 48));
                if (hi) a_mov(a, qh, x_mem(RSP, FRAME_TMP + 40));
                if (rh) a_mov(a, rr, x_mem(RSP, FRAME_TMP + 56));
                a_here(a, over);
            }
            g_used(g, o->a); g_used(g, o->b); g_used(g, o->c); g_used(g, o->d);
            if (hi) g_bind(g, self + 1U, qh);
            if (rh) g_bind(g, self + 3U, rr);
            const uint32_t held = (hi ? 1U << qh : 0U) | (rh ? 1U << rr : 0U);
            uint32_t also = held;
            if (!dead) { const uint8_t d = g_take(g, also); a_mov(a, d, x_reg(RAX)); g_bind(g, self, d); also |= 1U << d; }
            if (g_left(g, self + 2U)) { const uint8_t d = g_take(g, also); a_mov(a, d, x_reg(RDX)); g_bind(g, self + 2U, d); }
            return;
        }
        default: a->bad = 1; return;
    }
}

FxTapeFn fx_jit_tape(FxCode *c, const FxTapeX *t) {
    if (!c || t->n_ops == 0U || t->n_ops > FX_TREE_OPS) return NULL;
    FxGen g;
    memset(&g, 0, sizeof(g));
    g.code = c; g.t = t; g.base = t->n_params + t->n_consts; g.nv = g.base + t->n_ops;
    FxTapeFn fn = NULL;
    const size_t nv = (size_t)g.nv + 8U;
    g.reg = (int8_t *)malloc(nv); g.slot = (int32_t *)malloc(nv * 4U);
    g.use_at = (uint32_t *)calloc(nv, 4U); g.use_end = (uint32_t *)calloc(nv, 4U);
    g.use = (uint32_t *)malloc(((size_t)t->n_ops * 4U + (size_t)t->n_calls * (5U + FX_CALL_MAX_IN) + 8U) * 4U);
    g.fail = (size_t *)malloc(((size_t)t->n_ops * 2U + 8U) * sizeof(size_t));
    g.slow_from = (size_t *)malloc(sizeof(size_t));
    if (!g.reg || !g.slot || !g.use_at || !g.use_end || !g.use || !g.fail || !g.slow_from) goto done;
    memset(g.reg, 0xFF, nv); memset(g.slot, 0xFF, nv * 4U);
    /* uses in order, per value; and what the generator relies on: no guard after a store */
    uint32_t u[5U + FX_CALL_MAX_IN];
    int stored = 0;
    for (uint32_t i = 0U; i < t->n_ops; i++) {
        const TrjittFissionOp *o = &t->ops[i];
        if (o->op == TRJITT_FX_STORE || o->op == TRJITT_FX_STOREX) stored = 1;
        else if (o->op == FX_OP_END) stored = 0;
        else if (stored && o->op != TRJITT_FX_NOP) goto done;
        const int n = g_operands(t, o, u);
        for (int j = 0; j < n; j++) g.use_end[u[j]]++;
    }
    uint32_t sum = 0U;
    for (uint32_t v = 0U; v < g.nv; v++) { const uint32_t k = g.use_end[v]; g.use_at[v] = sum; g.use_end[v] = sum; sum += k; }
    for (uint32_t i = 0U; i < t->n_ops; i++) {
        const int n = g_operands(t, &t->ops[i], u);
        for (int j = 0; j < n; j++) g.use[g.use_end[u[j]]++] = i;
    }
    size_t f0, f1;
    a_enter(&g.a, &f0);
    a_mov(&g.a, R8, x_reg(RDX));
    for (uint32_t i = 0U; i < t->n_ops && !g.a.bad; i++) {
        /* a guard folded into the comparison before it */
        if (t->ops[i].op == TRJITT_FX_GUARD && !g_const(&g, t->ops[i].a) && g_left(&g, t->ops[i].a) == 0U) continue;
        g_op(&g, i);
    }
    a_movi(&g.a, RAX, 1ULL);
    const size_t leave = g.a.n;
    a_leave(&g.a, &f1);
    const size_t fail = g.a.n;
    a_movi(&g.a, RAX, 0ULL);
    a_link(&g.a, a_jmp(&g.a), leave);
    for (uint32_t i = 0U; i < g.n_fail; i++) a_link(&g.a, g.fail[i], fail);
    for (uint32_t i = 0U; i < g.n_end; i++) a_link(&g.a, g.end[i], leave);
    {
        uint32_t frame = (uint32_t)FRAME_SLOT + 8U * g.n_slots;
        frame = ((frame + 15U) & ~15U) + 8U;            /* six registers and the return address are pushed: 16-byte aligned again */
        if (g.a.bad || frame > 60000U) goto done;
        memcpy(g.a.p + f0 - 4U, &frame, 4U); memcpy(g.a.p + f1 - 4U, &frame, 4U);
    }
    { void *p = fx_code_publish(c, g.a.p, g.a.n); memcpy(&fn, &p, sizeof(fn)); }
done:
    for (uint32_t i = 0U; i < FX_TREE_FORKS; i++) { free(g.fork[i].reg); free(g.fork[i].slot); free(g.fork[i].use_at); }
    free(g.reg); free(g.slot); free(g.use_at); free(g.use_end); free(g.use); free(g.fail); free(g.slow_from); free(g.a.p);
    return fn;
}

/* ---- callees ------------------------------------------------------------------------------------------------- */

#define CL_CELLS  192U          /* 8-byte words of its own frames */
#define CL_BLOCKS 768U
#define CL_CTX    64U           /* call sites, each compiled as its own copy */

typedef struct ClState {
    uint8_t  known[11];         /* the register holds `val` */
    uint64_t val[11];
    uint8_t  init[CL_CELLS];    /* bytes written on every way here */
    uint8_t  cknown[CL_CELLS];
    uint64_t cval[CL_CELLS];
    uint32_t wrote;             /* output cells written on every way here */
} ClState;

typedef struct ClBlock { uint32_t pc, ctx; uint8_t seen, dirty; size_t at; ClState in; } ClBlock;
typedef struct ClCtx { uint32_t parent, ret, depth; uint8_t have; uint8_t known[4]; uint64_t val[4]; } ClCtx;

typedef struct Cl {
    const FxCall *k;
    const TrjittSimdProgram *p;
    uint64_t  ro_base;
    uint8_t  *leader;           /* per slot of the span below: starts a block */
    ClBlock  *b; uint32_t nb;
    ClCtx     ctx[CL_CTX]; uint32_t nc;
    uint64_t  cell[CL_CELLS]; uint32_t ncell;
    int       bad;
    FxAsm     a;
    FxCode   *code;
    struct { size_t from; uint32_t to; } *fix; uint32_t nfix, capfix;
    size_t    bail[CL_BLOCKS * 8U]; uint32_t nbail;
} Cl;

typedef struct ClMem { enum { CM_NONE, CM_CELL, CM_IN, CM_OUT, CM_CONST, CM_RO } kind; uint32_t i, sh; uint64_t c; } ClMem;

static uint32_t cl_cell(Cl *c, uint64_t va8) {
    for (uint32_t i = 0U; i < c->ncell; i++) if (c->cell[i] == va8) return i;
    if (c->ncell == CL_CELLS) { c->bad = 1; return 0U; }
    c->cell[c->ncell] = va8;
    return c->ncell++;
}
static uint32_t cl_block(Cl *c, uint32_t pc, uint32_t ctx) {
    for (uint32_t i = 0U; i < c->nb; i++) if (c->b[i].pc == pc && c->b[i].ctx == ctx) return i;
    if (c->nb == CL_BLOCKS || pc >= c->p->num_slots) { c->bad = 1; return 0U; }
    ClBlock *b = &c->b[c->nb];
    memset(b, 0, sizeof(*b));
    b->pc = pc; b->ctx = ctx;
    return c->nb++;
}
static void cl_join(Cl *c, uint32_t bi, const ClState *s) {
    ClBlock *b = &c->b[bi];
    if (!b->seen) { b->in = *s; b->seen = 1U; b->dirty = 1U; return; }
    ClState *d = &b->in;
    int ch = 0;
    for (int r = 0; r < 11; r++) if (d->known[r] && !(s->known[r] && s->val[r] == d->val[r])) { d->known[r] = 0U; ch = 1; }
    for (uint32_t i = 0U; i < c->ncell; i++) {
        if (d->init[i] & ~s->init[i]) { d->init[i] &= s->init[i]; ch = 1; }
        if (d->cknown[i] && !(s->cknown[i] && s->cval[i] == d->cval[i])) { d->cknown[i] = 0U; ch = 1; }
    }
    if (d->wrote & ~s->wrote) { d->wrote &= s->wrote; ch = 1; }
    if (ch) b->dirty = 1U;
}

/* Where an access goes, given what is known at that point. */
static ClMem cl_mem(Cl *c, const ClState *s, uint8_t base, int16_t off, uint32_t w, int store) {
    ClMem m = { CM_NONE, 0U, 0U, 0ULL };
    const FxCall *k = c->k;
    if (!s->known[base]) { if (!store) m.kind = CM_RO; return m; }
    const uint64_t va = s->val[base] + (uint64_t)(int64_t)off;
    if (va >= k->own_lo && va < FX_MM_HEAP) {
        if ((va & 7ULL) + w > 8ULL) return m;
        if (c->p->enable_stack_frame_gaps && (((va - FX_MM_STACK) / c->p->stack_frame_size) & 1ULL)) return m;
        if (va - k->own_lo + w > 65536ULL) return m;
        m.i = cl_cell(c, va & ~7ULL); m.sh = (uint32_t)(va & 7ULL);
        const uint8_t need = (uint8_t)(((1U << w) - 1U) << m.sh);
        if (!store && (s->init[m.i] & need) != need) return m;
        m.kind = CM_CELL;
        return m;
    }
    if (va >= FX_MM_STACK) {
        for (uint32_t j = 0U; j < k->n_out; j++) if (k->out[j].va == va && k->out[j].width == w) {
            if (store || ((s->wrote >> j) & 1U)) { m.kind = CM_OUT; m.i = j; }
            return m;
        }
        if (store) return m;
        for (uint32_t j = 0U; j < k->n_in; j++) if (k->in[j].va == va && k->in[j].width == w) { m.kind = CM_IN; m.i = j; return m; }
        return m;
    }
    if (store || va < c->ro_base || va - c->ro_base + w > c->p->rodata_len || !c->p->rodata_owned) return m;
    m.kind = CM_CONST;
    memcpy(&m.c, c->p->rodata_owned + (va - c->ro_base), w);
    return m;
}

/* What an instruction that is not a jump leaves known. */
static void cl_flow(Cl *c, ClState *s, const TrjittSimdInsn *q) {
    const uint8_t d = q->dst, r = q->src;
    switch (q->kind) {
        case SIMD_OP_LDDW: s->known[d] = 1U; s->val[d] = q->imm64; break;
        case SIMD_OP_ALU64_IMM: case SIMD_OP_ALU64_REG: {
            const int imm = (q->kind == SIMD_OP_ALU64_IMM);
            const uint64_t a = s->val[d], b = imm ? q->imm64 : s->val[r];
            const int kb = imm || s->known[r];
            if (q->subop == SIMD_ALU_MOV) { s->known[d] = (uint8_t)kb; s->val[d] = b; break; }
            s->known[d] = (uint8_t)(s->known[d] && kb);
            switch (q->subop) {
                case SIMD_ALU_ADD: s->val[d] = a + b; break;
                case SIMD_ALU_SUB: s->val[d] = a - b; break;
                case SIMD_ALU_OR: s->val[d] = a | b; break;
                case SIMD_ALU_AND: s->val[d] = a & b; break;
                case SIMD_ALU_LSH: s->val[d] = a << (b & 63ULL); break;
                case SIMD_ALU_RSH: s->val[d] = a >> (b & 63ULL); break;
                default: s->known[d] = 0U; break;
            }
            break;
        }
        case SIMD_OP_ALU32_IMM: case SIMD_OP_ALU32_REG: case SIMD_OP_ENDIAN: s->known[d] = 0U; break;
        case SIMD_OP_LDX: {
            const ClMem m = cl_mem(c, s, r, q->off, q->subop, 0);
            s->known[d] = 0U;
            if (m.kind == CM_CONST) { s->known[d] = 1U; s->val[d] = m.c; }
            else if (m.kind == CM_CELL && q->subop == 8U && s->cknown[m.i]) { s->known[d] = 1U; s->val[d] = s->cval[m.i]; }
            break;
        }
        case SIMD_OP_STX: case SIMD_OP_ST_IMM: {
            const ClMem m = cl_mem(c, s, d, q->off, q->subop, 1);
            if (m.kind == CM_CELL) {
                s->init[m.i] |= (uint8_t)(((1U << q->subop) - 1U) << m.sh);
                const int kv = (q->kind == SIMD_OP_ST_IMM) || s->known[r];
                s->cknown[m.i] = (uint8_t)(q->subop == 8U && kv);
                s->cval[m.i] = (q->kind == SIMD_OP_ST_IMM) ? q->imm64 : s->val[r];
            } else if (m.kind == CM_OUT) s->wrote |= 1U << m.i;
            break;
        }
        default: break;
    }
}

static inline int cl_is_jcc(uint8_t k) { return k >= SIMD_OP_JCC64_IMM && k <= SIMD_OP_JCC32_REG; }

/* The state after a return from context `x`. */
static void cl_return(const Cl *c, uint32_t x, ClState *s) {
    for (int i = 0; i < 4; i++) { s->known[6 + i] = c->ctx[x].known[i]; s->val[6 + i] = c->ctx[x].val[i]; }
    s->known[10] = 1U; s->val[10] = c->k->r10 + (uint64_t)c->ctx[c->ctx[x].parent].depth * c->p->frame_bump;
}

/* Follow one block from its entry state; with `emit`, write its code. Returns its successors. */
static const uint8_t CL_REG[10] = { R8, R9, R10, R11, RSI, RBX, RBP, R12, R13, R14 };
#define CL_STEPS R15
#define CL_SAVE(depth) ((int32_t)(CL_CELLS * 8U + 32U * (depth)))

static FxX cl_src(const ClState *s, uint8_t r) { return r == 10U ? x_imm(s->val[10]) : x_reg(CL_REG[r]); }
static void cl_goto(Cl *c, uint32_t bi, uint32_t cur, int cc) {
    /* a backward edge may close a loop */
    if (c->b[bi].at != SIZE_MAX || bi == cur) {
        size_t skip = 0U;
        if (cc >= 0) skip = a_jcc(&c->a, cc ^ 1);
        a_alui(&c->a, 0, X_CMP, x_reg(CL_STEPS), (int32_t)(FX_CALLEE_LIMIT - 4096U));
        if (c->nbail < CL_BLOCKS * 8U) c->bail[c->nbail++] = a_jcc(&c->a, CC_A); else c->bad = 1;
        a_link(&c->a, a_jmp(&c->a), c->b[bi].at);
        if (cc >= 0) a_here(&c->a, skip);
        return;
    }
    if (c->nfix == c->capfix) {
        c->capfix = c->capfix ? c->capfix * 2U : 256U;
        void *n = realloc(c->fix, (size_t)c->capfix * sizeof(*c->fix));
        if (!n) { c->bad = 1; return; }
        c->fix = n;
    }
    c->fix[c->nfix].from = (cc >= 0) ? a_jcc(&c->a, cc) : a_jmp(&c->a);
    c->fix[c->nfix++].to = bi;
}
static void cl_bail(Cl *c) { if (c->nbail < CL_BLOCKS * 8U) c->bail[c->nbail++] = a_jmp(&c->a); else c->bad = 1; }
static void cl_bail_on(Cl *c, int cc) { if (c->nbail < CL_BLOCKS * 8U) c->bail[c->nbail++] = a_jcc(&c->a, cc); else c->bad = 1; }

static void cl_emit_alu(Cl *c, const ClState *s, const TrjittSimdInsn *q) {
    FxAsm *a = &c->a;
    const int w = (q->kind == SIMD_OP_ALU64_IMM || q->kind == SIMD_OP_ALU64_REG);
    const int imm = (q->kind == SIMD_OP_ALU64_IMM || q->kind == SIMD_OP_ALU32_IMM);
    if (q->dst > 9U) { c->bad = 1; return; }
    const uint8_t d = CL_REG[q->dst];
    FxX b = imm ? x_imm(w ? q->imm64 : (uint64_t)(uint32_t)q->imm32) : cl_src(s, q->src);
    int sext = 0;
    switch (q->subop) {
        case SIMD_ALU_ADD: a_alu(a, w, X_ADD, d, b, RAX); sext = 1; break;
        case SIMD_ALU_SUB: a_alu(a, w, X_SUB, d, b, RAX); sext = 1; break;
        case SIMD_ALU_OR: case SIMD_ALU_HOR64: a_alu(a, w, X_OR, d, b, RAX); break;
        case SIMD_ALU_AND: a_alu(a, w, X_AND, d, b, RAX); break;
        case SIMD_ALU_XOR: a_alu(a, w, X_XOR, d, b, RAX); break;
        case SIMD_ALU_MUL:
            if (b.kind == X_IMM) { a_movi(a, RAX, b.c); b = x_reg(RAX); }
            a_op(a, 0, w, 0, 1, 0xAFU, d, b); sext = 1; break;
        case SIMD_ALU_MOV: if (w) a_mov(a, d, b); else a_mov32(a, d, b); break;
        case SIMD_ALU_NEG: a_op(a, 0, w, 0, 0, 0xF7U, 3U, x_reg(d)); break;
        case SIMD_ALU_LSH: case SIMD_ALU_RSH: case SIMD_ALU_ARSH: {
            const uint8_t e = (q->subop == SIMD_ALU_LSH) ? 4U : (q->subop == SIMD_ALU_RSH) ? 5U : 7U;
            if (!w) a_op(a, 0, 0, 0, 0, 0x8BU, d, x_reg(d));
            if (b.kind == X_IMM) { const uint8_t n = (uint8_t)(b.c & (w ? 63ULL : 31ULL)); if (n) a_shifti(a, w, e, d, n); }
            else { a_mov(a, RCX, b); a_shiftcl(a, w, e, d); if (!w) a_op(a, 0, 0, 0, 0, 0x8BU, d, x_reg(d)); }
            break;
        }
        case SIMD_ALU_DIV: case SIMD_ALU_MOD:
            if (w) a_mov(a, RCX, b); else a_mov32(a, RCX, b);
            a_test(a, w, RCX, RCX);
            cl_bail_on(c, CC_E);
            if (w) a_mov(a, RAX, x_reg(d)); else a_mov32(a, RAX, x_reg(d));
            a_movi(a, RDX, 0ULL);
            a_op(a, 0, w, 0, 0, 0xF7U, 6U, x_reg(RCX));
            if (w) a_mov(a, d, x_reg(q->subop == SIMD_ALU_DIV ? RAX : RDX)); else a_mov32(a, d, x_reg(q->subop == SIMD_ALU_DIV ? RAX : RDX));
            break;
        case SIMD_ALU_UHMUL: case SIMD_ALU_SHMUL:
            if (!w) { c->bad = 1; return; }
            a_mov(a, RCX, b); a_mov(a, RAX, x_reg(d));
            a_op(a, 0, 1, 0, 0, 0xF7U, q->subop == SIMD_ALU_UHMUL ? 4U : 5U, x_reg(RCX));
            a_mov(a, d, x_reg(RDX));
            break;
        default: c->bad = 1; return;
    }
    if (!w && sext) a_op(a, 0, 1, 0, 0, 0x63U, d, x_reg(d));
}

/* The inputs that a load of `w` bytes finds wherever in the callee it is: a mask. One the callee
 * may have stored to is not among them. */
static uint32_t cl_inputs(const FxCall *k, uint32_t w) {
    uint32_t mask = 0U;
    for (uint32_t j = 0U; j < k->n_in; j++) {
        int plain = k->in[j].width == w && k->in[j].va < k->own_lo;
        for (uint32_t o = 0U; o < k->n_out; o++) if (k->out[o].va < k->in[j].va + w && k->in[j].va < k->out[o].va + k->out[o].width) plain = 0;
        for (uint32_t i = 0U; i < j; i++) if (k->in[i].va == k->in[j].va && k->in[i].width == w) plain = 0;     /* the first one counts */
        if (plain) mask |= 1U << j;
    }
    return mask;
}

/* A load at an address that differs from one time to the next, as in a loop over two buffers: from
 * the read-only data, from one of the inputs, or not ours to decide. */
static void cl_emit_somewhere(Cl *c, const ClState *s, const TrjittSimdInsn *q) {
    FxAsm *a = &c->a;
    const FxCall *k = c->k;
    const uint32_t w = q->subop, mask = cl_inputs(k, w);
    const uint8_t d = CL_REG[q->dst];
    size_t done[FX_CALL_MAX_IN + 1U];
    uint32_t n = 0U;
    if (c->p->rodata_owned && c->p->rodata_len >= w) {
        const uint8_t *data = fx_code_rodata(c->code, c->p);
        if (!data) { c->bad = 1; return; }
        a_mov(a, RAX, cl_src(s, q->src));
        a_alu(a, 1, X_SUB, RAX, x_imm(c->ro_base - (uint64_t)(int64_t)q->off), RCX);
        a_alu(a, 1, X_CMP, RAX, x_imm(c->p->rodata_len - w), RCX);
        const size_t no = a_jcc(a, CC_A);
        a_alu(a, 1, X_ADD, RAX, x_imm((uint64_t)(uintptr_t)data), RCX);
        const FxX at = x_mem(RAX, 0);
        if (w == 8U) a_mov(a, d, at);
        else if (w == 4U) a_mov32(a, d, at);
        else a_op(a, 0, 0, 0, 1, w == 2U ? 0xB7U : 0xB6U, d, at);
        done[n++] = a_jmp(a);
        a_here(a, no);
    }
    const uint64_t base = k->in[__builtin_ctz(mask)].va;
    a_mov(a, RAX, cl_src(s, q->src));
    a_alu(a, 1, X_SUB, RAX, x_imm(base - (uint64_t)(int64_t)q->off), RCX);
    for (uint32_t m = mask; m; m &= m - 1U) {
        const uint32_t j = (uint32_t)__builtin_ctz(m);
        a_alu(a, 1, X_CMP, RAX, x_imm(k->in[j].va - base), RCX);
        const size_t next = a_jcc(a, CC_NE);
        a_mov(a, d, x_mem(RDI, (int32_t)offsetof(FxCallBlk, in) + 8 * (int32_t)j));     /* zero-extended */
        done[n++] = a_jmp(a);
        a_here(a, next);
    }
    cl_bail(c);
    for (uint32_t i = 0U; i < n; i++) a_here(a, done[i]);
}

static int cl_can_store(Cl *c, const ClState *s, const TrjittSimdInsn *q) {
    const ClMem m = cl_mem(c, s, q->dst, q->off, q->subop, 1);
    return m.kind == CM_CELL || m.kind == CM_OUT;
}

static void cl_run(Cl *c, uint32_t bi, int emit) {
    ClBlock *b = &c->b[bi];
    static __thread ClState st;
    st = b->in;
    ClState *s = &st;
    FxAsm *a = &c->a;
    const uint32_t x = b->ctx;
    uint32_t pc = b->pc, n = 0U;
    size_t count_at = 0U;
    if (emit) {
        b->at = a->n;
        a_op(a, 0, 0, 0, 0, 0x81U, X_ADD, x_reg(CL_STEPS)); a_32(a, 0U);
        count_at = a->n;
    }
    for (;;) {
        if (pc >= c->p->num_slots || n > 4000U || c->bad) { c->bad = 1; return; }
        if (n > 0U && c->leader[pc >> 3] >> (pc & 7U) & 1U) {
            const uint32_t t = cl_block(c, pc, x);
            if (c->bad) return;
            if (emit) { if (bi + 1U != t || c->b[t].at != SIZE_MAX) cl_goto(c, t, bi, -1); }
            else cl_join(c, t, s);
            break;
        }
        const TrjittSimdInsn *q = &c->p->insns[pc];
        n++;
        if (q->kind == SIMD_OP_JA) {
            const uint32_t t = cl_block(c, (uint32_t)((int64_t)pc + 1 + q->off), x);
            if (c->bad) return;
            if (emit) { if (bi + 1U != t || c->b[t].at != SIZE_MAX) cl_goto(c, t, bi, -1); }
            else cl_join(c, t, s);
            break;
        }
        if (cl_is_jcc(q->kind)) {
            const uint32_t f = cl_block(c, pc + 1U, x), t = cl_block(c, (uint32_t)((int64_t)pc + 1 + q->off), x);
            if (c->bad) return;
            const int stop = fx_skips_division(c->p, pc);
            if (!emit) { if (!stop) cl_join(c, t, s); cl_join(c, f, s); break; }
            const int w = (q->kind == SIMD_OP_JCC64_IMM || q->kind == SIMD_OP_JCC64_REG);
            const int imm = (q->kind == SIMD_OP_JCC64_IMM || q->kind == SIMD_OP_JCC32_IMM);
            FxX l = cl_src(s, q->dst), r = imm ? x_imm(q->imm64) : cl_src(s, q->src);
            if (l.kind == X_IMM) { a_movi(a, RCX, l.c); l = x_reg(RCX); }
            if (r.kind == X_IMM && w && !x_s32(r.c)) { a_movi(a, RAX, r.c); r = x_reg(RAX); }
            if (q->subop == SIMD_COND_SET) {
                a_mov(a, RCX, l);
                a_alu(a, w, X_AND, RCX, r, RAX);
            } else a_alu(a, w, X_CMP, l.r, r, RAX);
            static const uint8_t cc[11] = { CC_E, CC_A, CC_AE, CC_NE, CC_NE, CC_G, CC_GE, CC_B, CC_BE, CC_L, CC_LE };
            if (stop) cl_bail_on(c, cc[q->subop]); else cl_goto(c, t, bi, cc[q->subop]);
            if (bi + 1U != f || c->b[f].at != SIZE_MAX) cl_goto(c, f, bi, -1);
            break;
        }
        if (q->kind == SIMD_OP_CALL_IMM) {
            const uint32_t tgt = q->hash;
            uint32_t y = 1U;
            for (; y < c->nc; y++) if (c->ctx[y].parent == x && c->ctx[y].ret == pc + 1U) break;
            if (y == c->nc) {
                if (c->nc == CL_CTX || c->ctx[x].depth >= 7U || tgt >= c->p->num_slots) { c->bad = 1; return; }
                memset(&c->ctx[y], 0, sizeof(c->ctx[y]));
                c->ctx[y].parent = x; c->ctx[y].ret = pc + 1U; c->ctx[y].depth = c->ctx[x].depth + 1U;
                c->nc++;
            }
            ClCtx *cx = &c->ctx[y];
            const uint32_t t = cl_block(c, tgt, y);
            if (c->bad) return;
            if (emit) {
                for (int i = 0; i < 4; i++) a_store(a, x_mem(RSP, CL_SAVE(c->ctx[x].depth) + 8 * i), CL_REG[6 + i]);
                cl_goto(c, t, bi, -1);
                break;
            }
            int ch = !cx->have;
            for (int i = 0; i < 4; i++) {
                if (!cx->have) { cx->known[i] = s->known[6 + i]; cx->val[i] = s->val[6 + i]; }
                else if (cx->known[i] && !(s->known[6 + i] && s->val[6 + i] == cx->val[i])) { cx->known[i] = 0U; ch = 1; }
            }
            cx->have = 1U;
            if (ch) for (uint32_t i = 0U; i < c->nb; i++) if (c->b[i].ctx == y && c->b[i].seen) c->b[i].dirty = 1U;
            s->known[10] = 1U; s->val[10] += c->p->frame_bump;
            cl_join(c, t, s);
            break;
        }
        if (q->kind == SIMD_OP_EXIT) {
            if (x != 0U) {
                const uint32_t t = cl_block(c, c->ctx[x].ret, c->ctx[x].parent);
                if (c->bad) return;
                if (emit) {
                    for (int i = 0; i < 4; i++) a_mov(a, CL_REG[6 + i], x_mem(RSP, CL_SAVE(c->ctx[c->ctx[x].parent].depth) + 8 * i));
                    cl_goto(c, t, bi, -1);
                } else { cl_return(c, x, s); cl_join(c, t, s); }
                break;
            }
            if (emit) {
                /* a way out that leaves an output alone is not what was recorded: the interpreter says what to make of it */
                if (s->wrote != ((1U << c->k->n_out) - 1U)) { cl_bail(c); break; }
                a_store(a, x_mem(RDI, (int32_t)offsetof(FxCallBlk, r0)), CL_REG[0]);
                a_mov(a, RAX, x_reg(CL_STEPS));
                size_t f;
                a_leave(a, &f);
                const uint32_t frame = ((CL_CELLS * 8U + 32U * 8U + 15U) & ~15U) + 8U;
                if (!a->bad) memcpy(a->p + f - 4U, &frame, 4U);
            }
            break;
        }
        /* What this cannot do may stand in a branch that is never taken (a panic): the run that gets here
         * is given up, and the interpreter has it from the start. */
        if (q->kind == SIMD_OP_CALL_SYS || q->kind == SIMD_OP_CALL_REG || q->kind == SIMD_OP_INVALID || q->kind == SIMD_OP_LDDW_HI ||
            (q->kind == SIMD_OP_LDX && cl_mem(c, s, q->src, q->off, q->subop, 0).kind == CM_NONE) ||
            ((q->kind == SIMD_OP_STX || q->kind == SIMD_OP_ST_IMM) && !cl_can_store(c, s, q))) {
            if (emit) cl_bail(c);
            break;
        }
        if (emit) {
            switch (q->kind) {
                case SIMD_OP_LDDW: if (q->dst > 9U) { c->bad = 1; return; } a_movi(a, CL_REG[q->dst], q->imm64); break;
                case SIMD_OP_ALU64_IMM: case SIMD_OP_ALU64_REG: case SIMD_OP_ALU32_IMM: case SIMD_OP_ALU32_REG: cl_emit_alu(c, s, q); break;
                case SIMD_OP_ENDIAN: {
                    if (q->dst > 9U) { c->bad = 1; return; }
                    const uint8_t d = CL_REG[q->dst];
                    if (q->subop == SIMD_END_LE16) a_op(a, 0, 0, 0, 1, 0xB7U, d, x_reg(d));
                    else if (q->subop == SIMD_END_LE32) a_op(a, 0, 0, 0, 0, 0x8BU, d, x_reg(d));
                    else if (q->subop != SIMD_END_LE64) {
                        const int w = (q->subop == SIMD_END_BE64);
                        a_b(a, (uint8_t)(0x40U | (w ? 8U : 0U) | (d >> 3))); a_b(a, 0x0FU); a_b(a, (uint8_t)(0xC8U | (d & 7U)));
                        if (q->subop == SIMD_END_BE16) a_shifti(a, 0, 5U, d, 16U);
                    }
                    break;
                }
                case SIMD_OP_LDX: {
                    if (q->dst > 9U) { c->bad = 1; return; }
                    const ClMem m = cl_mem(c, s, q->src, q->off, q->subop, 0);
                    const uint8_t d = CL_REG[q->dst];
                    FxX at;
                    if (m.kind == CM_CONST) { a_movi(a, d, m.c); break; }
                    else if (m.kind == CM_CELL) at = x_mem(RSP, (int32_t)(m.i * 8U + m.sh));
                    else if (m.kind == CM_IN) { a_mov(a, d, x_mem(RDI, (int32_t)offsetof(FxCallBlk, in) + 8 * (int32_t)m.i)); break; }
                    else if (m.kind == CM_OUT) { a_mov(a, d, x_mem(RDI, (int32_t)offsetof(FxCallBlk, out) + 8 * (int32_t)m.i)); break; }
                    else if (m.kind == CM_RO && cl_inputs(c->k, q->subop)) { cl_emit_somewhere(c, s, q); break; }
                    else if (m.kind == CM_RO && c->p->rodata_owned && c->p->rodata_len >= q->subop) {
                        /* a table indexed by a value: inside the read-only data, or not ours to decide */
                        const uint8_t *data = fx_code_rodata(c->code, c->p);
                        if (!data) { c->bad = 1; return; }
                        a_mov(a, RAX, cl_src(s, q->src));
                        a_alu(a, 1, X_SUB, RAX, x_imm(c->ro_base - (uint64_t)(int64_t)q->off), RCX);
                        a_alu(a, 1, X_CMP, RAX, x_imm(c->p->rodata_len - q->subop), RCX);
                        cl_bail_on(c, CC_A);
                        a_alu(a, 1, X_ADD, RAX, x_imm((uint64_t)(uintptr_t)data), RCX);
                        at = x_mem(RAX, 0);
                    } else { c->bad = 1; return; }
                    if (q->subop == 8U) a_mov(a, d, at);
                    else if (q->subop == 4U) a_mov32(a, d, at);
                    else a_op(a, 0, 0, 0, 1, q->subop == 2U ? 0xB7U : 0xB6U, d, at);
                    break;
                }
                case SIMD_OP_STX: case SIMD_OP_ST_IMM: {
                    const ClMem m = cl_mem(c, s, q->dst, q->off, q->subop, 1);
                    FxX v = (q->kind == SIMD_OP_ST_IMM) ? x_imm(q->imm64) : cl_src(s, q->src);
                    if (v.kind == X_IMM) { a_movi(a, RAX, v.c); v = x_reg(RAX); }
                    if (m.kind == CM_OUT) {
                        /* the cell holds the stored bytes, zero-extended */
                        if (q->subop == 4U) a_mov32(a, RAX, v);
                        else if (q->subop < 4U) a_op(a, 0, 0, 1, 1, q->subop == 2U ? 0xB7U : 0xB6U, RAX, v);
                        a_store(a, x_mem(RDI, (int32_t)offsetof(FxCallBlk, out) + 8 * (int32_t)m.i), q->subop == 8U ? v.r : RAX);
                        break;
                    }
                    if (m.kind != CM_CELL) { c->bad = 1; return; }
                    const FxX at = x_mem(RSP, (int32_t)(m.i * 8U + m.sh));
                    if (q->subop == 8U) a_store(a, at, v.r);
                    else if (q->subop == 4U) a_op(a, 0, 0, 0, 0, 0x89U, v.r, at);
                    else if (q->subop == 2U) a_op(a, 0x66, 0, 0, 0, 0x89U, v.r, at);
                    else a_op(a, 0, 0, 1, 0, 0x88U, v.r, at);
                    break;
                }
                default: c->bad = 1; return;
            }
        }
        cl_flow(c, s, q);
        if (s->known[10] == 0U) { c->bad = 1; return; }
        pc += (q->kind == SIMD_OP_LDDW) ? 2U : 1U;
    }
    if (emit && !a->bad) memcpy(a->p + count_at - 4U, &n, 4U);
}

/* Mark where blocks start in the code that can be reached from `entry`. */
static int cl_leaders(Cl *c, uint64_t entry) {
    const uint64_t n = c->p->num_slots;
    uint8_t *seen = (uint8_t *)calloc((size_t)n / 8U + 8U, 1U);
    uint64_t *todo = NULL;
    size_t nt = 0U, cap = 0U;
    int rc = seen ? 0 : -1;
    #define BIT(m, at) ((m)[(at) >> 3] & (uint8_t)(1U << ((at) & 7U)))
    #define SET(m, at) ((m)[(at) >> 3] |= (uint8_t)(1U << ((at) & 7U)))
    #define LEAD(to) do { const uint64_t at_ = (uint64_t)(to);                                             \
        if (at_ < n && !BIT(c->leader, at_)) {                                                              \
            SET(c->leader, at_);                                                                            \
            if (nt == cap) {                                                                                \
                cap = cap ? cap * 2U : 64U;                                                                 \
                uint64_t *g = (uint64_t *)realloc(todo, cap * sizeof(uint64_t));                            \
                if (!g) { rc = -1; break; }                                                                 \
                todo = g;                                                                                   \
            }                                                                                               \
            todo[nt++] = at_;                                                                               \
        } } while (0)
    if (!rc) LEAD(entry);
    while (nt && !rc) {
        for (uint64_t pc = todo[--nt]; pc < n && !BIT(seen, pc) && !rc; pc++) {
            const TrjittSimdInsn *q = &c->p->insns[pc];
            SET(seen, pc);
            if (q->kind == SIMD_OP_JA) { LEAD((int64_t)pc + 1 + q->off); break; }
            if (q->kind == SIMD_OP_EXIT) break;
            if (cl_is_jcc(q->kind)) { LEAD((int64_t)pc + 1 + q->off); LEAD(pc + 1U); }
            else if (q->kind == SIMD_OP_CALL_IMM) { LEAD(q->hash); LEAD(pc + 1U); }
        }
    }
    #undef LEAD
    #undef SET
    #undef BIT
    free(seen); free(todo);
    return rc;
}

FxCalleeFn fx_jit_callee(FxCode *code, const FxCall *k, const uint8_t known[5]) {
    if (!code || k->prog->sbpf_ver == 2U || k->n_out > 31U) return NULL;
    FxCalleeFn fn = NULL;
    Cl *c = (Cl *)calloc(1U, sizeof(*c));
    if (!c) return NULL;
    c->k = k; c->p = k->prog; c->code = code;
    c->ro_base = (c->p->sbpf_ver == 3U) ? 0ULL : c->p->rodata_vaddr;
    c->leader = (uint8_t *)calloc((size_t)c->p->num_slots / 8U + 8U, 1U);
    c->b = (ClBlock *)malloc((size_t)CL_BLOCKS * sizeof(ClBlock));
    if (!c->leader || !c->b) goto done;
    if (cl_leaders(c, k->entry_pc) != 0) goto done;
    c->nc = 1U;
    ClState *s0 = (ClState *)calloc(1U, sizeof(ClState));
    if (!s0) goto done;
    for (int r = 0; r < 11; r++) s0->known[r] = 1U;     /* zeros, but for the arguments and the frame pointer */
    for (int i = 0; i < 5; i++) { s0->known[1 + i] = known[i]; s0->val[1 + i] = k->reg[i].val; }
    s0->val[10] = k->r10;
    cl_join(c, cl_block(c, (uint32_t)k->entry_pc, 0U), s0);
    free(s0);
    for (int again = 1, rounds = 0; again && !c->bad; rounds++) {
        if (rounds > 2000) { c->bad = 1; break; }
        again = 0;
        for (uint32_t i = 0U; i < c->nb && !c->bad; i++) if (c->b[i].dirty) { c->b[i].dirty = 0U; cl_run(c, i, 0); again = 1; }
    }
    if (c->bad) goto done;
    for (uint32_t i = 0U; i < c->nb; i++) c->b[i].at = SIZE_MAX;
    size_t f0;
    a_enter(&c->a, &f0);
    const uint32_t frame = ((CL_CELLS * 8U + 32U * 8U + 15U) & ~15U) + 8U;
    if (c->a.bad) goto done;
    memcpy(c->a.p + f0 - 4U, &frame, 4U);
    a_movi(&c->a, CL_STEPS, 0ULL);
    for (int r = 0; r < 10; r++) if (r == 0 || r > 5) a_movi(&c->a, CL_REG[r], 0ULL);
    for (int i = 0; i < 5; i++) a_mov(&c->a, CL_REG[1 + i], x_mem(RDI, 8 * i));
    const uint32_t nb = c->nb;
    for (uint32_t i = 0U; i < nb && !c->bad; i++) if (c->b[i].seen) cl_run(c, i, 1);
    if (c->bad || c->nb != nb) goto done;
    for (uint32_t i = 0U; i < c->nfix; i++) { if (c->b[c->fix[i].to].at == SIZE_MAX) goto done; a_link(&c->a, c->fix[i].from, c->b[c->fix[i].to].at); }
    const size_t bail = c->a.n;
    a_mov(&c->a, RAX, x_imm(UINT64_MAX));
    size_t f1;
    a_leave(&c->a, &f1);
    if (c->a.bad) goto done;
    memcpy(c->a.p + f1 - 4U, &frame, 4U);
    for (uint32_t i = 0U; i < c->nbail; i++) a_link(&c->a, c->bail[i], bail);
    { void *p = fx_code_publish(code, c->a.p, c->a.n); memcpy(&fn, &p, sizeof(fn)); }
done:
    free(c->leader); free(c->b); free(c->fix); free(c->a.p);
    free(c);
    return fn;
}

#else  /* no generator for this machine: the interpreters stand in for it, and kept paths have proved code */

void       fx_code_calls(const void **table) { (void)table; }
FxTapeFn   fx_jit_tape(FxCode *c, const FxTapeX *t) { (void)c; (void)t; return NULL; }
FxCalleeFn fx_jit_callee(FxCode *c, const FxCall *k, const uint8_t known[5]) { (void)c; (void)k; (void)known; return NULL; }

#endif