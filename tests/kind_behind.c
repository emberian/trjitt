// SPDX-License-Identifier: Apache-2.0
/* Code for what comes behind a loop (`include/trjitt_kind_behind.h`), on a swap that walks ticks.
 *
 * The program checks its accounts, walks as many ticks as the amount needs, and settles: it books the pool, checks and copies the records of the accounts, builds an event on its stack and writes it to an account. The settlement is code that the
 * library makes from a few runs. Compared with the program's own image, for every outcome: the exit code, `r0`, the units, every byte of the input, the return of failing runs, and, where the program goes on by itself after the cut, the
 * stack, the heap and the place where it stopped.
 *
 *   kind_behind [ROUNDS]        ROUNDS: of the timing, 0 for none */
#define _POSIX_C_SOURCE 200809L
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include "trjitt_kind_behind.h"

enum { STACK = 262144, HEAP = 32768, ACCOUNTS = 8, DATA = 256, SLACK = 10240, TICKS = 64 };
#define BASE 0x400000000ULL
#define REC (96U + DATA + SLACK)                        /* one account in the input */
#define DATA_OF(i) (8U + (uint32_t)(i) * REC + 88U)     /* its data */
#define KEY_OF(i) (8U + (uint32_t)(i) * REC + 8U)
#define TICK_DATA (TICKS * 16U)

/* ---- a small assembler ---- */

typedef struct { uint64_t w[4096]; uint32_t n; } Text;
static uint32_t emit(Text *t, uint8_t op, int d, int s, int off, int32_t imm) {
    t->w[t->n] = (uint64_t)op | (uint64_t)(d & 15) << 8 | (uint64_t)(s & 15) << 12 | (uint64_t)(uint16_t)off << 16 | (uint64_t)(uint32_t)imm << 32;
    return t->n++;
}
#define MOVI(d, i) emit(t, 0xB7, d, 0, 0, (int32_t)(i))
#define MOV(d, s) emit(t, 0xBF, d, s, 0, 0)
#define ADDI(d, i) emit(t, 0x07, d, 0, 0, (int32_t)(i))
#define ADD(d, s) emit(t, 0x0F, d, s, 0, 0)
#define SUB(d, s) emit(t, 0x1F, d, s, 0, 0)
#define MULI(d, i) emit(t, 0x27, d, 0, 0, (int32_t)(i))
#define DIVI(d, i) emit(t, 0x37, d, 0, 0, (int32_t)(i))
#define XOR(d, s) emit(t, 0xAF, d, s, 0, 0)
#define LSHI(d, i) emit(t, 0x67, d, 0, 0, (int32_t)(i))
#define LD(d, s, o) emit(t, 0x79, d, s, o, 0)
#define LDB(d, s, o) emit(t, 0x71, d, s, o, 0)
#define ST(d, o, s) emit(t, 0x7B, d, s, o, 0)
#define CALL(id) emit(t, 0x85, 0, 0, 0, (int32_t)(id))
#define EXIT() emit(t, 0x95, 0, 0, 0, 0)
#define JMP(op, d, s, i) emit(t, op, d, s, 0, (int32_t)(i))      /* where to: `to` */
enum { JA = 0x05, JEQI = 0x15, JNEI = 0x55, JNE = 0x5D, JGT = 0x2D, JLT = 0xAD, JLE = 0xBD, JLTI = 0xA5 };
static void to(Text *t, uint32_t at, uint32_t target) { t->w[at] |= (uint64_t)(uint16_t)(int16_t)((int64_t)target - (int64_t)at - 1) << 16; }
#define MEMCPY 0x717cc4a3U
#define MEMSET 0x3770fb22U
#define LOG64 0x5c2a3178U
static const uint32_t CALLS[] = { MEMSET, LOG64, MEMCPY };      /* rising */

typedef struct { uint32_t head, behind; } Cut;
/* Accounts: 0 the pool, 1 the ticks, 2 to 7 what a swap has besides. The pool's data: 0 the price, 8 the liquidity, 16 the fee in ten thousandths, 24 the volume, 32 the tick. `tell`: the settlement prints a number.
 * `passes`: how often it reads the records of the accounts and writes its event: a swap that pays two transfers, checks both and reloads its accounts does it several times. */
static Cut program(Text *t, int tell, int passes) {
    uint32_t bad[64], nb = 0, a, b; Cut c;
    /* the instruction: r2 -> amount, least result, what to do wrong */
    MOV(6, 1); MOV(7, 2);
    LD(3, 6, 0); bad[nb++] = JMP(JNEI, 3, 0, ACCOUNTS);
    MOV(8, 6); ADDI(8, 8);
    MOVI(9, ACCOUNTS);
    a = t->n; LDB(3, 8, 0); bad[nb++] = JMP(JNEI, 3, 0, 255);
    LD(3, 8, 80); bad[nb++] = JMP(JNEI, 3, 0, DATA);
    ADDI(8, (int32_t)REC); ADDI(9, -1); to(t, JMP(JNEI, 9, 0, 0), a);
    LD(8, 7, 0); bad[nb++] = JMP(JEQI, 8, 0, 0);
    LD(3, 7, 16); bad[nb++] = JMP(JEQI, 3, 0, 1);       /* fails before the loop */
    MOV(1, 6); ADDI(1, (int32_t)DATA_OF(0)); ST(10, -8, 1);         /* pointers go to the stack, as a compiler puts them */
    MOV(1, 6); ADDI(1, (int32_t)DATA_OF(1)); ST(10, -16, 1);
    ST(10, -24, 7);
    LD(5, 1, -(int)(REC) + 8); ST(10, -32, 5);          /* the liquidity */
    MOVI(9, 0);                                         /* what the swap gives */
    LD(4, 10, -16);                                     /* the next tick */
    MOVI(2, 0);                                         /* how many were crossed */
    /* one tick: r8 what is left of the amount */
    c.head = t->n;
    LD(3, 4, 0); LD(5, 4, 8);
    bad[nb++] = JMP(JEQI, 3, 0, 0);                     /* a tick without liquidity: fails in the loop */
    b = JMP(JLT, 3, 8, 0); MOV(3, 8); to(t, b, t->n);   /* min(liquidity, left) */
    SUB(8, 3); MOV(1, 3); emit(t, 0x2F, 1, 5, 0, 0); DIVI(1, 1000); ADD(9, 1);
    ADDI(4, 16); ADDI(2, 1);
    to(t, JMP(JNEI, 8, 0, 0), c.head);
    /* behind it: r9 the result, r2 the ticks */
    c.behind = t->n;
    LD(7, 10, -24); LD(6, 10, -8);
    LD(3, 7, 8); bad[nb++] = JMP(JLT, 9, 3, 0);         /* less than asked for: fails behind the loop */
    LD(3, 6, 16); MOV(4, 9); emit(t, 0x2F, 4, 3, 0, 0); DIVI(4, 10000); SUB(9, 4);
    LD(3, 6, 24); ADD(3, 9); ST(6, 24, 3);
    LD(3, 6, 32); ADD(3, 2); ST(6, 32, 3);
    LD(3, 6, 0); ADD(3, 9); ST(6, 0, 3);
    ST(10, -40, 9); ST(10, -48, 4);
    for (int pass = 0; pass < passes; pass++) {
    /* the records of all accounts again: a library function reads them into structures on the stack */
    MOVI(2, 0); MOV(8, 6); ADDI(8, 8 - (int)DATA_OF(0)); MOV(5, 10); ADDI(5, -2048); MOVI(0, 0);
    a = t->n;
    LDB(3, 8, 0); bad[nb++] = JMP(JNEI, 3, 0, 255);
    for (int k = 0; k < 8; k++) { LD(3, 8, 8 + 8 * k); ST(5, 8 * k, 3); }
    LD(3, 8, 80); bad[nb++] = JMP(JNEI, 3, 0, DATA); ST(5, 72, 3); LD(3, 8, 72); ST(5, 64, 3);
    MOV(3, 8); ADDI(3, 88); ST(5, 80, 3); LDB(3, 8, 1); ST(5, 88, 3); LDB(3, 8, 2); ST(5, 96, 3);
    for (int k = 0; k < 4; k++) { LD(3, 5, 8 * k); LD(4, 5, 32 + 8 * k); const uint32_t same = JMP(JNE, 3, 4, 0); ADDI(0, 1); to(t, same, t->n); }
    ADDI(8, (int32_t)REC); ADDI(5, 104); ADDI(2, 1); to(t, JMP(JNEI, 2, 0, ACCOUNTS), a);
    ST(10, -56, 0);
    /* an event: a header, what was booked and the keys; a sum over it; then it goes to the data of account 2 */
    MOV(1, 10); ADDI(1, -512); MOVI(2, 0); MOVI(3, 256); CALL(MEMSET);
    MOVI(3, 0x45564E54); ST(10, -512, 3); LD(3, 10, -40); ST(10, -504, 3); LD(3, 10, -48); ST(10, -496, 3); LD(3, 10, -56); ST(10, -488, 3);
    for (int k = 0; k < 4; k++) { MOV(1, 10); ADDI(1, -480 + 32 * k); MOV(2, 10); ADDI(2, -2048 + 104 * k); MOVI(3, 32); CALL(MEMCPY); }
    MOVI(5, 0); MOVI(2, 32); MOV(4, 10); ADDI(4, -512);
    a = t->n; LD(3, 4, 0); XOR(5, 3); MULI(5, 31); ADDI(4, 8); ADDI(2, -1); to(t, JMP(JNEI, 2, 0, 0), a);
    ST(10, -264, 5);
    MOV(1, 6); ADDI(1, (int32_t)(2U * REC)); MOV(2, 10); ADDI(2, -512); MOVI(3, 256); CALL(MEMCPY);
    }
    if (tell) { LD(1, 10, -40); MOVI(2, 0); MOVI(3, 0); MOVI(4, 0); MOVI(5, 0); CALL(LOG64); }
    MOVI(0, 0); EXIT();
    const uint32_t fail = t->n;
    MOVI(0, 6000); EXIT();
    for (uint32_t k = 0; k < nb; k++) to(t, bad[k], fail);
    return c;
}

/* ---- the machine ---- */

typedef struct { uint8_t *in, *stack, *heap; TrjittNativeCtx c; uint64_t told, calls; } Vm;
static uint64_t in_len, r2_at;
static Vm *now;
static void *page(uint64_t n) { void *p = aligned_alloc(4096U, (size_t)((n + 4095ULL) & ~4095ULL)); if (!p) exit(2); memset(p, 0, (size_t)((n + 4095ULL) & ~4095ULL)); return p; }
static uint8_t *span(TrjittNativeCtx *c, uint64_t a, uint64_t n) {
    const uint64_t o = a & 0xFFFFFFFFULL; uint64_t len; uint8_t *p;
    switch (a >> 32) { case 2: p = c->stack_ptr; len = c->stack_len; break; case 3: p = c->heap_ptr; len = c->heap_len; break; case 4: p = c->input_ptr; len = c->input_len; break; default: return NULL; }
    return o <= len && n <= len - o ? p + o : NULL;
}
static int64_t host(TrjittNativeCtx *c) {
    if (c->fault_kind != TRJITT_FAULT_NONE) return 0;
    const uint64_t n = c->regs[3];
    const int log = c->syscall_id == LOG64;
    const int64_t cost = log ? 100 : (int64_t)(n / 250ULL > 10ULL ? n / 250ULL : 10ULL);
    now->calls++;
    if (c->cu < cost) { c->cu = -1; c->exit_code = TRJITT_HOST_EXIT_OOC; return 0; }
    c->cu -= cost;
    if (log) now->told = now->told * 31ULL + c->regs[1] + 1ULL;
    else {
        uint8_t *d = span(c, c->regs[1], n), *s = c->syscall_id == MEMCPY ? span(c, c->regs[2], n) : d;
        if (!d || !s) { c->exit_code = TRJITT_HOST_EXIT_ACCESS_VIOL; return 0; }
        if (c->syscall_id == MEMCPY) memcpy(d, s, (size_t)n); else memset(d, (int)(c->regs[2] & 255ULL), (size_t)n);
    }
    c->regs[0] = 0ULL;
    return 0;
}
static void *mark(TrjittNativeCtx *c) { (void)c; uint64_t *m = malloc(8U); if (m) *m = now->told; return m; }
static void rollback(TrjittNativeCtx *c, void *m) { (void)c; if (m) now->told = *(uint64_t *)m; free(m); }
static const TrjittBehindHost HOST = { mark, rollback };

static void put(uint8_t *p, uint64_t v) { memcpy(p, &v, 8U); }
/* `wrong`: 1 before the loop, 2 a tick with nothing, 3 a result below the least. `odd`: another key for one account. */
static void input(uint8_t *in, uint64_t seed, uint64_t ticks, int wrong, int odd) {
    memset(in, 0, (size_t)in_len);
    put(in, ACCOUNTS);
    for (uint32_t i = 0; i < ACCOUNTS; i++) {
        uint8_t *a = in + 8U + i * REC;
        a[0] = 255U; a[1] = i == 5U; a[2] = 1U;
        for (uint32_t k = 0; k < 64U; k++) a[8U + k] = (uint8_t)(17U * i + 3U * k + 1U);
        if (odd && i == 3U) for (uint32_t k = 0; k < 8U; k++) a[8U + k] = a[40U + k];
        put(a + 72U, 1000000ULL * (i + 1U) + seed); put(a + 80U, DATA); put(a + 88U + DATA + SLACK, UINT64_MAX);
    }
    uint8_t *pool = in + DATA_OF(0), *tick = in + DATA_OF(1);
    put(pool, 1000003ULL * (seed + 7ULL)); put(pool + 8, 5000ULL + seed); put(pool + 16, 30ULL); put(pool + 24, seed * 99ULL); put(pool + 32, seed % 64ULL);
    uint64_t sum = 0ULL;
    /* the tick array is as long as an account's data and what the runtime leaves behind it */
    for (uint32_t k = 0; k < TICKS; k++) { const uint64_t l = 1000ULL + (seed * 7919ULL + k * 104729ULL) % 5000ULL; put(tick + 16U * k, l); put(tick + 16U * k + 8U, 900ULL + (seed + k) % 200ULL); if (k + 1U < ticks) sum += l; }
    if (wrong == 2) put(tick + 16U * (uint32_t)(ticks / 2ULL), 0ULL);
    uint8_t *ix = in + r2_at;
    put(ix - 8, 24ULL); put(ix, sum + 1ULL + seed % 900ULL); put(ix + 8, wrong == 3 ? UINT64_MAX : 1ULL); put(ix + 16, wrong == 1);
}
static void vm_open(Vm *v) { v->in = page(in_len); v->stack = page(STACK); v->heap = page(HEAP); }
static void vm_set(Vm *v, const uint8_t *in, int64_t cu) {
    memcpy(v->in, in, (size_t)in_len); memset(v->stack, 0, STACK); memset(v->heap, 0, HEAP); v->told = v->calls = 0ULL;
    TrjittNativeCtx *c = &v->c; memset(c, 0, sizeof(*c));
    c->regs[1] = BASE; c->regs[2] = BASE + r2_at; c->regs[10] = 0x200001000ULL; c->cu = cu;
    c->stack_ptr = c->stack_wptr = v->stack; c->stack_len = c->stack_wlen = STACK; c->heap_ptr = c->heap_wptr = v->heap; c->heap_len = c->heap_wlen = HEAP;
    c->input_ptr = c->input_wptr = v->in; c->input_len = c->input_wlen = in_len; c->syscall_trampoline = host;
}
static uint64_t ns(void) { struct timespec t; clock_gettime(CLOCK_MONOTONIC, &t); return (uint64_t)t.tv_sec * 1000000000ULL + (uint64_t)t.tv_nsec; }

static int bad;
#define CHECK(x, ...) do { if (!(x)) { if (bad++ < 20) { printf("WRONG: " __VA_ARGS__); printf(" (%s)\n", #x); } } } while (0)

typedef struct { TrjittHostProgram *whole; TrjittBehind *behind; Cut cut; } Built;
static Built build(int tell, int passes) {
    static Text t; Built b = {0}; char why[256] = "";
    t.n = 0U; b.cut = program(&t, tell, passes);
    const uint64_t n = 8ULL * t.n;
    int64_t rc = trjitt_host_compile_with_registries((const uint8_t *)t.w, n, 0ULL, 0U, NULL, CALLS, 3ULL, NULL, 0ULL, &b.whole);
    if (rc != 0) { printf("the program: %lld\n", (long long)rc); exit(1); }
    /* four runs that differ in their amounts and in how many ticks they cross */
    enum { RUNS = 4 }; const uint64_t job_len = 5ULL + RUNS * (4ULL + in_len / 8ULL);
    uint64_t *job = calloc((size_t)job_len, 8U), *w = job; uint8_t *in = page(in_len);
    *w++ = 1; *w++ = STACK; *w++ = HEAP; *w++ = 0; *w++ = RUNS;
    for (uint64_t r = 0; r < RUNS; r++) { *w++ = BASE + r2_at; *w++ = 200000; *w++ = 0; *w++ = in_len; input(in, 11ULL + 37ULL * r, 3ULL + 5ULL * r, 0, 0); memcpy(w, in, (size_t)in_len); w += in_len / 8ULL; }
    const uint64_t t0 = ns();
    rc = trjitt_behind_build_with_registries((const uint8_t *)t.w, n, NULL, 0ULL, 0x100000000ULL, 0ULL, 0U, NULL, CALLS, 3ULL, NULL, 0ULL, job, job_len, 0ULL, 0ULL, &b.behind, why, sizeof(why));
    if (rc != 0) { printf("no code behind the loop: %lld %s\n", (long long)rc, why); exit(1); }
    TrjittBehindStats s; trjitt_behind_stats(b.behind, &s);
    printf("%s: cut at %llu, behind the loop %llu; before it %.0f instructions a run, behind it %.0f; the code has %llu operations in %llu instructions; compared at the cut: %llu registers, %llu words; kept: %llu bytes of the stack, %lld of the heap; made in %.0f ms\n",
           tell ? "prints" : "quiet", (unsigned long long)s.head_pc, (unsigned long long)s.behind_pc, (double)s.steps_before / (double)s.runs, (double)s.steps_behind / (double)s.runs, (unsigned long long)s.ops,
           (unsigned long long)s.code_insns, (unsigned long long)s.pins, (unsigned long long)s.words, (unsigned long long)s.kept_stack, (long long)s.kept_heap, (double)(ns() - t0) / 1e6);
    CHECK(s.head_pc == b.cut.head && s.behind_pc == b.cut.behind, "the cut is elsewhere: %u %u", b.cut.head, b.cut.behind);
    free(job); free(in);
    return b;
}
/* One run by both. Returns what `trjitt_behind_exec` did. */
static int both(const Built *b, Vm *p, Vm *q, const uint8_t *in, int64_t cu, const TrjittBehindHost *h, const char *what, uint64_t at) {
    vm_set(p, in, cu); now = p;
    const int64_t rc = trjitt_host_exec(b->whole, &p->c);
    vm_set(q, in, cu); now = q;
    const int r = trjitt_behind_exec(b->behind, &q->c, 0U, h);
    CHECK(rc >= 0 && (r == 0 || r == 1), "%s %llu: %lld %d", what, (unsigned long long)at, (long long)rc, r);
    CHECK(p->c.exit_code == q->c.exit_code, "%s %llu: exit %u, not %u", what, (unsigned long long)at, q->c.exit_code, p->c.exit_code);
    CHECK(p->c.cu == q->c.cu, "%s %llu: units %lld, not %lld", what, (unsigned long long)at, (long long)q->c.cu, (long long)p->c.cu);
    CHECK(p->told == q->told, "%s %llu: printed something else", what, (unsigned long long)at);
    if (p->c.exit_code == TRJITT_HOST_EXIT_OOC) return r; /* the host drops what a run without units wrote */
    CHECK(!memcmp(p->in, q->in, (size_t)in_len), "%s %llu: the accounts", what, (unsigned long long)at);
    if (p->c.exit_code == TRJITT_HOST_EXIT_OK) CHECK(p->c.regs[0] == q->c.regs[0], "%s %llu: r0", what, (unsigned long long)at);
    if (r == 0) {
        CHECK(!memcmp(p->stack, q->stack, STACK), "%s %llu: the stack", what, (unsigned long long)at);
        CHECK(!memcmp(p->heap, q->heap, HEAP), "%s %llu: the heap", what, (unsigned long long)at);
        CHECK(p->c.halt_pc == q->c.halt_pc && p->c.fault_kind == q->c.fault_kind, "%s %llu: halts at %llu, not %llu", what, (unsigned long long)at, (unsigned long long)q->c.halt_pc, (unsigned long long)p->c.halt_pc);
    }
    return r;
}

int main(int argc, char **argv) {
    const uint64_t rounds = argc > 1 ? strtoull(argv[1], NULL, 10) : 0ULL;
    r2_at = 8U + ACCOUNTS * REC + 8U; in_len = (r2_at + 24U + 32U + 7U) & ~7ULL;
    Vm p, q; vm_open(&p); vm_open(&q);
    uint8_t *in = page(in_len);
    for (int tell = 0; tell < 2; tell++) {
        const Built b = build(tell, 1);
        const TrjittBehindHost *h = tell ? &HOST : NULL;
        uint64_t hits = 0, runs = 0, cost = 0;
        /* any number of ticks, seen before or not */
        for (uint64_t k = 0; k < 600ULL; k++) {
            input(in, k * 13ULL + 1ULL, 1ULL + k % 60ULL, 0, 0);
            const int r = both(&b, &p, &q, in, 200000, h, "a swap", k);
            CHECK(r == 1, "swap %llu was not answered by the code", (unsigned long long)k);
            hits += r == 1; runs++;
        }
        /* what the runs did not show: it fails in each of the three pieces, and one account has another key */
        for (int wrong = 1; wrong <= 3; wrong++) for (uint64_t k = 0; k < 40ULL; k++) { input(in, k * 5ULL + 2ULL, 2ULL + k, wrong, 0); CHECK(both(&b, &p, &q, in, 200000, h, wrong == 1 ? "fails before" : wrong == 2 ? "fails in the loop" : "fails behind", k) == 0, "a hit"); }
        for (uint64_t k = 0; k < 40ULL; k++) { input(in, k * 5ULL + 3ULL, 2ULL + k, 0, 1); (void)both(&b, &p, &q, in, 200000, h, "another key", k); }
        /* every number of units that is not enough, and some more */
        input(in, 5ULL, 4ULL, 0, 0); (void)both(&b, &p, &q, in, 200000, h, "units", 0); cost = (uint64_t)(200000 - p.c.cu);
        uint64_t short_ = 0;
        for (uint64_t cu = 0; cu <= cost + 3ULL; cu++) { const int r = both(&b, &p, &q, in, (int64_t)cu, h, "units", cu); short_ += r == 0; CHECK((r == 1) == (cu >= cost), "%llu of %llu units", (unsigned long long)cu, (unsigned long long)cost); }
        TrjittBehindStats s; trjitt_behind_stats(b.behind, &s);
        printf("  %llu of %llu swaps end in the code; %llu runs too short of units; since it was made: %llu hits, %llu misses, %llu not started, %llu ended before the cut; kept now: %llu bytes of the stack, %lld of the heap\n", (unsigned long long)hits, (unsigned long long)runs,
               (unsigned long long)short_, (unsigned long long)s.hits, (unsigned long long)s.misses, (unsigned long long)s.refused, (unsigned long long)s.early, (unsigned long long)s.kept_stack, (long long)s.kept_heap);
        if (tell) { /* a host that cannot take back what was printed: the code gives up in front of the call */
            input(in, 9ULL, 6ULL, 0, 0); CHECK(both(&b, &p, &q, in, 200000, NULL, "no way back", 0) == 0, "a hit");
        }
        if (rounds) for (uint64_t ticks = 4; ticks <= 60; ticks += 28) {
            uint64_t best[2] = { UINT64_MAX, UINT64_MAX }; input(in, 21ULL, ticks, 0, 0);
            for (uint64_t r = 0; r < rounds; r++) for (int w = 0; w < 2; w++) {
                vm_set(&p, in, 200000); now = &p;
                const uint64_t t0 = ns();
                if (w) (void)trjitt_behind_exec(b.behind, &p.c, 0U, h); else (void)trjitt_host_exec(b.whole, &p.c);
                const uint64_t d = ns() - t0; if (d < best[w]) best[w] = d;
            }
            printf("  %2llu ticks, %lld units: %llu ns by the program, %llu ns with the code behind the loop, %.2fx\n", (unsigned long long)ticks, (long long)(200000 - p.c.cu), (unsigned long long)best[0], (unsigned long long)best[1], (double)best[0] / (double)best[1]);
        }
        trjitt_behind_free(b.behind); trjitt_host_free(b.whole);
    }
    /* from which size of the settlement on it pays */
    for (int passes = 2; passes <= 16; passes *= 2) {
        const Built b = build(0, passes);
        for (uint64_t k = 0; k < 60ULL; k++) { input(in, k * 13ULL + 1ULL, 1ULL + k, 0, 0); CHECK(both(&b, &p, &q, in, 200000, NULL, "a longer settlement", k) == 1, "no hit"); }
        input(in, 21ULL, 12ULL, 0, 0);
        uint64_t best[2] = { UINT64_MAX, UINT64_MAX };
        for (uint64_t r = 0; r < rounds; r++) for (int w = 0; w < 2; w++) {
            vm_set(&p, in, 200000); now = &p;
            const uint64_t t0 = ns();
            if (w) (void)trjitt_behind_exec(b.behind, &p.c, 0U, NULL); else (void)trjitt_host_exec(b.whole, &p.c);
            const uint64_t d = ns() - t0; if (d < best[w]) best[w] = d;
        }
        if (rounds) printf("  %2d passes, %lld units: %llu ns by the program, %llu ns with the code behind the loop, %.2fx\n", passes, (long long)(200000 - p.c.cu), (unsigned long long)best[0], (unsigned long long)best[1], (double)best[0] / (double)best[1]);
        trjitt_behind_free(b.behind); trjitt_host_free(b.whole);
    }
    if (bad) { printf("%d WRONG\n", bad); return 1; }
    printf("kind_behind: all runs as the program\n");
    return 0;
}
