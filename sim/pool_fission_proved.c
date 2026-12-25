/* SPDX-License-Identifier: Apache-2.0 */
/*
 * pool_fission_proved.c
 * Kept paths as the code that the proved compiler writes for them.
 *
 * `trjitt_lower_tapes` (`Trjitt/Decompile/TapeHost.lean`) turns the tapes of some paths into one sBPF program, holds that against every
 * tape (`codeOk`) and compiles it. What a run of the image is worth is `x64_paths_run` and `arm64_paths_run`
 * (`Trjitt/Decompile/TapeMachine.lean`): when it ends with r0 = 1 + n, tape n evaluates on the accounts, to the stores and the units that
 * lie in the frame.
 *
 * Trusted here is what those theorems ask of the caller. The inputs lie in the frame. An account's memory that the code reads itself is mapped at
 * 0x400000000 + slot * 2^24 with its length, and so is the data of a program at slot 200 + its number; the data of the program whose
 * functions the code re-runs lies at its own address as well. The two system calls answer as the runtime does. What is in the
 * rest of the stack does not matter. After the run the results go to the log of the path that held, in the order of its stores, from where
 * `fx_store` or the host puts them in place; nothing is written when r0 is 0.
 *
 * An account's data is mapped where the host has it. Its lamports are not next to it: they are read as inputs only, and a load the code would make
 * of them itself faults, which is a run that did not hold (`Mapped` speaks of loads that succeed).
 */
#include "pool_fission_internal.h"

#include <stdio.h>

#define FX_IMG_STACK 262144U
#define FX_IMG_CU (1LL << 40)               /* more than any run takes */
#define FX_AT_ACCOUNTS 0x400000000ULL
#define FX_DATA_SLOT 200U
#define SYS_CREATE_ADDRESS 0x9377323cU
#define SYS_FIND_ADDRESS   0x48504a38U

/* `n` words of the frame from `word` on: the first `bytes` of them are at `off` of the slot, and nothing is behind those. */
typedef struct FxIn  { uint32_t off, bytes; uint16_t word, n; uint8_t slot, lam; } FxIn;
/* `w` bytes of a result: kind 0: word `x`; 1: the value `x`. To `at` of the log; when `moves` is 0 or 1, that says the same of `d`, how far its run
 * is moved, which goes in front of it. To an entry that is no account, `slot`: right there. */
typedef struct FxOut { uint64_t x, d; uint32_t at; uint8_t slot, w, kind, moves; } FxOut;
typedef struct FxLeafOut { const FxOut *put; uint32_t n; uint8_t kind; uint64_t units; } FxLeafOut;
struct FxProved {
    trjitt_fn_t     fn;
    uint32_t        base;                   /* the frame's offset in the stack */
    uint32_t        n_in, n_leaf, n_map;
    const FxIn     *in;
    const FxLeafOut *leaf;
    const TrjittExtRegion *map;             /* `region_index`: the slot, for an account; the host's pointer is filled in for each run */
    const uint8_t  *data;                   /* of the program whose functions are re-run */
    uint64_t        data_len, data_at;
};

/* ---- the two system calls ---- */

static inline const uint8_t *guest(const TrjittNativeCtx *c, uint64_t va, uint64_t n) {
    return (va >= 0x200000000ULL && va - 0x200000000ULL <= c->stack_len && n <= c->stack_len - (va - 0x200000000ULL)) ? c->stack_ptr + (va - 0x200000000ULL) : NULL;
}
static int64_t derive(TrjittNativeCtx *c) {
    const int find = c->syscall_id == SYS_FIND_ADDRESS;
    uint64_t in[FX_CALL_MAX_IN], bump = 0ULL, out[4];
    uint32_t n = 0U;
    const uint8_t *table = NULL, *pid = NULL;
    if ((!find && c->syscall_id != SYS_CREATE_ADDRESS) || c->regs[2] > 15ULL || !(table = guest(c, c->regs[1], 16ULL * c->regs[2])) || !(pid = guest(c, c->regs[3], 32ULL))) goto stop;
    memset(in, 0, sizeof(in));
    for (uint64_t i = 0ULL; i < c->regs[2]; i++) {
        uint64_t s[2];
        memcpy(s, table + 16ULL * i, 16U);
        const uint8_t *b = s[1] <= 32ULL ? guest(c, s[0], s[1]) : NULL;
        if (!b || n + s[1] + 32ULL > sizeof(in)) goto stop;
        memcpy((uint8_t *)in + n, b, (size_t)s[1]);
        n += (uint32_t)s[1];
    }
    memcpy((uint8_t *)in + n, pid, 32U);
    uint8_t *to = (uint8_t *)(uintptr_t)guest(c, c->regs[4], 32ULL), *bt = find ? (uint8_t *)(uintptr_t)guest(c, c->regs[5], 1ULL) : NULL;
    if (!to || (find && !bt)) goto stop;
    const int64_t units = fx_pda_site(find ? FX_PDA_FIND : FX_PDA_CREATE, n, in, &bump, out);
    trjitt_host_regions_unchanged(c);
    if (units < 0) { c->regs[0] = 1ULL; return 0; }
    c->cu -= units;
    memcpy(to, out, 32U);
    if (find) *bt = (uint8_t)bump;
    c->regs[0] = 0ULL;
    return 0;
stop:
    c->exit_code = TRJITT_HOST_EXIT_SYSCALL_ABORT;
    return 0;
}

/* ---- a run ---- */

/* Persistent per-thread scratch, warmed before seccomp (`fx_proved_warm` via `trjitt_path_attach` / `fx_store_new`) so a run
 * makes no system call and does not touch 258 KiB of fresh stack frame or leave `region_guess` uninitialized. */
typedef struct FxProvedTls {
    uint8_t         stack[FX_IMG_STACK] __attribute__((aligned(64)));
    TrjittNativeCtx ctx;
    TrjittExtRegion map[TRJITT_SIM_MAX_TX_ACCOUNTS + 8U];
    const FxProved *last_map;
} FxProvedTls;

static _Thread_local FxProvedTls fx_proved_tls;

void fx_proved_warm(void) {
    FxProvedTls *t = &fx_proved_tls;
    t->last_map = NULL;
    memset(&t->ctx, 0, sizeof(t->ctx));
    t->stack[0] = 0U;
}

int fx_proved_run(const FxProved *p, const FxSlots *slots, uint64_t *left, int say) {
    FxProvedTls *const t = &fx_proved_tls;
    uint8_t *const f = t->stack + p->base;
    for (uint32_t i = 0U; i < p->n_in; i++) {
        const FxIn *q = &p->in[i];
        uint8_t *to = f + 8U * q->word;
        if (q->lam) { memcpy(to, &slots->lamports[q->slot], 8U); continue; }
        const uint8_t *from = (const uint8_t *)((uintptr_t)slots->at[q->slot] + q->off);
        if (q->bytes == 8U * q->n) { memcpy(to, from, q->bytes); continue; }
        memset(to, 0, 8U * q->n);
        if (q->bytes) memcpy(to, from, q->bytes);
    }
    TrjittNativeCtx *c = &t->ctx;
    memset(c, 0, offsetof(TrjittNativeCtx, region_guess));
    c->regs[10] = 0x200001000ULL;
    c->cu = FX_IMG_CU;
    c->fault_kind = TRJITT_FAULT_NONE;
    c->stack_ptr = c->stack_wptr = t->stack; c->stack_len = c->stack_wlen = FX_IMG_STACK;
    c->rodata_ptr = (uint8_t *)(uintptr_t)p->data; c->rodata_len = p->data_len; c->rodata_vaddr = p->data ? p->data_at : 0x100000000ULL;
    c->syscall_trampoline = derive;
    if (p->n_map) {
        if (t->last_map != p) {
            memcpy(t->map, p->map, p->n_map * sizeof(*t->map));
            memset(c->region_guess, 0, sizeof(c->region_guess));
            c->ext_regions_ptr = t->map; c->ext_regions_count = p->n_map;
            trjitt_host_guess_regions(c);
            t->last_map = p;
        } else {
            c->ext_regions_ptr = t->map; c->ext_regions_count = p->n_map;
        }
        for (uint32_t i = 0U; i < p->n_map; i++) if (t->map[i].region_index < FX_SLOTS)
            t->map[i].host_ptr = (uint8_t *)((uintptr_t)slots->at[t->map[i].region_index] + (t->map[i].region_index < FX_SLOT_KEYS ? 8U : 0U));
    }
    p->fn(c);
    const uint64_t n = c->regs[0] - 1ULL;
    if (c->exit_code != TRJITT_HOST_EXIT_OK || n >= p->n_leaf) {
        if (say) fprintf(stderr, "fission: proved code ended with %u and r0 = %llu at slot %llu after %lld instructions; fault %u at %#llx, %u bytes; system call %#x\n", c->exit_code, (unsigned long long)c->regs[0],
                         (unsigned long long)c->halt_pc, (long long)(FX_IMG_CU - c->cu), c->fault_kind, (unsigned long long)c->fault_vaddr, c->fault_len, c->syscall_id);
        return 0;
    }
    const FxLeafOut *l = &p->leaf[n];
    uint8_t *const log = (uint8_t *)left + FX_LOG_AT;
    #define VALUE(kind_, x_) __extension__ ({ uint64_t v_ = (x_); if ((kind_) == 0U) memcpy(&v_, f + 8U * v_, 8U); v_; })
    for (const FxOut *o = l->put, *end = o + l->n; o < end; o++) {
        const uint64_t v = VALUE(o->kind, o->x);
        uint8_t *const to = o->slot < FX_SLOT_KEYS ? log + o->at : (uint8_t *)(uintptr_t)slots->at[o->slot] + o->at;
        if (o->moves != 2U) { const uint64_t d = VALUE(o->moves, o->d); memcpy(to - 8U, &d, 8U); }
        switch (o->w) { case 8U: memcpy(to, &v, 8U); break; case 4U: memcpy(to, &v, 4U); break; case 2U: memcpy(to, &v, 2U); break; default: *to = (uint8_t)v; }
    }
    left[0] = VALUE(l->kind, l->units);
    left[1] = n;
    #undef VALUE
    return 1;
}

/* ---- from the words of `trjitt_lower_tapes` ---- */

static int by_address(const void *a, const void *b) {
    const uint64_t x = ((const uint64_t *)a)[1], y = ((const uint64_t *)b)[1];
    return (x > y) - (x < y);
}

/* What `w[0 .. n)` says, where the runs of all threads and processes find it. `x[0 .. n_x)`: the tapes it was made of. `len[s]`: how long the memory of
 * slot `s` is. `joined`: bit i is set if path i is in the code. NULL when there is no room, or something is read or written that no slot stands for. */
const FxProved *fx_proved_load(FxCode *code, uint64_t *w, uint64_t n, const FxTapeX *const *x, uint32_t n_x, const uint64_t len[FX_SLOTS], uint32_t *joined, void *(*take)(void *user, size_t n), void *user) {
    if (n < 8U || w[0] != 1ULL) return NULL;
    const uint64_t nest = w[1], n_in = w[2], n_slot = w[3], n_prog = w[4], n_leaf = w[5], own = w[6], native = w[7];
    uint64_t at = 8U;
    if (n_leaf != n_x || n_leaf > 32U || n_in > 512U || n_slot + n_prog > TRJITT_SIM_MAX_TX_ACCOUNTS) return NULL;
    FxProved *p = (FxProved *)take(user, sizeof(*p));
    FxIn *in = (FxIn *)take(user, (size_t)(n_in + 1U) * sizeof(*in));
    FxLeafOut *leaf = (FxLeafOut *)take(user, (size_t)n_leaf * sizeof(*leaf));
    TrjittExtRegion *map = (TrjittExtRegion *)take(user, (size_t)(n_slot + n_prog + 1U) * sizeof(*map));
    if (!p || !in || !leaf || !map) return NULL;
    *joined = 0U;
    for (uint64_t i = 0U; i < n_leaf; i++) *joined |= (uint32_t)(w[at++] != 0ULL) << i;
    qsort(w + at, (size_t)n_in, 16U, by_address);
    for (uint64_t i = 0U; i < n_in; i++, at += 2U) {
        const uint64_t slot = w[at + 1U] >> 24;
        const uint32_t off = (uint32_t)(w[at + 1U] & 0xFFFFFFULL);
        if (slot >= FX_SLOTS || w[at] >= 512ULL) return NULL;
        const uint8_t lam = (uint8_t)fx_is_lamports((uint32_t)slot, off);
        const uint32_t bytes = off >= len[slot] ? 0U : len[slot] - off < 8U ? (uint32_t)(len[slot] - off) : 8U;
        if (lam && off) return NULL;
        FxIn *q = p->n_in ? &in[p->n_in - 1U] : NULL;
        if (q && !lam && !q->lam && q->slot == slot && q->bytes == 8U * q->n && q->off + q->bytes == off && q->word + q->n == w[at]) { q->n++; q->bytes += bytes; }
        else in[p->n_in++] = (FxIn){ .off = off, .bytes = bytes, .word = (uint16_t)w[at], .n = 1U, .slot = (uint8_t)slot, .lam = lam };
    }
    for (uint64_t i = 0U; i < n_slot; i++, at++) {
        if (w[at] >= FX_SLOTS) return NULL;
        const uint64_t skip = w[at] < FX_SLOT_KEYS ? 8ULL : 0ULL;
        if (len[w[at]] <= skip) continue;
        map[p->n_map++] = (TrjittExtRegion){ .vm_addr = FX_AT_ACCOUNTS + (w[at] << 24) + skip, .len = len[w[at]] - skip, .region_index = (uint32_t)w[at] };
    }
    for (uint64_t i = 0U; i < n_prog; i++) {
        const uint64_t num = w[at], va = w[at + 1U], size = w[at + 2U];
        uint8_t *d = (uint8_t *)take(user, (size_t)size + 8U);
        if (!d) return NULL;
        memcpy(d, w + at + 3U, (size_t)size);
        at += 3U + (size + 7U) / 8U;
        if (num == own) { p->data = d; p->data_len = size; p->data_at = va; }
        map[p->n_map++] = (TrjittExtRegion){ .vm_addr = FX_AT_ACCOUNTS + ((FX_DATA_SLOT + num) << 24), .len = size, .host_ptr = d, .region_index = (uint32_t)(FX_DATA_SLOT + num) };
    }
    /* in the order of their addresses */
    for (uint32_t i = 1U; i < p->n_map; i++) for (uint32_t j = i; j > 0U && map[j - 1U].vm_addr > map[j].vm_addr; j--) { const TrjittExtRegion t = map[j]; map[j] = map[j - 1U]; map[j - 1U] = t; }
    for (uint64_t i = 0U; i < n_leaf; i++) {
        const uint64_t k = w[at];
        FxOut *o = (FxOut *)take(user, (size_t)(k + 1U) * sizeof(*o));
        if (!o) return NULL;
        leaf[i] = (FxLeafOut){ .put = o, .n = (uint32_t)k, .kind = (uint8_t)w[at + 1U], .units = w[at + 2U] };
        at += 3U;
        /* the results are the stores of the tape, one for one: each goes where the log of the tape has it */
        FxLogAt la;
        memset(&la, 0, sizeof(la));
        uint32_t s = 0U;
        for (uint64_t j = 0U; j < k; j++, at += 6U, s++) {
            while (s < x[i]->n_ops && x[i]->ops[s].op != TRJITT_FX_STORE && x[i]->ops[s].op != TRJITT_FX_STOREX) s++;
            if (s == x[i]->n_ops || x[i]->ops[s].imm != w[at + 1U] || x[i]->ops[s].aux != w[at]) return NULL;
            const TrjittFissionOp *t = &x[i]->ops[s];
            const int logged = fx_is_logged(t);
            if (!logged && t->op == TRJITT_FX_STOREX) return NULL;
            const uint32_t to = logged ? fx_log_step(&la, t) : t->imm & 0xFFFFFFU;
            o[j] = (FxOut){ .at = to, .slot = (uint8_t)(t->imm >> 24), .w = (uint8_t)w[at], .kind = (uint8_t)w[at + 2U], .x = w[at + 3U], .moves = logged && la.fresh ? (uint8_t)w[at + 4U] : 2U, .d = w[at + 5U] };
        }
    }
    if (at + (native + 7U) / 8U > n) return NULL;
    p->in = in; p->leaf = leaf; p->map = map; p->n_leaf = (uint32_t)n_leaf; p->base = (uint32_t)(4096U * nest);
    p->fn = (trjitt_fn_t)(uintptr_t)fx_code_publish(code, (const uint8_t *)(w + at), (size_t)native);
    if (fx_proved_tls.last_map == p) fx_proved_tls.last_map = NULL;
    return p->fn ? p : NULL;
}
