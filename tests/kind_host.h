// SPDX-License-Identifier: Apache-2.0
/* The machine that the replays of kinds run programs on: recorded runs, the accounts, the system calls, and calls into other programs.
 *
 * A call into another program is made as the runtime makes it. The instruction, the accounts and the seeds are read from the caller's memory in the C or the Rust
 * form, the accounts go from the caller's memory into the bank, the called program's image runs on an input of its own and may call others, and what it left goes
 * to the bank and to the caller's memory: lamports, owner, data, and a new length where the runtime writes it (in front of the data, and where the caller's `AccountInfo`
 * has it, on the heap or the stack). The system program is written out here (transfer, create, assign, allocate). A program without a file in ELF_DIR cannot be
 * called. Charges: 1,000 units for a call and one for 250 bytes of the instruction and of each account.
 *
 * With `with_regions` the data of every account is a region of its own (`direct_mapping`): read-only where the program may not write it, and every second one that it
 * may write is still to be copied. A called program that gives an account's data another length gives the region another length.
 *
 * The clock that programs read is `clock_now`: zeros, unless the test sets it before the first run. */
#ifndef TRJITT_KIND_HOST_H
#define TRJITT_KIND_HOST_H
#include "lean_svm_jit.h"
#include "trjitt_kind.h"
#include "../sim/trjitt_sim_crypto.h"
#include <pthread.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum { STACK = 262144, SLACK = 10240, HEAP_MOST = 1 << 20, LEVELS = 5, ACCTS = 256 };
typedef struct { uint8_t key[32], owner[32]; uint64_t lamports, len; uint8_t *data; int exec; } Acct;
typedef struct { uint8_t acct, signer, writable; } Meta;
typedef struct { uint8_t pid[32], rent[24], tag[8]; uint8_t *in; uint64_t n, r2, units, heap; int kind; Acct *acct; int na; Meta m[ACCTS]; int nm; } Run;

static const char *elf_dir;
static int with_calls, with_regions;
static const uint8_t RENT_ID[32] = {6,167,213,23,25,44,92,81,33,140,201,76,61,74,241,127,88,218,238,8,155,161,253,68,227,219,217,138};
static uint8_t clock_now[40];
static const uint8_t CLOCK_ID[32] = {6,167,213,23,24,199,116,201,40,86,99,152,105,29,94,182,139,94,184,163,155,75,109,92,115,85,91,33};

static uint8_t *slurp(const char *p, uint64_t *n) {
    FILE *f = fopen(p, "rb"); if (!f) return NULL;
    fseek(f, 0, SEEK_END); const long z = ftell(f); rewind(f);
    uint8_t *b = calloc(1U, (size_t)z + 16U);
    if (!b || fread(b, 1, (size_t)z, f) != (size_t)z) { fclose(f); free(b); return NULL; }
    fclose(f); *n = (uint64_t)z; return b;
}
static uint64_t rd(const uint8_t *p) { uint64_t v; memcpy(&v, p, 8U); return v; }
static uint8_t *wr(uint8_t *p, uint64_t v) { memcpy(p, &v, 8U); return p + 8; }
static uint8_t *page_alloc(uint64_t n) { n = (n + 4095U) & ~4095ULL; uint8_t *p = aligned_alloc(4096U, n ? n : 4096U); memset(p, 0, n ? n : 4096U); return p; }

/* ---- the input region as the runtime writes it ---- */

static uint64_t input_size(const Acct *a, const Meta *m, int nm, uint64_t nd) {
    uint64_t room = 8U + 8U + nd + 32U;
    for (int k = 0; k < nm; k++) room += 96U + SLACK + a[m[k].acct].len + 8U;
    return room;
}
/* Returns its size; `*r2`: the address of the instruction's data. */
static uint64_t input_write(uint8_t *in, const Acct *acct, const Meta *m, int nm, const uint8_t *data, uint64_t nd, const uint8_t *pid, uint64_t *r2) {
    uint8_t *o = wr(in, (uint64_t)nm);
    for (int k = 0; k < nm; k++) {
        int j = 0; while (j < k && m[j].acct != m[k].acct) j++;
        if (j < k) { memset(o, 0, 8U); *o = (uint8_t)j; o += 8; continue; }
        const Acct *a = &acct[m[k].acct];
        memset(o, 0, 8U); o[0] = 0xFFU; o[1] = m[k].signer; o[2] = m[k].writable; o[3] = (uint8_t)a->exec; o += 8;
        memcpy(o, a->key, 32U); memcpy(o + 32, a->owner, 32U); o += 64;
        o = wr(o, a->lamports); o = wr(o, a->len); if (a->len) memcpy(o, a->data, a->len); o += a->len;
        const uint64_t pad = SLACK + (8U - a->len % 8U) % 8U; memset(o, 0, pad); o += pad; o = wr(o, UINT64_MAX);
    }
    o = wr(o, nd); *r2 = 0x400000000ULL + (uint64_t)(o - in); if (nd) memcpy(o, data, nd); o += nd; memcpy(o, pid, 32U); o += 32;
    return (uint64_t)(o - in);
}

/* A run file is what keep_run_replay reads. 0 if there is none, or, without calls into other programs, if the machine stopped the run or it returned an error. */
static int load(Run *r, const char *path) {
    uint64_t z; uint8_t *b = slurp(path, &z); if (!b) return 0;
    memset(r, 0, sizeof(*r)); memcpy(r->pid, b, 32U);
    const uint64_t *w = (const uint64_t *)(void *)(b + 32); uint64_t i = 0U;
    #define NEXT (w[i++])
    #define BYTES(k) ({ const uint8_t *q_ = (const uint8_t *)(w + i); i += ((k) + 7U) / 8U; q_; })
    (void)NEXT; r->units = NEXT; r->heap = NEXT; memcpy(r->rent, BYTES(17U), 17U);
    const uint64_t na = NEXT, ni = NEXT, *acct = w + i; i += 12U * na;
    const uint8_t *ix = NULL, *data = NULL; uint64_t nx = 0, nd = 0, nv = 0; const uint64_t *vary = NULL;
    for (uint64_t k = 0; k < ni; k++) {
        (void)NEXT; const uint64_t a = NEXT, d = NEXT, v = NEXT; const uint8_t *pa = BYTES(a), *pd = BYTES(d);
        if (k == 0U) { ix = pa; nx = a; data = pd; nd = d; vary = w + i; nv = v; } i += 2U * v;
    }
    const uint8_t *slot[256] = {0}; uint64_t len[256] = {0};
    for (uint64_t np = NEXT; np--;) { const uint64_t s = NEXT, n = NEXT; const uint8_t *p = BYTES(n); if (s < 256U) { slot[s] = p; len[s] = n; } }
    if ((!with_calls && (w[i] != 0U || w[i + 1U] != 0U)) || na > 126U || nx > ACCTS || r->heap > HEAP_MOST) { free(b); return 0; }
    r->acct = calloc(na + 1U, sizeof(Acct)); r->na = (int)na; r->nm = (int)nx;
    for (uint64_t t = 0; t < na; t++) {
        const uint64_t *a = acct + 12U * t; Acct *q = &r->acct[t];
        memcpy(q->key, (a[0] & 1U) ? (const uint8_t *)(a + 4) : slot[126] + 32U * t, 32U); memcpy(q->owner, a + 8, 32U);
        q->exec = (a[0] & 2U) != 0U; q->lamports = rd(slot[t]); q->len = a[2]; q->data = malloc(a[2] + 1U); memcpy(q->data, slot[t] + 8, a[2]);
    }
    for (uint64_t k = 0; k < nx; k++) r->m[k] = (Meta){ ix[k], (acct[12U * ix[k]] & 4U) != 0U, (acct[12U * ix[k]] & 8U) != 0U };
    r->in = page_alloc(input_size(r->acct, r->m, r->nm, nd));
    r->n = input_write(r->in, r->acct, r->m, r->nm, data, nd, r->pid, &r->r2);
    uint8_t *o = r->in + (r->r2 - 0x400000000ULL);
    for (uint64_t k = 0; k < nv; k++) for (uint64_t j = vary[2U * k]; j < vary[2U * k] + vary[2U * k + 1U]; j++) if (j < len[128] && j < nd) o[j] = slot[128][j];
    memcpy(r->tag, o, nd < 8U ? nd : 8U); r->kind = -1; free(b); return 1;
}

/* ---- the state of a run ---- */

/* An account of the bank: the run's own, until a called program or a call writes it. */
typedef struct { Acct a; uint64_t room; uint8_t *mine; } Held;
typedef struct { uint8_t *stack, *heap, *in; uint64_t in_room, heap_len; const uint8_t *pid; const Meta *m; int nm; } Level;
typedef struct { uint8_t *b; uint64_t n, room, calls; } Notes;     /* what called programs did, as words of a job */
static _Thread_local struct {
    const Run *run; Held held[ACCTS]; int dirty; Level lv[LEVELS + 1]; int level;
    uint8_t ret[1024], ret_pid[32]; uint64_t ret_n;
    Notes *notes;
} vm;
static _Thread_local uint8_t *stack, *heap, *buf, rent[24]; static _Thread_local uint64_t heap_len, buf_len; static _Thread_local long calls, stop_at = -1;
/* What called programs did, for all threads: calls that went well, that changed the length of some data, that failed, and the id that no one answered. */
/* `grows`: every call of the run itself also changes the length of the first account's data, or, where that is a region, the region's. */
static _Thread_local int grows;
static uint64_t n_inner, n_resized, n_failed; static uint32_t unanswered;

static void bank_reset(void) {
    if (vm.dirty) for (int i = 0; i < vm.run->na; i++) vm.held[i].a = vm.run->acct[i];
    vm.dirty = 0; vm.ret_n = 0U; memset(vm.ret_pid, 0, 32U);
}
static void bank_open(const Run *r) {
    if (vm.run != r) { vm.run = r; vm.dirty = 1; }
    bank_reset(); vm.level = 0; vm.lv[0].pid = r->pid; vm.lv[0].m = r->m; vm.lv[0].nm = r->nm;
}
static void held_data(int i, const uint8_t *d, uint64_t n) {
    Held *h = &vm.held[i]; vm.dirty = 1;
    if (h->room < n) { uint8_t *p = malloc(n * 2U + 64U); if (h->a.data == h->mine && h->mine) { memcpy(p, h->mine, h->a.len); h->a.data = p; } free(h->mine); h->mine = p; h->room = n * 2U + 64U; }
    if (n) memmove(h->mine, d, n);
    h->a.data = h->mine; h->a.len = n;
}
static uint64_t mix(uint64_t h, const uint8_t *p, uint64_t n) {
    uint64_t v; for (; n >= 8U; n -= 8U, p += 8) { memcpy(&v, p, 8U); h = (h ^ v) * 0x9E3779B97F4A7C15ULL; h ^= h >> 29; }
    for (; n; n--) h = (h ^ *p++) * 0x100000001B3ULL;
    return h;
}
/* All that called programs left: the accounts in the bank and the return data. */
static uint64_t bank_hash(void) {
    uint64_t h = mix(vm.ret_n + 1U, vm.ret, vm.ret_n);
    h = mix(h, vm.ret_pid, 32U);
    if (vm.dirty) for (int i = 0; i < vm.run->na; i++) { const Acct *a = &vm.held[i].a; if (a->data == vm.run->acct[i].data && a->lamports == vm.run->acct[i].lamports && !memcmp(a->owner, vm.run->acct[i].owner, 32U)) continue;
        const uint64_t w[3] = { (uint64_t)i, a->lamports, a->len }; h = mix(mix(mix(h, (const uint8_t *)w, 24U), a->owner, 32U), a->data, a->len); }
    return h;
}

/* ---- memory ---- */

/* Accounts in regions of their own. `buf` has the input without the data; the data lies in `apart` at the same offsets, and a copy of a region that was still to be
 * copied in `copied`. */
static _Thread_local struct { TrjittExtRegion t[2 * ACCTS + 2]; uint64_t len[2 * ACCTS + 2], n, first; uint8_t *apart, *copied; uint64_t room; } reg;
static void region_copy(TrjittExtRegion *e) {
    uint8_t *to = reg.copied + (e->vm_addr - 0x400000000ULL);
    memcpy(to, e->host_ptr, e->len); e->host_ptr = to; e->flags = TRJITT_EXT_REGION_WRITABLE;
}
static uint8_t *at(const TrjittNativeCtx *c, uint64_t a, uint64_t n, int w) {
    uint64_t o = a & 0xffffffffULL;
    switch (a >> 32) {
    case 2: return o + n <= c->stack_len ? c->stack_ptr + o : NULL;
    case 3: return o + n <= c->heap_len ? c->heap_ptr + o : NULL;
    case 4: if (o + n <= c->input_len) return c->input_ptr + o;
        for (uint64_t i = 0; i < c->ext_regions_count; i++) {
            TrjittExtRegion *e = (TrjittExtRegion *)(uintptr_t)&c->ext_regions_ptr[i];
            if (a < e->vm_addr || a - e->vm_addr > e->len || n > e->len - (a - e->vm_addr)) continue;
            if (w && (e->flags & TRJITT_EXT_REGION_COW)) region_copy(e);
            return !w || (e->flags & TRJITT_EXT_REGION_WRITABLE) ? e->host_ptr + (a - e->vm_addr) : NULL;
        }
        return NULL;
    default: o = a - c->rodata_vaddr; return !w && o <= c->rodata_len && n <= c->rodata_len - o ? c->rodata_ptr + o : NULL;
    }
}

static void regions_open(TrjittNativeCtx *c, const Run *r) {
    if (reg.room < r->n) { free(reg.apart); free(reg.copied); reg.room = r->n; reg.apart = page_alloc(r->n); reg.copied = page_alloc(r->n); }
    uint64_t o = 8U, from = 0U; reg.n = 0U; reg.first = 0U;
    /* a changed bit in a length: the input stays in one piece */
    for (int k = 0; k < r->nm; k++) {
        int j = 0; while (j < k && r->m[j].acct != r->m[k].acct) j++;
        if (j == k && rd(buf + o + 80U) != r->acct[r->m[k].acct].len) return;
        o += j < k ? 8U : ((88U + r->acct[r->m[k].acct].len + SLACK + 7U) & ~7ULL) + 8U;
    }
    o = 8U;
    for (int k = 0; k < r->nm; k++) {
        int j = 0; while (j < k && r->m[j].acct != r->m[k].acct) j++;
        if (j < k) { o += 8U; continue; }
        const uint64_t dl = rd(buf + o + 80U), d = o + 88U, end = ((d + dl + SLACK + 7U) & ~7ULL);
        if (dl) {
            if (!reg.first) reg.first = d; else reg.t[reg.n++] = (TrjittExtRegion){ 0x400000000ULL + from, d - from, buf + from, TRJITT_EXT_REGION_WRITABLE, 0U };
            memcpy(reg.apart + d, buf + d, dl); memset(buf + d, 0xA5, dl);
            const int may = r->m[k].writable && !memcmp(r->acct[r->m[k].acct].owner, r->pid, 32U);
            reg.t[reg.n] = (TrjittExtRegion){ 0x400000000ULL + d, dl, reg.apart + d, !may ? 0U : (k & 1) ? TRJITT_EXT_REGION_COW : TRJITT_EXT_REGION_WRITABLE, (uint32_t)reg.n }; reg.n++;
            from = d + dl;
        }
        o = end + 8U;
    }
    if (!reg.first) return;
    reg.t[reg.n++] = (TrjittExtRegion){ 0x400000000ULL + from, r->n - from, buf + from, TRJITT_EXT_REGION_WRITABLE, 0U };
    for (uint64_t i = 0; i < reg.n; i++) reg.len[i] = reg.t[i].len;
    c->input_len = c->input_wlen = reg.first; c->ext_regions_ptr = reg.t; c->ext_regions_count = reg.n;
}
/* What a host takes back after a kind has called other programs: the bank, and regions that have another length now. `in`: the input that the run began with. */
static void take_back(const TrjittNativeCtx *c, const uint8_t *in) {
    bank_reset();
    if (c->ext_regions_count) for (uint64_t i = 0; i < reg.n; i++) if (reg.t[i].len != reg.len[i]) { reg.t[i].len = reg.len[i]; memcpy(reg.t[i].host_ptr, in + (reg.t[i].vm_addr - 0x400000000ULL), reg.len[i]); }
}
/* The input in one piece again. */
static void regions_close(const TrjittNativeCtx *c) {
    if (c->ext_regions_count) for (uint64_t i = 0; i < reg.n; i++) { const TrjittExtRegion *e = &reg.t[i]; const uint64_t o = e->vm_addr - 0x400000000ULL;
        if (e->host_ptr != buf + o) memcpy(buf + o, e->host_ptr, e->len); }
}
static int64_t region_copied(TrjittNativeCtx *c) {
    if (c->fault_kind == TRJITT_FAULT_STORE_AV) for (uint64_t i = 0; i < c->ext_regions_count; i++) {
        TrjittExtRegion *e = &reg.t[i];
        if (!(e->flags & TRJITT_EXT_REGION_COW) || c->fault_vaddr - e->vm_addr >= e->len) continue;
        region_copy(e); c->fault_kind = TRJITT_FAULT_NONE; return 0;
    }
    c->exit_code = TRJITT_HOST_EXIT_ACCESS_VIOL; return 0;
}

/* ---- calls into other programs ---- */

static int derive(const TrjittNativeCtx *c, const uint8_t *table, uint64_t n, int bump, const uint8_t *pid, uint8_t *out) {
    SimSha256 h; sim_sha256_init(&h);
    for (uint64_t i = 0; i < n; i++) { const uint64_t p = rd(table + 16U * i), l = rd(table + 16U * i + 8U); if (l > 32U) return -1; if (!l) continue; const uint8_t *s = at(c, p, l, 0); if (!s) return -1; sim_sha256_update(&h, s, l); }
    const uint8_t b = (uint8_t)bump; if (bump >= 0) sim_sha256_update(&h, &b, 1U);
    sim_sha256_update(&h, pid, 32U); sim_sha256_update(&h, (const uint8_t *)"ProgramDerivedAddress", 21U); sim_sha256_final(&h, out);
    return sim_ed25519_is_off_curve(out);
}

typedef struct { uint8_t key[32]; LeanSvmCompiledProgram *prog; } Callee;
static Callee callees[64]; static int n_callees; static pthread_mutex_t callee_lock = PTHREAD_MUTEX_INITIALIZER;
static const LeanSvmCompiledProgram *callee_of(const uint8_t *key) {
    const LeanSvmCompiledProgram *r = NULL; int i;
    pthread_mutex_lock(&callee_lock);
    for (i = 0; i < n_callees && memcmp(callees[i].key, key, 32U); i++) {}
    if (i < n_callees) r = callees[i].prog;
    else if (i < 64) {
        char p[4200], hex[65]; for (int j = 0; j < 32; j++) snprintf(hex + 2 * j, 3U, "%02x", key[j]);
        snprintf(p, sizeof(p), "%s/%s", elf_dir, hex); uint64_t z; uint8_t *elf = slurp(p, &z);
        memcpy(callees[i].key, key, 32U); if (elf && lean_svm_jit_compile_program(elf, z, &callees[i].prog) != 0) callees[i].prog = NULL;
        free(elf); r = callees[i].prog; n_callees++;
    }
    pthread_mutex_unlock(&callee_lock); return r;
}

/* The system program: what programs call it for. */
static int system_program(const Meta *m, int nm, const uint8_t *d, uint64_t nd) {
    static const uint8_t zero[32];
    #define A(i) (&vm.held[m[i].acct].a)
    if (nd < 4U || nm < 1) return 0;
    const uint32_t what = (uint32_t)d[0] | (uint32_t)d[1] << 8 | (uint32_t)d[2] << 16 | (uint32_t)d[3] << 24;
    vm.dirty = 1;
    if (what == 2U || what == 0U) {
        if (nd < 12U || nm < 2 || !m[0].signer || !m[0].writable || !m[1].writable) return 0;
        const uint64_t v = rd(d + 4); if (A(0)->lamports < v || (v && (A(0)->len || memcmp(A(0)->owner, zero, 32U)))) return 0;
        if (what == 0U && (nd < 52U || !m[1].signer || A(1)->lamports || A(1)->len || memcmp(A(1)->owner, zero, 32U))) return 0;
        A(0)->lamports -= v; A(1)->lamports += v; if (what == 2U) return 1;
        const uint64_t n = rd(d + 12); if (n > SLACK) return 0;
        uint8_t *p = calloc(1U, n + 1U); held_data(m[1].acct, p, n); free(p); memcpy(A(1)->owner, d + 20, 32U); return 1;
    }
    if (!m[0].signer || !m[0].writable || memcmp(A(0)->owner, zero, 32U)) return 0;
    if (what == 1U && nd >= 36U) { memcpy(A(0)->owner, d + 4, 32U); return 1; }
    if (what == 8U && nd >= 12U && rd(d + 4) <= SLACK && !A(0)->len) { const uint64_t n = rd(d + 4); uint8_t *p = calloc(1U, n + 1U); held_data(m[0].acct, p, n); free(p); return 1; }
    return 0;
    #undef A
}

static int64_t answer(TrjittNativeCtx *c);
/* Run a program on accounts of the bank. 1 if it ended well; its units are taken from `c`. */
static int run_callee(TrjittNativeCtx *c, const uint8_t *pid, const Meta *m, int nm, const uint8_t *data, uint64_t nd) {
    static const uint8_t zero[32];
    vm.ret_n = 0U; memcpy(vm.ret_pid, pid, 32U);
    if (!memcmp(pid, zero, 32U)) { if (c->cu < 150) return 0; c->cu -= 150; return system_program(m, nm, data, nd); }
    const LeanSvmCompiledProgram *prog = callee_of(pid);
    if (!prog || vm.level + 1 >= LEVELS) return 0;
    Level *l = &vm.lv[++vm.level];
    if (!l->stack) { l->stack = page_alloc(STACK); l->heap = page_alloc(HEAP_MOST); }
    const uint64_t room = input_size(&vm.held[0].a, m, 0, nd) + ({ uint64_t s = 0; for (int i = 0; i < nm; i++) s += 104U + SLACK + vm.held[m[i].acct].a.len; s; });
    if (l->in_room < room) { free(l->in); l->in = page_alloc(room); l->in_room = room; }
    l->pid = pid; l->m = m; l->nm = nm; l->heap_len = 32768U;
    memset(l->stack, 0, STACK); memset(l->heap, 0, l->heap_len);
    static _Thread_local Acct flat[LEVELS + 1][ACCTS]; Acct *a = flat[vm.level];
    for (int i = 0; i < vm.run->na; i++) a[i] = vm.held[i].a;
    TrjittNativeCtx *d = calloc(1U, sizeof(*d)); uint64_t r2;
    const uint64_t n = input_write(l->in, a, m, nm, data, nd, pid, &r2);
    d->regs[1] = 0x400000000ULL; d->regs[2] = r2; d->regs[10] = 0x200001000ULL; d->cu = c->cu;
    d->stack_ptr = d->stack_wptr = l->stack; d->stack_len = d->stack_wlen = STACK; d->heap_ptr = d->heap_wptr = l->heap; d->heap_len = d->heap_wlen = l->heap_len;
    d->input_ptr = d->input_wptr = l->in; d->input_len = d->input_wlen = n; d->syscall_trampoline = answer;
    const int64_t rc = trjitt_host_exec_program((const struct LeanSvmCompiledProgram *)prog, d);
    int ok = rc == 0 && d->exit_code == TRJITT_HOST_EXIT_OK && d->regs[0] == 0U;
    c->cu = d->cu < 0 ? 0 : d->cu;
    free(d); vm.level--;
    const uint8_t *o = l->in + 8;
    for (int k = 0; k < nm && ok; k++) {
        int j = 0; while (j < k && m[j].acct != m[k].acct) j++;
        if (j < k) { o += 8; continue; }
        const uint64_t was = a[m[k].acct].len, len = rd(o + 80), lam = rd(o + 72); Held *h = &vm.held[m[k].acct]; const uint8_t *p = o + 88;
        o += 88U + was + SLACK + (8U - was % 8U) % 8U + 8U;
        const int data_same = len == was && !memcmp(p, h->a.data, was), same = data_same && lam == h->a.lamports && !memcmp(p - 48, h->a.owner, 32U);
        if (same) continue;
        if (!m[k].writable || len > was + SLACK || (lam < h->a.lamports && memcmp(h->a.owner, pid, 32U)) || ((!data_same || memcmp(p - 48, h->a.owner, 32U)) && memcmp(h->a.owner, pid, 32U))) { ok = 0; break; }
        vm.dirty = 1; h->a.lamports = lam; if (!data_same) held_data(m[k].acct, p, len); memcpy(h->a.owner, p - 48, 32U);
    }
    return ok;
}

/* What the caller says of an account: addresses in its memory. */
typedef struct { uint64_t lamports, data, len_at, len, owner; int found; } Info;
static int invoke(TrjittNativeCtx *c, int rust) {
    const uint64_t R1 = c->regs[1], R2 = c->regs[2], R3 = c->regs[3], R4 = c->regs[4], R5 = c->regs[5];
    #define PEEK(a, n) ({ const uint8_t *p_ = at(c, (a), (n), 0); if (!p_) return 0; p_; })
    const uint8_t *ins = PEEK(R1, rust ? 80U : 40U), *pid; uint64_t metas, nm, dat, nd;
    if (rust) { metas = rd(ins); nm = rd(ins + 16); dat = rd(ins + 24); nd = rd(ins + 40); pid = ins + 48; }
    else { pid = PEEK(rd(ins), 32U); metas = rd(ins + 8); nm = rd(ins + 16); dat = rd(ins + 24); nd = rd(ins + 32); }
    if (nm > 255U || nd > 10240U || R3 > 255U || R5 > 16U) return 0;
    uint8_t prog[32], data[10240 + 8], pda[16][32]; memcpy(prog, pid, 32U); if (nd) memcpy(data, PEEK(dat, nd), nd);
    if ((c->cu -= (int64_t)(1000U + nd / 250U)) < 0) return 0;
    const Level *me = &vm.lv[vm.level];
    for (uint64_t i = 0; i < R5; i++) { const uint8_t *s = PEEK(R4 + 16U * i, 16U); const uint64_t n = rd(s + 8); if (n > 16U || derive(c, n ? PEEK(rd(s), 16U * n) : s, n, -1, me->pid, pda[i]) != 1) return 0; }
    static _Thread_local struct { Meta m[ACCTS]; Info info[ACCTS]; } keep[LEVELS + 1];
    Meta *m = keep[vm.level].m; Info *info = keep[vm.level].info; int8_t mine[ACCTS]; memset(info, 0, sizeof(keep[0].info)); memset(mine, 0, sizeof(mine));
    for (int i = 0; i < me->nm; i++) mine[me->m[i].acct] |= (int8_t)(1 | me->m[i].signer << 1 | me->m[i].writable << 2);
    for (uint64_t i = 0; i < nm; i++) {
        const uint8_t *q = PEEK(metas + (rust ? 34U : 16U) * i, rust ? 34U : 16U), *key = rust ? q : PEEK(rd(q), 32U);
        const int s = q[rust ? 32 : 9] != 0U, w = q[rust ? 33 : 8] != 0U; int t = 0, held = 0;
        while (t < vm.run->na && memcmp(vm.held[t].a.key, key, 32U)) t++;
        if (t == vm.run->na || !mine[t]) return 0;
        for (uint64_t j = 0; j < R5; j++) held |= !memcmp(pda[j], key, 32U);
        if ((s && !held && !(mine[t] & 2)) || (w && !(mine[t] & 4))) return 0;
        m[i] = (Meta){ (uint8_t)t, (uint8_t)s, (uint8_t)w };
    }
    for (uint64_t i = 0; i < nm; i++) for (uint64_t j = 0; j < i; j++) if (m[i].acct == m[j].acct) { m[i].signer |= m[j].signer; m[i].writable |= m[j].writable; m[j] = m[i]; }
    for (uint64_t k = 0; k < R3; k++) {
        const uint8_t *q = PEEK(R2 + (rust ? 48U : 56U) * k, rust ? 48U : 56U), *key = PEEK(rd(q), 32U); int t = 0;
        while (t < vm.run->na && memcmp(vm.held[t].a.key, key, 32U)) t++;
        if (t == vm.run->na || info[t].found) continue;
        Info *f = &info[t]; f->found = 1;
        if (rust) { f->lamports = rd(PEEK(rd(q + 8) + 24U, 8U)); f->len_at = rd(q + 16) + 32U; const uint8_t *v = PEEK(rd(q + 16) + 24U, 16U); f->data = rd(v); f->len = rd(v + 8); f->owner = rd(q + 24); }
        else { f->lamports = rd(q + 8); f->len = rd(q + 16); f->len_at = R2 + 56U * k + 16U; f->data = rd(q + 24); f->owner = rd(q + 32); }
        if (f->lamports >> 32 != 4U || f->owner >> 32 != 4U || (f->data >> 32 != 4U && f->len)) return 0;     /* the runtime wants its own addresses */
    }
    /* the caller's memory goes to the bank */
    for (uint64_t i = 0; i < nm; i++) {
        const int t = m[i].acct; Held *h = &vm.held[t]; const Info *f = &info[t]; if (h->a.exec) continue;
        if (!f->found) return 0;
        if ((c->cu -= (int64_t)(f->len / 250U)) < 0) return 0;
        if (!(mine[t] & 4)) continue;
        const uint64_t lam = rd(PEEK(f->lamports, 8U)); const uint8_t *owner = PEEK(f->owner, 32U), *d = f->len ? PEEK(f->data, f->len) : owner;
        if (lam != h->a.lamports) { h->a.lamports = lam; vm.dirty = 1; }
        if (f->len != h->a.len || (f->len && memcmp(d, h->a.data, f->len))) { if (memcmp(h->a.owner, me->pid, 32U)) return 0; held_data(t, d, f->len); }
        if (memcmp(owner, h->a.owner, 32U)) { memcpy(h->a.owner, owner, 32U); vm.dirty = 1; }
    }
    if (!run_callee(c, prog, m, (int)nm, data, nd)) return 0;
    /* and back */
    for (uint64_t i = 0; i < nm; i++) {
        const int t = m[i].acct; const Held *h = &vm.held[t]; Info *f = &info[t]; if (h->a.exec || !(mine[t] & 4) || !f->found) continue;
        uint8_t *q = at(c, f->lamports, 8U, 1), *o = at(c, f->owner, 32U, 1); if (!q || !o) return 0;
        wr(q, h->a.lamports); memcpy(o, h->a.owner, 32U);
        if (h->a.len != f->len) {
            __atomic_fetch_add(&n_resized, 1U, __ATOMIC_RELAXED);
            uint8_t *n1 = at(c, f->len_at, 8U, 1), *n2 = at(c, f->data - 8U, 8U, 1); if (!n1 || !n2) return 0;
            wr(n1, h->a.len); wr(n2, h->a.len);
            if (vm.level == 0) for (uint64_t j = 0; j < c->ext_regions_count; j++) if (reg.t[j].vm_addr == f->data) reg.t[j].len = h->a.len;
        }
        if (h->a.len || f->len) {
            const uint64_t most = h->a.len > f->len ? h->a.len : f->len;
            uint8_t *d = (uint8_t *)(uintptr_t)at(c, f->data, h->a.len, 0); if (!d) return 0;
            const int apart = vm.level == 0 && c->ext_regions_count;
            memset(d, 0, apart ? h->a.len : most); if (h->a.len) memcpy(d, h->a.data, h->a.len);
        }
        f->len = h->a.len;
    }
    return 1;
}

static uint8_t *note_room(Notes *q, uint64_t n) { if (q->n + n > q->room) { q->room = 2U * (q->n + n) + 4096U; q->b = realloc(q->b, q->room); } uint8_t *p = q->b + q->n; memset(p, 0, n); q->n += n; return p; }
static void note_diff(Notes *q, uint64_t *ranges, uint64_t va, const uint8_t *was, const uint8_t *is, uint64_t n) {
    for (uint64_t i = 0; i < n;) {
        if (was[i] == is[i]) { i++; continue; }
        uint64_t e = i + 1U; while (e < n && e - i < 4096U && was[e] != is[e]) e++;
        uint8_t *p = note_room(q, 16U + ((e - i + 7U) & ~7ULL)); memcpy(wr(wr(p, va + i), e - i), is + i, e - i); ++*ranges; i = e;
    }
}
static int64_t inner_call(TrjittNativeCtx *c, int rust) {
    Notes *q = vm.level == 0 ? vm.notes : NULL; uint8_t *was = NULL, *w2 = NULL; const uint64_t n = c->input_len;
    if (q) { was = malloc(n + 1U); memcpy(was, c->input_ptr, n); if (c->ext_regions_count) { w2 = malloc(reg.room + 1U); for (uint64_t i = 0; i < reg.n; i++) memcpy(w2 + (reg.t[i].vm_addr - 0x400000000ULL), reg.t[i].host_ptr, reg.t[i].len); } }
    const int ok = invoke(c, rust);
    __atomic_fetch_add(ok ? &n_inner : &n_failed, 1U, __ATOMIC_RELAXED);
    if (!ok) { c->exit_code = TRJITT_HOST_EXIT_SYSCALL_ABORT; }
    else { c->regs[0] = 0U;
        if (grows && vm.level == 0) { if (c->ext_regions_count && reg.t[0].len > 8U) reg.t[0].len -= 8U; else wr(c->input_ptr + 88, rd(c->input_ptr + 88) + 1U); }
        if (q) { const uint64_t head = q->n; uint64_t ranges = 0U; (void)note_room(q, 24U); note_diff(q, &ranges, 0x400000000ULL, was, c->input_ptr, n);
            if (w2) for (uint64_t i = 0; i < reg.n; i++) note_diff(q, &ranges, reg.t[i].vm_addr, w2 + (reg.t[i].vm_addr - 0x400000000ULL), reg.t[i].host_ptr, reg.t[i].len);
            wr(wr(wr(q->b + head, 0U), (uint64_t)c->cu), ranges); q->calls++; } }
    free(was); free(w2); return 0;
}

/* ---- the system calls ---- */

static int64_t answer(TrjittNativeCtx *c) {
    const uint64_t a = c->regs[1], b = c->regs[2], n = c->regs[3]; uint64_t r = 0; uint8_t *x, *y;
    #define DIE do { c->exit_code = TRJITT_HOST_EXIT_SYSCALL_ABORT; return 0; } while (0)
    #define PAY(k) do { const uint64_t k_ = (k); if (c->cu < 0 || (uint64_t)c->cu < k_) { c->cu = 0; c->exit_code = TRJITT_HOST_EXIT_OOC; return 0; } c->cu -= (int64_t)k_; } while (0)
    #define MEM(k) ((k) < 2500U ? 10U : (k) / 250U)
    if (c->fault_kind) return region_copied(c);
    if (vm.level == 0 && calls++ == stop_at) DIE;
    switch (c->syscall_id) {
    case 0x717cc4a3U: case 0x434371f8U: PAY(MEM(n)); if (!n) break;
        if (c->syscall_id == 0x717cc4a3U && (a - b < n || b - a < n)) DIE;
        x = at(c, a, n, 1); y = at(c, b, n, 0); if (!x || !y) DIE; memmove(x, y, n); break;
    case 0x3770fb22U: PAY(MEM(n)); if (!n) break; x = at(c, a, n, 1); if (!x) DIE; memset(x, (int)(b & 255U), n); break;
    case 0x5fdcde31U: { PAY(MEM(n)); uint8_t *o = at(c, c->regs[4], 4U, 1); x = n ? at(c, a, n, 0) : o; y = n ? at(c, b, n, 0) : o; if (!o || !x || !y) DIE;
        int32_t d = 0; for (uint64_t i = 0; i < n && !d; i++) d = (int32_t)x[i] - (int32_t)y[i];
        memcpy(o, &d, 4U); break; }
    case 0x207559bdU: PAY(b > 100U ? b : 100U); break;                              /* log */
    case 0x5c2a3178U: case 0x52ba5096U: case 0x7ef088caU: PAY(100U); break;        /* log_64, compute units, pubkey */
    case 0x7317b434U: { PAY(100U); x = at(c, a, 16U * b, 0); if (!x) DIE; uint64_t s = 0; for (uint64_t i = 0; i < b; i++) s += rd(x + 16U * i + 8U); PAY(100U * b + s); break; }
    case 0x85532d94U: PAY(100U); r = 1U + (uint64_t)vm.level; break;               /* stack height */
    case 0xbf7188f6U: PAY(124U); x = at(c, a, 24U, 1); if (!x) DIE; memset(x, 0, 24U); memcpy(x, rent, 17U); break;
    case 0xd56b5fe9U: PAY(140U); x = at(c, a, 40U, 1); if (!x) DIE; memcpy(x, clock_now, 40U); break;
    case 0x13c1b505U: { const uint64_t len = c->regs[4]; PAY(100U + MEM(len)); x = at(c, b, len, 1); y = at(c, a, 32U, 0); if (!x || !y || n + len < n) DIE;     /* any sysvar: rent and clock */
        const int is_rent = !memcmp(y, RENT_ID, 32U); const uint8_t *v = is_rent ? rent : clock_now; const uint64_t have = is_rent ? 17U : 40U;
        if (!is_rent && memcmp(y, CLOCK_ID, 32U)) r = 2U; else if (have < n + len) r = 1U; else memcpy(x, v + n, len); break; }
    case 0xa226d3ebU: PAY(b / 250U + 100U); if (b > 1024U) DIE; if (b) { x = at(c, a, b, 0); if (!x) DIE; memcpy(vm.ret, x, b); } vm.ret_n = b; memcpy(vm.ret_pid, vm.lv[vm.level].pid, 32U); break;
    case 0x5d2245e4U: { PAY(100U); const uint64_t k = b < vm.ret_n ? b : vm.ret_n; r = vm.ret_n; if (!k) break; PAY((k + 32U) / 250U); x = at(c, a, k, 1); y = at(c, n, 32U, 1); if (!x || !y) DIE; memcpy(x, vm.ret, k); memcpy(y, vm.ret_pid, 32U); break; }
    case 0x11f49d86U: { PAY(85U); SimSha256 h; sim_sha256_init(&h); x = b ? at(c, a, 16U * b, 0) : c->stack_ptr; y = at(c, n, 32U, 1); if (!x || !y) DIE;
        for (uint64_t i = 0; i < b; i++) { const uint64_t p = rd(x + 16U * i), l = rd(x + 16U * i + 8U); PAY(l / 2U > 10U ? l / 2U : 10U); if (!l) continue; const uint8_t *s = at(c, p, l, 0); if (!s) DIE; sim_sha256_update(&h, s, l); }
        sim_sha256_final(&h, y); break; }
    case 0x9377323cU: case 0x48504a38U: { const int find = c->syscall_id == 0x48504a38U; if (b > 16U) DIE; x = b ? at(c, a, 16U * b, 0) : c->stack_ptr; const uint8_t *pid = at(c, n, 32U, 0);
        uint8_t *o = at(c, c->regs[4], 32U, 1), dg[32]; if (!x || !pid || !o) DIE;
        int k = 0, found = 0;
        for (; k < (find ? 255 : 1) && !found; k += !found) { PAY(1500U); found = derive(c, x, b, find ? 255 - k : -1, pid, dg); if (found < 0) DIE; }
        if (!found) { r = 1U; break; }
        memcpy(o, dg, 32U); if (find) { x = at(c, c->regs[5], 1U, 1); if (!x) DIE; *x = (uint8_t)(255 - k); } break; }
    case 0xa22b9c85U: case 0xd7449092U: if (!with_calls) DIE; return inner_call(c, c->syscall_id == 0xd7449092U);
    default: __atomic_store_n(&unanswered, c->syscall_id, __ATOMIC_RELAXED); DIE;
    }
    c->regs[0] = r; trjitt_host_regions_unchanged(c); return 0;
}
/* A context as the runtime makes it for the run, on the input `in`. */
static void ready(TrjittNativeCtx *c, const Run *r, const uint8_t *in) {
    if (!stack) { stack = page_alloc(STACK); heap = page_alloc(HEAP_MOST); }
    if (buf_len < r->n) { free(buf); buf_len = (r->n + 8191U) & ~4095ULL; buf = page_alloc(buf_len); }
    memcpy(buf, in, r->n); memset(stack, 0, STACK); memset(heap, 0, r->heap); heap_len = r->heap; memcpy(rent, r->rent, 24U); calls = 0;
    bank_open(r);
    memset(c, 0, sizeof(*c)); c->regs[1] = 0x400000000ULL; c->regs[2] = r->r2; c->regs[10] = 0x200001000ULL; c->cu = (int64_t)r->units;
    c->stack_ptr = c->stack_wptr = stack; c->stack_len = c->stack_wlen = STACK;
    c->heap_ptr = c->heap_wptr = heap; c->heap_len = c->heap_wlen = heap_len; c->input_ptr = c->input_wptr = buf; c->input_len = c->input_wlen = r->n; c->syscall_trampoline = answer;
    if (with_regions) regions_open(c, r);
}
#endif
