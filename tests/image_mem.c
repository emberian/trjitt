/* SPDX-License-Identifier: Apache-2.0
 * tests/image_mem.c
 * Memory syscalls answered by the compiled image (`TRJITT_HOST_ANSWER_MEM`).
 * The same call runs twice over equal memory, once with the host's leave and once without: over
 * the stack, the heap, the first input region and a table of further regions, some read-only, some
 * pending copy-on-write, in range and out, overlapping, too long and with too few units. Registers,
 * exit code, units, fault details and every byte of memory must agree. A call the image may answer
 * must not reach the callback, and one it may not answer must.
 *   cc -O2 -Iinclude tests/image_mem.c -L<lib> -lleansvm_jit -o image_mem
 */
#include "trjitt_host.h"
#undef NDEBUG
#include <assert.h>
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define MEMCPY  0x717cc4a3U
#define MEMMOVE 0x434371f8U
#define MEMSET  0x3770fb22U
#define MEMCMP  0x5fdcde31U
#define REGIONS 9U

typedef struct Mem { uint8_t stack[8192], heap[4096], input[4096], acc[REGIONS][512]; } Mem;
typedef struct Host { TrjittNativeCtx c; uint32_t calls; } Host;

/* Host address of [va, va + n), n > 0, in one region with the access, or NULL. */
static uint8_t *at(TrjittNativeCtx *c, uint64_t va, uint64_t n, int store) {
    uint64_t off = va & 0xFFFFFFFFULL, len = 0;
    uint8_t *p = NULL;
    switch (va >> 32) {
        case 2: p = c->stack_ptr; len = store ? c->stack_wlen : c->stack_len; break;
        case 3: p = c->heap_ptr;  len = store ? c->heap_wlen  : c->heap_len;  break;
        case 4: p = c->input_ptr; len = store ? c->input_wlen : c->input_len; break;
        default: break;
    }
    if (p && off <= len && n <= len - off) return p + off;
    for (uint64_t i = 0; i < c->ext_regions_count; i++) {
        const TrjittExtRegion *r = &c->ext_regions_ptr[i];
        if (va >= r->vm_addr && va - r->vm_addr <= r->len && n <= r->len - (va - r->vm_addr))
            return (store && (r->flags & 3U) != 1U) ? NULL : (uint8_t *)r->host_ptr + (va - r->vm_addr);
    }
    return NULL;
}

static int direct(TrjittNativeCtx *c, uint32_t id, const uint64_t *r) { /* what the image promises to answer */
    uint64_t n = r[3];
#if defined(__aarch64__)
    const uint64_t least = 1U; /* bytes a compare or a fill needs */
    if (id == MEMMOVE && n && n < 2750U && c->cu >= 10 && at(c, r[1], n, 1) && at(c, r[2], n, 0)) return 1; /* overlapping, too */
#else
    const uint64_t least = 8U;
#endif
    if (n == 0U || n >= 2750U || c->cu < 10) return 0;
    if (id == MEMCMP) return n >= least && (r[4] >> 32) == 2U && (r[4] & 3U) == 0U && at(c, r[4], 4U, 1) && at(c, r[1], n, 0) && at(c, r[2], n, 0);
    if (id == MEMSET) return n >= least && at(c, r[1], n, 1);
    return at(c, r[1], n, 1) && at(c, r[2], n, 0) && (r[1] >= r[2] ? r[1] - r[2] : r[2] - r[1]) >= n;
}

static int64_t callback(TrjittNativeCtx *c) {
    Host *h = (Host *)c;
    uint64_t a = c->regs[1], b = c->regs[2], n = c->regs[3];
    h->calls++;
    int64_t cost = (int64_t)((n / 250U > 10U) ? n / 250U : 10U);
    if (c->cu < cost) { c->cu = 0; c->exit_code = TRJITT_HOST_EXIT_OOC; return 1; }
    c->cu -= cost;
    if (c->syscall_id == MEMCMP) {
        uint8_t *x = at(c, a, n, 0), *y = at(c, b, n, 0), *r = at(c, c->regs[4], 4U, 1);
        if ((n && (!x || !y)) || !r) { c->exit_code = TRJITT_HOST_EXIT_ACCESS_VIOL; return 1; }
        int32_t d = 0;
        for (uint64_t i = 0; i < n && d == 0; i++) d = (int32_t)x[i] - (int32_t)y[i];
        memcpy(r, &d, 4U);
    } else {
        uint8_t *d = at(c, a, n, 1);
        const uint8_t *s = (c->syscall_id == MEMSET) ? d : at(c, b, n, 0);
        int overlap = c->syscall_id == MEMCPY && a < b + n && b < a + n;
        if (n && (!d || !s || overlap)) { c->exit_code = TRJITT_HOST_EXIT_ACCESS_VIOL; return 1; }
        if (n && c->syscall_id == MEMSET) memset(d, (int)(b & 0xFFU), n);
        else if (n) memmove(d, s, n);
    }
    c->regs[0] = 0;
    trjitt_host_regions_unchanged(c);
    return 0;
}

/* The call, with values in every other register that must survive it. */
static uint8_t code[] = {
    0x85, 0, 0, 0, 0, 0, 0, 0,      /* call syscall   */
    0x0f, 0x60, 0, 0, 0, 0, 0, 0,   /* add64 r0, r6   */
    0x0f, 0x90, 0, 0, 0, 0, 0, 0,   /* add64 r0, r9   */
    0x95, 0, 0, 0, 0, 0, 0, 0,      /* exit           */
};

static uint64_t rnd(uint64_t *s) { *s ^= *s << 13; *s ^= *s >> 7; *s ^= *s << 17; return *s; }

int main(void) {
    static const uint32_t ids[4] = { MEMCPY, MEMSET, MEMCMP, MEMMOVE };
    static Mem m[2] __attribute__((aligned(64)));
    static const uint32_t flags[2] = { TRJITT_HOST_FLAG_QUICK, 0U };
    TrjittHostProgram *prog[2][4];
    for (int f = 0; f < 2; f++) for (int k = 0; k < 4; k++) {
        TrjittHostConfig cfg = { .text_vaddr = 0U, .max_call_depth = 64U, .stack_frame_size = 4096U, .flags = flags[f] };
        memcpy(code + 4, &ids[k], 4U);
        assert(trjitt_host_compile_with_config(code, sizeof code, 0, 3, &cfg, &prog[f][k]) == 0);
    }
    uint64_t rs = 0x9E3779B97F4A7C15ULL;
    uint32_t served = 0U, asked = 0U, runs = 400000U;
    for (uint32_t it = 0U; it < runs; it++) {
        int k = (int)(rnd(&rs) % 4U);
        TrjittExtRegion ext[2][REGIONS];
        uint32_t n_ext = (uint32_t)(rnd(&rs) % (REGIONS + 1U));
        uint64_t va = 0x400001000ULL;
        for (uint32_t i = 0; i < n_ext; i++) { /* close together, and many pages apart */
            uint32_t len = (uint32_t)(rnd(&rs) % 512U) + 1U;
            va += (rnd(&rs) & 1U) ? 0U : rnd(&rs) % 40000U;
            uint32_t fl = (uint32_t[]){ 1U, 1U, 0U, 2U }[rnd(&rs) % 4U];
            for (int e = 0; e < 2; e++) ext[e][i] = (TrjittExtRegion){ .vm_addr = va, .len = len, .host_ptr = m[e].acc[i], .flags = fl };
            va += len;
        }
        uint64_t r[5] = { 0 };
        for (int i = 1; i <= 4; i++) {
            uint32_t w = (uint32_t)(rnd(&rs) % 6U);
            if (i == 4) w = (rnd(&rs) % 8U) ? 0U : w;
            if (w >= 3U && n_ext) { const TrjittExtRegion *x = &ext[0][rnd(&rs) % n_ext]; r[i] = x->vm_addr + ((rnd(&rs) & 1U) ? rnd(&rs) % (x->len + 4U) : 0U); }
            else { w %= 3U; static const uint32_t len[3] = { 8192U, 4096U, 4096U }; r[i] = ((uint64_t)(w + 2U) << 32) + ((rnd(&rs) % 8U == 0U) ? len[w] - rnd(&rs) % 200U : rnd(&rs) % 600U); }
            if (i == 4 && rnd(&rs) % 8U) r[i] &= ~3ULL;
        }
        if (k == 1) r[2] = rnd(&rs);
        r[3] = (rnd(&rs) % 6U == 0U) ? rnd(&rs) % 3200U : (rnd(&rs) & 1U) ? 32U : rnd(&rs) % 200U;
        if (k == 2 && (rnd(&rs) & 1U)) r[2] = r[1];
        int64_t cu = (rnd(&rs) % 16U == 0U) ? (int64_t)(rnd(&rs) % 24U) : 1000;
        if (it % 256U == 0U) {
            for (size_t i = 0; i < sizeof(Mem); i += 8U) { uint64_t v = rnd(&rs) & 0x0101010101010101ULL; memcpy((uint8_t *)&m[0] + i, &v, 8U); }
            memcpy(&m[1], &m[0], sizeof(Mem));
        }
        static Host h[2];
        int may = 0;
        for (int e = 0; e < 2; e++) {
            memset(&h[e], 0, sizeof h[e]);
            TrjittNativeCtx *c = &h[e].c;
            for (int i = 1; i <= 4; i++) c->regs[i] = r[i];
            for (int i = 5; i <= 9; i++) c->regs[i] = 0x1111111111111111ULL * (uint64_t)i;
            c->regs[10] = 0x200001000ULL;
            c->cu = cu;
            c->stack_ptr = c->stack_wptr = m[e].stack; c->stack_len = 8192U; c->stack_wlen = 4096U;
            c->heap_ptr  = c->heap_wptr  = m[e].heap;  c->heap_len = c->heap_wlen = 4096U;
            c->input_ptr = c->input_wptr = m[e].input; c->input_len = c->input_wlen = 4096U;
            c->ext_regions_ptr = ext[e]; c->ext_regions_count = n_ext;
            if (it & 1U) trjitt_host_guess_regions(c);
            c->syscall_trampoline = callback;
            if (e == 1) c->halt_pc = TRJITT_HOST_ANSWER_MEM;
            else { c->cu -= 1; may = direct(c, ids[k], r); c->cu += 1; if (it & 2U) c->halt_pc = UINT64_MAX; }
            (void)trjitt_host_exec(prog[(it >> 2) & 1U][k], c);
        }
        const TrjittNativeCtx *a = &h[0].c, *b = &h[1].c;
        assert(memcmp(a->regs, b->regs, sizeof a->regs) == 0 && a->cu == b->cu && a->exit_code == b->exit_code);
        assert(a->halt_pc == b->halt_pc && a->halt_pc <= 3U && a->fault_kind == b->fault_kind);
        assert(memcmp(&m[0], &m[1], sizeof(Mem)) == 0);
        if (cu >= 1) {
            assert(h[0].calls == 1U);
            assert(h[1].calls == (may ? 0U : 1U));
            if (may) served++; else asked++;
        }
    }
    for (int f = 0; f < 2; f++) for (int k = 0; k < 4; k++) trjitt_host_free(prog[f][k]);
    assert(served > runs / 4U && asked > runs / 8U);
    printf("[OK] %u memory syscalls equal with and without the host's leave: the image answered %u, the host %u\n", runs, served, asked);
    return 0;
}
