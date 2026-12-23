/*
 * tests/inline_mem_ctx.c
 * The native memory leaf in a host whose callback needs a pointer of its own (`TrjittHostCtx`).
 * The same program runs with and without the leaf over random `sol_memcpy_`, `sol_memset_`,
 * `sol_memcmp_` and `sol_memmove_` calls, in range and out: results, compute units and memory
 * must agree, the callback must find its pointer, and with the leaf on it must not be asked for
 * the calls the leaf serves.
 *   cc -O2 -Iinclude tests/inline_mem_ctx.c -L<lib> -lleansvm_jit -o inline_mem_ctx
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

typedef struct Host { uint32_t calls, small; uint64_t tag; } Host;

static uint8_t *at(TrjittNativeCtx *c, uint64_t va, uint64_t n, int store) {
    uint64_t off = va & 0xFFFFFFFFULL, len;
    uint8_t *p;
    switch (va >> 32) {
        case 2: p = c->stack_ptr; len = store ? c->stack_wlen : c->stack_len; break;
        case 3: p = c->heap_ptr;  len = store ? c->heap_wlen  : c->heap_len;  break;
        case 4: p = c->input_ptr; len = store ? c->input_wlen : c->input_len; break;
        default: return NULL;
    }
    return (off <= len && n <= len - off) ? p + off : NULL;
}

static int64_t callback(TrjittNativeCtx *c) {
    Host *h = (Host *)trjitt_host_ctx_data(c);
    assert(h->tag == 0x600DF00DULL);
    uint64_t a = c->regs[1], b = c->regs[2], n = c->regs[3];
    h->calls++;
    if (n <= 128U) h->small++;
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

/* r1..r4 are the call's arguments; the hash is patched in. */
static uint8_t code[] = {
    0x85, 0, 0, 0, 0, 0, 0, 0,      /* call syscall */
    0x95, 0, 0, 0, 0, 0, 0, 0,      /* exit         */
};
typedef struct Mem { uint8_t stack[8192], heap[4096], input[4096]; } Mem;

static uint64_t rnd(uint64_t *s) { *s ^= *s << 13; *s ^= *s >> 7; *s ^= *s << 17; return *s; }

int main(void) {
    static const uint32_t ids[4] = { MEMCPY, MEMSET, MEMCMP, MEMMOVE };
    static Mem m[2] __attribute__((aligned(64)));
    TrjittHostProgram *prog[4];
    for (int k = 0; k < 4; k++) {
        memcpy(code + 4, &ids[k], 4U);
        assert(trjitt_host_compile(code, sizeof code, 0, 3, &prog[k]) == 0);
    }
    /* Nothing about the native layout moved. */
    assert(sizeof(TrjittNativeCtx) == 0x918 && trjitt_host_ctx_size() == 0x918);
    assert(offsetof(TrjittHostCtx, host_data) == 0x918);

    uint64_t rs = 0x1234567890ABCDEFULL;
    uint32_t served = 0U, runs = 200000U;
    for (uint32_t it = 0U; it < runs; it++) {
        int k = (int)(rnd(&rs) % 4U);
        uint64_t r[5] = { 0 };
        for (int i = 1; i <= 4; i++) {
            static const uint32_t len[3] = { 8192U, 4096U, 4096U };
            uint32_t reg = (uint32_t)(rnd(&rs) % 3U);
            uint64_t off = (rnd(&rs) % 8U == 0U) ? len[reg] - rnd(&rs) % 200U : rnd(&rs) % 600U;
            r[i] = ((uint64_t)(reg + 2U) << 32) + off;
        }
        if (k == 1) r[2] = rnd(&rs);
        r[3] = (rnd(&rs) % 6U == 0U) ? rnd(&rs) % 700U : rnd(&rs) % 130U;
        int64_t cu = (rnd(&rs) % 16U == 0U) ? (int64_t)(rnd(&rs) % 16U) : 1000;
        if (it % 512U == 0U) {
            for (size_t i = 0; i < sizeof(Mem); i += 8U) { uint64_t v = rnd(&rs) & 0x0101010101010101ULL; memcpy((uint8_t *)&m[0] + i, &v, 8U); }
            memcpy(&m[1], &m[0], sizeof(Mem));
        }
        TrjittHostCtx h[2];
        Host host[2] = { { 0U, 0U, 0x600DF00DULL }, { 0U, 0U, 0x600DF00DULL } };
        for (int e = 0; e < 2; e++) {
            memset(&h[e], 0, sizeof h[e]);
            TrjittNativeCtx *c = &h[e].native;
            for (int i = 1; i <= 4; i++) c->regs[i] = r[i];
            c->regs[10] = 0x200001000ULL;
            c->cu = cu;
            c->stack_ptr = c->stack_wptr = m[e].stack; c->stack_len = 8192U; c->stack_wlen = 4096U;
            c->heap_ptr  = c->heap_wptr  = m[e].heap;  c->heap_len = c->heap_wlen = 4096U;
            c->input_ptr = c->input_wptr = m[e].input; c->input_len = c->input_wlen = 4096U;
            c->syscall_trampoline = callback;
            h[e].host_data = &host[e];
            if (e == 1) {
                if (it & 1U) { c->user_data = &host[e]; h[e].host_data = NULL; }    /* moved over */
                if (!trjitt_host_enable_inline_mem_ctx(&h[e])) { printf("no native leaf on this host\n"); return 0; }
                assert(trjitt_host_enable_inline_mem_ctx(&h[e]) == 1);              /* idempotent */
                assert(trjitt_host_ctx_data(c) == &host[e]);
            }
            (void)trjitt_host_exec(prog[k], c);
        }
        assert(h[0].native.exit_code == h[1].native.exit_code && h[0].native.regs[0] == h[1].native.regs[0]);
        assert(h[0].native.cu == h[1].native.cu);
        assert(memcmp(&m[0], &m[1], sizeof(Mem)) == 0);
        if (host[1].calls == 0U && host[0].calls == 1U) served++;
        if (k != 3 && r[3] <= 128U && h[0].native.exit_code == 0U && (k != 2 || (r[4] & 3U) == 0U)) {
            assert(host[1].calls == 0U);
        }
    }
    /* A region table switches the leaf off. */
    TrjittHostCtx t;
    TrjittExtRegion reg = { .vm_addr = 0x400000000ULL, .len = 8U, .host_ptr = m[0].input, .flags = 1U };
    memset(&t, 0, sizeof t);
    t.native.syscall_trampoline = callback;
    t.native.ext_regions_ptr = &reg;
    t.native.ext_regions_count = 1U;
    assert(trjitt_host_enable_inline_mem_ctx(&t) == 0 && t.native.ext_regions_ptr == &reg);
    for (int k = 0; k < 4; k++) trjitt_host_free(prog[k]);
    assert(served > runs / 4U);
    printf("[OK] %u memory syscalls equal with and without the native leaf; %u never reached the host\n", runs, served);
    return 0;
}
