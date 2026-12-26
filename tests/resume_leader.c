// SPDX-License-Identifier: Apache-2.0
/* A depth-zero cut past a taken branch. Compare the relocated root
 * gate with ordinary execution, including CALLX and every CU boundary. */
#include "trjitt_host.h"
#include <assert.h>
#include <stdio.h>
#include <string.h>
#include <sys/mman.h>

typedef struct { uint8_t op, regs; int16_t off; int32_t imm; } Word;

static unsigned runs, biased;
static uint8_t stack[2][262144];

static void test(unsigned ver, unsigned quick, unsigned callx, unsigned layout) {
    Word code[] = {
        {0xb7, 4, 0, 17}, {0x15, 1, 1, 5}, {0x95, 0, 0, 0},
        {0x0f, 0x34, 0, 0}, {0xbf, 0x40, 0, 0}, {0x55, 5, 1, 0},
        {0x07, 0, 0, 9}, {0x07, 0, 0, 6}, {0x95, 0, 0, 0},
        {0x07, 0, 0, 11}, {0x95, 0, 0, 0}
    };
    if (callx) code[7] = (Word){0x8d, ver == 3 ? 2 : ver == 2 ? 0x20 : 0, 0, ver < 2 ? 2 : 0};
    const uint32_t starts[] = {7, 3, 6, 0};
    const TrjittBlockOrder order = {starts, 4};
    const TrjittHostConfig cfg = { .text_vaddr = TRJITT_HOST_DEFAULT_TEXT_VADDR,
        .max_call_depth = 64, .stack_frame_size = 4096, .flags = quick ? TRJITT_HOST_FLAG_QUICK : 0,
        .order = layout ? &order : NULL };
    TrjittHostProgram *p = NULL;
    assert(!trjitt_host_compile_resumable_with_registries((uint8_t *)code, sizeof(code),
        0, ver, &cfg, NULL, 0, NULL, 0, &p));
    const size_t len = trjitt_host_code_len(p);
    const uint8_t *base = trjitt_host_code_ptr(p);
    assert(len && base && !trjitt_host_resume_index(base, len - 1, 3));
    assert(!trjitt_host_resume_index(base, len, 4));
    assert(!trjitt_host_resume_index(base, len, UINT32_MAX));
    uint32_t idx = trjitt_host_resume_index(base, len, 3);
    assert(idx);
    uint8_t *copy = mmap(NULL, len, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    assert(copy != MAP_FAILED);
    memcpy(copy, base, len);
    assert(!mprotect(copy, len, PROT_READ | PROT_EXEC));
    uint32_t h[4], row[3];
    memcpy(h, copy, sizeof(h));
    memcpy(row, copy + h[2] + 12 * (idx - 1), sizeof(row));
    assert(row[0] == 3 && row[1] < h[1]);
    biased += row[2] != 0;
    trjitt_fn_t gate = (trjitt_fn_t)(copy + h[1]);
    for (int left = 0; left <= 10; left++) for (int taken = 0; taken <= 1; taken++) {
        TrjittNativeCtx a = { .regs = {0, 5, cfg.text_vaddr + 9 * 8, 123, 0, taken, [10] = 0x200001000ULL},
            .cu = left + 2, .stack_ptr = stack[0], .stack_wptr = stack[0],
            .stack_len = sizeof(stack[0]), .stack_wlen = sizeof(stack[0]) };
        TrjittNativeCtx b = a;
        b.stack_ptr = b.stack_wptr = stack[1];
        b.regs[4] = 17;
        b.cu = (int64_t)left + (int32_t)row[2];
        b.fault_vaddr = (uintptr_t)(copy + row[1]);
        trjitt_host_fn_ptr(p)(&a);
        gate(&b);
        assert(a.exit_code == b.exit_code && a.cu == b.cu && a.halt_pc == b.halt_pc);
        assert(a.fault_kind == b.fault_kind && a.fault_vaddr == b.fault_vaddr);
        if (left == 10) assert(!a.exit_code && a.regs[0] == 140U + (taken ? 0U : 9U) + (callx ? 11U : 6U));
        if (!a.exit_code) assert(a.regs[0] == b.regs[0]);
        runs++;
    }
    trjitt_host_free(p);
    assert(!munmap(copy, len));
}

static int64_t no_call(TrjittNativeCtx *c) { (void)c; assert(0); return 0; }

static void test_tree(unsigned quick, unsigned direct, unsigned prefer) {
    Word code[23];
    for (unsigned i = 0; i < 16; i++) code[i] = (Word){0x07, 6, 0, 1};
    const Word body[] = {
        {0x79, 0x13, 0, 0}, {0xb7, 0, 0, 42}, {0x15, 2, 1, 1}, {0x95, 0, 0, 0},
        {0x07, 0, 0, 1}, {0x0f, 0x30, 0, 0}, {0x95, 0, 0, 0}
    };
    memcpy(code + 16, body, sizeof(body));
    const TrjittHostConfig cfg = { .max_call_depth = 64, .stack_frame_size = 4096, .flags = quick ? TRJITT_HOST_FLAG_QUICK : 0 };
    TrjittHostProgram *p = NULL;
    TrjittSlotProg *sp = NULL;
    if (direct) assert(!trjitt_host_compile_resumable_with_registries((uint8_t *)code, sizeof(code), 0, 3, &cfg, NULL, 0, NULL, 0, &p));
    else assert(!trjitt_host_compile_with_config((uint8_t *)code, sizeof(code), 0, 3, &cfg, &p));
    TrjittHostConfig prep = cfg;
    prep.flags = 0;
    assert(!trjitt_slot_prog_prepare((uint8_t *)code, sizeof(code), 0, 3, &prep, &sp));
    uint64_t input = 17;
    uint8_t mask[8];
    memset(mask, 1, sizeof(mask));
    const TrjittNativeCtx tmpl = { .regs = {0, 0x400000000ULL, 1, [10] = 0x200001000ULL},
        .cu = 1000, .stack_ptr = stack[0], .stack_wptr = stack[0],
        .stack_len = sizeof(stack[0]), .stack_wlen = sizeof(stack[0]),
        .input_ptr = (uint8_t *)&input, .input_len = 8, .syscall_trampoline = no_call };
    const TrjittSlotSpecConfig spec = { .struct_size = sizeof(spec), .flags = prefer ? TRJITT_SLOT_SPEC_PREFER_LEADER : 0 };
    TrjittHybridTree *tree = NULL;
    assert(!trjitt_hybrid_new(sp, p, (uint8_t *)code, sizeof(code), 3, &cfg, &tmpl, mask, NULL, &spec, &tree));
    TrjittHybridInfo info;
    trjitt_hybrid_info(tree, &info);
    assert(info.prefix.resume_pc == (prefer ? 20U : 21U));
    assert((info.resume_code_len == 0) == (direct && prefer));
    for (int cu = 15; cu < 25; cu++) {
        TrjittNativeCtx a = tmpl, b = tmpl;
        a.cu = b.cu = cu;
        input += 39;
        TrjittHybridRoute route;
        assert(trjitt_hybrid_exec(tree, &a, &route) == trjitt_host_exec(p, &b));
        assert(route == (cu < (prefer ? 19 : 20) ? TRJITT_HYBRID_WHOLE : TRJITT_HYBRID_HANDOVER));
        assert(a.exit_code == b.exit_code && a.cu == b.cu && a.halt_pc == b.halt_pc);
        if (!a.exit_code) assert(a.regs[0] == b.regs[0] && b.regs[0] == input + 43);
    }
    trjitt_hybrid_free(tree);
    trjitt_slot_prog_free(sp);
    trjitt_host_free(p);
}

int main(void) {
    for (unsigned i = 0; i < 8; i++) test_tree(i % 2, (i >> 1) & 1, i >> 2);
    for (unsigned i = 0; i < 32; i++) test(i % 4, (i >> 2) & 1, (i >> 3) & 1, i >> 4);
    assert(biased);
    printf("%u root resumes, %u images with nonzero meter phi\n", runs, biased);
    return 0;
}
