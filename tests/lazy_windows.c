/* cc -O2 -Iinclude tests/lazy_windows.c -L.lake/build/lib \
 *    -Wl,-rpath,$PWD/.lake/build/lib -lleansvm_jit -o lazy_windows && ./lazy_windows */
#include "trjitt_host.h"
#include <assert.h>
#include <stdio.h>

typedef struct { uint8_t op, regs; int16_t off; int32_t imm; } Insn;
_Static_assert(sizeof(Insn) == 8, "sBPF instruction size");

static TrjittHostProgram *compile(unsigned policy, const Insn *code, size_t bytes) {
    TrjittHostConfig cfg = {.max_call_depth = 3, .stack_frame_size = 4096, .flags = policy};
    TrjittHostProgram *p;
    assert(!trjitt_host_compile_with_config((const uint8_t *)code, bytes, 0, 3, &cfg, &p));
    assert(trjitt_host_active_preset(p) == (int32_t)policy);
    return p;
}

static int64_t cow(TrjittNativeCtx *s) {
    TrjittExtRegion *r = s->user_data;
    assert(r->flags == TRJITT_EXT_REGION_COW);
    assert(s->fault_kind == TRJITT_FAULT_STORE_AV && s->fault_len == 8);
    assert(s->fault_vaddr == r->vm_addr + 8 && s->cu == 9);
    r->flags = TRJITT_EXT_REGION_WRITABLE;
    return 0;
}

static void windows(unsigned policy) {
    /* The first write is above the minimum. A speculative check must
     * neither invoke COW on the minimum nor suppress the first write. */
    const Insn code[] = {
        {0x7b, 0x21, 8, 0}, {0x79, 0x10, 8, 0}, {0x07, 0, 0, 1},
        {0x7b, 0x01, 0, 0}, {0x7b, 0x01, 16, 0}, {0x95, 0, 0, 0}
    };
    TrjittHostProgram *p = compile(policy, code, sizeof code);
    uint64_t words[3] = {0};
    TrjittExtRegion r = {UINT64_C(0x400010000), 16, (uint8_t *)words, TRJITT_EXT_REGION_COW, 0};
    for (unsigned i = 0; i < 2; i++) {
        TrjittNativeCtx s = {.cu = 10, .syscall_trampoline = cow, .user_data = &r,
            .ext_regions_ptr = &r, .ext_regions_count = 1};
        s.regs[1] = r.vm_addr;
        s.regs[2] = 71 + i;
        s.regs[10] = UINT64_C(0x200001000);
        if (!i) {
            assert(trjitt_host_exec(p, &s) == 3 && s.halt_pc == 4 && s.cu == 5);
            assert(s.fault_kind == TRJITT_FAULT_STORE_AV && s.fault_len == 8);
            assert(s.fault_vaddr == r.vm_addr + 16 && words[2] == 0);
            assert(r.flags == TRJITT_EXT_REGION_WRITABLE);
            r.len = sizeof words;
        } else {
            assert(!trjitt_host_exec(p, &s) && s.cu == 4 && words[2] == 73);
        }
        assert(words[1] == 71 + i && words[0] == 72 + i);
    }
    trjitt_host_free(p);
}

static void frame(unsigned policy) {
    /* Form r6 from r10, then load r6 through itself. The next two
     * accesses use distinct writable and readable input mappings. */
    const Insn code[] = {
        {0xbf, 0xa6, 0, 0}, {0x17, 6, 0, 80}, {0x07, 6, 0, 16},
        {0x7b, 0x16, 8, 0}, {0x79, 0x66, 8, 0}, {0x7a, 6, 8, 41},
        {0x79, 0x60, 8, 0}, {0x95, 0, 0, 0}
    };
    TrjittHostProgram *p = compile(policy, code, sizeof code);
    uint64_t stack[512] = {0}, input[2] = {0, 37}, output[2] = {0};
    TrjittNativeCtx s = {.cu = 10, .stack_ptr = (uint8_t *)stack, .stack_wptr = (uint8_t *)stack,
        .stack_len = sizeof stack, .stack_wlen = sizeof stack, .input_ptr = (uint8_t *)input,
        .input_wptr = (uint8_t *)output, .input_len = sizeof input, .input_wlen = sizeof output};
    s.regs[1] = UINT64_C(0x400000000);
    s.regs[10] = UINT64_C(0x200001000);
    assert(!trjitt_host_exec(p, &s) && s.cu == 2 && s.regs[0] == 37);
    assert(output[1] == 41 && stack[505] == UINT64_C(0x400000000));
    trjitt_host_free(p);
}

static void linked_call(unsigned policy) {
    /* The distant taken arm calls back into a published fallthrough. */
    Insn code[43];
    for (unsigned i = 0; i < 43; ++i) code[i] = (Insn){0x95, 0, 0, 0};
    code[0] = (Insn){0x15, 2, 39, 0};
    code[1] = (Insn){0xb7, 0, 0, 41};
    code[40] = (Insn){0x85, 0x10, 0, -40};
    code[41] = (Insn){0x07, 0, 0, 1};
    TrjittHostProgram *p = compile(policy, code, sizeof code);
    TrjittNativeCtx s = {.cu = 10};
    s.regs[10] = UINT64_C(0x200001000);
    assert(!trjitt_host_exec(p, &s) && s.regs[0] == 42 && s.cu == 4);
    trjitt_host_free(p);
}

/* A single access tests its exclusive end against the length of its own
 * mapping. A 32-bit sum would accept the last case after wrapping to zero. */
static void single_access(unsigned policy, int store) {
    const Insn code[] = {
        {store ? 0x7b : 0x79, store ? 0x21 : 0x10, 0, 0}, {0x95, 0, 0, 0}
    };
    TrjittHostProgram *p = compile(policy, code, sizeof code);
    const uint32_t offsets[] = {8, 9, 0, UINT32_C(0xfffffff8)};
    const uint32_t lengths[] = {16, 16, 7, 16};
    for (unsigned i = 0; i < 4; i++) {
        uint64_t input[3] = {11, 23, 35}, output[3] = {41, 53, 65};
        TrjittNativeCtx s = {.cu = 3, .input_ptr = (uint8_t *)input,
            .input_len = store ? sizeof input : lengths[i], .input_wptr = (uint8_t *)output,
            .input_wlen = store ? lengths[i] : sizeof output};
        const uint64_t addr = UINT64_C(0x400000000) + offsets[i];
        s.regs[1] = addr;
        s.regs[2] = 71;
        s.regs[10] = UINT64_C(0x200001000);
        int64_t rc = trjitt_host_exec(p, &s);
        if (i == 0) {
            assert(!rc && s.cu == 1);
            if (!store) assert(s.regs[0] == 23);
        } else {
            assert(rc == TRJITT_HOST_EXIT_ACCESS_VIOL && s.cu == 2 && s.halt_pc == 0);
            assert(s.fault_kind == (store ? TRJITT_FAULT_STORE_AV : TRJITT_FAULT_LOAD_AV));
            assert(s.fault_vaddr == addr && s.fault_len == 8);
        }
        assert(input[0] == 11 && input[1] == 23 && input[2] == 35);
        assert(output[0] == 41 && output[1] == (store && !i ? 71 : 53) && output[2] == 65);
    }
    trjitt_host_free(p);
}

/* 1-byte single-access specialization (`span == 1`: no `add rax, 1`, `jae` at `len`). */
static void single_access_byte(unsigned policy, int store) {
    const Insn code[] = {
        {store ? 0x73 : 0x71, store ? 0x21 : 0x10, 0, 0}, {0x95, 0, 0, 0}
    };
    TrjittHostProgram *p = compile(policy, code, sizeof code);
    const uint32_t offsets[] = {6, 7, 0};
    const uint32_t lengths[] = {7, 7, 0};
    for (unsigned i = 0; i < 3; i++) {
        uint8_t input[8] = {1, 2, 3, 4, 5, 6, 99, 8}, output[8] = {10, 20, 30, 40, 50, 60, 70, 80};
        TrjittNativeCtx s = {.cu = 3, .input_ptr = input,
            .input_len = store ? sizeof input : lengths[i], .input_wptr = output,
            .input_wlen = store ? lengths[i] : sizeof output};
        const uint64_t addr = UINT64_C(0x400000000) + offsets[i];
        s.regs[1] = addr;
        s.regs[2] = 0x5a;
        s.regs[10] = UINT64_C(0x200001000);
        int64_t rc = trjitt_host_exec(p, &s);
        if (i == 0) {
            assert(!rc && s.cu == 1);
            if (!store) assert(s.regs[0] == 99);
            else assert(output[6] == 0x5a);
        } else {
            assert(rc == TRJITT_HOST_EXIT_ACCESS_VIOL && s.cu == 2 && s.halt_pc == 0);
            assert(s.fault_kind == (store ? TRJITT_FAULT_STORE_AV : TRJITT_FAULT_LOAD_AV));
            assert(s.fault_vaddr == addr && s.fault_len == 1);
            assert(output[6] == 70);
        }
    }
    trjitt_host_free(p);
}

/* Exercise in-place `sub w, [rax]` + `add w, [rax]` miss restoration across Way 0 -> Way 1 -> slow helper
 * using three split regions that alias to the same 2-KiB guess slot (`(va >> 11) & 0x1ff`). */
static void guess_way_restore(unsigned policy, int byte_mode, int store) {
    /* Loop-like sequence of 4 accesses to r1, r2, r3, r4 in one execution so region_guess Way 0/1 populate & collide. */
    const uint8_t ld = byte_mode ? 0x71 : 0x79;
    const uint8_t st = byte_mode ? 0x73 : 0x7b;
    const Insn code[] = {
        {store ? st : ld, store ? 0x51 : 0x10, 0, 0},
        {store ? st : ld, store ? 0x52 : 0x26, 0, 0},
        {store ? st : ld, store ? 0x53 : 0x37, 0, 0},
        {store ? st : ld, store ? 0x54 : 0x48, 0, 0},
        {0x0f, 0x60, 0, 0}, {0x0f, 0x70, 0, 0}, {0x0f, 0x80, 0, 0},
        {0x95, 0, 0, 0}
    };
    TrjittHostProgram *p = compile(policy, code, sizeof code);
    uint64_t b0[2] = {101, 0}, b1[2] = {202, 0}, b2[2] = {204, 0};
    /* Stride by 0x400000 (4 MiB = 512 * 8 KiB) so `(va >> 11) & 0x1ff` is identical for all three regions! */
    TrjittExtRegion regs[3] = {
        {UINT64_C(0x400000000), 8, (uint8_t *)b0, TRJITT_EXT_REGION_WRITABLE, 0},
        {UINT64_C(0x400400000), 8, (uint8_t *)b1, TRJITT_EXT_REGION_WRITABLE, 0},
        {UINT64_C(0x400800000), 8, (uint8_t *)b2, TRJITT_EXT_REGION_WRITABLE, 0},
    };
    TrjittNativeCtx s = {.cu = 20, .ext_regions_ptr = regs, .ext_regions_count = 3};
    /* r1 -> reg0 (populates Way 0), r2 -> reg1 (Way-0 miss+restore -> slow, promotes reg1/reg0),
     * r3 -> reg0 (Way-0 miss+restore -> Way-1 hit+MRU swap!), r4 -> reg2 (Way-0 miss+restore -> Way-1 miss+restore -> slow!). */
    s.regs[1] = regs[0].vm_addr;
    s.regs[2] = regs[1].vm_addr;
    s.regs[3] = regs[0].vm_addr;
    s.regs[4] = regs[2].vm_addr;
    s.regs[5] = 77;
    s.regs[10] = UINT64_C(0x200001000);
    assert(!trjitt_host_exec(p, &s) && s.cu == 12);
    if (!store) {
        assert(s.regs[0] == 101 + 202 + 101 + 204);
    } else {
        assert((b0[0] & 0xff) == 77 && (b1[0] & 0xff) == 77 && (b2[0] & 0xff) == 77);
    }
    trjitt_host_free(p);
}

int main(void) {
    const unsigned probes[] = {0, TRJITT_HOST_FLAG_QUICK, TRJITT_HOST_FLAG_LAZY, TRJITT_HOST_FLAG_COMPACT};
    for (unsigned i = 0; i < sizeof probes / sizeof probes[0]; i++) {
        single_access(probes[i], 0);
        single_access(probes[i], 1);
        single_access_byte(probes[i], 0);
        single_access_byte(probes[i], 1);
        guess_way_restore(probes[i], 0, 0);
        guess_way_restore(probes[i], 0, 1);
        guess_way_restore(probes[i], 1, 0);
        guess_way_restore(probes[i], 1, 1);
    }
    const unsigned modes[] = {TRJITT_HOST_FLAG_LAZY, TRJITT_HOST_FLAG_COMPACT};
    for (unsigned i = 0; i < 2; i++) {
        windows(modes[i]);
        frame(modes[i]);
        linked_call(modes[i]);
    }
    puts("Lazy and Compact windows, frame aliases and linked calls passed");
}
