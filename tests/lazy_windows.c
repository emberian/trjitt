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

int main(void) {
    const unsigned modes[] = {TRJITT_HOST_FLAG_LAZY, TRJITT_HOST_FLAG_COMPACT};
    for (unsigned i = 0; i < 2; i++) {
        windows(modes[i]);
        frame(modes[i]);
        linked_call(modes[i]);
    }
    puts("Lazy and Compact windows, frame aliases and linked calls passed");
}
