/*
 * tests/prefix_alignment.c
 * A skipped `sol_create_program_address` must be one the host would have made. Agave and Firedancer ask of the array of seeds
 * that its host address is a multiple of 8. With accounts mapped directly, the region behind the data of an account starts where that
 * data ends, padded: its host address is its guest address modulo 16, and seldom a multiple of 8.
 *   cc -O2 -Iinclude tests/prefix_alignment.c -L<lib> -lleansvm_jit
 */
#include "trjitt_host.h"
#undef NDEBUG
#include <assert.h>
#include <stdio.h>
#include <string.h>

#define INPUT 0x400000000ULL
#define CREATE_PROGRAM_ADDRESS 0x9377323cU
enum { LEN = 96, CALL_AT = 15 };
static uint8_t code[32 * 8];
static uint32_t n;
static void ins(uint8_t op, uint8_t dst, uint8_t src, int16_t off, int32_t imm) {
    uint8_t *p = code + 8U * n++;
    p[0] = op; p[1] = (uint8_t)(dst | src << 4);
    memcpy(p + 2, &off, 2U); memcpy(p + 4, &imm, 4U);
}
static void lddw(uint8_t dst, uint64_t v) { ins(0x18, dst, 0, 0, (int32_t)(uint32_t)v); ins(0, 0, 0, 0, (int32_t)(v >> 32)); }

/* Whether the prefix leaves the call out: the region starts at `INPUT + 4096 + at`, on the host at the same address modulo 16, and the array lies `into` bytes in it. */
static int skipped(uint32_t at, uint32_t into, uint8_t seed) {
    static uint8_t first[LEN] __attribute__((aligned(16))), room[LEN + 16] __attribute__((aligned(16)));
    static uint8_t stack[64 * 4096] __attribute__((aligned(16))), heap[32768] __attribute__((aligned(16)));
    static uint8_t known[LEN], mask[LEN];
    const uint64_t second = INPUT + 4096U + at;
    memset(first, 0, sizeof first); first[0] = seed; mask[64] = 1U;   /* byte 64 of the first region varies from call to call */
    n = 0;
    ins(0xbf, 6, 1, 0, 0);
    lddw(7, second + into);
    lddw(8, INPUT);
    ins(0x7b, 7, 8, 0, 0);                          /* seeds[0] = { INPUT, 4 } */
    ins(0xb7, 1, 0, 0, 4);
    ins(0x7b, 7, 1, 8, 0);
    ins(0xbf, 1, 7, 0, 0);
    ins(0xb7, 2, 0, 0, 1);
    ins(0xbf, 3, 6, 0, 0); ins(0x07, 3, 0, 0, 8);   /* the program's id: 32 bytes of the first region */
    ins(0xbf, 4, 10, 0, 0); ins(0x07, 4, 0, 0, -32);
    ins(0xb7, 5, 0, 0, 0);
    assert(n == CALL_AT);
    ins(0x85, 0, 0, 0, (int32_t)CREATE_PROGRAM_ADDRESS);
    ins(0xbf, 9, 0, 0, 0);
    ins(0x71, 0, 6, 64, 0);
    ins(0x15, 0, 0, 1, 7);
    ins(0xbf, 0, 9, 0, 0);
    ins(0x95, 0, 0, 0, 0);
    TrjittExtRegion ext[2] = {
        { .vm_addr = INPUT, .len = LEN, .host_ptr = first, .flags = TRJITT_EXT_REGION_WRITABLE },
        { .vm_addr = second, .len = LEN, .host_ptr = room + at % 16U, .flags = TRJITT_EXT_REGION_WRITABLE, .region_index = 1U },
    };
    TrjittNativeCtx c;
    memset(&c, 0, sizeof c);
    c.regs[1] = INPUT; c.regs[10] = 0x200001000ULL; c.cu = 1400000;
    c.stack_ptr = c.stack_wptr = stack; c.stack_len = c.stack_wlen = sizeof stack;
    c.heap_ptr = c.heap_wptr = heap; c.heap_len = c.heap_wlen = sizeof heap;
    c.ext_regions_ptr = ext; c.ext_regions_count = 2U;
    const uint8_t *masks[2] = { mask, known };
    const TrjittHostConfig cfg = { .text_vaddr = TRJITT_HOST_DEFAULT_TEXT_VADDR, .max_call_depth = 64U, .stack_frame_size = 4096U };
    const TrjittSlotSpecConfig spec = { .struct_size = sizeof spec, .max_prefix_steps = 1000U,
        .flags = TRJITT_SLOT_SPEC_STD_MEM_SYSCALLS | TRJITT_SLOT_SPEC_STD_SYSCALLS | TRJITT_SLOT_SPEC_SKIP_SYSCALLS };
    TrjittSlotProg *prog = NULL;
    TrjittFastPrefix *fp = NULL;
    TrjittFastPrefixInfo info;
    assert(trjitt_slot_prog_prepare(code, 8U * n, 0, 0, &cfg, &prog) == 0);
    const int64_t rc = trjitt_slot_prog_fast_prefix(prog, &c, NULL, masks, &spec, &info, &fp);
    assert(rc == 0);
    const int made = info.ok && info.n_skipped_syscalls != 0U;
    trjitt_fast_prefix_free(fp);
    trjitt_slot_prog_free(prog);
    return made;
}

int main(void) {
    /* A seed that gives an address, with everything aligned: otherwise nothing below means anything. */
    uint32_t seed = 0;
    while (seed < 64U && !skipped(0U, 0U, (uint8_t)seed)) seed++;
    assert(seed < 64U);
    uint32_t left_out = 0, wrong = 0;
    for (uint32_t at = 0; at < 16U; at++) for (uint32_t into = 0; into < 16U; into++) {
        const int made = skipped(at, into, (uint8_t)seed), aligned = (at + into) % 8U == 0U;
        left_out += (uint32_t)made;
        if (made && !aligned) { if (wrong++ < 4U) printf("region at %u modulo 16, seeds %u bytes in it: left out, and a host refuses it\n", at, into); }
        if (!made && aligned) printf("region at %u modulo 16, seeds %u bytes in it: not left out\n", at, into);
    }
    printf("seed %u; %u of 256 calls left out, %u of them unaligned on the host\n", seed, left_out, wrong);
    return wrong != 0U || left_out != 32U;
}
