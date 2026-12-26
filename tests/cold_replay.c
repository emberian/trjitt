/* cc -std=c11 -O2 -Iinclude tests/cold_replay.c -L.lake/build/lib \
 *    -Wl,-rpath,$PWD/.lake/build/lib -lleansvm_jit -o cold_replay && ./cold_replay
 *
 * Interrupt small programs at every CU boundary. Compare the native path with
 * the verified interpreter, including trap details and partial stores.
 *
 * Out of units an image answers for the exit code and the units, 0, and for
 * nothing else: its meter is tested only off a spanning tree of the control
 * flow, so it may have run on past the place where the units ended, and the
 * place and the memory it reports mean nothing then (`VerifiedTarget`). Every
 * other end is compared whole, at every budget. */
#include "trjitt_host.h"
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef struct { uint8_t op, regs; int16_t off; int32_t imm; } Insn;
_Static_assert(sizeof(Insn) == 8, "unexpected sBPF instruction size");

static unsigned checks, whole_ends;

static void compare_through(const char *name, const Insn *code, size_t bytes, unsigned depth,
                            unsigned len, uint64_t arg, int limit) {
    TrjittHostProgram *prog[2];
    for (unsigned i = 0; i < 2; i++) {
        TrjittHostConfig cfg = {.max_call_depth = depth, .stack_frame_size = 4096,
            .flags = i ? TRJITT_HOST_FLAG_EXEC_SEMANTICS : 0};
        int64_t rc = trjitt_host_compile_with_config((const uint8_t *)code, bytes, 0, 3,
                                                     &cfg, &prog[i]);
        if (rc) {
            fprintf(stderr, "%s compile failed %" PRId64 "\n", name, rc);
            exit(1);
        }
    }
    int slots = (int)(bytes / 8);
    int first = slots > 65535 ? slots - 6 : 0;
    for (int cu = first; cu <= limit; cu++) {
        uint64_t mem[2][5] = {{7, 19, 31, 47, 53}, {7, 19, 31, 47, 53}};
        uint8_t stack[2][3 * 4096] = {{0}};
        TrjittNativeCtx state[2] = {0};
        for (unsigned i = 0; i < 2; i++) {
            TrjittNativeCtx *s = state + i;
            s->regs[1] = UINT64_C(4) << 32;
            s->regs[2] = arg;
            s->regs[3] = 23;
            s->regs[10] = (UINT64_C(2) << 32) + 4096;
            s->cu = cu;
            s->stack_ptr = s->stack_wptr = stack[i];
            s->stack_len = s->stack_wlen = sizeof(stack[i]);
            s->input_ptr = s->input_wptr = (uint8_t *)mem[i];
            s->input_len = s->input_wlen = len;
            if (trjitt_host_exec(prog[i], s) != s->exit_code) exit(1);
        }
        TrjittNativeCtx *a = state, *b = state + 1;
        const int whole = b->exit_code != TRJITT_HOST_EXIT_OOC;
        if (a->exit_code != b->exit_code || a->cu != b->cu ||
            (whole && (a->halt_pc != b->halt_pc || a->fault_vaddr != b->fault_vaddr ||
                       a->fault_kind != b->fault_kind || a->fault_len != b->fault_len ||
                       memcmp(mem[0], mem[1], sizeof(mem[0])))) ||
            (!a->exit_code && a->regs[0] != b->regs[0])) {
            fprintf(stderr, "%s budget %d, len %u\n", name, cu, len);
            for (unsigned i = 0; i < 2; i++) {
                TrjittNativeCtx *s = state + i;
                fprintf(stderr, "%s exit %u, cu %" PRId64 ", pc %" PRIu64 ", r0 %" PRIx64
                        ", fault %u/%u at %" PRIx64 "\n", i ? "reference" : "native",
                        s->exit_code, s->cu, s->halt_pc, s->regs[0], s->fault_kind,
                        s->fault_len, s->fault_vaddr);
            }
            exit(1);
        }
        checks++;
        whole_ends += (unsigned)whole;
    }
    for (unsigned i = 0; i < 2; i++) trjitt_host_free(prog[i]);
}

static void compare(const char *name, const Insn *code, size_t bytes, unsigned depth,
                    unsigned len, uint64_t arg) {
    compare_through(name, code, bytes, depth, len, arg, (int)(bytes / 8) + 3);
}

#define EXIT_INSN {0x95, 0, 0, 0}
#define CHECK(name, depth, len, arg) compare(#name, name, sizeof(name), depth, len, arg)

static void loops(void) {
    const Insn count[] = {
        {0x07, 0, 0, 1}, {0xad, 0x20, -2, 0}, EXIT_INSN
    };
    const Insn write[] = {
        {0x79, 0x10, 0, 0}, {0x07, 0, 0, 1}, {0x7b, 0x01, 0, 0},
        {0x07, 2, 0, -1}, {0x55, 2, -5, 0}, EXIT_INSN
    };
    /* An exit from the guarded header and a separate backward branch.
     * The canonical successor still needs its own debit. */
    const Insn two[] = {
        {0x79, 0x10, 0, 0}, {0x15, 2, 2, 3}, {0x07, 2, 0, -1},
        {0x55, 2, -4, 0}, EXIT_INSN
    };
    /* Changing the base must invalidate the first word's translation. */
    const Insn advance[] = {
        {0x79, 0x10, 0, 0}, {0x07, 1, 0, 8}, {0x07, 2, 0, -1},
        {0x55, 2, -4, 0}, EXIT_INSN
    };
    for (unsigned trips = 1; trips <= 9; ++trips) {
        /* Give even one-trip exits enough CU to select the batch. */
        compare_through("count", count, sizeof count, 3, 8, trips, 21);
        compare_through("write", write, sizeof write, 3, 8, trips, 48);
    }
    compare_through("fault", write, sizeof write, 3, 7, 9, 23);
    compare_through("two", two, sizeof two, 3, 8, 9, 38);
    compare_through("advance", advance, sizeof advance, 3, 32, 6, 28);
}

/* An ALU op and a branch on its result against zero fuse into one latch. AND
 * only sets flags, the others also write. Cover both widths, both operand
 * forms and every condition, on values that take and skip each branch. */
static void latches(void) {
    static const uint8_t alus[] = {0x57, 0x5f, 0x07, 0x0f, 0x47, 0x4f, 0xa7, 0xaf};
    static const uint8_t conds[] = {0x10, 0x50, 0x20, 0x30, 0xa0, 0xb0, 0x60, 0x70, 0xc0, 0xd0};
    static const uint64_t args[] = {0, 1, 8, 23, UINT64_C(0x80000000), UINT64_C(0x100000000),
                                    UINT64_C(0xffffffffffffffe9), UINT64_MAX};
    static const int32_t imms[] = {1, 8, 255, -1, INT32_MIN};
    for (unsigned w = 0; w < 2; w++)
        for (unsigned a = 0; a < sizeof alus; a++)
            for (unsigned c = 0; c < sizeof conds; c++)
                for (unsigned v = 0; v < sizeof args / sizeof *args; v++)
                    for (unsigned k = 0; k < (alus[a] & 8 ? 1 : sizeof imms / sizeof *imms); k++) {
                        const Insn latch[] = {
                            {0xbf, 0x25, 0, 0},
                            {(uint8_t)(w ? (alus[a] & 0xf8) | 4 : alus[a]), alus[a] & 8 ? 0x35 : 5,
                             0, alus[a] & 8 ? 0 : imms[k]},
                            {(uint8_t)(conds[c] | (w ? 6 : 5)), 5, 1, 0},
                            {0x07, 0, 0, 11}, {0x07, 0, 0, 5}, EXIT_INSN
                        };
                        CHECK(latch, 3, 8, args[v]);
                    }
}

/* A trap at the head of a block that charges more than 65535 units must
 * hand all of the unspent charge back. */
static void wide_refund(void) {
    enum { SLOTS = 70000 };
    Insn *code = calloc(SLOTS, sizeof(Insn));
    if (!code) exit(1);
    code[0] = (Insn){0x3f, 0x60, 0, 0};
    for (int i = 1; i < SLOTS - 1; i++) code[i] = (Insn){0x07, 0, 0, i};
    code[SLOTS - 1] = (Insn)EXIT_INSN;
    compare("wide refund", code, SLOTS * sizeof(Insn), 3, 8, 0);
    free(code);
}

/* A conditional move or a materialised comparison costs one CU less on one of
 * its paths. The block header charges the higher cost, so a replay can finish
 * the block with budget left, or trap in the middle of it. The unreachable
 * callx keeps the join points from splitting the block. */
static void uneven(void) {
    #define FLAG(r) {0xb7, r, 0, 1}, {0xad, 0x23, 1, 0}, {0xb7, r, 0, 0}
    #define TAIL EXIT_INSN, {0x8d, 1, 0, 0}, EXIT_INSN
    const Insn left_over[] = {
        FLAG(5), FLAG(6), {0x0f, 0x50, 0, 0}, {0x0f, 0x60, 0, 0},
        {0x55, 9, 1, 0}, EXIT_INSN, TAIL
    };
    const Insn left_over_store[] = {
        FLAG(5), FLAG(6), {0x0f, 0x50, 0, 0}, {0x0f, 0x60, 0, 0},
        {0x55, 9, 1, 0}, {0x7b, 0x01, 0, 0}, {0x7b, 0x01, 8, 0}, TAIL
    };
    const Insn divide[] = {{0x3f, 0x40, 0, 0}, FLAG(5), {0x0f, 0x50, 0, 0}, TAIL};
    const Insn divide_last[] = {FLAG(5), FLAG(6), {0x0f, 0x50, 0, 0}, {0x3f, 0x40, 0, 0}, TAIL};
    const Insn load[] = {FLAG(5), {0x79, 0x10, 0, 0}, {0x0f, 0x50, 0, 0}, {0x79, 0x17, 8, 0},
                         {0x0f, 0x70, 0, 0}, TAIL};
    const Insn store[] = {FLAG(5), {0x7b, 0x51, 0, 0}, {0x7a, 1, 8, 9}, {0x0f, 0x50, 0, 0}, TAIL};
    const Insn nested[] = {
        FLAG(5), FLAG(6), {0x85, 0x10, 0, 3}, {0x0f, 0x60, 0, 0}, TAIL,
        FLAG(5), {0x85, 0x10, 0, -4}, EXIT_INSN
    };
    for (unsigned arg = 0; arg <= 81; arg += 81) {
        CHECK(left_over, 3, 24, arg);
        CHECK(left_over_store, 3, 24, arg);
        CHECK(divide, 3, 24, arg);
        CHECK(divide_last, 3, 24, arg);
        CHECK(nested, 3, 24, arg);
        for (unsigned len = 0; len <= 16; len += 8) {
            CHECK(load, 3, len, arg);
            CHECK(store, 3, len, arg);
        }
    }
    #undef FLAG
    #undef TAIL
}

int main(void) {
    loops();
    latches();
    wide_refund();
    uneven();
    /* A definition before the slice can disappear after propagation. The
     * original r4 is zero, so using it to replay the load would be wrong. */
    const Insn windows[] = {
        {0xbf, 0x14, 0, 0}, {0x79, 0x45, 0, 0}, {0xbf, 0x50, 0, 0},
        {0x07, 0, 0, 13}, {0x7b, 0x01, 0, 0}, {0x7b, 0x21, 8, 0},
        {0x79, 0x13, 16, 0}, {0x0f, 0x30, 0, 0}, EXIT_INSN
    };
    const Insn math[] = {
        {0xbf, 0x20, 0, 0}, {0x07, 0, 0, -9}, {0x67, 0, 0, 32},
        {0xc7, 0, 0, 32}, {0x37, 0, 0, 7}, {0x7b, 0x01, 0, 0},
        {0x3f, 0x60, 0, 0}, EXIT_INSN
    };
    /* Interior entry skips the initial move. LDDW advances two slots at
     * one CU. The conditional branch must redispatch to the right leader. */
    const Insn interior[] = {
        {0x8d, 2, 0, 0}, EXIT_INSN, {0xb7, 3, 0, 1},
        {0x18, 0, 0, 42}, {0, 0, 0, 1}, {0x7b, 0x01, 0, 0},
        {0x15, 3, 1, 23}, {0xb7, 0, 0, 0}, EXIT_INSN
    };
    const Insn calls[] = {
        {0x85, 0x10, 0, 2}, {0x85, 0x10, 0, 1}, EXIT_INSN,
        {0xbf, 0x20, 0, 0}, {0x07, 0, 0, 2}, {0x7b, 0x01, 0, 0}, EXIT_INSN
    };
    const Insn shift[] = {
        {0xbf, 0x28, 0, 0}, {0x67, 8, 0, 13}, {0x77, 2, 0, 51},
        {0x4f, 0x82, 0, 0}, {0xbf, 0x38, 0, 0}, {0x67, 8, 0, 3},
        {0x0f, 0x82, 0, 0}, {0x7b, 0x21, 0, 0}, {0x77, 2, 0, 8},
        {0x57, 2, 0, 65535}, {0x7b, 0x21, 8, 0}, EXIT_INSN
    };
    for (unsigned len = 0; len <= 24; len += 8) {
        CHECK(windows, 3, len, 81);
        CHECK(math, 3, len, 72);
        CHECK(shift, 3, len, UINT64_C(0x9876543210abcdef));
        CHECK(calls, 3, len, 40);
        CHECK(interior, 3, len, 24);
    }
    /* The two interior entries have identical LDDW heads and CALL_IMM
     * encodings. The ADD at each site is safe to reuse across PCs. */
    const Insn contextual[] = {
        {0x8d, 2, 0, 0}, EXIT_INSN, {0xb7, 0, 0, 0},
        {0x18, 0, 0, 11}, {0, 0, 0, 1}, {0x07, 0, 0, 5},
        {0x85, 0x10, 0, 1}, EXIT_INSN, {0x07, 0, 0, 31}, EXIT_INSN,
        {0xb7, 0, 0, 0}, {0x18, 0, 0, 11}, {0, 0, 0, 2}, {0x07, 0, 0, 5},
        {0x85, 0x10, 0, 1}, EXIT_INSN, {0x07, 0, 0, 47}, EXIT_INSN
    };
    CHECK(contextual, 4, 8, 3 * 8);
    CHECK(contextual, 4, 8, 11 * 8);
    CHECK(calls, 1, 24, 40);
    CHECK(interior, 3, 24, 32);
    /* Exercise both orders of window failure, and taken and untaken paths. */
    const Insn dual[] = {
        {0x79, 0x10, 0, 0}, {0x79, 0x26, 0, 0}, {0x0f, 0x60, 0, 0},
        {0x7b, 0x01, 0, 0}, {0x7b, 0x02, 0, 0}, EXIT_INSN
    };
    const Insn branch[] = {
        {0x79, 0x10, 0, 0}, {0x07, 0, 0, 34}, {0x15, 0, 1, 41},
        {0xb7, 0, 0, 0}, EXIT_INSN
    };
    const Insn diamond[] = {
        {0xbf, 0x20, 0, 0}, {0xad, 0x32, 1, 0}, {0xbf, 0x30, 0, 0},
        {0x7b, 0x01, 0, 0}, EXIT_INSN
    };
    for (unsigned n = 0; n <= 24; n += 8) {
        CHECK(dual, 3, n, UINT64_C(0x400000008));
        CHECK(branch, 3, n, 0);
        CHECK(diamond, 3, n, 12);
        CHECK(diamond, 3, n, 42);
    }
    /* A second-word fault must expose the first store. Load the first
     * half and store the second to make the read and write guard extents different. */
    const Insn pairs[] = {
        {0x79, 0x14, 0, 0}, {0x79, 0x15, 8, 0},
        {0x7b, 0x51, 16, 0}, {0x7b, 0x41, 24, 0},
        {0xbf, 0x50, 0, 0}, EXIT_INSN
    };
    /* The two inputs may alias. Even a mismatch in the first word must
     * not suppress an access violation on the eighth load. */
    const Insn pubkey[] = {
        {0x79, 0x13, 0, 0}, {0x79, 0x24, 0, 0}, {0xaf, 0x43, 0, 0},
        {0x79, 0x15, 8, 0}, {0x79, 0x24, 8, 0}, {0xaf, 0x45, 0, 0}, {0x4f, 0x53, 0, 0},
        {0x79, 0x15, 16, 0}, {0x79, 0x24, 16, 0}, {0xaf, 0x45, 0, 0}, {0x4f, 0x53, 0, 0},
        {0x79, 0x15, 24, 0}, {0x79, 0x24, 24, 0}, {0xaf, 0x45, 0, 0}, {0x4f, 0x53, 0, 0},
        {0x15, 3, 2, 0}, {0xb7, 0, 0, 11}, EXIT_INSN, {0xb7, 0, 0, 17}, EXIT_INSN
    };
    for (unsigned n = 0; n <= 40; n += 8) {
        CHECK(pairs, 3, n, 0);
        CHECK(pubkey, 3, n, UINT64_C(0x400000000));
        CHECK(pubkey, 3, n, UINT64_C(0x400000008));
    }
    /* The callee writes the same displacement in its own frame.
     * The paired loads also exercise the bottom of the frame. */
    const Insn frames[] = {
        {0x7b, 0x2a, -4088, 0}, {0x7b, 0x3a, -4096, 0},
        {0x85, 0x10, 0, 6}, {0x79, 0x14, 0, 0}, {0x79, 0x15, 8, 0},
        {0x79, 0xa0, -4096, 0}, {0x79, 0xa4, -4088, 0}, {0x0f, 0x40, 0, 0}, EXIT_INSN,
        {0x7b, 0x1a, -4096, 0}, EXIT_INSN
    };
    CHECK(frames, 3, 32, 42);
    /* The first load covers two fallthroughs. A widened miss must still
     * short-circuit before the unavailable word, at every CU boundary. */
    Insn chain[] = {
        {0x79, 0x10, 0, 0}, {0x55, 0, 3, 7},
        {0x79, 0x10, 8, 0}, {0x55, 0, 1, 19},
        {0x79, 0x10, 16, 0}, EXIT_INSN
    };
    for (unsigned n = 0; n <= 24; n += 8) {
        chain[1].imm = 7;
        CHECK(chain, 3, n, 0);
        chain[1].imm = 8;
        CHECK(chain, 3, n, 0);
    }
    /* A real callx to either arm or to the comparison must see the raw
     * instruction at that PC. A direct entry may execute the whole macro. */
    const Insn bool_entry[] = {
        {0x15, 2, 2, 0}, {0x8d, 2, 0, 0}, EXIT_INSN,
        {0xb7, 0, 0, 1}, {0x15, 3, 1, 23}, {0xb7, 0, 0, 0}, EXIT_INSN
    };
    CHECK(bool_entry, 3, 8, 0);
    CHECK(bool_entry, 3, 8, 3 * 8);
    CHECK(bool_entry, 3, 8, 4 * 8);
    CHECK(bool_entry, 3, 8, 5 * 8);
    /* The hot fallthrough knows r4 = r1. Callx landing at the load
     * bypasses the copy and must fault through its original zero r4. */
    const Insn copy_entry[] = {
        {0x15, 2, 2, 0}, {0x8d, 2, 0, 0}, EXIT_INSN,
        {0xbf, 0x14, 0, 0}, {0x55, 3, 1, 23}, {0x79, 0x40, 0, 0}, EXIT_INSN
    };
    CHECK(copy_entry, 3, 8, 0);
    CHECK(copy_entry, 3, 8, 5 * 8);
    /* The direct arm reaches each diamond in a program that also
     * contains a reachable indirect call. Exercise both CU costs. */
#define INDIRECT_ARM {0x55, 2, 2, -1}, {0x8d, 2, 0, 0}, EXIT_INSN
    const Insn add128[] = {
        INDIRECT_ARM, {0x0f, 0x32, 0, 0}, {0x3d, 0x32, 1, 0},
        {0x07, 4, 0, 1}, {0x0f, 0x64, 0, 0},
        {0xbf, 0x20, 0, 0}, {0xaf, 0x40, 0, 0}, EXIT_INSN
    };
    const Insn sub128[] = {
        INDIRECT_ARM, {0x3d, 0x32, 1, 0}, {0x07, 4, 0, -1},
        {0x1f, 0x32, 0, 0}, {0x1f, 0x64, 0, 0},
        {0xbf, 0x20, 0, 0}, {0xaf, 0x40, 0, 0}, EXIT_INSN
    };
    const Insn saturation[] = {
        INDIRECT_ARM, {0x3d, 0x32, 2, 0}, {0xb7, 2, 0, 0}, {0x05, 0, 1, 0},
        {0x1f, 0x32, 0, 0}, {0xbf, 0x20, 0, 0}, EXIT_INSN
    };
    Insn choose[] = {
        INDIRECT_ARM, {0xbf, 0x20, 0, 0}, {0xad, 0x32, 1, 0}, {0xbf, 0x30, 0, 0}, EXIT_INSN
    };
#undef INDIRECT_ARM
    for (unsigned side = 0; side < 2; side++) {
        uint64_t val = side ? UINT64_MAX - 3 : 7;
        CHECK(add128, 3, 8, val);
        CHECK(sub128, 3, 8, val);
        CHECK(saturation, 3, 8, val);
        choose[4].op = 0xad;
        CHECK(choose, 3, 8, val);
        choose[4].op = 0x2d;
        CHECK(choose, 3, 8, val);
        choose[4].op = 0x1d;
        CHECK(choose, 3, 8, side ? 23 : 7);
    }
    /* A flag made by a move, a branch over one slot and a move costs two or
     * three units, so the shared stepper cannot have its block. Stores, a
     * load that may fault and a division stand around it, and a block has
     * two of them: every slot of the copy is a place to run out. */
    for (unsigned c = 0; c < 4; c++) {
        static const uint8_t ops[] = {0x15, 0x55, 0x25, 0xa5};
        const Insn flags[] = {
            {0x7b, 0x21, 0, 0}, {0xb7, 4, 0, 1}, {ops[c], 2, 1, 23}, {0xb7, 4, 0, 0},
            {0x7b, 0x41, 8, 0}, {0x79, 0x15, 16, 0}, {0x3f, 0x25, 0, 0},
            {0xb7, 6, 0, 1}, {ops[c], 5, 1, 1}, {0xb7, 6, 0, 0},
            {0x37, 5, 0, 10}, {0x7b, 0x61, 24, 0}, {0x0f, 0x64, 0, 0}, {0xbf, 0x40, 0, 0}, EXIT_INSN
        };
        static const uint64_t with[] = {0, 1, 22, 23, 24, UINT64_MAX};
        for (unsigned v = 0; v < sizeof with / sizeof *with; v++)
            for (unsigned n = 0; n <= 32; n += 8) CHECK(flags, 3, n, with[v]);
    }
    /* Cross both the short refund and dictionary index limits. A short
     * input forces deopt, then the second store faults after the first. */
    Insn *longrun = calloc(65540, sizeof(Insn));
    if (!longrun) return 1;
    longrun[0] = (Insn){0x79, 0x10, 0, 0};
    for (int i = 1; i < 65537; i++) longrun[i] = (Insn){0x07, 0, 0, i};
    longrun[65537] = (Insn){0x7b, 0x01, 0, 0};
    longrun[65538] = (Insn){0x7b, 0x01, 8, 0};
    longrun[65539] = (Insn)EXIT_INSN;
    compare("large", longrun, 65540 * sizeof(Insn), 3, 8, 0);
    free(longrun);
    /* Every budget below a program's cost ends out of units; a third of the runs at least must
     * reach an end that is compared whole, or this test has stopped comparing. */
    if (3 * whole_ends < checks) {
        fprintf(stderr, "only %u of %u runs ended otherwise than out of units\n", whole_ends, checks);
        return 1;
    }
    printf("%u cold replay checks passed, %u of them not out of units and compared whole\n", checks, whole_ends);
    return 0;
}
