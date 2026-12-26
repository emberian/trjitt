// SPDX-License-Identifier: Apache-2.0
/* kind_memory: what `ffi/kind_run.h` keeps, puts back and clears, on code made up at random.
 *   kind_memory [CASES [SEED]]
 * A case is straight code with stores to the stack (through r10 and not), the heap and the accounts, system calls, and calls into other programs, and a host: the
 * accounts in one piece or in regions, some of them read-only or still to be copied. The code ends with a hit, without one, or with a store to where it may not. It
 * runs once by itself on the host's memory, which says what has to come out, and then as a kind.
 * On a hit the accounts must be what they were in the first run, and the units what the system calls left. Half of the hosts let an image answer memory calls itself
 * (TRJITT_HOST_ANSWER_MEM): a kind's code may not, its units are in a word. After anything else they must be as before, the stack and the heap zero, and the context and the
 * table the host's. In the callback the host must find its own table and lengths. Without calls into other programs the code keeps a journal as synthesized code
 * does, which is taken back by the library and, in a second run, by the proved program.
 *   T=$(lean --print-prefix); cc -O2 -DTRJITT_KIND_CHECK -Iinclude -Iffi -I$T/include tests/kind_memory.c -L<lib> -lleansvm_jit -L$T/lib/lean -lleanshared -lInit_shared -lpthread \
 *     -Wl,-rpath,<lib> -Wl,-rpath,$T/lib/lean -o kind_memory */
#undef NDEBUG
#include <assert.h>
#include <lean/lean.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "trjitt_kind.h"
#define TRJITT_KIND_API
static int cabi_ensure_lean_thread(void) { return 0; }
static lean_object *trjitt_mk_lean_byte_array(const uint8_t *p, size_t n) { (void)p; (void)n; return NULL; }
/* No kind is built from registries here. */
static lean_object *cabi_mk_u32_le_byte_array(const uint32_t *v, uint64_t n) { (void)v; (void)n; return lean_alloc_sarray(1, 0, 0); }
#include "kind_run.h"
/* No run here begins in the middle of the program's own (`ffi/kind_behind.h`). */
static int kind_own_call(TrjittNativeCtx *c, KindOwn *o, uint64_t effect) { (void)c; (void)o; (void)effect; return 1; }
lean_object *trjitt_cabi_keep_kind(lean_obj_arg elf, lean_obj_arg job) { (void)elf; (void)job; return NULL; }    /* no kind is built here */
lean_object *trjitt_cabi_undo_text(lean_obj_arg unit) { (void)unit; return NULL; }

/* `Dirty.words` of a text (`Trjitt/Decompile/KindKeep.lean`): what the kind's builder computes for the code that it writes, here for code made up at random. */
extern lean_object *trjitt_kind_dirty_of(lean_obj_arg text, lean_obj_arg lay);
static lean_object *bytes_of(const void *p, size_t n) { lean_object *o = lean_alloc_sarray(1U, n, n); memcpy(lean_sarray_cptr(o), p, n); return o; }

/* `undoText`, `Trjitt/Decompile/KindUndoText.lean` */
static const uint8_t undo_text[] = {
    0x1d, 0x21, 8, 0, 0, 0, 0, 0,  0x07, 0x01, 0, 0, 0xf0, 0xff, 0xff, 0xff,  0x79, 0x13, 0, 0, 0, 0, 0, 0,  0x15, 0x03, 0xfc, 0xff, 0, 0, 0, 0,
    0x79, 0x14, 8, 0, 0, 0, 0, 0,  0x79, 0x35, 0, 0, 0, 0, 0, 0,  0x1d, 0x54, 0xf9, 0xff, 0, 0, 0, 0,  0x7b, 0x43, 0, 0, 0, 0, 0, 0,
    0x05, 0, 0xf7, 0xff, 0, 0, 0, 0,  0xb7, 0, 0, 0, 1, 0, 0, 0,  0x95, 0, 0, 0, 0, 0, 0, 0 };

enum { STACK = 262144, HEAP = 32768, ACCTS = 4, ROOM = 10240, INPUT_MOST = 1 << 17, JOURNAL = 32 };
#define STACK_VA (2ULL << 32)
#define HEAP_VA (3ULL << 32)
#define INPUT_VA (4ULL << 32)
#define INVOKE 0xa22b9c85U
#define MEMSET 0x3770fb22U
#define LOG 0x207559bdU
#define CLOCK 0xd56b5fe9U
#define OTHER 0x12345678U

static uint64_t seed;
static uint64_t rnd(uint64_t n) { seed ^= seed << 13; seed ^= seed >> 7; seed ^= seed << 17; return (seed >> 11) % n; }

/* ---- the host ---- */
static uint8_t stack[STACK], heap[HEAP];
static uint8_t first[INPUT_MOST], input[INPUT_MOST], copied[INPUT_MOST], wanted[INPUT_MOST];
static uint64_t input_len, data_at[ACCTS], data_len[ACCTS], one_piece;
static TrjittExtRegion table[2 * ACCTS + 2], table_first[2 * ACCTS + 2];
static uint64_t n_table;
static int writable[ACCTS], grows, wrong_view, by_itself, faults, inner_calls, told;

/* The accounts as they are now, in one piece. */
static void gather(uint8_t *to) {
    memcpy(to, input, input_len);
    for (uint64_t i = 0; i < n_table; i++) memcpy(to + (table[i].vm_addr - INPUT_VA), table[i].host_ptr, table[i].len);
}
static uint8_t *at(uint64_t a, uint64_t n) {            /* where the host may write, copying what is still to be copied */
    const uint64_t o = a & 0xFFFFFFFFULL;
    if (a >> 32 == 2) return o + n <= STACK ? stack + o : NULL;
    if (a >> 32 == 3) return o + n <= HEAP ? heap + o : NULL;
    if (a >> 32 != 4) return NULL;
    if (o + n <= one_piece) return input + o;
    for (uint64_t i = 0; i < n_table; i++) {
        TrjittExtRegion *e = &table[i];
        if (a < e->vm_addr || a - e->vm_addr + n > e->len) continue;
        if (e->flags == TRJITT_EXT_REGION_COW) { memcpy(copied + (e->vm_addr - INPUT_VA), e->host_ptr, e->len); e->host_ptr = copied + (e->vm_addr - INPUT_VA); e->flags = TRJITT_EXT_REGION_WRITABLE; }
        return e->flags == TRJITT_EXT_REGION_WRITABLE ? e->host_ptr + (a - e->vm_addr) : NULL;
    }
    return NULL;
}
static uint64_t mixed(uint64_t x) { x *= 0x9E3779B97F4A7C15ULL; return x ^ (x >> 29); }
static int64_t charged;
static void charge(TrjittNativeCtx *c, int64_t n) { c->cu -= n; charged += n; }
static int64_t host(TrjittNativeCtx *c) {
    wrong_view += c->ext_regions_count != n_table || c->ext_regions_ptr != (n_table ? table : NULL) || c->stack_wlen != STACK || c->heap_wlen != HEAP || c->input_wlen != one_piece;
    for (uint64_t i = 0; i < n_table; i++) wrong_view += table[i].vm_addr != table_first[i].vm_addr;
    if (c->fault_kind == TRJITT_FAULT_STORE_AV) {
        faults++;
        /* only for a region that is still to be copied, whether the store fits it or not */
        uint64_t i = n_table;
        while (i-- > 0 && table[i].vm_addr > c->fault_vaddr) {}
        wrong_view += i >= n_table || table[i].flags != TRJITT_EXT_REGION_COW;
        if (!at(c->fault_vaddr, c->fault_len)) c->exit_code = TRJITT_HOST_EXIT_ACCESS_VIOL; else c->fault_kind = TRJITT_FAULT_NONE;
        return 0;
    }
    const uint64_t a = c->regs[1], n = c->regs[3];
    uint8_t *p;
    c->regs[0] = 0;
    switch (c->syscall_id) {
    case LOG: told = 1; break;
    case MEMSET: if (n) { if (!(p = at(a, n))) { c->exit_code = TRJITT_HOST_EXIT_SYSCALL_ABORT; return 0; } memset(p, (int)c->regs[2], n); } break;
    case CLOCK: if (!(p = at(a, 40))) { c->exit_code = TRJITT_HOST_EXIT_SYSCALL_ABORT; return 0; } memset(p, 0x77, 40); break;
    case OTHER: told = 1;                                  /* nobody has said what this one writes: what its arguments point to, and more of the stack and the heap */
        if (!(p = at(a, 16))) { c->exit_code = TRJITT_HOST_EXIT_SYSCALL_ABORT; return 0; }
        memset(p, 0x55, 16); stack[(a >> 3) % STACK] = 1; heap[(a >> 3) % HEAP] = 1; break;
    case INVOKE:
        inner_calls++; told = 1;
        for (int i = 0; i < ACCTS; i++) if (writable[i] && data_len[i]) {        /* also where this program may not write */
            const uint64_t h = mixed(a + (uint64_t)i), o = data_at[i] + h % data_len[i];
            if (o < one_piece) { input[o] ^= 0x5A; continue; }
            for (uint64_t j = 0; j < n_table; j++) if (table[j].vm_addr == INPUT_VA + data_at[i]) {
                TrjittExtRegion *e = &table[j];
                if (e->host_ptr == first + data_at[i]) { memcpy(copied + data_at[i], e->host_ptr, e->len); e->host_ptr = copied + data_at[i]; if (e->flags) e->flags = TRJITT_EXT_REGION_WRITABLE; }
                e->host_ptr[o - data_at[i]] ^= 0x5A;
            }
        }
        /* a new length, of any of the accounts: in front of the data, and in the caller's `AccountInfo` */
        if (grows) { const uint64_t g = a % ACCTS, l = data_len[g] + 1; if ((p = at(INPUT_VA + data_at[g] - 8, 8))) memcpy(p, &l, 8); memcpy(heap + 64, &l, 8); memcpy(stack + 200000, &l, 8); }
        break;
    default: abort();
    }
    charge(c, c->syscall_id == MEMSET ? 10 : 100);
    if (!grows && (a & 1U)) trjitt_host_regions_unchanged(c);
    return 0;
}

/* ---- a case ---- */
static uint8_t text[8 * 2048];
static int n_insn;
static void I(uint8_t op, int dst, int src, int64_t off, int64_t imm) {
    const int16_t o = (int16_t)off; const int32_t i = (int32_t)imm; uint8_t *p = text + 8 * n_insn++;
    p[0] = op; p[1] = (uint8_t)(dst | src << 4); memcpy(p + 2, &o, 2); memcpy(p + 4, &i, 4);
}
static void lddw(int dst, uint64_t v) { I(0x18, dst, 0, 0, (int64_t)(int32_t)(uint32_t)v); I(0, 0, 0, 0, (int64_t)(int32_t)(uint32_t)(v >> 32)); }

static void accounts(void) {
    uint64_t o = 8;
    memset(first, 0, sizeof first);
    first[0] = ACCTS;
    n_table = 0;
    const int regions = rnd(3) != 0;
    uint64_t from = 0;
    one_piece = 0;
    for (int i = 0; i < ACCTS; i++) {
        static const uint64_t sizes[6] = { 0, 8, 165, 520, 1000, 9000 };
        const uint64_t len = sizes[rnd(6)];
        writable[i] = rnd(3) != 0;
        first[o] = 0xFF; first[o + 2] = (uint8_t)writable[i];
        for (int j = 8; j < 80; j++) first[o + (uint64_t)j] = (uint8_t)rnd(256);
        memcpy(first + o + 80, &len, 8);
        data_at[i] = o + 88; data_len[i] = len;
        for (uint64_t j = 0; j < len; j++) first[o + 88 + j] = (uint8_t)rnd(256);
        if (rnd(8) == 0) first[o + 88 + len + rnd(ROOM)] = 9;           /* a room that is not empty */
        if (regions && len) {
            if (!one_piece) one_piece = data_at[i];
            else { table[n_table] = (TrjittExtRegion){ INPUT_VA + from, data_at[i] - from, NULL, TRJITT_EXT_REGION_WRITABLE, 0 }; n_table++; }
            table[n_table] = (TrjittExtRegion){ INPUT_VA + data_at[i], len, NULL, writable[i] ? (uint32_t[]){ TRJITT_EXT_REGION_WRITABLE, TRJITT_EXT_REGION_COW, 0U }[rnd(3)] : 0U, (uint32_t)n_table }; n_table++;
            from = data_at[i] + len;
        }
        o = ((o + 88 + len + ROOM + 7) & ~7ULL) + 8;
    }
    first[o] = 8; o += 16 + 32;                                         /* the instruction */
    input_len = o;
    if (n_table) { table[n_table] = (TrjittExtRegion){ INPUT_VA + from, o - from, NULL, TRJITT_EXT_REGION_WRITABLE, 0 }; n_table++; } else one_piece = o;
    memcpy(table_first, table, sizeof table);
}
static void ready(TrjittNativeCtx *c, uint64_t leave) {
    charged = 0;
    memset(stack, 0, STACK); memset(heap, 0, HEAP); memcpy(input, first, input_len);
    memcpy(table, table_first, sizeof table);
    for (uint64_t i = 0; i < n_table; i++) table[i].host_ptr = (table[i].flags == TRJITT_EXT_REGION_WRITABLE ? input : first) + (table[i].vm_addr - INPUT_VA);
    memset(c, 0, sizeof *c);
    c->regs[1] = INPUT_VA; c->regs[10] = STACK_VA + 4096; c->cu = 100000;
    c->stack_ptr = c->stack_wptr = stack; c->stack_len = c->stack_wlen = STACK; c->heap_ptr = c->heap_wptr = heap; c->heap_len = c->heap_wlen = HEAP;
    c->input_ptr = c->input_wptr = input; c->input_len = c->input_wlen = one_piece; c->syscall_trampoline = host;
    c->halt_pc = leave;
    c->rodata_ptr = heap; c->rodata_len = 0; c->rodata_vaddr = 1ULL << 32;
    if (n_table) { c->ext_regions_ptr = table; c->ext_regions_count = n_table; }
}
/* An address of the accounts, mostly one that may be written. */
static uint64_t account_word(uint64_t n) {
    for (int t = 0; t < 40; t++) {
        const uint64_t a = rnd(2) ? data_at[rnd(ACCTS)] - 88 + rnd(12) * 8 : (rnd(input_len - 64) & ~7ULL);
        if (a + n > input_len) continue;
        if (!n_table) return INPUT_VA + a;
        if (a + n <= one_piece) return INPUT_VA + a;
        for (uint64_t i = 0; i < n_table; i++) { const uint64_t o = table_first[i].vm_addr - INPUT_VA; if (a >= o && a + n <= o + table_first[i].len && table_first[i].flags) return INPUT_VA + a; }
    }
    return INPUT_VA + 8;
}
static uint64_t anywhere(uint64_t n) {
    switch (rnd(3)) { case 0: return STACK_VA + 8192 + rnd(STACK - 8192 - n); case 1: return HEAP_VA + rnd(HEAP - n); default: return account_word(n); }
}

/* The journal lies at 0, the units behind it, then the result: the frame's end is at 32 KiB. */
enum { UNITS = 16 * JOURNAL, RESULT = UNITS + 8, FP = 32768 };
static void journal(int *pairs) { I(0x79, 4, 5, 0, 0); I(0x7b, 10, 4, 16 * *pairs + 8 - FP, 0); I(0x7b, 10, 5, 16 * *pairs - FP, 0); ++*pairs; }
static void code(int copy) {
    int pairs = 0; n_insn = 0;
    I(0x7b, 10, 3, UNITS - FP, 0);
    I(0x7a, 10, 0, RESULT - FP, 0);
    const int n = (int)rnd(14);
    for (int i = 0; i < n; i++) {
        const uint64_t what = rnd(copy ? 12 : 9);
        if (what < 2) I(0x7a, 10, 0, -(int64_t)(8 + rnd(3000) * 8), 5);                     /* the stack, through r10 */
        else if (what == 2) { static const uint8_t op[4] = { 0x72, 0x6a, 0x62, 0x7a }; I(op[rnd(4)], 10, 0, -(int64_t)(8 + rnd(24000)), -1); }
        else if (what == 3) { lddw(5, STACK_VA + 8192 + (rnd(4) ? rnd(24000) : rnd(STACK - 8200))); I(0x7a, 5, 0, 0, 3); }     /* and not */
        else if (what == 4) { lddw(5, HEAP_VA + rnd(HEAP - 8)); I(0x7a, 5, 0, 0, 4); }
        else if (what < 7) {                                                                /* the accounts */
            if (!copy && pairs == JOURNAL) continue;
            lddw(5, account_word(8));
            if (!copy) journal(&pairs);
            I(0x7a, 5, 0, 0, (int64_t)rnd(1U << 30));
        } else if (what < 9) {                                                              /* system calls that write what they are known to write */
            const uint64_t len = rnd(3) ? rnd(200) : rnd(2000);
            const uint32_t id = rnd(3) == 0 ? LOG : rnd(2) ? MEMSET : CLOCK;
            uint64_t a = id == LOG ? HEAP_VA : anywhere(id == CLOCK ? 40 : len + 1);
            if (!copy && a >> 32 == 4) a = HEAP_VA + 100;                                   /* a journal has words */
            lddw(1, a); I(0xb7, 2, 0, 0, 0x33); I(0xb7, 3, 0, 0, (int64_t)len); I(0x85, 0, 0, 0, (int32_t)id);
        } else if (what == 9) { lddw(1, anywhere(16)); for (int r = 2; r < 6; r++) I(0xb7, r, 0, 0, 0); I(0x85, 0, 0, 0, OTHER); }
        else { lddw(1, HEAP_VA + rnd(1000)); I(0x85, 0, 0, 0, (int32_t)INVOKE); }
    }
    if (rnd(6) == 0 && pairs < JOURNAL) {                          /* a store to where nothing may be stored: just behind a region or a part, or the read-only data */
        uint64_t a = n_table && rnd(3) ? table_first[rnd(n_table)].vm_addr - 4 + (rnd(2) ? 0 : table_first[rnd(n_table)].len) : rnd(2) ? INPUT_VA + input_len - 4 : 1ULL << 32;
        lddw(5, a);                             /* it may be allowed after all: the plain run says so */
        if (!copy) journal(&pairs);
        I(0x7a, 5, 0, 0, 6);
    }
    I(0xb7, 0, 0, 0, rnd(2) ? 1 : 0);
    I(0x95, 0, 0, 0, 0);
}

int main(int argc, char **argv) {
    const long cases = argc > 1 ? atol(argv[1]) : 3000; const uint64_t s0 = argc > 2 ? strtoull(argv[2], NULL, 0) : 1; long hits = 0, misses = 0, calls = 0, wrong = 0, taken_back = 0, copies = 0, farther = 0, limited = 0;
    static uint8_t now[INPUT_MOST];
    { TrjittHostProgram *p = NULL; static const uint8_t leave[16] = { 0xb7, 0, 0, 0, 0, 0, 0, 0, 0x95 }; assert(trjitt_host_compile(leave, 16, 0, 0, &p) == 0); trjitt_host_free(p); }   /* the library starts Lean */
    for (long i = 0; i < cases; i++) {
        seed = mixed(s0 * 1000003ULL + (uint64_t)i) | 1ULL; for (int q = 0; q < 8; q++) (void)rnd(2);
        accounts();
        const int copy = (int)rnd(2); code(copy); grows = copy && rnd(6) == 0;
        TrjittKind *k = calloc(1, sizeof *k);
        k->ret = RESULT; k->units = UNITS; k->jnl = STACK_VA; k->jnl_end = STACK_VA + 16 * JOURNAL; k->fp = STACK_VA + FP; k->copy = copy; k->n_own = 1; k->own[0] = 0; k->own[1] = UNITS + 16;
        k->ro = calloc(1, 1); k->ro_at = 1ULL << 32;
        const uint64_t lay[7] = { k->fp, STACK_VA + UNITS, STACK_VA + RESULT, STACK_VA, JOURNAL, STACK_VA, UNITS + 16 };
        lean_object *dirty = trjitt_kind_dirty_of(bytes_of(text, 8U * (size_t)n_insn), bytes_of(lay, sizeof lay));
        assert(lean_sarray_size(dirty) == 16U + sizeof k->lines);
        limited += ((const uint64_t *)(const void *)lean_sarray_cptr(dirty))[0] == 0U;
        assert(kind_code(k, text, 8ULL * (uint64_t)n_insn, 0, undo_text, sizeof undo_text, lean_sarray_cptr(dirty)) == 0);
        lean_dec_ref(dirty);
        TrjittNativeCtx c;
        const uint64_t leave = rnd(2) ? TRJITT_HOST_ANSWER_MEM : 5ULL;
        ready(&c, 0ULL); wrong_view = faults = inner_calls = 0; c.regs[3] = 100000; c.regs[10] = k->fp;
        (void)trjitt_host_exec(k->code, &c);
        const int hit = c.exit_code == TRJITT_HOST_EXIT_OK && c.regs[0] == 1 && !(grows && inner_calls);
        const int64_t units = 100000 - charged;
        by_itself += wrong_view; gather(wanted);
        for (int run = 0; run < 4; run++) {                             /* the limits may have risen in the first; the last takes the journal back with the proved program */
            ready(&c, leave); wrong_view = faults = told = inner_calls = 0;
            const uint32_t flags = run == 3 ? TRJITT_KIND_UNDO_IMAGE : 0U; const uint64_t stack_to = k->reach[0], heap_to = k->reach[1];
            const int got = trjitt_kind_exec_with(k, &c, flags); gather(now);
            int ok = wrong_view == 0 && c.syscall_trampoline == host && c.ext_regions_count == n_table && c.ext_regions_ptr == (n_table ? table : NULL) && c.input_wlen == one_piece && c.stack_wlen == STACK && c.heap_wlen == HEAP;
            const int lost = grows && inner_calls;                      /* a new length has to end in a miss */
            const int raised = k->reach[0] != stack_to || k->reach[1] != heap_to;
            farther += raised; calls += inner_calls;
            if (got == 1) { hits++; ok = ok && hit && !lost && c.cu == units && !memcmp(now, wanted, input_len); }
            else {
                misses++; taken_back += memcmp(first, wanted, input_len) != 0; copies += faults;
                ok = ok && (got == 0 || got == 2) && (got == 2) == (inner_calls != 0) && !memcmp(now, first, input_len) && kind_all_zero(stack, STACK) && kind_all_zero(heap, HEAP) && c.cu == 100000 && c.halt_pc == leave && c.regs[1] == INPUT_VA && c.regs[3] == 0 && c.regs[10] == STACK_VA + 4096;
                /* a hit may be lost when a limit rises, if the host had to know of the run */
                ok = ok && (!hit || lost || (raised && told));
            }
            if (!ok) { wrong++; if (wrong < 12) printf("case %ld run %d: got %d, units %lld for %lld, plain hit %d, copy %d, regions %d, accounts %s, view %d, calls %d, grows %d\n", i, run, got, (long long)c.cu, (long long)units, hit, copy, n_table != 0, memcmp(now, got == 1 ? wanted : first, input_len) ? "differ" : "same", wrong_view, inner_calls, grows); }
        }
        trjitt_kind_free(k);
    }
    printf("%ld cases: %ld hits, %ld misses (%ld with changed accounts, %ld copies made by the host), %ld calls into other programs, %ld raised limits, host's view wrong in plain runs %d; WRONG %ld\n", cases, hits, misses, taken_back, copies, calls, farther, by_itself, wrong);
    if (limited != cases) printf("%ld cases without limits\n", cases - limited);
    return limited != cases || wrong != 0 || by_itself != 0 || hits == 0 || misses == 0;
}
