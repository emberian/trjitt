// SPDX-License-Identifier: Apache-2.0
/* What Agave answers where a program's units, calls or text end: tests/fixtures/agave-edges, instruction fixtures whose effects
 * Agave 4.5.1 computed (generator beside them). Every program runs in each mode and in the Lean semantics, and what a validator
 * would tell of the end (the error code, the units left, the units a failure drained) is compared with Agave's.
 *
 *   agave_edges [DIRECTORY] */
#include "trjitt_host.h"
#include "elf_image.h"
#include <dirent.h>
#include <inttypes.h>

enum { FIXTURES = 67, PROGRAM_FAILED = 41, UNITS_EXCEEDED = 38, LOG_64 = 0x5c2a3178 };

/* Where trjitt is known to differ: a v3 call into the second slot of an lddw. Agave enters the frame and fails one instruction later.
 * A fixture that agrees has to leave this list. */
static const char *const OPEN[] = {"edge_call-into-constant_v3_3.fix", "edge_call-into-constant_v3_1000.fix"};
static int is_open(const char *name) {
    for (size_t i = 0; i < sizeof OPEN / sizeof OPEN[0]; i++) if (!strcmp(name, OPEN[i])) return 1;
    return 0;
}

typedef struct { const uint8_t *p, *end; } Msg;
typedef struct { uint32_t id; uint64_t num; Msg sub; } Field;

static uint64_t varint(Msg *m) {
    uint64_t v = 0;
    for (unsigned s = 0; m->p < m->end && s < 64U; s += 7U) { const uint8_t b = *m->p++; v |= (uint64_t)(b & 127U) << s; if (b < 128U) break; }
    return v;
}
static int next(Msg *m, Field *f) {
    if (m->p >= m->end) return 0;
    const uint64_t key = varint(m);
    memset(f, 0, sizeof *f); f->id = (uint32_t)(key >> 3);
    switch (key & 7U) {
    case 0: f->num = varint(m); return 1;
    case 1: if (m->end - m->p < 8) break; f->num = rd_u64(m->p); m->p += 8; return 1;
    case 2: { const uint64_t n = varint(m); if (n > (uint64_t)(m->end - m->p)) break; f->sub = (Msg){m->p, m->p + n}; m->p += n; return 1; }
    }
    fprintf(stderr, "not a fixture\n"); exit(1);
}

/* sol_log_64_ is the only call these programs make that exists. */
static int64_t host(TrjittNativeCtx *c) {
    if (c->syscall_id != LOG_64) { c->exit_code = TRJITT_HOST_EXIT_INVALID_CALL; return 1; }
    if (c->cu < 100) { c->cu = 0; c->exit_code = TRJITT_HOST_EXIT_SYSCALL_ABORT; return 1; }
    c->cu -= 100; c->regs[0] = 0;
    return 0;
}

/* An entry or a call that leads into the second slot of an lddw: the only texts here without an image. Their host runs them itself. */
static int leads_into_constant(const LoadedProgram *p) {
    const uint64_t n = p->text_len / 8U;
    uint8_t *second = xcalloc(n + 1U); int found = 0;
    for (uint64_t i = 0; i < n; i++) if (p->text[8U * i] == 0x18U) second[++i] = 1U;
    for (uint64_t i = 0; i < n; i++) {
        const uint8_t *w = p->text + 8U * i;
        const uint64_t to = i + 1U + (uint64_t)(int64_t)(int32_t)rd_u32(w + 4);
        found |= !second[i] && w[0] == 0x85U && w[1] >> 4 == 1U && to < n && second[to];
    }
    found |= second[p->entry_pc];
    free(second);
    return found;
}

int main(int argc, char **argv) {
    static const struct { const char *name; uint32_t flags; } modes[] = {
        {"full", 0U}, {"quick", TRJITT_HOST_FLAG_QUICK},
#if defined(__x86_64__)
        {"lazy", TRJITT_HOST_FLAG_LAZY}, {"compact", TRJITT_HOST_FLAG_COMPACT},
#endif
        {"the Lean semantics", TRJITT_HOST_FLAG_EXEC_SEMANTICS}};
    const char *dir = argc > 1 ? argv[1] : "tests/fixtures/agave-edges";
    DIR *d = opendir(dir);
    if (!d) { fprintf(stderr, "FAIL: no directory %s\n", dir); return 1; }
    static uint8_t stack[64 * 4096], heap[32768], input[64];
    unsigned files = 0, runs = 0, refused = 0, open = 0, bad = 0, seen[3] = {0};
    for (struct dirent *e; (e = readdir(d));) {
        const char *dot = strrchr(e->d_name, '.');
        if (!dot || strcmp(dot, ".fix")) continue;
        char path[4096]; snprintf(path, sizeof path, "%s/%s", dir, e->d_name);
        uint64_t len = 0; uint8_t *file = read_entire_file(path, &len);
        if (!file) { fprintf(stderr, "FAIL: cannot read %s\n", path); return 1; }
        files++;
        Msg m = {file, file + len}, ctx = {0}, out = {0}, id = {0}, elf = {0}; Field f, a;
        while (next(&m, &f)) { if (f.id == 2U) ctx = f.sub; if (f.id == 3U) out = f.sub; }
        uint64_t units = 0, result = 0, left = 0, drained = 0;
        for (m = ctx; next(&m, &f);) { if (f.id == 1U) id = f.sub; if (f.id == 6U) units = f.num; }
        for (m = ctx; next(&m, &f);) if (f.id == 3U) {
            Msg acct = f.sub, key = {0}, data = {0};
            while (next(&acct, &a)) { if (a.id == 1U) key = a.sub; if (a.id == 9U) data = a.sub; }
            if (key.end - key.p == 32 && id.end - id.p == 32 && !memcmp(key.p, id.p, 32)) elf = data;
        }
        for (m = out; next(&m, &f);) { if (f.id == 1U) result = f.num; if (f.id == 4U) left = f.num; if (f.id == 7U) drained = f.num; }
        if (elf.end - elf.p < 64) { fprintf(stderr, "FAIL: %s has no program\n", e->d_name); return 1; }
        seen[result == 0U ? 0 : result == UNITS_EXCEEDED ? 1 : 2]++;

        LoadedProgram p; memset(&p, 0, sizeof p);
        const char *why = load_program(elf.p, (uint64_t)(elf.end - elf.p), &p);
        if (why) { fprintf(stderr, "FAIL: %s: %s\n", e->d_name, why); return 1; }
        for (size_t k = 0; k < sizeof modes / sizeof modes[0]; k++) {
            const TrjittHostConfig cfg = {.text_vaddr = p.text_vaddr, .max_call_depth = 64U, .stack_frame_size = 4096U, .flags = modes[k].flags};
            TrjittHostProgram *prog = NULL;
            const int64_t rc = trjitt_host_compile_with_config(p.text, p.text_len, p.entry_pc, p.sbpf_ver, &cfg, &prog);
            if (rc != 0) {
                refused++;
                if (!leads_into_constant(&p)) { bad++; fprintf(stderr, "%s, %s: refused with %" PRId64 "\n", e->d_name, modes[k].name, rc); }
                continue;
            }
            memset(stack, 0, sizeof stack); memset(heap, 0, sizeof heap); memset(input, 0, sizeof input);
            TrjittNativeCtx c; memset(&c, 0, sizeof c);
            c.regs[1] = 0x400000000ULL; c.regs[10] = 0x200001000ULL; c.cu = (int64_t)units; c.syscall_trampoline = host;
            c.rodata_ptr = p.rodata; c.rodata_len = p.rodata_len; c.rodata_vaddr = p.rodata_vaddr;
            c.stack_ptr = c.stack_wptr = stack; c.stack_len = c.stack_wlen = sizeof stack;
            c.heap_ptr = c.heap_wptr = heap; c.heap_len = c.heap_wlen = sizeof heap;
            c.input_ptr = c.input_wptr = input; c.input_len = c.input_wlen = sizeof input;
            const int64_t end = trjitt_host_exec(prog, &c);
            runs++;
            /* As solana-program-runtime ends an invocation: a failed system call keeps its error and the units, any other failure takes them all. */
            uint64_t got = 0U, got_left = (uint64_t)c.cu, got_drained = 0U;
            if (end == TRJITT_HOST_EXIT_SYSCALL_ABORT) got = UNITS_EXCEEDED;
            else if (end != TRJITT_HOST_EXIT_OK || c.regs[0] != 0U) { got = PROGRAM_FAILED; got_drained = got_left; got_left = 0U; }
            const int differs = end < 0 || got != result || got_left != left || got_drained != drained;
            open += (unsigned)(differs && is_open(e->d_name));
            if (!differs && is_open(e->d_name)) { bad++; fprintf(stderr, "%s, %s: agrees now, take it off the list\n", e->d_name, modes[k].name); }
            if (differs && !is_open(e->d_name)) {
                bad++;
                fprintf(stderr, "%s, %s: exit %" PRId64 ", so error %" PRIu64 "/%" PRIu64 ", left %" PRIu64 "/%" PRIu64 ", drained %" PRIu64 "/%" PRIu64 " (here/Agave)\n",
                        e->d_name, modes[k].name, end, got, result, got_left, left, got_drained, drained);
            }
            trjitt_host_free(prog);
        }
        free_program(&p); free(file);
    }
    closedir(d);
    printf("agave edges: %u fixtures (%u succeed, %u stop in an unpaid call, %u fail otherwise), %u runs, %u texts without an image, %u known differences, %u wrong\n",
           files, seen[0], seen[1], seen[2], runs, refused, open, bad);
    if (files != FIXTURES) { fprintf(stderr, "FAIL: %u fixtures, not %u\n", files, (unsigned)FIXTURES); return 1; }
    return bad || !seen[0] || !seen[1] || !seen[2] || !refused;
}
