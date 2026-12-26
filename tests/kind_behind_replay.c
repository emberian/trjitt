// SPDX-License-Identifier: Apache-2.0
/* kind_behind_replay: code for what comes behind a loop (`include/trjitt_kind_behind.h`), made from some runs of mainnet programs, on the other runs.
 *   kind_behind_replay ELF_DIR RUN_FILE...
 * Runs are of one kind if they have the program and the first eight bytes of the instruction in common; each kind learns from its first three that end well. Every run is compared with the program's own image: the end,
 * the result, the units, the return data, the input region, and the accounts that called programs left; where the program goes on by itself after the cut, the stack and the heap too. Then a bit of the input is changed, 40 times for each run.
 * KIND_CALLS and KIND_REGIONS as in `kind_run_replay`. Times are the least of 30 calls for each run, then the mean. */
#include "kind_host.h"
#include "trjitt_kind_behind.h"
#include <time.h>

enum { LEARN = 3 };
static double now(void) { struct timespec t; clock_gettime(CLOCK_MONOTONIC, &t); return (double)t.tv_sec * 1e9 + (double)t.tv_nsec; }

/* What called programs did in the bank is taken back with the bank; the caller's memory the library puts back itself, but for what `kind_run_replay` calls the host's own. */
typedef struct { Acct a[ACCTS]; uint8_t *data[ACCTS]; int dirty; uint8_t ret[1024], ret_pid[32]; uint64_t ret_n; } Bank;
static void *mark(TrjittNativeCtx *c) {
    (void)c; Bank *b = calloc(1U, sizeof(*b)); if (!b) return NULL;
    b->dirty = vm.dirty; b->ret_n = vm.ret_n; memcpy(b->ret, vm.ret, 1024U); memcpy(b->ret_pid, vm.ret_pid, 32U);
    for (int i = 0; i < vm.run->na; i++) { b->a[i] = vm.held[i].a; b->data[i] = malloc(b->a[i].len + 1U); if (b->a[i].len) memcpy(b->data[i], b->a[i].data, b->a[i].len); }
    return b;
}
static void rollback(TrjittNativeCtx *c, void *m) {
    (void)c; Bank *b = m; if (!b) return;
    for (int i = 0; i < vm.run->na; i++) {
        if (b->a[i].data != vm.run->acct[i].data) { const Acct k = b->a[i]; held_data(i, b->data[i], k.len); uint8_t *d = vm.held[i].a.data; vm.held[i].a = k; vm.held[i].a.data = d; } else vm.held[i].a = b->a[i];
        free(b->data[i]);
    }
    vm.dirty = 1; vm.ret_n = b->ret_n; memcpy(vm.ret, b->ret, 1024U); memcpy(vm.ret_pid, b->ret_pid, 32U); free(b);
}
static const TrjittBehindHost HOST = { mark, rollback };

static TrjittBehind *learn(const LeanSvmCompiledProgram *prog, const Run *const *rs, int n, const uint8_t *elf, uint64_t elf_len, char *why) {
    Notes j = {0}; TrjittNativeCtx c;
    wr(wr(wr(wr(wr(note_room(&j, 40U), 2U), STACK), rs[0]->heap), 2U), (uint64_t)n);
    uint8_t *p = note_room(&j, 64U); memcpy(p, RENT_ID, 32U); wr(p + 32, 17U); memcpy(p + 40, rs[0]->rent, 17U);
    p = note_room(&j, 80U); memcpy(p, CLOCK_ID, 32U); wr(p + 32, 40U);
    for (int i = 0; i < n; i++) {
        ready(&c, rs[i], rs[i]->in);
        wr(wr(wr(wr(note_room(&j, 32U), rs[i]->r2), rs[i]->units), c.ext_regions_count), c.input_len);
        memcpy(note_room(&j, (c.input_len + 7U) & ~7ULL), c.input_ptr, c.input_len);
        for (uint64_t q = 0; q < c.ext_regions_count; q++) { const TrjittExtRegion *e = &c.ext_regions_ptr[q];
            wr(wr(wr(note_room(&j, 24U), e->vm_addr), e->len), e->flags != 0U); memcpy(note_room(&j, (e->len + 7U) & ~7ULL), e->host_ptr, e->len); }
        const uint64_t at_ = j.n; (void)note_room(&j, 8U); j.calls = 0U;
        vm.notes = &j; if (with_calls) (void)trjitt_host_exec_program((const struct LeanSvmCompiledProgram *)prog, &c); vm.notes = NULL;
        wr(j.b + at_, j.calls);
    }
    TrjittBehind *b = NULL; const int64_t rc = trjitt_behind_build(elf, elf_len, (const uint64_t *)(void *)j.b, j.n / 8U, 0U, 0U, &b, why, 200U);
    if (rc != 0 && rc != 1) snprintf(why, 200U, "status %lld", (long long)rc);
    free(j.b); return b;
}
static int ends_well(const LeanSvmCompiledProgram *prog, const Run *r) { TrjittNativeCtx c; ready(&c, r, r->in); return trjitt_host_exec_program((const struct LeanSvmCompiledProgram *)prog, &c) == 0 && c.exit_code == TRJITT_HOST_EXIT_OK; }

/* 1: in the code; 0: the program by itself; -1: wrong. */
static int once(const TrjittBehind *b, const LeanSvmCompiledProgram *prog, const Run *r, const uint8_t *in, int loud) {
    TrjittNativeCtx c, d; static uint8_t *mine; static uint64_t mine_len; static uint8_t st[STACK], hp[HEAP_MOST];
    if (mine_len < r->n) { free(mine); mine_len = r->n; mine = malloc(mine_len); }
    ready(&c, r, in); const int got = trjitt_behind_exec(b, &c, 0U, with_calls ? &HOST : NULL); regions_close(&c);
    memcpy(mine, buf, r->n); memcpy(st, stack, STACK); memcpy(hp, heap, c.heap_len); const uint64_t left = bank_hash();
    ready(&d, r, in); (void)trjitt_host_exec_program((const struct LeanSvmCompiledProgram *)prog, &d); regions_close(&d);
    const int ok = d.exit_code == TRJITT_HOST_EXIT_OK;
    int same = got >= 0 && c.exit_code == d.exit_code && c.cu == d.cu && (!ok || c.regs[0] == d.regs[0]) && bank_hash() == left && !memcmp(mine, buf, r->n);
    if (got == 0) same = same && !memcmp(st, stack, STACK) && !memcmp(hp, heap, d.heap_len) && c.halt_pc == d.halt_pc;
    if (!same && loud) printf("  wrong: did %d; exit %u and %u at %llu and %llu; r0 %llu and %llu; units %lld and %lld; input %d, bank %d\n", got, c.exit_code, d.exit_code, (unsigned long long)c.halt_pc, (unsigned long long)d.halt_pc,
        (unsigned long long)c.regs[0], (unsigned long long)d.regs[0], (long long)c.cu, (long long)d.cu, !memcmp(mine, buf, r->n), bank_hash() == left);
    return same ? got : -1;
}

int main(int argc, char **argv) {
    if (argc < 3) { fprintf(stderr, "kind_behind_replay ELF_DIR RUN_FILE...\n"); return 2; }
    elf_dir = argv[1]; with_calls = getenv("KIND_CALLS") != NULL; with_regions = getenv("KIND_REGIONS") != NULL; setvbuf(stdout, NULL, _IOLBF, 0U);
    Run *R = calloc((size_t)argc, sizeof(Run)); int nr = 0, kinds = 0, built = 0; long wrong = 0, hits = 0, runs = 0, changed = 0; double prog_ns = 0, code_ns = 0;
    for (int i = 2; i < argc; i++) if (load(&R[nr], argv[i])) nr++;
    for (int i = 0; i < nr; i++) {
        if (R[i].kind >= 0) continue;
        static const Run *m[4096]; int n = 0;
        for (int j = i; j < nr && n < 4096; j++) if (R[j].kind < 0 && !memcmp(R[j].pid, R[i].pid, 32U) && !memcmp(R[j].tag, R[i].tag, 8U)) { R[j].kind = i; m[n++] = &R[j]; }
        if (n <= LEARN) continue;
        char path[4200], hex[65], why[200] = ""; for (int j = 0; j < 32; j++) snprintf(hex + 2 * j, 3U, "%02x", R[i].pid[j]);
        snprintf(path, sizeof(path), "%s/%s", argv[1], hex);
        uint64_t z; uint8_t *elf = slurp(path, &z); LeanSvmCompiledProgram *prog = NULL;
        if (!elf || lean_svm_jit_compile_program(elf, z, &prog) != 0) { free(elf); continue; }
        int w = 0; for (int j = 0; j < n; j++) if (ends_well(prog, m[j])) m[w++] = m[j];
        if ((n = w) > LEARN) {
            kinds++; const double t0 = now(); TrjittBehind *b = learn(prog, m, LEARN, elf, z, why);
            if (!b) printf("%.8s %02x%02x runs %d: %s\n", hex, R[i].tag[0], R[i].tag[1], n, why);
            else {
                built++; const double ms = (now() - t0) / 1e6; long h = 0, bad = 0; double a = 0, c_ = 0; TrjittNativeCtx c;
                for (int j = LEARN; j < n; j++) {
                    int got = once(b, prog, m[j], m[j]->in, 1); if (got == 0) got = once(b, prog, m[j], m[j]->in, 1);
                    runs++; bad += got < 0; h += got == 1;
                    if (got == 1) { double x = 1e18, y = 1e18; for (int q = 0; q < 30; q++) { double t; ready(&c, m[j], m[j]->in); t = now(); (void)trjitt_host_exec_program((const struct LeanSvmCompiledProgram *)prog, &c); t = now() - t; if (t < x) x = t;
                        ready(&c, m[j], m[j]->in); t = now(); (void)trjitt_behind_exec(b, &c, 0U, with_calls ? &HOST : NULL); t = now() - t; if (t < y) y = t; } a += x; c_ += y; }
                    uint8_t *in = malloc(m[j]->n);
                    for (int q = 0; q < 40; q++) { memcpy(in, m[j]->in, m[j]->n); in[(uint64_t)rand() * 7919U % m[j]->n] ^= (uint8_t)(1U << (rand() % 8)); bad += once(b, prog, m[j], in, 1) < 0; changed++; }
                    free(in);
                }
                TrjittBehindStats s; trjitt_behind_stats(b, &s);
                printf("%.8s %02x%02x runs %d: cut at %llu/%llu, %llu before and %llu behind; %llu operations, %llu instructions, %llu bytes, %llu+%llu compared, %.0f ms; hits %ld of %d, WRONG %ld; %.0f -> %.0f ns\n", hex, R[i].tag[0], R[i].tag[1], n,
                    (unsigned long long)s.head_pc, (unsigned long long)s.behind_pc, (unsigned long long)(s.steps_before / s.runs), (unsigned long long)(s.steps_behind / s.runs), (unsigned long long)s.ops, (unsigned long long)s.code_insns,
                    (unsigned long long)s.code_bytes, (unsigned long long)s.pins, (unsigned long long)s.words, ms, h, n - LEARN, bad, h ? a / (double)h : 0., h ? c_ / (double)h : 0.);
                hits += h; wrong += bad; prog_ns += a; code_ns += c_; trjitt_behind_free(b);
            }
        }
        lean_svm_jit_free_program(prog); free(elf);
    }
    printf("behind a loop: %d of %d kinds; %ld of %ld runs end in the code, WRONG %ld; %ld runs on changed input; %.0f -> %.0f us\n", built, kinds, hits, runs, wrong, changed, prog_ns / 1e3, code_ns / 1e3);
    return wrong != 0;
}
