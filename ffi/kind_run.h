// SPDX-License-Identifier: Apache-2.0
/* Kinds of runs (`include/trjitt_kind.h`).
 *
 * Trusted here: the image runs on the memory the program would have, with a zeroed stack and heap; a system call sees the program's units, which are in a
 * word of the stack (`metered`, `Trjitt/Decompile/KindCode.lean`); after anything but a hit the undo image runs on the same memory; the results
 * are read from their words. What the two images do is proved: `kept_kind_sound` (`Trjitt/Decompile/KindKept.lean`). */
#define TRJITT_KIND_STACK_AT 0x200000000ULL
#define TRJITT_KIND_STACK_LEN 262144ULL
#define TRJITT_KIND_UNITS (1LL << 32)   /* more than any run takes, and few enough for the theorem: (2^32 + 2) * fuel < 2^62 */

struct TrjittKind {
    TrjittHostProgram *code, *undo;
    uint64_t ret, units;                /* offsets on the stack */
    uint64_t jnl, jnl_end;              /* addresses */
    uint64_t stats[6];
    uint8_t *ro;                        /* the program's read-only data, relocated */
    uint64_t ro_len, ro_at;
};

typedef struct { trjitt_host_syscall_cb_t host; uint64_t units; } TrjittKindRun;
static _Thread_local TrjittKindRun trjitt_kind_now;

static int64_t trjitt_kind_syscall(TrjittNativeCtx *c) {
    const trjitt_host_syscall_cb_t host = trjitt_kind_now.host;
    if (c->fault_kind != TRJITT_FAULT_NONE) return host(c);   /* a store to a copy-on-write region */
    uint8_t *word = c->stack_ptr + trjitt_kind_now.units;
    const int64_t own = c->cu;
    int64_t cu;
    memcpy(&cu, word, 8U);
    if (cu < 0) { c->exit_code = TRJITT_HOST_EXIT_SYSCALL_ABORT; return 0; }
    c->cu = cu;
    const int64_t rc = host(c);
    cu = c->cu;
    memcpy(word, &cu, 8U);
    c->cu = own;
    return rc;
}

TRJITT_KIND_API int trjitt_kind_exec(const TrjittKind *k, TrjittNativeCtx *c) {
    if (!k || !c || c->cu < 0 || c->stack_ptr != c->stack_wptr || c->stack_len < TRJITT_KIND_STACK_LEN || c->stack_wlen < TRJITT_KIND_STACK_LEN ||
        !c->syscall_trampoline || (c->ext_regions_count == 0ULL && c->ext_regions_ptr != NULL)) return 0;
    uint64_t regs[11];
    memcpy(regs, c->regs, sizeof(regs));
    const int64_t cu = c->cu;
    const int lend = c->rodata_ptr == NULL;
    const uint64_t ro_len = c->rodata_len, ro_at = c->rodata_vaddr;
    if (lend) { c->rodata_ptr = k->ro; c->rodata_len = k->ro_len; c->rodata_vaddr = k->ro_at; }
    const TrjittKindRun outer = trjitt_kind_now;
    const trjitt_host_syscall_cb_t host = c->syscall_trampoline;
    trjitt_kind_now = (TrjittKindRun){ .host = host, .units = k->units };
    c->syscall_trampoline = trjitt_kind_syscall;
    c->regs[3] = (uint64_t)cu;
    c->regs[10] = TRJITT_KIND_STACK_AT + 4096ULL;
    c->cu = TRJITT_KIND_UNITS;
    const int64_t rc = trjitt_host_exec(k->code, c);
    trjitt_kind_now = outer;
    c->syscall_trampoline = host;
    if (rc == 0 && c->exit_code == TRJITT_HOST_EXIT_OK && c->regs[0] == 1ULL) {
        memcpy(&c->regs[0], c->stack_ptr + k->ret, 8U);
        memcpy(&c->cu, c->stack_ptr + k->units, 8U);
        if (lend) { c->rodata_ptr = NULL; c->rodata_len = ro_len; c->rodata_vaddr = ro_at; }
        return 1;
    }
    c->regs[1] = k->jnl_end;
    c->regs[2] = k->jnl;
    c->regs[10] = TRJITT_KIND_STACK_AT + 4096ULL;
    c->cu = TRJITT_KIND_UNITS;
    c->exit_code = 0U;
    c->fault_kind = TRJITT_FAULT_NONE;
    const int undone = trjitt_host_exec(k->undo, c) == 0 && c->exit_code == TRJITT_HOST_EXIT_OK && c->regs[0] == 1ULL;
    memset(c->stack_wptr, 0, (size_t)c->stack_wlen);
    if (c->heap_wlen) memset(c->heap_wptr, 0, (size_t)c->heap_wlen);
    if (lend) { c->rodata_ptr = NULL; c->rodata_len = ro_len; c->rodata_vaddr = ro_at; }
    memcpy(c->regs, regs, sizeof(regs));
    c->cu = cu;
    c->exit_code = 0U;
    c->fault_kind = TRJITT_FAULT_NONE;
    c->fault_vaddr = 0ULL;
    c->fault_len = 0U;
    return undone ? 0 : -1;
}

TRJITT_KIND_API void trjitt_kind_free(TrjittKind *k) {
    if (!k) return;
    trjitt_host_free(k->code);
    trjitt_host_free(k->undo);
    free(k->ro);
    free(k);
}

TRJITT_KIND_API void trjitt_kind_stats(const TrjittKind *k, uint64_t out[6]) { if (k && out) memcpy(out, k->stats, sizeof(k->stats)); }

extern lean_object *trjitt_cabi_keep_kind(lean_obj_arg elf, lean_obj_arg job);
extern lean_object *trjitt_cabi_undo_text(lean_obj_arg unit);

TRJITT_KIND_API int64_t trjitt_kind_build(
    const uint8_t *elf, uint64_t elf_len, const uint64_t *job, uint64_t n_job, TrjittKind **out, char *why, uint64_t n_why
) {
    if (!elf || !job || !out || n_job > (SIZE_MAX >> 4)) return -1;
    *out = NULL;
    if (why && n_why) why[0] = '\0';
    if (!cabi_ensure_lean_thread()) return -10;
    lean_object *r = trjitt_cabi_keep_kind(trjitt_mk_lean_byte_array(elf, (size_t)elf_len), trjitt_mk_lean_byte_array((const uint8_t *)job, (size_t)n_job * 8U));
    const uint8_t *p = lean_sarray_cptr(r);
    const uint64_t bytes = (uint64_t)lean_sarray_size(r);
    /* 1; version; the result's word, the units' word; the journal and its pairs; runs, steps, nodes, operations; the size of the text; the address
     * and the size of the read-only data; the text; the data */
    uint64_t h[13] = {0};
    memcpy(h, p, (size_t)(bytes < sizeof(h) ? bytes : sizeof(h)));
    if (h[0] != 1ULL) {
        if (why && n_why && bytes > 8ULL) {
            const uint64_t n = bytes - 8ULL < n_why - 1ULL ? bytes - 8ULL : n_why - 1ULL;
            memcpy(why, p + 8, (size_t)n);
            why[n] = '\0';
        }
        lean_dec_ref(r);
        return 1;
    }
    TrjittKind *k = calloc(1U, sizeof(*k));
    lean_object *u = trjitt_cabi_undo_text(lean_box(0));
    int64_t rc = k ? 0 : -10;
    if (k) {
        k->ret = h[2] - TRJITT_KIND_STACK_AT;
        k->units = h[3] - TRJITT_KIND_STACK_AT;
        k->jnl = h[4];
        k->jnl_end = h[4] + 16ULL * h[5];
        memcpy(k->stats, h + 6, 4U * 8U);
        k->stats[4] = h[10] / 8ULL;
        k->ro_at = h[11];
        k->ro_len = h[12];
        k->ro = malloc((size_t)h[12] + 1U);
        if (k->ro) memcpy(k->ro, p + sizeof(h) + h[10], (size_t)h[12]);
        /* the memory layout of the program's version: read-only data at 0 from version 3 on */
        const TrjittHostConfig code_cfg = { .text_vaddr = h[1] == 3ULL ? 0ULL : 0x100000000ULL, .max_call_depth = 64U };
        const TrjittHostConfig undo_cfg = { .text_vaddr = 0x100000000ULL, .max_call_depth = 64U };
        if (!k->ro || trjitt_host_compile_with_config(p + sizeof(h), h[10], 0ULL, (uint32_t)h[1], &code_cfg, &k->code) != 0 ||
            trjitt_host_compile_with_config(lean_sarray_cptr(u), (uint64_t)lean_sarray_size(u), 0ULL, 0U, &undo_cfg, &k->undo) != 0) rc = -10;
        else k->stats[5] = trjitt_host_code_len(k->code);
    }
    lean_dec(u);
    lean_dec_ref(r);
    if (rc != 0) { trjitt_kind_free(k); return rc; }
    *out = k;
    return 0;
}
