// SPDX-License-Identifier: Apache-2.0
/* Code for what comes behind a loop (`include/trjitt_kind_behind.h`). Included behind `kind_run.h`.
 *
 * Trusted here, besides what `kind_run.h` names: the image that stops calls back with all of the program's registers and units, one of them paid for the call; the comparison at the cut is `Midway.holds`
 * (`Trjitt/Decompile/KindSound.lean`), and the code's own words are zero there (`CodeBegins.zero`); and what the code can write of the stack and the heap is kept before it does (`KindOwn`): the stack and the heap
 * are the program's there, and it goes on with them after a miss. */

#define TRJITT_BEHIND_STOP 0x504F5453U                  /* `STOP`, `Trjitt/Decompile/KindBehind.lean` */
#define TRJITT_BEHIND_ROOT 0x200001000ULL               /* what r10 holds while no caller waits */

typedef struct { uint64_t at, len; } KindSpan;
static const uint8_t kind_zeros[TRJITT_KIND_OWN_BYTES];

struct TrjittBehind {
    TrjittHostProgram *before, *rest;                   /* the program with the call at the cut; the program entered there */
    TrjittKind *kind;
    KindSpan *spans, own[TRJITT_KIND_OWN_MAX + 1U];     /* lines of the stack that the code names (`Dirty.lines`), as stretches, without its own words; and those, with the journal */
    uint32_t n_spans, n_own;
    uint64_t head, at, spare, pins[11], pinned[11], n_words, *words;    /* of a word: its address, its width, its value */
    uint64_t steps_before, steps_behind, runs;
    uint64_t hits, misses, refused, early;
};

typedef struct { trjitt_host_syscall_cb_t host; int stopped; uint64_t regs[11]; int64_t cu; } KindStop;
static _Thread_local KindStop *t_kind_stop;

static int64_t kind_stop_syscall(TrjittNativeCtx *c) {
    KindStop *s = t_kind_stop;                          /* a call may run other programs on this thread */
    if (c->fault_kind != TRJITT_FAULT_NONE || c->syscall_id != TRJITT_BEHIND_STOP) {
        if (s->host) return s->host(c);
        if (c->fault_kind == TRJITT_FAULT_NONE) c->exit_code = TRJITT_HOST_EXIT_SYSCALL_ABORT;      /* without a callback every system call stops the program */
        return 0;
    }
    s->stopped = 1;
    memcpy(s->regs, c->regs, sizeof(s->regs));
    s->cu = c->cu + 1;                                  /* the call has paid for itself; the program has not been there */
    c->exit_code = TRJITT_HOST_EXIT_SYSCALL_ABORT;
    return 0;
}

/* A word of the stack or the heap, and what the comparison looks at has to be there. */
static int behind_word(const TrjittNativeCtx *c, uint64_t a, uint64_t w, uint64_t *v) {
    const uint64_t at = a & 0xFFFFFFFFULL, len = a >> 32 == 2ULL ? c->stack_len : a >> 32 == 3ULL ? c->heap_len : 0ULL;
    if (at >= len || w > len - at) return 0;
    *v = 0ULL;
    memcpy(v, (a >> 32 == 2ULL ? c->stack_ptr : c->heap_ptr) + at, (size_t)w);
    return 1;
}
/* `Midway.holds`. */
static int behind_holds(const TrjittBehind *b, const TrjittNativeCtx *c, const KindStop *s) {
    for (int r = 0; r < 11; r++) if (b->pinned[r] && s->regs[r] != b->pins[r]) return 0;
    for (uint64_t i = 0, v; i < b->n_words; i++) if (!behind_word(c, b->words[3U * i], b->words[3U * i + 1U], &v) || v != b->words[3U * i + 2U]) return 0;
    return 1;
}

/* What the code may write of the stack and the heap, as it was. */
static int own_keep(KindOwn *o, const TrjittNativeCtx *c, int heap, uint64_t at, uint64_t len) {
    const uint64_t room = heap ? c->heap_wlen : c->stack_wlen;
    if (o->whole[heap] || at >= room) return 1;
    if (len > room - at) len = room - at;
    if (len == 0ULL) return 1;
    if (o->n == TRJITT_KIND_OWN_PARTS) return 0;
    const uint64_t k = kind_room(t_kind_store, len);
    if (k == UINT64_MAX) return 0;
    memcpy(t_kind_store->bytes + k, (heap ? c->heap_wptr : c->stack_wptr) + at, (size_t)len);
    o->part[o->n++] = (KindOwnPart){ .at = at, .len = len, .kept = k, .heap = heap };
    return 1;
}
/* The first copy of a byte is the right one, so they go back in the order of the last first. */
static void own_back(const KindOwn *o, TrjittNativeCtx *c) {
    for (uint32_t i = o->n; i-- > 0U;) memcpy((o->part[i].heap ? c->heap_wptr : c->stack_wptr) + o->part[i].at, t_kind_store->bytes + o->part[i].kept, (size_t)o->part[i].len);
}
/* Before a system call of the code: what it may write, or all of the stack and the heap. 0: the code has to give up in front of the call. `kind_run.h` calls it with the host's lengths in place. */
static int kind_own_call(TrjittNativeCtx *c, KindOwn *o, uint64_t effect) {
    if (!(effect & KIND_QUIET) && !o->told) {
        if (!o->host || !o->host->mark || !o->host->rollback) return 0;
        o->mark = o->host->mark(c);
        o->told = 1;
    }
    if (!(effect & KIND_KNOWN)) {
        if (!own_keep(o, c, 0, 0ULL, c->stack_wlen) || !own_keep(o, c, 1, 0ULL, c->heap_wlen)) return 0;
        o->whole[0] = o->whole[1] = 1;
        return 1;
    }
    for (uint64_t e = effect >> 4; e & 7ULL; e >>= 12) {
        const uint64_t len = (e >> 4) & 255ULL, a = c->regs[e & 7ULL], n = e & 8ULL ? c->regs[len] : len;
        if ((a >> 32 == 2ULL || a >> 32 == 3ULL) && !own_keep(o, c, a >> 32 == 3ULL, a & 0xFFFFFFFFULL, n)) return 0;
    }
    return 1;
}

/* The code from the cut. 1: a hit; 0: all is as it was; -1: it could not be put back. `*started`: the comparison held. */
static int behind_code(const TrjittBehind *b, TrjittNativeCtx *c, const KindStop *s, uint32_t flags, const TrjittBehindHost *host, int *started) {
    const TrjittKind *k = b->kind;
    if (!s->host || s->cu < 0 || c->stack_ptr != c->stack_wptr || c->stack_len < TRJITT_KIND_STACK_LEN || c->stack_wlen < TRJITT_KIND_STACK_LEN || c->heap_ptr != c->heap_wptr || c->heap_wlen != c->heap_len ||
        (c->ext_regions_count == 0ULL && c->ext_regions_ptr != NULL)) return 0;
    for (uint64_t i = 0; i < c->ext_regions_count && c->ext_regions_ptr[i].vm_addr < TRJITT_KIND_INPUT_AT; i++) if (c->ext_regions_ptr[i].flags) return 0;
    if (!behind_holds(b, c, s) || (k->solid && !kind_gaps(c)) || (k->n_facts && !(flags & TRJITT_KIND_FACTS_HOLD) && !kind_facts(k, c))) return 0;
    for (uint32_t i = 0; i < b->n_own; i++) if (memcmp(c->stack_ptr + b->own[i].at, kind_zeros, (size_t)b->own[i].len)) return 0;
    KindStore *store = kind_store();
    if (!store || (k->copy && (c->input_ptr != c->input_wptr || c->input_len != c->input_wlen))) return 0;
    const uint64_t used = store->used;
    KindWalk walk;
    KindBefore before;
    KindOwn own;
    own.n = 0U; own.whole[0] = own.whole[1] = 0; own.told = 0; own.host = host; own.mark = NULL;
    walk.looked = 0;
    before.walk = &walk; before.empty = (flags & TRJITT_KIND_EMPTY_ROOMS) != 0U;
    const uint64_t reach[2] = { __atomic_load_n(&k->reach[0], __ATOMIC_RELAXED), __atomic_load_n(&k->reach[1], __ATOMIC_RELAXED) };
    int kept = (!k->copy || kind_before(c, store, &before)) && own_keep(&own, c, 0, 0ULL, reach[0]) && own_keep(&own, c, 1, 0ULL, reach[1]);
    if (reach[0] < c->stack_wlen) for (uint32_t i = 0; i < b->n_spans && kept; i++) kept = own_keep(&own, c, 0, b->spans[i].at, b->spans[i].len);
    if (!kept) { kind_store_back(store, used); return 0; }
    *started = 1;
    TrjittKindRun *const outer = trjitt_kind_now, run = { .host = c->syscall_trampoline, .kind = k, .before = k->copy ? &before : NULL, .own = &own };
    TrjittKindRun *const now = &run;
    run.stack = (KindDirty){ .reach = reach[0], .lo = UINT64_MAX };
    run.heap = (KindDirty){ .reach = reach[1], .lo = UINT64_MAX };
    memcpy(c->regs, s->regs, sizeof(c->regs));
    c->regs[b->spare] = (uint64_t)s->cu;
    c->regs[10] = k->fp;
    c->cu = s->cu < (TRJITT_KIND_UNITS - 65536LL) / 8 ? s->cu * 8 + 65536LL : TRJITT_KIND_UNITS;
    c->halt_pc = 0ULL;
    c->exit_code = 0U;
    c->fault_kind = TRJITT_FAULT_NONE; c->fault_vaddr = 0ULL; c->fault_len = 0U;
    trjitt_kind_now = now;
    c->syscall_trampoline = trjitt_kind_syscall;
    (void)kind_show(c, now, 0);
    const int64_t rc = trjitt_host_exec(k->code, c);
    if (!run.open) kind_hide(c, now);
    trjitt_kind_now = outer;
    c->syscall_trampoline = run.host;
    if (rc == 0 && c->exit_code == TRJITT_HOST_EXIT_OK && c->regs[0] == 1ULL) {
        memcpy(&c->regs[0], c->stack_ptr + k->ret, 8U);
        memcpy(&c->cu, c->stack_ptr + k->units, 8U);
        kind_store_back(store, used);
        return 1;
    }
    /* the next run may go further up */
    if (c->exit_code != TRJITT_HOST_EXIT_OK && c->fault_kind == TRJITT_FAULT_STORE_AV) {
        (void)kind_farther(&k->reach[0], TRJITT_KIND_STACK_AT, c->stack_wlen, c, &run.stack, 32768ULL);
        (void)kind_farther(&k->reach[1], 0x300000000ULL, c->heap_wlen, c, &run.heap, UINT64_MAX / 16ULL);
    }
    int undone = 1;
    if (k->copy) kind_put_back(c, store, &before);
    else undone = kind_undo(k, c) || kind_undo_image(k, c);
    own_back(&own, c);
    for (uint32_t i = 0; i < b->n_own; i++) memset(c->stack_wptr + b->own[i].at, 0, (size_t)b->own[i].len);
    kind_store_back(store, used);
    if (own.told) host->rollback(c, own.mark);
    return undone ? 0 : -1;
}

static int behind_run(const TrjittBehind *behind, TrjittNativeCtx *c, uint32_t flags, const TrjittBehindHost *host) {
    TrjittBehind *b = (TrjittBehind *)(uintptr_t)behind;
    const uint64_t halt_pc = c->halt_pc;
    KindStop stop, *const outer = t_kind_stop;
    stop.host = c->syscall_trampoline;
    stop.stopped = 0;
    t_kind_stop = &stop;
    c->syscall_trampoline = kind_stop_syscall;
    int64_t rc = trjitt_host_exec(b->before, c);
    c->syscall_trampoline = stop.host;
    t_kind_stop = outer;
    if (!stop.stopped) { (void)__atomic_fetch_add(&b->early, 1ULL, __ATOMIC_RELAXED); return rc < 0 ? (int)rc : 0; }
    if (stop.regs[10] != TRJITT_BEHIND_ROOT) return -1;
    int started = 0;
    const int hit = behind_code(b, c, &stop, flags, host, &started);
    if (hit < 0) return -1;
    if (hit) { (void)__atomic_fetch_add(&b->hits, 1ULL, __ATOMIC_RELAXED); return 1; }
    (void)__atomic_fetch_add(started ? &b->misses : &b->refused, 1ULL, __ATOMIC_RELAXED);
    memcpy(c->regs, stop.regs, sizeof(c->regs));
    c->cu = stop.cu;
    c->halt_pc = halt_pc;
    c->exit_code = 0U;
    c->fault_kind = TRJITT_FAULT_NONE; c->fault_vaddr = 0ULL; c->fault_len = 0U;
    rc = trjitt_host_exec(b->rest, c);
    return rc < 0 ? (int)rc : 0;
}

TRJITT_KIND_API int trjitt_behind_exec(const TrjittBehind *b, TrjittNativeCtx *c, uint32_t flags, const TrjittBehindHost *host) {
    if (!b || !c) return -10;
    if (c->rodata_ptr) return behind_run(b, c, flags, host);
    const uint64_t ro_len = c->rodata_len, ro_at = c->rodata_vaddr;
    c->rodata_ptr = b->kind->ro; c->rodata_len = b->kind->ro_len; c->rodata_vaddr = b->kind->ro_at;
    const int r = behind_run(b, c, flags, host);
    c->rodata_ptr = NULL; c->rodata_len = ro_len; c->rodata_vaddr = ro_at;
    return r;
}

TRJITT_KIND_API void trjitt_behind_free(TrjittBehind *b) {
    if (!b) return;
    trjitt_host_free(b->before);
    trjitt_host_free(b->rest);
    trjitt_kind_free(b->kind);
    free(b->words);
    free(b->spans);
    free(b);
}

TRJITT_KIND_API void trjitt_behind_stats(const TrjittBehind *b, TrjittBehindStats *out) {
    if (!b || !out) return;
    uint64_t k[6] = {0}, pins = 0ULL;
    trjitt_kind_stats(b->kind, k);
    for (int r = 0; r < 11; r++) pins += b->pinned[r];
    uint64_t stack = __atomic_load_n(&b->kind->reach[0], __ATOMIC_RELAXED), heap = __atomic_load_n(&b->kind->reach[1], __ATOMIC_RELAXED);
    if (stack >= TRJITT_KIND_STACK_LEN) stack = TRJITT_KIND_STACK_LEN;
    else for (uint32_t i = 0; i < b->n_spans; i++) stack += b->spans[i].len;
    *out = (TrjittBehindStats){ .head_pc = b->head, .behind_pc = b->at, .runs = k[0], .steps_before = b->steps_before, .steps_behind = b->steps_behind, .nodes = k[2], .ops = k[3], .code_insns = k[4], .code_bytes = k[5],
        .pins = pins, .words = b->n_words, .kept_stack = stack, .kept_heap = heap, .hits = __atomic_load_n(&b->hits, __ATOMIC_RELAXED), .misses = __atomic_load_n(&b->misses, __ATOMIC_RELAXED), .refused = __atomic_load_n(&b->refused, __ATOMIC_RELAXED),
        .early = __atomic_load_n(&b->early, __ATOMIC_RELAXED) };
}

extern lean_object *trjitt_cabi_keep_behind_code(
    lean_obj_arg code, lean_obj_arg ro, uint64_t entry_pc, uint32_t sbpf_ver, uint64_t text_vaddr, uint64_t ro_at, uint32_t max_call_depth, uint32_t stack_frame_size, uint8_t enable_gaps,
    lean_obj_arg syscall_keys, lean_obj_arg func_keys_and_pcs, lean_obj_arg job, uint64_t head, uint64_t post);

extern lean_object *trjitt_cabi_keep_behind(lean_obj_arg elf, lean_obj_arg job, uint64_t head, uint64_t post);

/* The code's own words are zero when it starts, so nobody has to keep them: they are cleared after a miss. All else that it names is kept. */
static int64_t behind_spans(TrjittBehind *b) {
    const TrjittKind *k = b->kind;
    if (k->n_own > TRJITT_KIND_OWN_MAX || k->jnl < TRJITT_KIND_STACK_AT || k->jnl_end < k->jnl) return -10;
    const uint64_t jnl = k->jnl - TRJITT_KIND_STACK_AT, end = k->jnl_end - TRJITT_KIND_STACK_AT;
    int apart = end > jnl;                              /* the journal is no part of a range of own words */
    for (uint64_t i = 0; i < k->n_own; i++) {
        if (k->own[2U * i + 1U] > TRJITT_KIND_OWN_BYTES || k->own[2U * i] > TRJITT_KIND_STACK_LEN - k->own[2U * i + 1U]) return -10;
        b->own[b->n_own++] = (KindSpan){ k->own[2U * i], k->own[2U * i + 1U] };
        if (k->own[2U * i] <= jnl && end <= k->own[2U * i] + k->own[2U * i + 1U]) apart = 0;
    }
    if (apart) {
        if (end - jnl > TRJITT_KIND_OWN_BYTES || jnl > TRJITT_KIND_STACK_LEN - (end - jnl)) return -10;
        b->own[b->n_own++] = (KindSpan){ jnl, end - jnl };
    }
    uint8_t *line = calloc(TRJITT_KIND_LINES + 1U, 1U);
    if (!line) return -10;
    for (uint64_t l = 0; l < TRJITT_KIND_LINES; l++) line[l] = (uint8_t)(k->lines[l / 64ULL] >> (l % 64ULL) & 1ULL);
    for (uint32_t i = 0; i < b->n_own; i++) for (uint64_t l = (b->own[i].at + 63ULL) / 64ULL; 64ULL * (l + 1ULL) <= b->own[i].at + b->own[i].len; l++) line[l] = 0U;
    for (int fill = 0; fill < 2; fill++) {
        uint32_t n = 0U;
        for (uint64_t l = 0, from; l < TRJITT_KIND_LINES; l++) {
            if (!line[l]) continue;
            for (from = l; line[l + 1ULL];) l++;
            if (fill) b->spans[n] = (KindSpan){ 64ULL * from, 64ULL * (l + 1ULL - from) };
            n++;
        }
        if (!fill && !(b->spans = malloc((n + 1U) * sizeof(*b->spans)))) { free(line); return -10; }
        b->n_spans = n;
    }
    free(line);
    return b->n_spans < TRJITT_KIND_OWN_PARTS / 2U ? 0 : -10;
}

/* Takes `r`. `cfg`: how the program is compiled, NULL for one from a file. */
static int64_t behind_decode(lean_object *r, const TrjittHostConfig *cfg, TrjittBehind **out, char *why, uint64_t n_why) {
    const uint8_t *p = lean_sarray_cptr(r);
    const uint64_t bytes = (uint64_t)lean_sarray_size(r);
    /* `KeptBehind.bytes`: 1; the head and the cut; the register for the units; the size of the text; the words of the comparison; instructions before and behind; the entry, the version, the address of the text;
     * the 11 registers; the words; the two texts; the kind */
    enum { FIRST = 11, WORDS = FIRST + 22 };
    uint64_t h[WORDS] = {0};
    memcpy(h, p, (size_t)(bytes < sizeof(h) ? bytes : sizeof(h)));
    if (h[0] != 1ULL) return kind_decode_built(r, NULL, why, n_why);
    TrjittBehind *b = calloc(1U, sizeof(*b));
    int64_t rc = b && (b->words = malloc((size_t)(24ULL * h[5] + 8ULL))) ? 0 : -10;
    if (rc == 0) {
        b->head = h[1]; b->at = h[2]; b->spare = h[3]; b->n_words = h[5]; b->steps_before = h[6]; b->steps_behind = h[7];
        for (int i = 0; i < 11; i++) { b->pins[i] = h[FIRST + 2 * i]; b->pinned[i] = h[FIRST + 1 + 2 * i]; }
        memcpy(b->words, p + sizeof(h), (size_t)(24ULL * h[5]));
        const uint8_t *stop = p + sizeof(h) + 24ULL * h[5], *text = stop + h[4], *kind = text + h[4];
        const TrjittHostConfig own = { .text_vaddr = h[10], .max_call_depth = 64U };
        rc = kind_decode_built(trjitt_mk_lean_byte_array(kind, (size_t)(bytes - (uint64_t)(kind - p))), &b->kind, why, n_why);
        if (rc == 0 && b->spare > 9ULL) rc = -10;
        if (rc == 0) rc = behind_spans(b);
        /* the calls in these texts are resolved */
        if (rc == 0) rc = trjitt_host_compile_with_config(stop, h[4], h[8], (uint32_t)h[9], cfg ? cfg : &own, &b->before);
        if (rc == 0) rc = trjitt_host_compile_with_config(text, h[4], b->at, (uint32_t)h[9], cfg ? cfg : &own, &b->rest);
    }
    lean_dec_ref(r);
    if (rc != 0) { trjitt_behind_free(b); return rc; }
    *out = b;
    return 0;
}

TRJITT_KIND_API int64_t trjitt_behind_build(
    const uint8_t *elf, uint64_t elf_len, const uint64_t *job, uint64_t n_job, uint64_t head_pc, uint64_t behind_pc, TrjittBehind **out, char *why, uint64_t n_why
) {
    if (out) *out = NULL;
    if (!elf || !job || !out || n_job > (SIZE_MAX >> 4)) return -1;
    if (why && n_why) why[0] = '\0';
    if (!cabi_ensure_lean_thread()) return -10;
    return behind_decode(trjitt_cabi_keep_behind(trjitt_mk_lean_byte_array(elf, (size_t)elf_len), trjitt_mk_lean_byte_array((const uint8_t *)job, (size_t)n_job * 8U), head_pc, behind_pc), NULL, out, why, n_why);
}

TRJITT_KIND_API int64_t trjitt_behind_build_with_registries(
    const uint8_t *code, uint64_t code_len, const uint8_t *rodata, uint64_t rodata_len, uint64_t rodata_vaddr, uint64_t entry_pc, uint32_t sbpf_ver, const TrjittHostConfig *cfg,
    const uint32_t *syscall_keys, uint64_t syscall_keys_count, const uint32_t *func_keys_and_pcs, uint64_t func_pairs_count,
    const uint64_t *job, uint64_t n_job, uint64_t head_pc, uint64_t behind_pc, TrjittBehind **out, char *why, uint64_t n_why
) {
    if (out) *out = NULL;
    if (!code || !code_len || (code_len & 7ULL) != 0ULL || sbpf_ver > 3U || (rodata_len != 0ULL && !rodata) || (syscall_keys_count != 0ULL && !syscall_keys) || (func_pairs_count != 0ULL && !func_keys_and_pcs) ||
        !job || !out || n_job > (SIZE_MAX >> 4)) return -1;
    if (why && n_why) why[0] = '\0';
    if (!cabi_ensure_lean_thread()) return -10;
    return behind_decode(trjitt_cabi_keep_behind_code(
        trjitt_mk_lean_byte_array(code, (size_t)code_len), trjitt_mk_lean_byte_array(rodata, (size_t)rodata_len), entry_pc, sbpf_ver, cfg ? cfg->text_vaddr : (sbpf_ver == 3U ? 0ULL : 0x100000000ULL), rodata_vaddr,
        cfg ? cfg->max_call_depth : 64U, (cfg && cfg->stack_frame_size != 0U) ? cfg->stack_frame_size : 4096U, (cfg && cfg->enable_stack_frame_gaps != 0U) ? 1U : 0U,
        cabi_mk_u32_le_byte_array(syscall_keys, syscall_keys_count), cabi_mk_u32_le_byte_array(func_keys_and_pcs, func_pairs_count * 2ULL), trjitt_mk_lean_byte_array((const uint8_t *)job, (size_t)n_job * 8U),
        head_pc, behind_pc), cfg, out, why, n_why);
}
