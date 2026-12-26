/*
 * Memory syscalls against the region table, in front of a host's syscall callback.
 *
 * `trjitt_region_mem_trampoline` sits in `TrjittNativeCtx.syscall_trampoline`. It answers
 * `sol_memcpy_`, `sol_memmove_`, `sol_memset_` and `sol_memcmp_` when each slice lies inside one
 * flat region or one `ext_regions` entry, every written slice may be stored to directly, and the
 * compute budget covers the charge. Everything else reaches `TrjittHostCtx.host_callback` with
 * the context exactly as emitted code left it: faults, slices that span entries, pending
 * copy-on-write, overlapping `sol_memcpy_`, a misaligned `sol_memcmp_` result, exhausted compute,
 * every other syscall, and the store-fault callback itself.
 *
 * A write is direct exactly when an emitted store is: `(flags & (WRITABLE | COW)) == WRITABLE`.
 */
#define TRJITT_REGION_MEMCPY   0x717cc4a3U
#define TRJITT_REGION_MEMMOVE  0x434371f8U
#define TRJITT_REGION_MEMSET   0x3770fb22U
#define TRJITT_REGION_MEMCMP   0x5fdcde31U

#define TRJITT_REGION_INLINE static inline __attribute__((always_inline))

/* Host address of the nonempty slice `[va, va + n)`, or NULL when it is not inside one region
 * with the access asked for. `hint` holds the entry the slot's previous lookup resolved, and
 * `region_guess` what emitted code or a search here last found for the page; both are checked like
 * any other candidate, so a stale value only costs the search. */
TRJITT_REGION_INLINE uint8_t *trjitt_region_at(TrjittNativeCtx *c, uint32_t *hint,
                                               uint64_t va, uint64_t n, int store) {
    uint64_t len = 0, off = va & 0xFFFFFFFFULL;
    uint8_t *base = NULL;
    switch (va >> 32) {
    case 2: base = store ? c->stack_wptr : c->stack_ptr; len = store ? c->stack_wlen : c->stack_len; break;
    case 3: base = store ? c->heap_wptr  : c->heap_ptr;  len = store ? c->heap_wlen  : c->heap_len;  break;
    case 4: base = store ? c->input_wptr : c->input_ptr; len = store ? c->input_wlen : c->input_len; break;
    default:
        if (!store) { base = c->rodata_ptr; len = c->rodata_len; off = va - c->rodata_vaddr; }
        break;
    }
    if (n <= len && off <= len - n && base) return base + off;

    uint64_t count = c->ext_regions_count;
    const TrjittExtRegion *table = c->ext_regions_ptr;
    if (!count || !table || va < table[0].vm_addr) return NULL;
    uint64_t at = *hint;
    if (at >= count || va < table[at].vm_addr || va - table[at].vm_addr >= table[at].len) {
        uint32_t *guess = &c->region_guess[(va >> TRJITT_REGION_GUESS_SHIFT) % TRJITT_REGION_GUESS_COUNT];
        uint32_t gw = *guess;
        at = gw & 0xFFFFU;
        if (at >= count || va < table[at].vm_addr || va - table[at].vm_addr >= table[at].len) {
            uint64_t at1 = gw >> 16;
            if (at1 < count && va >= table[at1].vm_addr && va - table[at1].vm_addr < table[at1].len) {
                at = at1;
                *guess = (gw << 16) | (gw >> 16);
            } else {
                /* Last entry that starts at or below `va`. */
                at = 0;
                for (uint64_t size = count; size > 1;) {
                    uint64_t half = size / 2;
                    at = table[at + half].vm_addr <= va ? at + half : at;
                    size -= half;
                }
                if (at < 65536ULL) *guess = (gw << 16) | (uint32_t)at;
            }
        }
        *hint = (uint32_t)at;
    }
    const TrjittExtRegion *r = &table[at];
    off = va - r->vm_addr;
    if (n > r->len || off > r->len - n || !r->host_ptr) return NULL;
    if (store && (r->flags & (TRJITT_EXT_REGION_WRITABLE | TRJITT_EXT_REGION_COW)) !=
                     TRJITT_EXT_REGION_WRITABLE) return NULL;
    return r->host_ptr + off;
}

/* Difference of the first unequal byte pair, 0 when there is none. */
TRJITT_REGION_INLINE int32_t trjitt_region_diff(const uint8_t *a, const uint8_t *b, uint64_t n) {
    uint64_t i = 0;
    for (; n - i >= 8; i += 8) {
        uint64_t x, y;
        memcpy(&x, a + i, 8);
        memcpy(&y, b + i, 8);
        if (x != y) {
            i += (uint64_t)__builtin_ctzll(x ^ y) / 8; /* both hosts are little-endian */
            return (int32_t)a[i] - (int32_t)b[i];
        }
    }
    for (; i < n; i++)
        if (a[i] != b[i]) return (int32_t)a[i] - (int32_t)b[i];
    return 0;
}

static int64_t trjitt_region_mem_trampoline(TrjittNativeCtx *c) {
    TrjittHostCtx *h = (TrjittHostCtx *)(void *)c;
    uint32_t id = c->syscall_id;
    /* A store-fault callback leaves the previous call's `syscall_id` in place. */
    if (c->fault_kind != TRJITT_FAULT_NONE) goto host;
    if (id != TRJITT_REGION_MEMCPY && id != TRJITT_REGION_MEMMOVE &&
        id != TRJITT_REGION_MEMSET && id != TRJITT_REGION_MEMCMP) goto host;

    uint64_t a = c->regs[1], b = c->regs[2], n = c->regs[3];
    uint64_t cost = h->mem_base_cost;
    if (n > h->mem_max_len) goto host;
    if (n > h->mem_base_len) cost = n / h->mem_bytes_per_unit;
    if (c->cu < 0 || cost > (uint64_t)c->cu) goto host;

    if (id == TRJITT_REGION_MEMCMP) {
        const uint8_t *x = NULL, *y = NULL;
        if (n && (!(x = trjitt_region_at(c, &h->mem_hint[0], a, n, 0)) ||
                  !(y = trjitt_region_at(c, &h->mem_hint[1], b, n, 0)))) goto host;
        uint8_t *out = trjitt_region_at(c, &h->mem_hint[2], c->regs[4], 4, 1);
        if (!out || (c->regs[4] & 3U) || ((uintptr_t)out & 3U)) goto host;
        int32_t diff = trjitt_region_diff(x, y, n);
        memcpy(out, &diff, 4);
    } else if (n) {
        if (id == TRJITT_REGION_MEMCPY && (a - b < n || b - a < n)) goto host;
        uint8_t *dst = trjitt_region_at(c, &h->mem_hint[0], a, n, 1);
        if (!dst) goto host;
        if (id == TRJITT_REGION_MEMSET) {
            memset(dst, (int)(b & 0xFFU), n);
        } else {
            const uint8_t *src = trjitt_region_at(c, &h->mem_hint[1], b, n, 0);
            if (!src) goto host;
            memmove(dst, src, n); /* two entries may share backing memory */
        }
    }
    c->regs[0] = 0;
    c->cu -= (int64_t)cost;
    trjitt_host_regions_unchanged(c);
    return 0;
host:
    return h->host_callback(c);
}

#ifdef REGION_MEM_LOCAL
static trjitt_host_syscall_cb_t *trjitt_callback_slot(TrjittNativeCtx *c) { return &c->syscall_trampoline; }
#endif /* else own_stack.h has it: the callback is not in `c` during `trjitt_host_exec_tracked` */

LEAN_EXPORT int trjitt_host_enable_region_mem(TrjittHostCtx *h, uint64_t base_cost,
                                              uint64_t bytes_per_unit) {
    if (!h || !h->native.syscall_trampoline || !bytes_per_unit ||
        base_cost > (uint64_t)INT64_MAX / bytes_per_unit - 1) return 0;
    trjitt_host_syscall_cb_t *callback = trjitt_callback_slot(&h->native);
    if (*callback != trjitt_region_mem_trampoline) h->host_callback = *callback;
    h->mem_base_cost = base_cost;
    h->mem_bytes_per_unit = bytes_per_unit;
    h->mem_base_len = (base_cost + 1) * bytes_per_unit - 1;
    memset(h->mem_hint, 0, sizeof h->mem_hint);
    h->mem_max_len = UINT32_MAX;
    *callback = trjitt_region_mem_trampoline;
    return 1;
}

LEAN_EXPORT uint64_t trjitt_host_embed_ctx_size(void) { return sizeof(TrjittHostCtx); }
#undef TRJITT_REGION_INLINE
