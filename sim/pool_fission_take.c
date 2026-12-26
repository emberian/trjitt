/* SPDX-License-Identifier: Apache-2.0 */
/*
 * pool_fission_take.c
 * Results of kept paths that wait for their transaction's turn (`trjitt_path_run_receipt`, `trjitt_path_take`).
 *
 * What is compared is the footprint that Lean computed from the certified tape (`footprint`, `Trjitt/Decompile/PathTake.lean`), and when it agrees (`Agrees`) the result is
 * what the path would give now (`take_sound`, `PathTakeSound.lean`). `room_of` is `Need.room`, and what `trjitt_path_take` stores is `adjust`.
 */
#include "pool_fission_internal.h"
#include "../include/trjitt_early.h"

static int by_place(const void *a, const void *b) {
    const uint64_t x = *(const uint64_t *)a, y = *(const uint64_t *)b;
    return (x > y) - (x < y);
}

/* ---- from the words of `trjitt_certify_footprint` ---- */

/* The operations that compute a value of the tape, once each. What a callee returned is not computed again: a value that the path stores is in its log, and of a sum or a
 * difference with one unknown part the rest gives that part. */
#define FX_FOOT_LOG TRJITT_FX_OP_COUNT          /* 8 bytes at `imm` of the log */
#define FX_FOOT_NONE UINT16_MAX
typedef struct Build { const FxTapeX *x; FxFootOp *op; uint32_t n; uint16_t *at; /* by value: 1 + its operation, 0: not looked at */ uint32_t *log; /* by value: 1 + where the log has it, or 0 */ } Build;
static uint16_t put_op(Build *b, uint8_t op, uint8_t aux, uint16_t p, uint16_t q, uint64_t imm) {
    if (b->n == FX_FOOT_OPS || p == FX_FOOT_NONE || q == FX_FOOT_NONE) return FX_FOOT_NONE;
    b->op[b->n] = (FxFootOp){ imm, (uint16_t)(p - 1U), (uint16_t)(q - 1U), op, aux };
    return (uint16_t)++b->n;
}
static uint16_t value_of(Build *b, uint32_t v) {
    const uint32_t nc = b->x->n_consts;
    if (v >= nc + b->x->n_ops) return FX_FOOT_NONE;
    if (b->at[v]) return b->at[v];
    b->at[v] = FX_FOOT_NONE;        /* so for whoever asks while it is looked for */
    if (v < nc) return b->at[v] = put_op(b, TRJITT_FX_CONST, 0U, 1U, 1U, b->x->consts[v]);
    if (b->log[v]) return b->at[v] = put_op(b, FX_FOOT_LOG, 0U, 1U, 1U, b->log[v] - 1U);
    const TrjittFissionOp *t = &b->x->ops[v - nc];
    uint16_t r = FX_FOOT_NONE;
    if (t->op == TRJITT_FX_LOAD) r = put_op(b, t->op, t->aux, 1U, 1U, t->imm);
    else if (t->op == TRJITT_FX_RANGE) r = value_of(b, t->a);
    else if (fx_op_is_unary(t->op)) r = put_op(b, t->op, 0U, value_of(b, t->a), 1U, 0ULL);
    else if (fx_op_is_binary(t->op)) { const uint16_t p = value_of(b, t->a); r = put_op(b, t->op, 0U, p, p == FX_FOOT_NONE ? p : value_of(b, t->b), 0ULL); }
    for (uint32_t i = v - nc + 1U; r == FX_FOOT_NONE && i < b->x->n_ops; i++) {
        const TrjittFissionOp *u = &b->x->ops[i];
        if ((u->op != TRJITT_FX_ADD && u->op != TRJITT_FX_SUB) || (u->a == v) == (u->b == v)) continue;
        const uint16_t sum = value_of(b, nc + i), other = sum == FX_FOOT_NONE ? sum : value_of(b, u->a == v ? u->b : u->a);
        /* sum = v + other; sum = v - other; sum = other - v */
        if (u->op == TRJITT_FX_ADD) r = put_op(b, TRJITT_FX_SUB, 0U, sum, other, 0ULL);
        else r = u->a == v ? put_op(b, TRJITT_FX_ADD, 0U, sum, other, 0ULL) : put_op(b, TRJITT_FX_SUB, 0U, other, sum, 0ULL);
    }
    return b->at[v] = r;
}

const FxFoot *fx_foot_new(const uint64_t *w, uint64_t n, const FxTapeX *x, const uint64_t len[FX_SLOTS], const uint64_t fixed[2], void *(*take)(void *user, size_t n), void *user) {
    /* Bound the count arithmetic and allocations before decoding the sections. */
    if (!w || n < 6U || n > UINT32_MAX || n > SIZE_MAX / 16U || w[0] != 1ULL) return NULL;
    for (uint32_t i = 1U; i < 6U; i++) if (w[i] > n) return NULL;
    const uint64_t n_read = w[1], n_whole = w[2], n_move = w[3], n_need = w[4], n_mark = w[5];
    if (6ULL + 2ULL * n_read + n_whole + n_move + 3ULL * n_need + n_mark != n || n_move > 4096ULL) return NULL;
    const uint64_t *const whole = w + 6U + 2U * n_read, *const move = whole + n_whole, *const need = move + n_move, *const mark = need + 3U * n_need;
    const FxLog *const log = x->log;
    FxFoot *f = (FxFoot *)take(user, sizeof(*f)), *done = NULL;
    /* Each move can become at most one read. Merging can only decrease the count. */
    const size_t read_cap = (size_t)(n_read + n_move + 1U);
    uint64_t *s = (uint64_t *)malloc(read_cap * 16U);
    Build b = { x, (FxFootOp *)malloc(FX_FOOT_OPS * sizeof(FxFootOp)), 0U, (uint16_t *)calloc((size_t)x->n_consts + x->n_ops + 1U, 2U), (uint32_t *)calloc((size_t)x->n_consts + x->n_ops + 1U, 4U) };
    FxFootRead *read = (FxFootRead *)take(user, read_cap * sizeof(*read));
    FxFootMove *mv = (FxFootMove *)take(user, (size_t)(n_move + 1U) * sizeof(*mv));
    FxFootNeed *nd = (FxFootNeed *)take(user, (size_t)(n_need + 1U) * sizeof(*nd));
    FxFootAdjust *ad = (FxFootAdjust *)take(user, (size_t)(n_mark + 1U) * sizeof(*ad));
    if (!f || !s || !b.op || !b.at || !b.log || !read || !mv || !nd || !ad) goto out;
    f->whole[0] = fixed[0]; f->whole[1] = fixed[1];
    #define WHOLE(slot_) ((f->whole[(slot_) >> 6] >> ((slot_) & 63U)) & 1ULL)
    for (uint64_t i = 0ULL; i < n_whole; i++) {
        if (whole[i] >= FX_SLOTS) goto out;
        if (whole[i] < FX_SLOT_KEYS) f->whole[whole[i] >> 6] |= 1ULL << (whole[i] & 63U);     /* the others are the transaction's own */
    }
    uint64_t nr = n_read;
    memcpy(s, w + 6U, (size_t)n_read * 16U);
    for (uint64_t i = 0ULL; i < n_move; i++) {
        const uint64_t slot = move[i] >> 24, off = move[i] & 0xFFFFFFULL;
        if (slot >= FX_SLOT_KEYS || (off && off < 8ULL)) goto out;
        if (WHOLE(slot)) continue;
        /* a word that ends behind the data is no word that could move */
        if (off + 8ULL > len[slot]) { s[2U * nr] = move[i]; s[2U * nr + 1U] = 8ULL; nr++; continue; }
        mv[f->n_move++] = (FxFootMove){ (uint32_t)off, (uint8_t)slot, 0U };
    }
    /* what the log has */
    FxLogAt la;
    memset(&la, 0, sizeof(la));
    for (uint32_t i = 0U; i < x->n_ops; i++) {
        const TrjittFissionOp *o = &x->ops[i];
        if (!fx_is_logged(o)) continue;
        const uint32_t at = fx_log_step(&la, o);
        if (o->aux == 8U) b.log[o->a] = 1U + at;
    }
    #define MOVE(address_) __extension__ ({ uint32_t m_ = 0U; while (m_ < f->n_move && (((uint64_t)mv[m_].slot << 24) | mv[m_].off) != (address_)) m_++; m_; })
    for (uint64_t i = 0ULL; i < n_need; i++) {
        const uint32_t m = MOVE(need[3U * i]);
        if (m == f->n_move || mv[m].fixed) continue;        /* it does not move, so there is room */
        const uint64_t k = need[3U * i + 2U];
        const uint16_t y = need[3U * i + 1U] > UINT32_MAX ? UINT16_MAX : value_of(&b, (uint32_t)need[3U * i + 1U]), v = k < 2ULL ? 1U : k > UINT32_MAX ? UINT16_MAX : value_of(&b, (uint32_t)(k - 2ULL));
        if (y == FX_FOOT_NONE || v == FX_FOOT_NONE) { mv[m].fixed = 1U; continue; }
        const FxFootNeed q = { (uint16_t)(y - 1U), (uint16_t)(v - 1U), (uint16_t)m, (uint8_t)(k < 2ULL ? k : 2U) };
        uint32_t j = 0U;
        while (j < f->n_need && memcmp(&nd[j], &q, sizeof(q)) != 0) j++;
        if (j == f->n_need) nd[f->n_need++] = q;
    }
    /* a word without room is read like any other */
    for (uint32_t m = 0U; m < f->n_move; m++) if (mv[m].fixed) { s[2U * nr] = ((uint64_t)mv[m].slot << 24) | mv[m].off; s[2U * nr + 1U] = 8ULL; nr++; }
    qsort(s, (size_t)nr, 16U, by_place);
    for (uint64_t i = 0ULL; i < nr; i++) {
        const uint64_t slot = s[2U * i] >> 24;
        uint32_t off = (uint32_t)(s[2U * i] & 0xFFFFFFULL);
        const uint64_t len64 = s[2U * i + 1U];
        /* PathTake.maxWindowSpanBytes applies to input reads, before merging. */
        if (slot >= FX_SLOTS || !len64 || len64 > 4096ULL || (uint64_t)off + len64 > 0x1000000ULL) goto out;
        uint32_t end = off + (uint32_t)len64;
        if (slot >= FX_SLOT_KEYS || WHOLE(slot)) continue;
        if (off < 8U) { if (end > 8U) goto out; off = 0U; end = 8U; }       /* the lamports are one word */
        else {
            if (end > len[slot]) end = (uint32_t)len[slot];
            if (end <= off) continue;               /* behind the data: the length says what is there */
        }
        FxFootRead *q = f->n_read ? &read[f->n_read - 1U] : NULL;
        if (q && q->slot == slot && off <= q->off + q->len && (q->off < 8U) == (off < 8U)) { if (end > q->off + q->len) q->len = end - q->off; }
        else read[f->n_read++] = (FxFootRead){ off, end - off, (uint8_t)slot };
    }
    /* Merged reads are disjoint within each account, including the lamport word. */
    _Static_assert(FX_SLOT_KEYS <= (UINT32_MAX >> 24), "read_bytes fits every account slot");
    for (uint32_t i = 0U; i < f->n_read; i++) f->read_bytes += read[i].len;
    /* the marks are of the stores of the tape, one for one */
    memset(&la, 0, sizeof(la));
    uint64_t j = 0ULL;
    for (uint32_t i = 0U; i < x->n_ops; i++) {
        const TrjittFissionOp *o = &x->ops[i];
        if (o->op != TRJITT_FX_STORE && o->op != TRJITT_FX_STOREX) continue;
        if (j == n_mark) goto out;
        const uint64_t to = mark[j++];
        const int logged = fx_is_logged(o);
        const uint32_t at = logged ? fx_log_step(&la, o) : 0U;
        if (!to) continue;
        const uint32_t m = MOVE(to - 1ULL);
        if (m == f->n_move || mv[m].fixed) continue;
        if (!logged || o->aux != 8U) goto out;
        ad[f->n_adjust++] = (FxFootAdjust){ at, (uint16_t)m };
    }
    if (j != n_mark) goto out;
    #undef MOVE
    #undef WHOLE
    /* the others move up */
    uint16_t *to = (uint16_t *)s;
    uint32_t left = 0U;
    for (uint32_t m = 0U; m < f->n_move; m++) { to[m] = (uint16_t)left; if (!mv[m].fixed) mv[left++] = mv[m]; else to[m] = UINT16_MAX; }
    f->n_move = left; left = 0U;
    for (uint32_t i = 0U; i < f->n_need; i++) if (to[nd[i].move] != UINT16_MAX) { nd[left] = nd[i]; nd[left].move = to[nd[i].move]; left++; }
    f->n_need = left;
    for (uint32_t i = 0U; i < f->n_adjust; i++) ad[i].move = to[ad[i].move];
    /* lamports are stored as one word */
    for (uint32_t i = log->first[0]; i < (uint32_t)log->first[0] + log->n[0]; i++) if (!log->run[i].moves && log->run[i].off < 8U && log->run[i].len != 8U) goto out;
    FxFootOp *op = (FxFootOp *)take(user, ((size_t)b.n + 1U) * sizeof(*op));
    if (!op) goto out;
    memcpy(op, b.op, b.n * sizeof(*op));
    f->read = read; f->move = mv; f->op = op; f->n_op = b.n; f->need = nd; f->adjust = ad;
    done = f;
out:
    free(s); free(b.op); free(b.at); free(b.log);
    return done;
}

/* ---- a receipt ---- */

static inline uint64_t offset_of(uint32_t off) { return off < 8U ? TRJITT_PATH_LAMPORTS : off - 8ULL; }

/* The least and the most there may be in each word that moves, `Need.room` added to what was found. */
static void room_of(const FxFoot *f, const FxSlots *slots, const uint8_t *stored, TrjittPathMove *mo) {
    uint64_t v[f->n_op + 1U];
    for (uint32_t i = 0U; i < f->n_op; i++) {
        const FxFootOp *o = &f->op[i];
        if (o->op == TRJITT_FX_CONST) v[i] = o->imm;
        else if (o->op == TRJITT_FX_LOAD) { uint64_t x = 0ULL; memcpy(&x, fx_slot_at(slots, (uint32_t)(o->imm >> 24), (uint32_t)(o->imm & 0xFFFFFFULL)), o->aux); v[i] = x; }
        else if (o->op == FX_FOOT_LOG) memcpy(&v[i], stored + o->imm, 8U);
        else v[i] = fx_eval_op(o->op, v[o->a], v[o->b]);
    }
    for (uint32_t i = 0U; i < f->n_need; i++) {
        const FxFootNeed *q = &f->need[i];
        TrjittPathMove *m = &mo[q->move];
        const uint64_t y = v[q->y], x = q->kind == 2U ? v[q->x] : 0ULL;
        __int128 lo = -(__int128)y, hi = (__int128)(UINT64_MAX - y);
        if (q->kind) { if (y > x) lo = -(__int128)(y - x - 1ULL); else if (y < x) hi = (__int128)(x - y - 1ULL); else lo = hi = 0; }
        lo += m->found; hi += m->found;
        if (lo > (__int128)m->least) m->least = (uint64_t)lo;
        if (hi < (__int128)m->most) m->most = (uint64_t)hi;
    }
}

int fx_receipt(const FxFoot *f, const FxLog *log, const uint64_t *left, const FxSlots *slots, const TrjittPathAccount *ac, uint32_t n_ac, const uint8_t *from, TrjittPathReceipt *r, size_t room) {
    const FxLogRun *const run = &log->run[log->first[0]];
    const uint8_t *const stored = (const uint8_t *)left + FX_LOG_AT;
    const uint32_t n_store = log->n[0], log_bytes = (uint32_t)(log->words * 8U - FX_LOG_AT);
    /* Compute the complete layout in 64 bits before narrowing any receipt offset or writing a byte. */
    const uint64_t form = sizeof(*r), read = form + (uint64_t)n_ac * sizeof(TrjittPathForm), move = read + (uint64_t)f->n_read * sizeof(TrjittPathBytes),
                   store = move + (uint64_t)f->n_move * sizeof(TrjittPathMove), adjust = store + (uint64_t)n_store * sizeof(TrjittPathBytes),
                   bytes = adjust + (uint64_t)f->n_adjust * sizeof(TrjittPathAdjust), logged = (bytes + f->read_bytes + 7U) & ~7ULL;
    if (logged + log_bytes > room || logged + log_bytes > UINT32_MAX) return 0;
    uint8_t *const base = (uint8_t *)r;
    r->size = (uint32_t)(logged + log_bytes);
    r->n_form = n_ac; r->n_read = f->n_read; r->n_move = f->n_move; r->n_store = n_store; r->n_adjust = f->n_adjust;
    r->form = (uint32_t)form; r->read = (uint32_t)read; r->move = (uint32_t)move; r->store = (uint32_t)store; r->adjust = (uint32_t)adjust; r->pad = 0U;
    r->whole[0] = r->whole[1] = 0ULL;
    #define FROM(slot_) (from ? from[slot_] : (uint32_t)(slot_))
    TrjittPathForm *fo = (TrjittPathForm *)(void *)(base + form);
    for (uint32_t a = 0U; a < n_ac; a++) {
        const uint32_t p = FROM(a);
        fo[a].data_len = ac[a].data_len; fo[a].account = p; fo[a].executable = ac[a].executable;
        memcpy(fo[a].owner, ac[a].owner, 32U);
        r->whole[p >> 6] |= ((f->whole[a >> 6] >> (a & 63U)) & 1ULL) << (p & 63U);
    }
    TrjittPathBytes *re = (TrjittPathBytes *)(void *)(base + read);
    uint32_t at = (uint32_t)bytes;
    for (uint32_t i = 0U; i < f->n_read; i++) {
        const FxFootRead *q = &f->read[i];
        re[i] = (TrjittPathBytes){ offset_of(q->off), FROM(q->slot), q->len, at, 0U };
        memcpy(base + at, fx_slot_at(slots, q->slot, q->off), q->len);
        at += q->len;
    }
    TrjittPathMove *mo = (TrjittPathMove *)(void *)(base + move);
    for (uint32_t i = 0U; i < f->n_move; i++) {
        const FxFootMove *q = &f->move[i];
        mo[i] = (TrjittPathMove){ offset_of(q->off), 0ULL, 0ULL, UINT64_MAX, FROM(q->slot), 0U };
        memcpy(&mo[i].found, fx_slot_at(slots, q->slot, q->off), 8U);
    }
    room_of(f, slots, stored, mo);
    memcpy(base + logged, stored, log_bytes);
    TrjittPathBytes *st = (TrjittPathBytes *)(void *)(base + store);
    for (uint32_t i = 0U; i < n_store; i++) {
        uint64_t off = run[i].off, by = 0ULL;
        if (run[i].moves) { memcpy(&by, stored + run[i].at - 8U, 8U); off += by; }
        st[i] = (TrjittPathBytes){ !run[i].moves && off < 8ULL ? TRJITT_PATH_LAMPORTS : off - 8ULL, FROM(run[i].acct), run[i].len, (uint32_t)logged + run[i].at, 0U };
    }
    TrjittPathAdjust *aj = (TrjittPathAdjust *)(void *)(base + adjust);
    for (uint32_t i = 0U; i < f->n_adjust; i++) aj[i] = (TrjittPathAdjust){ (uint32_t)logged + f->adjust[i].at, f->adjust[i].move };
    #undef FROM
    return 1;
}

int trjitt_path_take_chunks(TrjittPathReceipt *r, const uint64_t same[2], const uint64_t *dirty_chunks, const TrjittPathAccount *ac,
                            void (*write)(void *user, uint32_t account, uint64_t offset, const void *bytes, uint64_t len), void *user, uint32_t *why) {
    if (!r || !r->size || !same || (!ac && !write)) return 0;
    uint8_t *const base = (uint8_t *)r;
    uint8_t shift[TRJITT_SIM_MAX_TX_ACCOUNTS];
    memset(shift, 0xFF, sizeof(shift));
    uint32_t a = 0U;
    #define SAME(a_) ((same[(a_) >> 6] >> ((a_) & 63U)) & 1ULL)
    #define NO(a_) do { if (why) *why = (a_); return 0; } while (0)
    const TrjittPathForm *fo = (const TrjittPathForm *)(const void *)(base + r->form);
    for (uint32_t i = 0U; i < r->n_form; i++) {
        a = fo[i].account;
        if (a >= TRJITT_SIM_MAX_TX_ACCOUNTS) NO(a);
        if (SAME(a)) continue;
        if (!ac || ((r->whole[a >> 6] >> (a & 63U)) & 1ULL) || ac[a].program || ac[a].data_len != fo[i].data_len || !ac[a].executable != !fo[i].executable || memcmp(ac[a].owner, fo[i].owner, 32U) != 0) NO(a);
        shift[a] = (uint8_t)trjitt_path_chunk_shift(fo[i].data_len);
    }
    const TrjittPathBytes *re = (const TrjittPathBytes *)(const void *)(base + r->read);
    for (uint32_t i = 0U; i < r->n_read; i++) {
        a = re[i].account;
        if (a >= TRJITT_SIM_MAX_TX_ACCOUNTS) NO(a);
        if (SAME(a)) continue;
        if (re[i].offset == TRJITT_PATH_LAMPORTS) {
            if (!ac || !ac[a].lamports || memcmp(ac[a].lamports, base + re[i].at, re[i].len) != 0) NO(a);
        } else {
            if (dirty_chunks && shift[a] != 0xFFU) {
                const uint64_t dc = dirty_chunks[a];
                if (dc != UINT64_MAX && (trjitt_path_chunk_range_mask(re[i].offset, re[i].len, shift[a]) & dc) == 0ULL) continue;
            }
            if (re[i].len && (!ac || !ac[a].data || memcmp(ac[a].data + re[i].offset, base + re[i].at, re[i].len) != 0)) NO(a);
        }
    }
    const TrjittPathMove *mo = (const TrjittPathMove *)(const void *)(base + r->move);
    #define NOW(i_) __extension__ ({ uint64_t v_; memcpy(&v_, mo[i_].offset == TRJITT_PATH_LAMPORTS ? (const uint8_t *)ac[mo[i_].account].lamports : ac[mo[i_].account].data + mo[i_].offset, 8U); v_; })
    for (uint32_t i = 0U; i < r->n_move; i++) {
        a = mo[i].account;
        if (a >= TRJITT_SIM_MAX_TX_ACCOUNTS) NO(a);
        if (SAME(a)) continue;
        if (mo[i].offset != TRJITT_PATH_LAMPORTS && dirty_chunks && shift[a] != 0xFFU) {
            const uint64_t dc = dirty_chunks[a];
            if (dc != UINT64_MAX && (trjitt_path_chunk_range_mask(mo[i].offset, 8ULL, shift[a]) & dc) == 0ULL) continue;
        }
        if (!ac || (mo[i].offset == TRJITT_PATH_LAMPORTS ? !ac[a].lamports : !ac[a].data)) NO(a);
        const uint64_t now = NOW(i);
        if (now != mo[i].found && !trjitt_early_room_ok(mo[i].least, mo[i].most, now)) NO(a);
    }
    const TrjittPathAdjust *aj = (const TrjittPathAdjust *)(const void *)(base + r->adjust);
    for (uint32_t i = 0U; i < r->n_adjust; i++) if (aj[i].move >= r->n_move) NO(0U);
    const TrjittPathBytes *st = (const TrjittPathBytes *)(const void *)(base + r->store);
    if (!write) {
        for (uint32_t i = 0U; i < r->n_store; i++) {
            const uint32_t sa = st[i].account;
            if (!ac || sa >= TRJITT_SIM_MAX_TX_ACCOUNTS || (st[i].offset == TRJITT_PATH_LAMPORTS ? !ac[sa].lamports : (st[i].len && !ac[sa].data))) NO(sa);
        }
    }
    /* it stands */
    for (uint32_t i = 0U; i < r->n_adjust; i++) {
        const uint32_t m = aj[i].move;
        const uint32_t ma = mo[m].account;
        uint64_t put;
        if (SAME(ma)) continue;
        if (mo[m].offset != TRJITT_PATH_LAMPORTS && dirty_chunks && shift[ma] != 0xFFU) {
            const uint64_t dc = dirty_chunks[ma];
            if (dc != UINT64_MAX && (trjitt_path_chunk_range_mask(mo[m].offset, 8ULL, shift[ma]) & dc) == 0ULL) continue;
        }
        memcpy(&put, base + aj[i].at, 8U);
        put = trjitt_early_balance(mo[m].found, put, NOW(m));
        memcpy(base + aj[i].at, &put, 8U);
    }
    for (uint32_t i = 0U; i < r->n_store; i++) {
        if (write) write(user, st[i].account, st[i].offset, base + st[i].at, st[i].len);
        else if (st[i].len) memcpy(st[i].offset == TRJITT_PATH_LAMPORTS ? (uint8_t *)ac[st[i].account].lamports : ac[st[i].account].data + st[i].offset, base + st[i].at, st[i].len);
    }
    r->size = 0U;
    return 1;
    #undef NOW
    #undef NO
    #undef SAME
}

int trjitt_path_take(TrjittPathReceipt *r, const uint64_t same[2], const TrjittPathAccount *ac,
                     void (*write)(void *user, uint32_t account, uint64_t offset, const void *bytes, uint64_t len), void *user, uint32_t *why) {
    return trjitt_path_take_chunks(r, same, NULL, ac, write, user, why);
}
