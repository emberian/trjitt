// The CPI service: sol_invoke_signed_c and sol_invoke_signed_rust for any caller and any installed
// callee. It runs lanes parked at ACO_STATUS_YIELD_CPI and callee lanes that have finished.
//
// A callee runs in the lane `lanesPerLevel` above its caller's, with its own stack, heap and input
// region, so every execution tier and the scheduler treat it as an ordinary lane.
//
// The callee's input region is a pure function of the caller's layout, the callee, the instruction
// data length and the account metas. The host builds that layout once per distinct combination (its
// segment tables, a skeleton image and a list of word runs to move) and this shader matches the
// call against the ones it has; a call it cannot match posts its signature for the host.
//
// The service completes only calls whose every check it can prove. Anything else (privilege
// escalation, an AccountInfo that does not point at the serialized account, a changed owner or
// length, unbalanced lamports, an unknown native program) ends as ACO_STATUS_NEEDS_CPU, and the CPU
// engine decides what the guest would have seen.

const uint SIG_MAX_METAS = 64u;
const uint META_SIGNER = 1u << 24, META_WRITABLE = 1u << 25;
const uint RUN_BACK = 0x80000000u, RUN_NO_IN = 0x40000000u, RUN_LEN = 0x3fffffffu;

uint lanesPerLevel() { return (cfg.flagsAndProg >> 16) * 32u; }
uint laneIdxOf(uint lid) { return (lid & ~31u) * (ZONE_COW + cfg.cowLines * 17u) + (lid & 31u); }
#define X_LD32(b, w)    (lane_w[(b) + ((w) << 5)])
#define X_ST32(b, w, v) (lane_w[(b) + ((w) << 5)] = (v))

uint64_t rd64(uint64_t a) { return memoryOpCold(a, 8u, false, 0ul); }
uint rdByte(uint64_t a)   { return uint(memoryOpCold(a, 1u, false, 0ul)); }
bool charge(uint n) {
    if (cu < int64_t(n)) { cu = 0; code = ACO_STATUS_OUT_OF_CU; return false; }
    cu -= int64_t(n);
    return true;
}
bool decline() { if (code == ACO_STATUS_OK) code = ACO_STATUS_NEEDS_CPU; return false; }
uint stageOf(uint prog, uint at) {
    uvec4 p = prog_arena[4u + 4u * prog];
    return at < p.y ? (prog_arena[p.x + at].x >> 16) : 0u;
}

// System transfer on the caller's own accounts. `sig` metas are at HASH_SCRATCH + 3.
bool systemTransfer(uint table, uint n, uint64_t data, uint len) {
    if (!charge(150u)) return false;
    if (n != 2u || len != 12u || uint(memoryOpCold(data, 4u, false, 0ul)) != 2u) return decline();
    uint64_t amount = rd64(data + 4ul);
    uint m0 = L_LD32(HASH_SCRATCH + 3u), m1 = L_LD32(HASH_SCRATCH + 4u);
    uint a0 = m0 & 0xffffffu, a1 = m1 & 0xffffffu;
    if (code != ACO_STATUS_OK || (m0 & (META_SIGNER | META_WRITABLE)) != (META_SIGNER | META_WRITABLE) ||
        (m1 & META_WRITABLE) == 0u) return decline();
    uvec4 e0 = shared_arena[(table >> 2) + 2u * a0], e1 = shared_arena[(table >> 2) + 2u * a1];
    uint h0 = ZONE_PRIV + e0.y, h1 = ZONE_PRIV + e1.y, owner = e0.w;
    [[dont_unroll]] for (uint k = 0u; k < 8u; k++) owner |= L_LD32(h0 + 10u + k);
    uint64_t b0 = L_LD64(h0 + 18u), b1 = L_LD64(h1 + 18u);
    if (owner != 0u || b0 < amount || ~b1 < amount) return decline();
    if (a0 != a1) {
        uint s0 = ZONE_PRIV + shared_arena[(table >> 2) + 2u * a0 + 1u].x;
        uint s1 = ZONE_PRIV + shared_arena[(table >> 2) + 2u * a1 + 1u].x;
        L_ST64(h0 + 18u, b0 - amount); L_ST64(s0, b0 - amount);
        L_ST64(h1 + 18u, b1 + amount); L_ST64(s1, b1 + amount);
    }
    r0 = 0ul;
    retDataLen = 0u;
    code = ACO_STATUS_YIELD_COLD;
    return true;
}

// A plain token transfer between two of the caller's accounts, without running the callee.
//
// The host writes a description into a callee layout when the callee is one of the two token programs
// by the SHA-256 of its ELF, and the layout's accounts, privileges and extensions leave the program
// one thing to do (token_transfer in trjitt_gpu_quote.c). uvec4s from `d`:
//   0: 1 fee | 2 native (lamports move too) | 4 no transfer, see below; conditions, amount words of source and destination
//   1: source's lamports and their snapshot, the destination's
//   2: byte of the destination's withheld fee, basis points, maximum fee (u64)
//   3: 1 + units of a transfer whose fee is below the maximum, at the maximum; 0 not known yet,
//      0xffffffff never use
//   4: instruction tag | decimals << 8, mask of the two
//   5..: conditions (word, mask, value): the lane has to hold these for the transfer to succeed the
//      usual way
// All words are the caller's, relative to ZONE_PRIV. What is not a plain successful transfer runs in
// the callee as before.
//
// What a transfer costs depends on its amount only in the ways excluded or told apart here (0, a
// product no longer than the divisor, the fee at, below or above the maximum): quote_bench --suites k
// sweeps the amounts. The units themselves are not written down anywhere: the first calls through a layout run the callee, and
// finishCpi compares each with what this function makes of the same call (`learn`), to the last
// word the callee could write. The host allows the short cut once all of them agree.
//
// `ix` holds the first three words of the instruction data. Returns 1 + units after applying the
// transfer, or 0 with nothing changed; with `learn`, 1 for applied. `cls` is the class of its cost.
//
// Bit 4 describes a call that changes nothing: Anchor's emit_cpi!, whose instruction data is the
// event. The host has shown that all calls through the layout that begin with the tag do the same
// (event_call in trjitt_gpu_quote.c); only the tag and the units are left to check.
const uint TF_FEE = 1u, TF_NATIVE = 2u, TF_EVENT = 4u;
uint tokenTransfer(uint d, uvec3 ix, bool learn, out uint cls) {
    uvec4 t0 = shared_arena[d], t1 = shared_arena[d + 1u], t2 = shared_arena[d + 2u], t3 = shared_arena[d + 3u], t4 = shared_arena[d + 4u];
    cls = 0u;
    if (t0.x == TF_EVENT) {
        if (ix.x != 0x2ea545e4u || ix.y != 0x1d9acb51u) return 0u;
        return learn ? uint(t3.x == 0u) : ((t3.x == 0u || t3.x == 0xffffffffu || cu <= int64_t(t3.x)) ? 0u : t3.x);
    }
    uint64_t amount = pair64((ix.x >> 8) | (ix.y << 24), (ix.y >> 8) | (ix.z << 24)), fee = 0ul;
    // 2^48 keeps the fee's product in 64 bits, where the program divides in constant time
    if ((((ix.x & 255u) | (ix.z & 0xff00u)) & t4.y) != t4.x || amount == 0ul || amount >= (1ul << 48)) return 0u;
    if ((t0.x & TF_FEE) != 0u) {
        uint64_t most = pair64(t2.z, t2.w), top = amount * uint64_t(t2.y) + 9999ul;
        if (top < 16384ul) return 0u; // no longer than the divisor in bits: the program's division goes another way
        fee = top / 10000ul;
        if (fee == most) return 0u;
        if (fee > most) { fee = most; cls = 1u; }
    }
    uint cost = t3[cls];
    if (learn ? cost != 0u : (cost == 0u || cost == 0xffffffffu || cu <= int64_t(cost))) return 0u;
    uint diff = 0u;
    [[dont_unroll]] for (uint c = 0u; c < t0.y; c += 4u) {
        uvec4 k[4];
        [[unroll]] for (uint j = 0u; j < 4u; j++) k[j] = shared_arena[d + 5u + min(c + j, t0.y - 1u)];
        [[unroll]] for (uint j = 0u; j < 4u; j++) diff |= (L_LD32(ZONE_PRIV + k[j].x) & k[j].y) ^ k[j].z;
    }
    uint s = ZONE_PRIV + t0.z, r = ZONE_PRIV + t0.w, sl = ZONE_PRIV + t1.x, rl = ZONE_PRIV + t1.z;
    uint64_t sb = L_LD64(s), rb = L_LD64(r), sn = L_LD64(sl), rn = L_LD64(rl), held = 0ul;
    bool native = (t0.x & TF_NATIVE) != 0u;
    if (diff != 0u || sb < amount || ~rb < amount || (native && (sn < amount || ~rn < amount))) return 0u;
    if ((t0.x & TF_FEE) != 0u) {
        uint w = ZONE_PRIV + (t2.x >> 2), sh = (t2.x & 3u) * 8u; // extensions are packed: never on a word
        uint a = L_LD32(w), b = L_LD32(w + 1u), c = L_LD32(w + 2u);
        held = pair64((a >> sh) | (b << (32u - sh)), (b >> sh) | (c << (32u - sh)));
        if (~held < fee) return 0u;
        held += fee;
        uint lo = uint(held), hi = uint(held >> 32), keep = (1u << sh) - 1u;
        L_ST32(w, (a & keep) | (lo << sh)); L_ST32(w + 1u, (lo >> (32u - sh)) | (hi << sh)); L_ST32(w + 2u, (c & ~keep) | (hi >> (32u - sh)));
    }
    L_ST64(s, sb - amount); L_ST64(r, rb + (amount - fee));
    if (native) {
        L_ST64(sl, sn - amount); L_ST64(ZONE_PRIV + t1.y, sn - amount);
        L_ST64(rl, rn + amount); L_ST64(ZONE_PRIV + t1.w, rn + amount);
    }
    return learn ? 1u : cost;
}

// Tell the host what the callee really charged for a transfer tokenTransfer() has described
const uint COST_SLOTS = 64u;
void postCost(uint child, uint cls, uint units, bool wrong) {
    uint q = cfg.laneBase + ((cfg.laneCount + 31u) >> 5) + MEMO_REQ_WORDS + MEMO_Q * (1u + MEMO_REC);
    uint key = 1u + ((child << 1) | cls);
    [[dont_unroll]] for (uint p = 0u; p < 8u; p++) {
        uint slot = (((key * 0x9e3779b1u) >> 26) + p) & (COST_SLOTS - 1u);
        uint was = atomicCompSwap(lane_w[q + slot], 0u, key);
        if (was != 0u && was != key) continue;
        atomicMax(lane_w[q + COST_SLOTS + 2u * slot], wrong ? 0xffffffffu : units + 1u);
        atomicMax(lane_w[q + COST_SLOTS + 2u * slot + 1u], ~units);
        return;
    }
}

#ifdef ACO_PDA_MEMO
// The signer addresses of this call, from the memo. False sends the lane to the crypto service,
// which derives them (or refuses the call) and posts what it derived.
bool signersFromMemo() {
    uint n = uint(r5), wOff, rel, span;
    if (r5 > 4ul || cfg.frameWords < 512u || !resolveSpan(r4, n * 16u, false, wOff, rel, span)) return false;
    [[dont_unroll]] for (uint job = 0u; job < n; job++) {
        uint64_t list = rd64(r4 + uint64_t(job * 16u)), count = rd64(r4 + uint64_t(job * 16u + 8u));
        if (code != ACO_STATUS_OK) return false;
        uint h, kw = pdaKey(2u, list, count, 0ul, true);
        uint e = (kw != 0u) ? pdaMemoFind(kw, h) : 0u;
        if (e == 0u) return false;
        [[dont_unroll]] for (uint k = 0u; k < 8u; k++) L_ST32(SIGNER_BASE + job * 8u + k, sharedLoad32(e + 1u + kw + k));
    }
    return true;
}
#endif

// Ten consecutive words of a window from word `w`, with the index held at `last` so that every load
// is inside the resolved span. One branch on the window's source, then loads nothing separates:
// they are in flight together, where a load per call would cost a round trip each.
void winWords10(uint winOff, uint w, uint last, out uint v[10]) {
    uint base = winOff & WIN_OFF_MASK, tag = winOff & 0xc0000000u;
    if (tag == WIN_SRC_LANE) {
        [[unroll]] for (uint j = 0u; j < 10u; j++) v[j] = L_LD32(base + min(w + j, last));
    } else if (tag == WIN_SRC_SHARED) {
        [[unroll]] for (uint j = 0u; j < 10u; j++) v[j] = sharedLoad32(base + min(w + j, last));
    } else {
        [[unroll]] for (uint j = 0u; j < 10u; j++) v[j] = progWordLoad32(base + min(w + j, last));
    }
}

// The 34 bytes at byte `b` of a window, at any alignment: a 32-byte key as eight words, and the two
// bytes after it (the flags of a Rust AccountMeta)
void winKey(uint winOff, uint b, uint last, out uint k[8], out uint tail) {
    uint v[10];
    winWords10(winOff, b >> 2, last, v);
    uint s = (b & 3u) * 8u, c = (32u - s) & 31u;
    [[unroll]] for (uint j = 0u; j < 8u; j++) k[j] = (s == 0u) ? v[j] : ((v[j] >> s) | (v[j + 1u] << c));
    tail = ((s == 0u) ? v[8] : ((v[8] >> s) | (v[9] << c))) & 0xffffu;
}

// A 32-byte key anywhere in guest memory; false when it is not readable as one span
bool keyOf(uint64_t ptr, out uint k[8]) {
    uint w, rel, span, tail;
    if (!resolveSpan(ptr, 32u, false, w, rel, span) || span < 32u) return false;
    winKey(w, rel, (rel + span - 1u) >> 2, k, tail);
    return true;
}

// The first account at or after `from` whose key begins with k0..k2, or nAcc. The account table keeps
// those three words beside each entry, so the search loads four entries per turn and nothing else.
uint findAccount(uint table, uint nAcc, uint from, uint k0, uint k1, uint k2) {
    [[dont_unroll]] for (uint a = from; a < nAcc; a += 4u) {
        uvec4 t[4];
        [[unroll]] for (uint j = 0u; j < 4u; j++) t[j] = shared_arena[table + 2u * min(a + j, nAcc - 1u) + 1u];
        [[unroll]] for (uint j = 0u; j < 4u; j++) {
            if (a + j < nAcc && t[j].y == k0 && t[j].z == k1 && t[j].w == k2) return a + j;
        }
    }
    return nAcc;
}

// The first AccountInfo at or after `from` whose key pointer is 0x4_0000_0000 + want, or nInfo.
// `first` is the array's first word in its window, `sw` an AccountInfo's size in words.
uint findInfo(uint win, uint first, uint sw, uint nInfo, uint from, uint want) {
    if ((win & 0xc0000000u) == WIN_SRC_LANE) {
        uint base = (win & WIN_OFF_MASK) + first;
        [[dont_unroll]] for (uint j = from; j < nInfo; j += 4u) {
            uint lo[4], hi[4];
            [[unroll]] for (uint t = 0u; t < 4u; t++) {
                uint c = min(j + t, nInfo - 1u);
                lo[t] = L_LD32(base + c * sw); hi[t] = L_LD32(base + c * sw + 1u);
            }
            [[unroll]] for (uint t = 0u; t < 4u; t++) if (j + t < nInfo && lo[t] == want && hi[t] == 4u) return j + t;
        }
        return nInfo;
    }
    [[dont_unroll]] for (uint j = from; j < nInfo; j++) {
        if (readWinWord(win, first + j * sw) == want && readWinWord(win, first + j * sw + 1u) == 4u) return j;
    }
    return nInfo;
}

// Words [dst, dst + n) of lane `toBase` <- words [src, src + n) of lane `fromBase`, eight per turn
void copyLane(uint toBase, uint dst, uint fromBase, uint src, uint n) {
    [[dont_unroll]] for (uint w = 0u; w < n; w += 8u) {
        uint v[8];
        [[unroll]] for (uint j = 0u; j < 8u; j++) v[j] = X_LD32(fromBase, src + min(w + j, n - 1u));
        [[unroll]] for (uint j = 0u; j < 8u; j++) if (w + j < n) X_ST32(toBase, dst + w + j, v[j]);
    }
}

// Callee lane `cb` of the current lane, for the layout `child`: its memory, except instruction data
// that a CPI has to copy
void loadCallee(uint cb, uint child) {
    uvec4 c2 = shared_arena[child + 2u], c4 = shared_arena[child + 4u];
    uint pb = laneBaseIdx;
    // Callee lane: stack and heap cleared where its last call wrote, then the skeleton image
    // and the account words that live in the caller
    laneBaseIdx = cb;
    clearTouched();
    copyFromShared(ZONE_PRIV, c2.x, c2.y);
    [[dont_unroll]] for (uint e = 0u; e < c4.y; e++) {
        uint t = c4.x + 3u * e, dst = ZONE_PRIV + sharedLoad32(t), src = ZONE_PRIV + sharedLoad32(t + 1u), c = sharedLoad32(t + 2u);
        if ((c & RUN_NO_IN) != 0u) continue;
        copyLane(cb, dst, pb, src, c & RUN_LEN);
    }
    laneBaseIdx = pb;
}
// ... and its header: `prog` at `level`, about to run its first instruction
void armCallee(uint cb, uint child, uint prog, uint level, uint lid) {
    uvec4 pr = prog_arena[4u + 4u * prog];
    uint64_t sp = 0x200000000ul + ((pr.w == 1u || pr.w == 2u) ? uint64_t(cfg.stackWords * 4u) : 4096ul);
    X_ST32(cb, 0u, child);
    X_ST32(cb, 2u, uint(uint64_t(cu))); X_ST32(cb, 3u, uint(uint64_t(cu) >> 32));
    [[dont_unroll]] for (uint w = 4u; w < 24u; w++) X_ST32(cb, w, 0u);
    X_ST32(cb, 7u, 4u);                             // r1 = start of the input region
    X_ST32(cb, 8u, shared_arena[child].z); X_ST32(cb, 9u, 4u);       // r2 = instruction data
    X_ST32(cb, 24u, uint(sp)); X_ST32(cb, 25u, uint(sp >> 32));
    X_ST32(cb, 26u, pr.z);
    X_ST32(cb, 27u, (prog << 16) | (level << 24));
    X_ST32(cb, 28u, 0u); X_ST32(cb, 29u, 0u); X_ST32(cb, 30u, 0u); X_ST32(cb, 31u, 1u);
    [[unroll]] for (uint k = 0u; k < 16u; k++) X_ST32(cb, HDR_STK_TOUCH + k, 0u); X_ST32(cb, HDR_HEAP_TOUCH, 0u);
    X_ST32(cb, HDR_PARENT, lid + 1u);
    X_ST32(cb, HDR_ACCT_TOUCH, 0u); X_ST32(cb, HDR_ACCT_TOUCH_HI, 0u);
    X_ST32(cb, HDR_NEXT, 0u); X_ST32(cb, HDR_CHAIN, 0u);
    X_ST32(cb, 1u, laneWord(ACO_STATUS_YIELD_COLD, stageOf(prog, pr.z)));
}

bool invokeCpi(uint lid) {
    bool rust = ((L_LD32(28u) & 255u) == 21u);
    uint per = lanesPerLevel();
    uvec4 ph3 = shared_arena[patVecOff + 3u];
    uint table = ph3.x >> 2, nAcc = ph3.y, img = shared_arena[patVecOff + 2u].x;
    if (nAcc == 0u || cfg.frameWords < 512u) return decline();
    if (!charge(946u)) return false;
    // The instruction: Rust { accounts: ptr, cap, len; data: ptr, cap, len; program_id: [u8; 32] },
    // C { program_id: ptr; accounts: ptr, len; data: ptr, len }
    uint sWin, sRel, sSpan, sLen = rust ? 80u : 40u, h[10];
    if (!resolveSpan(r1, sLen, false, sWin, sRel, sSpan) || sSpan < sLen || (sRel & 3u) != 0u) return decline();
    winWords10(sWin, sRel >> 2, (sRel + sLen - 1u) >> 2, h);
    uint64_t list = rust ? pair64(h[0], h[1]) : pair64(h[2], h[3]), n64 = pair64(h[4], h[5]), data = pair64(h[6], h[7]);
    uint64_t len64 = pair64(h[8], h[9]), key = rust ? r1 + 48ul : pair64(h[0], h[1]);
    if (rust) len64 = pair64(readWinWord(sWin, (sRel >> 2) + 10u), readWinWord(sWin, (sRel >> 2) + 11u));
    if (n64 > uint64_t(SIG_MAX_METAS) || len64 > 1024ul || r3 > 128ul) return decline();
    uint n = uint(n64), len = uint(len64), nInfo = uint(r3);
    if (!charge(len / 250u + n * 34u / 250u + nInfo * 80u / 250u)) return false;
    if (!verifyAccounts()) return decline();

    // Which program
    uint pk[8], prog = 0xffffffffu, any = 0u;
    if (!keyOf(key, pk)) return decline();
    [[unroll]] for (uint j = 0u; j < 8u; j++) any |= pk[j];
    [[dont_unroll]] for (uint p = 0u; p < 16u && any != 0u; p++) {
        uvec4 a = prog_arena[4u + 4u * p + 2u], b = prog_arena[4u + 4u * p + 3u];
        if (prog_arena[4u + 4u * p].y != 0u && a == uvec4(pk[0], pk[1], pk[2], pk[3]) && b == uvec4(pk[4], pk[5], pk[6], pk[7])) { prog = p; break; }
    }
    if (any != 0u && prog == 0xffffffffu) return decline();

    // The meta and AccountInfo arrays, each resolved once. One that is not a single span, or
    // AccountInfos off a word boundary, is the CPU's.
    uint mWin = 0u, mRel = 0u, mSpan = 0u, mSize = rust ? 34u : 16u;
    uint iWin = 0u, iRel = 0u, iSpan = 0u, iSize = rust ? 48u : 56u;
    if (n != 0u && (!resolveSpan(list, n * mSize, false, mWin, mRel, mSpan) || mSpan < n * mSize ||
                    (!rust && (mRel & 3u) != 0u))) return decline();
    if (nInfo != 0u && (!resolveSpan(r2, nInfo * iSize, false, iWin, iRel, iSpan) || iSpan < nInfo * iSize ||
                        (iRel & 3u) != 0u)) return decline();
    uint mLast = (mRel + mSpan - 1u) >> 2, iLast = (iRel + iSpan - 1u) >> 2;

    // Metas: i == n stands for the program account itself
    uint sig = HASH_SCRATCH, nameCost = 0u, sigHash = 0x811c9dc5u;
    uint seen[8] = uint[](0u, 0u, 0u, 0u, 0u, 0u, 0u, 0u);
    [[dont_unroll]] for (uint i = 0u; i <= n; i++) {
        uint k[8] = pk, flags = 0u;
        if (i < n) {
            uint sg, wr;
            if (rust) {
                uint tail;
                winKey(mWin, mRel + 34u * i, mLast, k, tail);
                sg = tail & 255u; wr = tail >> 8;
            } else {
                uint v[10];
                winWords10(mWin, (mRel >> 2) + 4u * i, mLast, v);
                wr = v[2] & 255u; sg = (v[2] >> 8) & 255u;
                if (!keyOf(pair64(v[0], v[1]), k)) return decline();
            }
            if ((sg | wr) > 1u) return decline();
            flags = (sg != 0u ? META_SIGNER : 0u) | (wr != 0u ? META_WRITABLE : 0u);
        }
        // The account with this key: the first one whose whole key matches (keys of the caller's
        // accounts equal the template's, which verifyAccounts has just checked)
        uint a = 0u;
        uvec4 e = uvec4(0u);
        [[dont_unroll]] for (;;) {
            a = findAccount(table, nAcc, a, k[0], k[1], k[2]);
            if (a == nAcc) return decline();
            e = shared_arena[table + 2u * a];
            uint kb = img + e.y + 2u, diff = 0u;
            [[unroll]] for (uint j = 3u; j < 8u; j++) diff |= sharedLoad32(kb + j) ^ k[j];
            if (diff == 0u) break;
            a++;
        }
        if ((e.z >> 8) != a || (i < n && (e.z & 16u) != 0u)) return decline(); // bit 4: data lives in overlay lines
        if (i == n) { if ((e.z & 4u) == 0u && prog != 0xffffffffu) return decline(); break; }
        if ((flags & META_WRITABLE) != 0u && (e.z & 2u) == 0u) return decline();
        if ((flags & META_SIGNER) != 0u && (e.z & 1u) == 0u) {
            bool ok = false;
            [[dont_unroll]] for (uint s = 0u; s < uint(r5) && !ok; s++) {
                uint diff = 0u;
                [[unroll]] for (uint j = 0u; j < 8u; j++) diff |= L_LD32(SIGNER_BASE + 8u * s + j) ^ k[j];
                ok = (diff == 0u);
            }
            if (!ok) return decline();
        }
        bool first = (seen[a >> 5] & (1u << (a & 31u))) == 0u;
        seen[a >> 5] |= 1u << (a & 31u);
        L_ST32(sig + 3u + i, a | flags);
        sigHash = (sigHash ^ (a | flags)) * 0x01000193u;
        if (!first) continue;
        nameCost += e.w / 250u;
        if ((e.z & 4u) != 0u) continue; // executable accounts need no AccountInfo
        // The caller's AccountInfo for this key must point into the serialized account
        uint64_t at = 0x400000000ul + uint64_t(e.x);
        bool found = false;
        [[dont_unroll]] for (uint j = 0u; j < nInfo && !found; j++) {
            j = findInfo(iWin, iRel >> 2, iSize >> 2, nInfo, j, e.x + 8u);
            if (j == nInfo) break;
            uint v[10];
            winWords10(iWin, (iRel >> 2) + j * (iSize >> 2), iLast, v);
            uint64_t lam = pair64(v[2], v[3]), slice = pair64(v[4], v[5]), third = pair64(v[6], v[7]);
            if (rust) {
                // Rc<RefCell<&mut u64>> and Rc<RefCell<&mut [u8]>>: counts and borrow flag, then the reference
                uint lw, lr, ls, dw, dr, ds;
                if (!resolveSpan(lam + 24ul, 8u, false, lw, lr, ls) || !resolveSpan(slice + 24ul, 16u, false, dw, dr, ds) ||
                    ls < 8u || ds < 16u || ((lr | dr) & 3u) != 0u) return decline();
                uint q0 = readWinWord(lw, lr >> 2), q1 = readWinWord(lw, (lr >> 2) + 1u);
                uint q2 = readWinWord(dw, dr >> 2), q3 = readWinWord(dw, (dr >> 2) + 1u);
                uint q4 = readWinWord(dw, (dr >> 2) + 2u), q5 = readWinWord(dw, (dr >> 2) + 3u);
                found = pair64(q0, q1) == at + 72ul && pair64(q2, q3) == at + 88ul && pair64(q4, q5) == uint64_t(e.w) && third == at + 40ul;
            } else {
                found = lam == at + 72ul && slice == uint64_t(e.w) && third == at + 88ul && pair64(v[8], v[9]) == at + 40ul;
            }
            if (code != ACO_STATUS_OK) return decline();
        }
        if (!found) return decline();
    }
    if (!charge(nameCost)) return false;
    if (prog == 0xffffffffu) return systemTransfer(ph3.x, n, data, len);
    if (cpiLevel >= 4u || lid + per >= cfg.laneCount) return decline();
    L_ST32(sig + 0u, prog); L_ST32(sig + 1u, len); L_ST32(sig + 2u, n);
    sigHash = (sigHash ^ prog) * 0x01000193u;
    sigHash = (sigHash ^ len) * 0x01000193u;
    sigHash = (sigHash ^ n) * 0x01000193u;

    // The layout built for this signature: its hash picks the candidate, a full compare confirms it
    uint child = 0xffffffffu;
    [[dont_unroll]] for (uint d = 0u; d < ph3.w; d++) {
        uint cand = sharedLoad32(ph3.z + d);
        if (cand == 0u) break;
        uint sw = shared_arena[cand + 4u].w, diff = 0u;
        if (sharedLoad32(sw - 1u) != sigHash) continue; // kept in the word ahead of the signature
        [[dont_unroll]] for (uint j = 0u; j < 3u + n && diff == 0u; j += 8u) {
            [[unroll]] for (uint t = 0u; t < 8u; t++) {
                uint c = min(j + t, 2u + n);
                diff |= sharedLoad32(sw + c) ^ L_LD32(sig + c);
            }
        }
        if (diff == 0u) { child = cand; break; }
    }
    if (child == 0xffffffffu) {
        // Post the signature and leave the lane as it was: it is retried once the host has answered.
        // Requests follow this stage's group list: a count, then 8 records of 4 + 64 words.
        uint req = cfg.laneBase + ((cfg.laneCount + 31u) >> 5);
        uint slot = atomicAdd(lane_w[req], 1u);
        if (slot < 8u) {
            uint w = req + 1u + slot * 68u;
            lane_w[w] = patVecOff;
            [[dont_unroll]] for (uint j = 0u; j < 3u + n; j++) lane_w[w + 1u + j] = L_LD32(sig + j);
        }
        return false;
    }

    uint cb = laneIdxOf(lid + per);
    uvec4 c4 = shared_arena[child + 4u], c5 = shared_arena[child + 5u];
    uint dWin, dRel, dSpan, ixw = ZONE_PRIV + c4.z;
    bool whole = len != 0u && resolveSpan(data, len, false, dWin, dRel, dSpan) && dSpan >= len;
    if (c5.x != 0u && whole) {
        uint v[8], cls;
        winWords8(dWin, dRel, (dRel + len - 1u) >> 2, v);
        uint cost = tokenTransfer(c5.x, uvec3(v[0], v[1], v[2]), false, cls);
        if (cost != 0u) {
            cu -= int64_t(cost - 1u);
            r0 = 0ul;
            retDataLen = 0u;
            L_ST32(31u, L_LD32(31u) + 1u);
            code = ACO_STATUS_YIELD_COLD;
            return true;
        }
    }
    loadCallee(cb, child);
    if (whole && (dRel & 3u) == 0u) {
        uint nw = len >> 2, dLast = (dRel + len - 1u) >> 2;
        [[dont_unroll]] for (uint j = 0u; j < nw; j += 8u) {
            uint v[8];
            winWords8(dWin, dRel + 4u * j, dLast, v);
            [[unroll]] for (uint t = 0u; t < 8u; t++) if (j + t < nw) X_ST32(cb, ixw + j + t, v[t]);
        }
        if ((len & 3u) != 0u) {
            uint v = readWinWord(dWin, (dRel >> 2) + nw) & ((1u << ((len & 3u) * 8u)) - 1u);
            X_ST32(cb, ixw + nw, X_LD32(cb, ixw + nw) | v);
        }
    } else {
        code = ACO_STATUS_OK;
        [[dont_unroll]] for (uint j = 0u; j < len; j += 4u) {
            uint v = 0u;
            if (len - j >= 4u) v = uint(memoryOpCold(data + uint64_t(j), 4u, false, 0ul));
            else { [[dont_unroll]] for (uint b = 0u; b < len - j; b++) v |= rdByte(data + uint64_t(j + b)) << (8u * b); }
            uint w = ixw + (j >> 2);
            X_ST32(cb, w, (len - j >= 4u) ? v : (X_LD32(cb, w) | v));
        }
    }
    if (code != ACO_STATUS_OK) return decline();

    armCallee(cb, child, prog, cpiLevel + 1u, lid);
    retDataLen = 0u;
    code = ACO_STATUS_WAIT_CHILD;
    return true;
}

// verifyAccounts for a top-level call: its program may also have closed accounts of its own (no
// lamports, no data, owned by the System program). Their data is cleared, since that is what a later
// read finds. `closedAny` tells whether there were any.
bool closedAny = false;
bool verifyClosing() {
    uvec4 ph3 = shared_arena[patVecOff + 3u];
    uint img = shared_arena[patVecOff + 2u].x;
    uint64_t net = 0ul;
    [[dont_unroll]] for (uint a = 0u; a < ph3.y; a++) {
        uvec4 e = shared_arena[(ph3.x >> 2) + 2u * a];
        if ((e.z >> 8) != a) continue;
        uint h = ZONE_PRIV + e.y, moved = 0u, diff = 0u, left = 0u;
        [[dont_unroll]] for (uint w = 2u; w < 22u; w++) {
            if (w == 18u || w == 19u) continue;
            uint v = L_LD32(h + w), d = v ^ sharedLoad32(img + e.y + w);
            if (w < 10u) moved |= d; else { diff |= d; left |= v; }
        }
        uint64_t was = L_LD64(ZONE_PRIV + shared_arena[(ph3.x >> 2) + 2u * a + 1u].x), now = L_LD64(h + 18u);
        if (moved != 0u) return false;
        if (diff != 0u) {
            if (left != 0u || now != 0ul || (e.z & 26u) != 10u) return false; // writable, owned, data in the lane
            closedAny = true;
            [[dont_unroll]] for (uint w = 0u; w < (e.w + 3u) >> 2; w++) L_ST32(h + 22u + w, 0u);
        }
        if (was != now && ((e.z & 2u) == 0u || (now < was && (e.z & 8u) == 0u))) return false;
        net += now - was;
    }
    return net == 0ul;
}

// A root lane whose call returned success and whose transaction goes on: start the next call one
// level up, exactly like a callee but at stack height 1 and without the cost of a CPI. The lane's
// ZONE_PRIV holds every account the later calls use.
void startNext(uint lid) {
    uint child = L_LD32(HDR_NEXT), cb = laneIdxOf(lid + lanesPerLevel());
    L_ST32(HDR_NEXT, 0u);
    if ((L_LD32(4u) | L_LD32(5u)) != 0u) return;
    patVecOff = L_LD32(0u);
    if (lid + lanesPerLevel() >= cfg.laneCount || !verifyAccounts()) { L_ST32(1u, laneWord(ACO_STATUS_NEEDS_CPU, 0u)); return; }
    cu = int64_t(L_LD64(2u));
    L_ST32(HDR_NEXT, shared_arena[child + 2u].z);
    L_ST32(HDR_CHAIN, 1u);
    loadCallee(cb, child);
    armCallee(cb, child, shared_arena[child].x & 65535u, 0u, lid);
    L_ST32(1u, laneWord(ACO_STATUS_WAIT_CHILD, 0u));
}

// A callee lane has reached a final status: give its results to the caller and make that runnable.
void finishCpi(uint lid, uint parentLid) {
    uint st = L_LD32(1u) & 255u, pb = laneIdxOf(parentLid), cb = laneBaseIdx;
    patVecOff = L_LD32(0u);
    progIdx = (L_LD32(27u) >> 16) & 255u;
    uint r0any = L_LD32(4u) | L_LD32(5u);
    L_ST32(HDR_PARENT, 0u);
    L_ST32(1u, laneWord(ACO_STATUS_RUNNING, 0u));
    uint spent = X_LD32(pb, 2u) - L_LD32(2u); // of a budget that fits 32 bits whenever it is used
    X_ST32(pb, 2u, L_LD32(2u)); X_ST32(pb, 3u, L_LD32(3u));
    X_ST32(pb, 31u, X_LD32(pb, 31u) + L_LD32(31u));
    if (st == ACO_STATUS_OK && r0any != 0u) st = ACO_STATUS_PROG_ERR;
    bool chained = X_LD32(pb, HDR_CHAIN) != 0u;
    if (st == ACO_STATUS_OK && !(chained ? verifyClosing() : verifyAccounts())) st = ACO_STATUS_NEEDS_CPU;
    if (closedAny && X_LD32(pb, HDR_NEXT) != 0u) st = ACO_STATUS_NEEDS_CPU; // later layouts have it open
    if (st != ACO_STATUS_OK) {
        X_ST32(pb, 4u, L_LD32(4u)); X_ST32(pb, 5u, L_LD32(5u));
        X_ST32(pb, 1u, laneWord(st, 0u));
        return;
    }
    uvec4 c4 = shared_arena[patVecOff + 4u], c5 = shared_arena[patVecOff + 5u];
    uint cls = 0u, ixw = ZONE_PRIV + c4.z;
    if (c5.x != 0u && !chained) {
        // Would tokenTransfer() have done the same? Let it, on the caller, and compare every word the
        // callee may have written; the copy below then puts the callee's own results there.
        uvec3 ix = uvec3(L_LD32(ixw), L_LD32(ixw + 1u), L_LD32(ixw + 2u));
        laneBaseIdx = pb;
        bool same = tokenTransfer(c5.x, ix, true, cls) != 0u;
        laneBaseIdx = cb;
        if (same) {
            uint diff = L_LD32(29u) >> 16; // a transfer returns no data
            [[dont_unroll]] for (uint e = 0u; e < c4.y; e++) {
                uint t = c4.x + 3u * e, dst = ZONE_PRIV + sharedLoad32(t), src = ZONE_PRIV + sharedLoad32(t + 1u), c = sharedLoad32(t + 2u);
                if ((c & RUN_BACK) == 0u) continue;
                [[dont_unroll]] for (uint w = 0u; w < (c & RUN_LEN); w++) diff |= L_LD32(dst + w) ^ X_LD32(pb, src + w);
            }
            postCost(patVecOff, cls, spent, diff != 0u);
        }
    }
    [[dont_unroll]] for (uint e = 0u; e < c4.y; e++) {
        uint t = c4.x + 3u * e, dst = ZONE_PRIV + sharedLoad32(t), src = ZONE_PRIV + sharedLoad32(t + 1u), c = sharedLoad32(t + 2u);
        if ((c & RUN_BACK) == 0u) continue;
        copyLane(pb, src, cb, dst, c & RUN_LEN);
    }
    uint rl = L_LD32(29u) >> 16, ret = ZONE_FRAMES + cfg.frameWords - 264u;
    X_ST32(pb, 29u, (X_LD32(pb, 29u) & 65535u) | (rl << 16));
    if (rl != 0u) copyLane(pb, ret, cb, ret, 8u + ((rl + 3u) >> 2));
    X_ST32(pb, 4u, 0u); X_ST32(pb, 5u, 0u);
    if (chained) { X_ST32(pb, HDR_CHAIN, 0u); X_ST32(pb, 1u, laneWord(ACO_STATUS_OK, 0u)); return; }
    X_ST32(pb, 1u, laneWord(ACO_STATUS_YIELD_COLD, stageOf((X_LD32(pb, 27u) >> 16) & 255u, X_LD32(pb, 26u))));
}

void main() {
    uint lid = laneId();
    if (lid >= cfg.laneCount) return;
    laneBaseIdx = laneIdxOf(lid);
    uint word = L_LD32(1u), st = word & 255u, parent = L_LD32(HDR_PARENT);
    if (thisRound(word)) return;
    if (st == ACO_STATUS_YIELD_CPI) {
        if (!initLaneState(true, ACO_STATUS_YIELD_CPI)) return;
#ifdef ACO_PDA_MEMO
        if (r5 != 0ul && (L_LD32(28u) & 256u) == 0u && !signersFromMemo()) {
            L_ST32(1u, laneWord(ACO_STATUS_YIELD_CRYPTO, 0u));
            return;
        }
#endif
        if (!invokeCpi(lid) && code == ACO_STATUS_OK) return; // waiting for its layout
        L_ST32(29u, (heapTop & 65535u) | (retDataLen << 16));
        L_ST64(2u, uint64_t(cu));
        if (code == ACO_STATUS_YIELD_COLD) L_ST64(4u, r0);
        L_ST32(1u, laneWord(code, code == ACO_STATUS_YIELD_COLD ? stageOf(progIdx, pc) : 0u));
    } else if (parent != 0u && (st <= ACO_STATUS_PROG_ERR || st == ACO_STATUS_NEEDS_CPU)) {
        finishCpi(lid, parent - 1u);
    } else if (parent == 0u && st == ACO_STATUS_OK && L_LD32(HDR_NEXT) != 0u) {
        startNext(lid);
    }
}
