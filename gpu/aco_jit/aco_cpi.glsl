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

bool invokeCpi(uint lid) {
    bool rust = (L_LD32(28u) == 21u);
    uint per = lanesPerLevel();
    uvec4 ph3 = shared_arena[patVecOff + 3u];
    uint table = ph3.x, nAcc = ph3.y;
    if (nAcc == 0u || cfg.frameWords < 512u) return decline();
    if (!charge(946u)) return false;
    uint64_t list = rd64(r1 + (rust ? 0ul : 8ul)), n64 = rd64(r1 + 16ul), data = rd64(r1 + 24ul);
    uint64_t len64 = rd64(r1 + (rust ? 40ul : 32ul)), key = rust ? r1 + 48ul : rd64(r1);
    if (code != ACO_STATUS_OK || n64 > uint64_t(SIG_MAX_METAS) || len64 > 1024ul || r3 > 128ul) return decline();
    uint n = uint(n64), len = uint(len64), nInfo = uint(r3);
    if (!charge(len / 250u + n * 34u / 250u + nInfo * 80u / 250u)) return false;
    if (!verifyAccounts()) return decline();

    // Which program, and is it among the accounts this caller was given
    uint k[8], prog = 0xffffffffu, any = 0u;
    [[dont_unroll]] for (uint j = 0u; j < 8u; j++) { k[j] = uint(memoryOpCold(key + uint64_t(4u * j), 4u, false, 0ul)); any |= k[j]; }
    [[dont_unroll]] for (uint p = 0u; p < 16u && any != 0u; p++) {
        uvec4 a = prog_arena[4u + 4u * p + 2u], b = prog_arena[4u + 4u * p + 3u];
        if (prog_arena[4u + 4u * p].y != 0u && a == uvec4(k[0], k[1], k[2], k[3]) && b == uvec4(k[4], k[5], k[6], k[7])) { prog = p; break; }
    }
    if (any != 0u && prog == 0xffffffffu) return decline();

    // Metas: i == n stands for the program account itself
    uint sig = HASH_SCRATCH, nameCost = 0u;
    [[dont_unroll]] for (uint i = 0u; i <= n; i++) {
        uint flags = 0u;
        if (i < n) {
            uint64_t m = list + uint64_t((rust ? 34u : 16u) * i);
            uint64_t kp = rust ? m : rd64(m);
            [[dont_unroll]] for (uint j = 0u; j < 8u; j++) k[j] = uint(memoryOpCold(kp + uint64_t(4u * j), 4u, false, 0ul));
            uint f0 = rdByte(m + (rust ? 32ul : 8ul)), f1 = rdByte(m + (rust ? 33ul : 9ul));
            uint sg = rust ? f0 : f1, wr = rust ? f1 : f0;
            if ((sg | wr) > 1u) return decline();
            flags = (sg != 0u ? META_SIGNER : 0u) | (wr != 0u ? META_WRITABLE : 0u);
        } else {
            [[dont_unroll]] for (uint j = 0u; j < 8u; j++) k[j] = uint(memoryOpCold(key + uint64_t(4u * j), 4u, false, 0ul));
        }
        if (code != ACO_STATUS_OK) return decline();
        uint a = 0u;
        uvec4 e = uvec4(0u);
        [[dont_unroll]] for (; a < nAcc; a++) {
            e = shared_arena[(table >> 2) + 2u * a];
            if ((e.z >> 8) != a) continue; // a repeat of an earlier account
            uint h = ZONE_PRIV + e.y + 2u, j = 0u;
            [[dont_unroll]] while (j < 8u && L_LD32(h + j) == k[j]) j++;
            if (j == 8u) break;
        }
        if (a == nAcc || (i < n && (e.z & 16u) != 0u)) return decline(); // bit 4: data lives in overlay lines
        if (i == n) { if ((e.z & 4u) == 0u && prog != 0xffffffffu) return decline(); break; }
        if ((flags & META_WRITABLE) != 0u && (e.z & 2u) == 0u) return decline();
        if ((flags & META_SIGNER) != 0u && (e.z & 1u) == 0u) {
            bool ok = false;
            [[dont_unroll]] for (uint s = 0u; s < uint(r5) && !ok; s++) {
                uint j = 0u;
                [[dont_unroll]] while (j < 8u && L_LD32(SIGNER_BASE + 8u * s + j) == k[j]) j++;
                ok = (j == 8u);
            }
            if (!ok) return decline();
        }
        bool first = true;
        [[dont_unroll]] for (uint j = 0u; j < i; j++) if ((L_LD32(sig + 3u + j) & 0xffffffu) == a) { first = false; break; }
        L_ST32(sig + 3u + i, a | flags);
        if (!first) continue;
        nameCost += e.w / 250u;
        if ((e.z & 4u) != 0u) continue; // executable accounts need no AccountInfo
        // The caller's AccountInfo for this key must point into the serialized account
        uint64_t at = 0x400000000ul + uint64_t(e.x);
        bool found = false;
        [[dont_unroll]] for (uint j = 0u; j < nInfo && !found; j++) {
            uint64_t q = r2 + uint64_t((rust ? 48u : 56u) * j);
            if (rd64(q) != at + 8ul) continue;
            uint64_t lam = rd64(q + 8ul), slice = rd64(q + 16ul), third = rd64(q + 24ul);
            if (rust) {
                found = rd64(lam + 24ul) == at + 72ul && rd64(slice + 24ul) == at + 88ul &&
                        rd64(slice + 32ul) == uint64_t(e.w) && third == at + 40ul;
            } else {
                found = lam == at + 72ul && slice == uint64_t(e.w) && third == at + 88ul && rd64(q + 32ul) == at + 40ul;
            }
            if (code != ACO_STATUS_OK) return decline();
        }
        if (!found) return decline();
    }
    if (!charge(nameCost)) return false;
    if (prog == 0xffffffffu) return systemTransfer(table, n, data, len);
    if (cpiLevel >= 4u || lid + per >= cfg.laneCount) return decline();
    L_ST32(sig + 0u, prog); L_ST32(sig + 1u, len); L_ST32(sig + 2u, n);

    // The layout built for this signature
    uint child = 0xffffffffu;
    [[dont_unroll]] for (uint d = 0u; d < ph3.w; d++) {
        uint cand = sharedLoad32(ph3.z + d);
        if (cand == 0u) break;
        uint sw = shared_arena[cand + 4u].w, j = 0u;
        [[dont_unroll]] while (j < 3u + n && sharedLoad32(sw + j) == L_LD32(sig + j)) j++;
        if (j == 3u + n) { child = cand; break; }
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

    uvec4 c0 = shared_arena[child], c2 = shared_arena[child + 2u], c4 = shared_arena[child + 4u];
    uint pb = laneBaseIdx, cb = laneIdxOf(lid + per);
    // Callee lane: stack and heap cleared where its last call wrote, then the skeleton image, the
    // account words that live in the caller, and the instruction data
    laneBaseIdx = cb;
    clearTouched();
    [[dont_unroll]] for (uint w = 0u; w < c2.y; w++) L_ST32(ZONE_PRIV + w, sharedLoad32(c2.x + w));
    [[dont_unroll]] for (uint e = 0u; e < c4.y; e++) {
        uint t = c4.x + 3u * e, dst = ZONE_PRIV + sharedLoad32(t), src = ZONE_PRIV + sharedLoad32(t + 1u), c = sharedLoad32(t + 2u);
        if ((c & RUN_NO_IN) != 0u) continue;
        [[dont_unroll]] for (uint w = 0u; w < (c & RUN_LEN); w++) L_ST32(dst + w, X_LD32(pb, src + w));
    }
    laneBaseIdx = pb;
    [[dont_unroll]] for (uint j = 0u; j < len; j += 4u) {
        uint v = 0u;
        if (len - j >= 4u) v = uint(memoryOpCold(data + uint64_t(j), 4u, false, 0ul));
        else { [[dont_unroll]] for (uint b = 0u; b < len - j; b++) v |= rdByte(data + uint64_t(j + b)) << (8u * b); }
        uint w = ZONE_PRIV + c4.z + (j >> 2);
        X_ST32(cb, w, (len - j >= 4u) ? v : (X_LD32(cb, w) | v));
    }
    if (code != ACO_STATUS_OK) return decline();

    uvec4 pr = prog_arena[4u + 4u * prog];
    uint64_t sp = 0x200000000ul + ((pr.w == 1u || pr.w == 2u) ? uint64_t(cfg.stackWords * 4u) : 4096ul);
    X_ST32(cb, 0u, child);
    X_ST32(cb, 2u, uint(uint64_t(cu))); X_ST32(cb, 3u, uint(uint64_t(cu) >> 32));
    [[dont_unroll]] for (uint w = 4u; w < 24u; w++) X_ST32(cb, w, 0u);
    X_ST32(cb, 7u, 4u);                             // r1 = start of the input region
    X_ST32(cb, 8u, c0.z); X_ST32(cb, 9u, 4u);       // r2 = instruction data
    X_ST32(cb, 24u, uint(sp)); X_ST32(cb, 25u, uint(sp >> 32));
    X_ST32(cb, 26u, pr.z);
    X_ST32(cb, 27u, (prog << 16) | ((cpiLevel + 1u) << 24));
    X_ST32(cb, 28u, 0u); X_ST32(cb, 29u, 0u); X_ST32(cb, 30u, 0u); X_ST32(cb, 31u, 1u);
    X_ST32(cb, HDR_STK_TOUCH, 0u); X_ST32(cb, HDR_STK_TOUCH_HI, 0u); X_ST32(cb, HDR_HEAP_TOUCH, 0u);
    X_ST32(cb, HDR_STAGE, stageOf(prog, pr.z));
    X_ST32(cb, HDR_PARENT, lid + 1u);
    X_ST32(cb, 1u, ACO_STATUS_YIELD_COLD);
    retDataLen = 0u;
    code = ACO_STATUS_WAIT_CHILD;
    return true;
}

// A callee lane has reached a final status: give its results to the caller and make that runnable.
void finishCpi(uint lid, uint parentLid) {
    uint st = L_LD32(1u), pb = laneIdxOf(parentLid), cb = laneBaseIdx;
    patVecOff = L_LD32(0u);
    progIdx = (L_LD32(27u) >> 16) & 255u;
    uint r0any = L_LD32(4u) | L_LD32(5u);
    L_ST32(HDR_PARENT, 0u);
    L_ST32(1u, ACO_STATUS_RUNNING);
    X_ST32(pb, 2u, L_LD32(2u)); X_ST32(pb, 3u, L_LD32(3u));
    X_ST32(pb, 31u, X_LD32(pb, 31u) + L_LD32(31u));
    if (st == ACO_STATUS_OK && r0any != 0u) st = ACO_STATUS_PROG_ERR;
    if (st == ACO_STATUS_OK && !verifyAccounts()) st = ACO_STATUS_NEEDS_CPU;
    if (st != ACO_STATUS_OK) {
        X_ST32(pb, 4u, L_LD32(4u)); X_ST32(pb, 5u, L_LD32(5u));
        X_ST32(pb, 1u, st);
        return;
    }
    uvec4 c4 = shared_arena[patVecOff + 4u];
    [[dont_unroll]] for (uint e = 0u; e < c4.y; e++) {
        uint t = c4.x + 3u * e, dst = ZONE_PRIV + sharedLoad32(t), src = ZONE_PRIV + sharedLoad32(t + 1u), c = sharedLoad32(t + 2u);
        if ((c & RUN_BACK) == 0u) continue;
        [[dont_unroll]] for (uint w = 0u; w < (c & RUN_LEN); w++) X_ST32(pb, src + w, L_LD32(dst + w));
    }
    uint rl = L_LD32(29u) >> 16, ret = ZONE_FRAMES + cfg.frameWords - 264u;
    X_ST32(pb, 29u, (X_LD32(pb, 29u) & 65535u) | (rl << 16));
    if (rl != 0u) {
        [[dont_unroll]] for (uint w = 0u; w < 8u + ((rl + 3u) >> 2); w++) X_ST32(pb, ret + w, L_LD32(ret + w));
    }
    X_ST32(pb, 4u, 0u); X_ST32(pb, 5u, 0u);
    X_ST32(pb, HDR_STAGE, stageOf((X_LD32(pb, 27u) >> 16) & 255u, X_LD32(pb, 26u)));
    X_ST32(pb, 1u, ACO_STATUS_YIELD_COLD);
}

void main() {
    uint lid = laneId();
    if (lid >= cfg.laneCount) return;
    laneBaseIdx = laneIdxOf(lid);
    uint st = L_LD32(1u), parent = L_LD32(HDR_PARENT);
    if (st == ACO_STATUS_YIELD_CPI) {
        if (!initLaneState(true, ACO_STATUS_YIELD_CPI)) return;
        if (!invokeCpi(lid) && code == ACO_STATUS_OK) return; // waiting for its layout
        L_ST32(29u, (heapTop & 65535u) | (retDataLen << 16));
        L_ST64(2u, uint64_t(cu));
        if (code == ACO_STATUS_YIELD_COLD) { L_ST64(4u, r0); L_ST32(HDR_STAGE, stageOf(progIdx, pc)); }
        L_ST32(1u, code);
    } else if (parent != 0u && (st <= ACO_STATUS_PROG_ERR || st == ACO_STATUS_NEEDS_CPU)) {
        finishCpi(lid, parent - 1u);
    }
}
