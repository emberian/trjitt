-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Decompile.DeltaLensExtract

/-!
# C-ABI word codec and export for `extractDeltaLens`

Serializes and deserializes per-account `AcctLens` values produced by `DeltaLens.extractDeltaLens`
as flat little-endian `UInt64` word buffers for `trjitt_certify_delta_lens`:

* `RunPacket` / `parseRunPacket`: compact word packet carrying optional per-account chunk shifts
  (defaulting to canonical `waveStateChunkShift dlen`, bit-identical to WaveState's
  `fd_wavestate_chunk_shift`) and initial tape memory slot bytes.
* `encodeLenses` / `decodeLenses` and `wordsToBytes` / `bytesToWords`: deterministic flat
  `UInt64`-word codec `[1, n, (lam_lo, lam_hi, reads, writes, n_rooms, (off, lo, hi)*)*]`.
* `certifyDeltaLensWords`: certifies the tape certificate against `Ps`, runs the tape on the
  supplied memory slots, invokes `extractDeltaLens`, and emits `[status, payload...]`.
* `decodeAcctLens_ok_hostTake_sound`, `decodeAcctLens_ok_tape_sound`, `certifyDeltaLensWords_sound`:
  proved round-trip inversion tying decoded C-ABI words directly to `DeltaLens.extractDeltaLens_sound`
  and `DeltaLens.extractDeltaLens_tape`.
-/

set_option autoImplicit false

namespace Trjitt.Decompile.DeltaLens
open Sbpf FissionCert PathWindow EarlyRun EarlyKernel

/-! ## Canonical WaveState chunk shift -/

/-- Iterative step for `waveStateChunkShift`: find the smallest `s ∈ [2, 24]` with `dlen ≤ 64 * 2 ^ s`. -/
def waveStateChunkShiftAux (dlen : Nat) : Nat → Nat → UInt64
  | 0, s => s.toUInt64
  | k + 1, s => if dlen > 64 * 2 ^ s then waveStateChunkShiftAux dlen k (s + 1) else s.toUInt64

/-- Canonical power-of-two chunk shift mapping `[0, dlen)` across 64 chunks
    (minimum 4 bytes per chunk for `dlen ≤ 256`; matches WaveState's `fd_wavestate_chunk_shift`
    and `trjitt_path_chunk_shift`). -/
def waveStateChunkShift (dlen : Nat) : UInt64 := waveStateChunkShiftAux dlen 22 2

theorem waveStateChunkShift_examples :
    waveStateChunkShift 0 = 2 ∧
    waveStateChunkShift 82 = 2 ∧
    waveStateChunkShift 256 = 2 ∧
    waveStateChunkShift 257 = 3 ∧
    waveStateChunkShift 4096 = 6 ∧
    waveStateChunkShift 4097 = 7 ∧
    waveStateChunkShift 10485760 = 18 := by
  decide

/-! ## Little-endian word buffer packing -/

/-- Pack little-endian `UInt64` words into a flat `ByteArray` in a single allocation. -/
def wordsToBytes (ws : List UInt64) : ByteArray :=
  let arr := ws.toArray
  ⟨Array.ofFn (n := 8 * arr.size) fun i =>
    byteOf (arr[i.val / 8]'(Nat.div_lt_of_lt_mul i.isLt)) (i.val % 8)⟩

/-- Unpack a little-endian `ByteArray` whose byte length is a multiple of 8 into `List UInt64`. -/
def bytesToWords (b : ByteArray) : Option (List UInt64) :=
  if b.size % 8 == 0 then
    some ((List.range (b.size / 8)).map fun i => Sbpf.readU64LE b (8 * i))
  else
    none

private theorem u64_pack_bytes (w : UInt64) :
    (((byteOf w 0).toUInt32 ||| ((byteOf w 1).toUInt32 <<< 8) |||
      ((byteOf w 2).toUInt32 <<< 16) ||| ((byteOf w 3).toUInt32 <<< 24)).toUInt64 |||
     (((byteOf w 4).toUInt32 ||| ((byteOf w 5).toUInt32 <<< 8) |||
       ((byteOf w 6).toUInt32 <<< 16) ||| ((byteOf w 7).toUInt32 <<< 24)).toUInt64 <<< 32)) = w := by
  apply UInt64.toNat_inj.mp
  have hw := w.toNat_lt
  unfold byteOf
  simp only [UInt64.toNat_or, UInt64.toNat_shiftLeft, UInt32.toNat_toUInt64,
    UInt32.toNat_or, UInt32.toNat_shiftLeft, UInt8.toNat_toUInt32, UInt64.toNat_toUInt8,
    UInt64.toNat_shiftRight, UInt64.reduceToNat, UInt32.reduceToNat,
    Nat.reduceMod, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_or, Nat.testBit_mod_two_pow, Nat.testBit_mul_two_pow, Nat.testBit_div_two_pow]
  have hge : 64 ≤ i → w.toNat.testBit i = false := fun hi =>
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hw (Nat.pow_le_pow_right (by omega) hi))
  by_cases h0 : i < 8
  · simp (disch := omega) [decide_eq_true, decide_eq_false]
  · by_cases h1 : i < 16
    · simp (disch := omega) [decide_eq_true, decide_eq_false, show i - 8 + 8 = i by omega]
    · by_cases h2 : i < 24
      · simp (disch := omega) [decide_eq_true, decide_eq_false, show i - 16 + 16 = i by omega]
      · by_cases h3 : i < 32
        · simp (disch := omega) [decide_eq_true, decide_eq_false, show i - 24 + 24 = i by omega]
        · by_cases h4 : i < 40
          · simp (disch := omega) [decide_eq_true, decide_eq_false, show i - 32 + 32 = i by omega]
          · by_cases h5 : i < 48
            · simp (disch := omega) [decide_eq_true, decide_eq_false, show i - 32 - 8 + 40 = i by omega]
            · by_cases h6 : i < 56
              · simp (disch := omega) [decide_eq_true, decide_eq_false, show i - 32 - 16 + 48 = i by omega]
              · by_cases h7 : i < 64
                · simp (disch := omega) [decide_eq_true, decide_eq_false, show i - 32 - 24 + 56 = i by omega]
                · simp (disch := omega) [decide_eq_true, decide_eq_false, hge (by omega)]

theorem readU64LE_byteOf (b : ByteArray) (off : Nat) (w : UInt64)
    (h : ∀ k, k < 8 → b.get! (off + k) = byteOf w k) :
    Sbpf.readU64LE b off = w := by
  have h0 := h 0 (by omega)
  have h1 := h 1 (by omega)
  have h2 := h 2 (by omega)
  have h3 := h 3 (by omega)
  have h4 := h 4 (by omega)
  have h5 := h 5 (by omega)
  have h6 := h 6 (by omega)
  have h7 := h 7 (by omega)
  simp only [Nat.add_zero] at h0
  unfold Sbpf.readU64LE Sbpf.readU32LE
  rw [h0, h1, h2, h3, show off + 4 + 1 = off + 5 by omega, show off + 4 + 2 = off + 6 by omega,
      show off + 4 + 3 = off + 7 by omega, h4, h5, h6, h7]
  exact u64_pack_bytes w

theorem wordsToBytes_size (ws : List UInt64) : (wordsToBytes ws).size = 8 * ws.length := by
  unfold wordsToBytes
  show (Array.ofFn _).size = _
  rw [Array.size_ofFn, List.size_toArray]

theorem wordsToBytes_get! (ws : List UInt64) {i : Nat} (hi : i < 8 * ws.length) :
    (wordsToBytes ws).get! i = byteOf (ws[i / 8]'(Nat.div_lt_of_lt_mul hi)) (i % 8) := by
  unfold wordsToBytes
  simp [ByteArray.get!, hi]

theorem readU64LE_wordsToBytes (ws : List UInt64) {j : Nat} (hj : j < ws.length) :
    Sbpf.readU64LE (wordsToBytes ws) (8 * j) = ws[j] := by
  refine readU64LE_byteOf (wordsToBytes ws) (8 * j) ws[j] fun k hk => ?_
  rw [wordsToBytes_get! ws (by omega)]
  have ed : (8 * j + k) / 8 = j := by omega
  have em : (8 * j + k) % 8 = k := by omega
  simp only [ed, em]

theorem bytesToWords_wordsToBytes (ws : List UInt64) : bytesToWords (wordsToBytes ws) = some ws := by
  unfold bytesToWords
  rw [wordsToBytes_size, show (8 * ws.length) % 8 = 0 by omega, show (8 * ws.length) / 8 = ws.length by omega]
  simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq]
  refine List.ext_getElem (by simp) fun j hj _ => ?_
  simp only [List.getElem_map, List.getElem_range]
  exact readU64LE_wordsToBytes ws (by simpa using hj)

/-! ## Flat `AcctLens` word codec -/

deriving instance DecidableEq for AcctLens

/-- Encode one `(offset, lo, hi)` data room as three `UInt64` words. -/
def encodeRoom (r : Nat × UInt64 × UInt64) : List UInt64 :=
  [r.1.toUInt64, r.2.1, r.2.2]

/-- Encode a list of data rooms in order. -/
def encodeRooms : List (Nat × UInt64 × UInt64) → List UInt64
  | [] => []
  | r :: rest => encodeRoom r ++ encodeRooms rest

/-- Encode one `AcctLens` as `[lam.1, lam.2, reads, writes, rooms.length] ++ encodeRooms rooms`. -/
def encodeAcctLens (L : AcctLens) : List UInt64 :=
  [L.lam.1, L.lam.2, L.reads, L.writes, L.rooms.length.toUInt64] ++ encodeRooms L.rooms

/-- Encode a list of per-account lenses back-to-back. -/
def encodeAcctLenses : List AcctLens → List UInt64
  | [] => []
  | L :: rest => encodeAcctLens L ++ encodeAcctLenses rest

/-- Encode `n` extracted per-account lenses with header `[1, n]`. -/
def encodeLenses (n : Nat) (L : Nat → AcctLens) : List UInt64 :=
  1 :: n.toUInt64 :: encodeAcctLenses ((List.range n).map L)

/-- Decode `k` `(offset, lo, hi)` rooms from the front of a word list. -/
def decodeRooms : Nat → List UInt64 → Option (List (Nat × UInt64 × UInt64) × List UInt64)
  | 0, ws => some ([], ws)
  | k + 1, off :: lo :: hi :: rest =>
    (decodeRooms k rest).map fun (rs, tail) => ((off.toNat, lo, hi) :: rs, tail)
  | _ + 1, _ => none

/-- Decode one `AcctLens` from the front of a word list. -/
def decodeAcctLens : List UInt64 → Option (AcctLens × List UInt64)
  | lamLo :: lamHi :: reads :: writes :: nRooms :: rest =>
    (decodeRooms nRooms.toNat rest).map fun (rooms, tail) =>
      ({ lam := (lamLo, lamHi), rooms, reads, writes }, tail)
  | _ => none

/-- Decode `k` per-account lenses from the front of a word list. -/
def decodeAcctLenses : Nat → List UInt64 → Option (List AcctLens × List UInt64)
  | 0, ws => some ([], ws)
  | k + 1, ws =>
    (decodeAcctLens ws).bind fun (L, rest) =>
      (decodeAcctLenses k rest).map fun (Ls, tail) => (L :: Ls, tail)

/-- Decode a full `[1, n, ...]` delta-lens word payload, requiring exact consumption. -/
def decodeLenses : List UInt64 → Option (List AcctLens)
  | 1 :: n :: rest =>
    (decodeAcctLenses n.toNat rest).bind fun (Ls, tail) =>
      if tail.isEmpty then some Ls else none
  | _ => none

private theorem toUInt64_toNat_of_lt {x : Nat} (hx : x < 2 ^ 64) : x.toUInt64.toNat = x := by
  rw [Nat.toUInt64_eq, UInt64.toNat_ofNat']
  exact Nat.mod_eq_of_lt hx

theorem decodeRooms_encodeRooms : ∀ (rs : List (Nat × UInt64 × UInt64)) (tail : List UInt64),
    (∀ r ∈ rs, r.1 < 2 ^ 64) → decodeRooms rs.length (encodeRooms rs ++ tail) = some (rs, tail)
  | [], _, _ => rfl
  | (off, lo, hi) :: rs, tail, h => by
    have hoff : off < 2 ^ 64 := h (off, lo, hi) (List.mem_cons_self ..)
    have hrest : ∀ r ∈ rs, r.1 < 2 ^ 64 := fun r hr => h r (List.mem_cons_of_mem _ hr)
    show decodeRooms (rs.length + 1) (off.toUInt64 :: lo :: hi :: (encodeRooms rs ++ tail)) = _
    simp only [decodeRooms]
    rw [decodeRooms_encodeRooms rs tail hrest, Option.map_some, toUInt64_toNat_of_lt hoff]

theorem decodeAcctLens_encodeAcctLens (L : AcctLens) (tail : List UInt64)
    (hlen : L.rooms.length < 2 ^ 64) (hoff : ∀ r ∈ L.rooms, r.1 < 2 ^ 64) :
    decodeAcctLens (encodeAcctLens L ++ tail) = some (L, tail) := by
  cases L with
  | mk lam rooms reads writes =>
    cases lam with
    | mk lamLo lamHi =>
      dsimp only at hlen hoff
      show decodeAcctLens (lamLo :: lamHi :: reads :: writes :: rooms.length.toUInt64 :: (encodeRooms rooms ++ tail)) = _
      simp only [decodeAcctLens]
      rw [toUInt64_toNat_of_lt hlen, decodeRooms_encodeRooms rooms tail hoff]
      rfl

theorem decodeAcctLenses_encodeAcctLenses : ∀ (Ls : List AcctLens) (tail : List UInt64),
    (∀ L ∈ Ls, L.rooms.length < 2 ^ 64 ∧ ∀ r ∈ L.rooms, r.1 < 2 ^ 64) →
    decodeAcctLenses Ls.length (encodeAcctLenses Ls ++ tail) = some (Ls, tail)
  | [], _, _ => rfl
  | L :: Ls, tail, h => by
    have h0 := h L (List.mem_cons_self ..)
    have hr : ∀ X ∈ Ls, X.rooms.length < 2 ^ 64 ∧ ∀ r ∈ X.rooms, r.1 < 2 ^ 64 :=
      fun X hX => h X (List.mem_cons_of_mem _ hX)
    show decodeAcctLenses (Ls.length + 1) ((encodeAcctLens L ++ encodeAcctLenses Ls) ++ tail) = _
    rw [List.append_assoc]
    simp only [decodeAcctLenses]
    rw [decodeAcctLens_encodeAcctLens L (encodeAcctLenses Ls ++ tail) h0.1 h0.2, Option.bind_some]
    dsimp only
    rw [decodeAcctLenses_encodeAcctLenses Ls tail hr]
    rfl

theorem decodeLenses_encodeLenses (n : Nat) (L : Nat → AcctLens) (hn : n < 2 ^ 64)
    (hL : ∀ s, s < n → (L s).rooms.length < 2 ^ 64 ∧ ∀ r ∈ (L s).rooms, r.1 < 2 ^ 64) :
    decodeLenses (encodeLenses n L) = some ((List.range n).map L) := by
  simp only [encodeLenses, decodeLenses]
  rw [toUInt64_toNat_of_lt hn]
  have hlen : ((List.range n).map L).length = n := by simp
  have hall : ∀ X ∈ (List.range n).map L, X.rooms.length < 2 ^ 64 ∧ ∀ r ∈ X.rooms, r.1 < 2 ^ 64 := by
    intro X hX
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hX
    exact hL s (List.mem_range.mp hs)
  have hdec := decodeAcctLenses_encodeAcctLenses ((List.range n).map L) [] hall
  rw [hlen, List.append_nil] at hdec
  rw [hdec]
  rfl

/-! ## Extracting and serializing `extractDeltaLens` -/

theorem extractDeltaLens_rooms_lt {n : Nat} {len : Nat → Nat} {shift : Nat → UInt64} {M : Mem}
    {F : Footprint} {fin : TSt} {L : Nat → AcctLens}
    (hL : extractDeltaLens n len shift M F fin = some L) (s : Nat) :
    ∀ r ∈ (L s).rooms, r.1 < 2 ^ 64 := by
  unfold extractDeltaLens at hL
  split at hL
  · cases hL
    intro r hr
    obtain ⟨b, -, -, -, rfl⟩ := mem_rooms.mp hr
    dsimp only
    omega
  · cases hL

/-- Word payload for `extractDeltaLens`: `[1, n, ...]` on success, or `[0]` on `none`. -/
def extractDeltaLensWordList (n : Nat) (len : Nat → Nat) (shift : Nat → UInt64)
    (M : Mem) (F : Footprint) (fin : TSt) : List UInt64 :=
  match extractDeltaLens n len shift M F fin with
  | none => [0]
  | some L =>
    if decide (n < 2 ^ 64) && (List.range n).all (fun s => decide ((L s).rooms.length < 2 ^ 64)) then
      encodeLenses n L
    else
      [0]

/-- Serialized little-endian byte payload for `extractDeltaLens`. -/
def extractDeltaLensWords (n : Nat) (len : Nat → Nat) (shift : Nat → UInt64)
    (M : Mem) (F : Footprint) (fin : TSt) : ByteArray :=
  wordsToBytes (extractDeltaLensWordList n len shift M F fin)

/-- Decode a serialized little-endian delta-lens byte payload into per-account `AcctLens` values. -/
def decodeDeltaLensBytes (b : ByteArray) : Option (List AcctLens) :=
  (bytesToWords b).bind decodeLenses

theorem decodeDeltaLensBytes_extractDeltaLensWords_some {n : Nat} {len : Nat → Nat} {shift : Nat → UInt64}
    {M : Mem} {F : Footprint} {fin : TSt} {L : Nat → AcctLens}
    (hL : extractDeltaLens n len shift M F fin = some L) (hn : n < 2 ^ 64)
    (hrooms : ∀ s, s < n → (L s).rooms.length < 2 ^ 64) :
    decodeDeltaLensBytes (extractDeltaLensWords n len shift M F fin) = some ((List.range n).map L) := by
  unfold decodeDeltaLensBytes extractDeltaLensWords
  rw [bytesToWords_wordsToBytes, Option.bind_some]
  unfold extractDeltaLensWordList
  rw [hL]
  dsimp only
  have hcond : (decide (n < 2 ^ 64) && (List.range n).all (fun s => decide ((L s).rooms.length < 2 ^ 64))) = true := by
    rw [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    exact ⟨hn, fun s hs => decide_eq_true (hrooms s (List.mem_range.mp hs))⟩
  rw [ite_eq_left hcond]
  exact decodeLenses_encodeLenses n L hn fun s hs => ⟨hrooms s hs, extractDeltaLens_rooms_lt hL s⟩

theorem decodeDeltaLensBytes_extractDeltaLensWords_inv {n : Nat} {len : Nat → Nat} {shift : Nat → UInt64}
    {M : Mem} {F : Footprint} {fin : TSt} {Ls : List AcctLens}
    (hdec : decodeDeltaLensBytes (extractDeltaLensWords n len shift M F fin) = some Ls) :
    ∃ L, extractDeltaLens n len shift M F fin = some L ∧
      Ls = (List.range n).map L ∧
      Ls.length = n ∧
      ∀ s, s < n → Ls.getD s default = L s := by
  unfold decodeDeltaLensBytes extractDeltaLensWords at hdec
  rw [bytesToWords_wordsToBytes, Option.bind_some] at hdec
  unfold extractDeltaLensWordList at hdec
  cases hL : extractDeltaLens n len shift M F fin with
  | none =>
    rw [hL] at hdec
    dsimp only at hdec
    cases hdec
  | some L =>
    rw [hL] at hdec
    dsimp only at hdec
    split at hdec
    · rename_i hcond
      rw [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hcond
      have hrooms : ∀ s, s < n → (L s).rooms.length < 2 ^ 64 :=
        fun s hs => of_decide_eq_true (hcond.2 s (List.mem_range.mpr hs))
      rw [decodeLenses_encodeLenses n L hcond.1 fun s hs => ⟨hrooms s hs, extractDeltaLens_rooms_lt hL s⟩] at hdec
      cases hdec
      refine ⟨L, rfl, rfl, by simp, fun s hs => ?_⟩
      simp [List.getD_eq_getElem?_getD, hs]
    · cases hdec

/-! ## End-to-end soundness of decoded C-ABI lenses -/

/-- Decoded lenses for a checked path on the early bank and a fitting
    bank after payment. Each slot needs `Compared` for its dirty mask and
    rest flag as well as the decoded `ok` check. On success the image and
    rebased balances must both be nonzero in every slot. The transaction
    then writes back `hostTake`. On error it keeps the bank after payment.
    Both cases use the tape's unit count. -/
theorem decodeAcctLens_ok_hostTake_sound {t : Tx} (h : t.Ok) {m : Member} (hm : t.path = some m)
    {A B B' : Bank} {F : Footprint} {fin : TSt} (hF : footprint m.cert.tape = some F)
    (hr : trun m.Ps m.cert.tape (m.view A) m.cert.tape.ops.toList { vals := m.cert.tape.consts } = some fin)
    (hA : m.fits A = true) (hp : m.pay B = some B') (hf : m.fits B' = true)
    {shift : Nat → UInt64} {Ls : List AcctLens}
    (hdec : decodeDeltaLensBytes (extractDeltaLensWords m.size (fun s => (m.cert.shape.acct s).dlen) shift (m.view A) F fin) = some Ls)
    {dirty : Nat → UInt64} {rest : Nat → Bool}
    (hC : ∀ s, s < m.size → Compared (Ls.getD s default) (shift s) (A (m.acct s)) (B' (m.acct s)) (dirty s) (rest s))
    (hok : ∀ s, s < m.size → (Ls.getD s default).ok (B' (m.acct s)) (dirty s) (rest s) = true)
    {image : Nat → AcctSt}
    (hi : ∀ s, s < m.size → image s = readAcct (applyStores (m.view A) fin.stores) (m.view A) s)
    (live : m.cert.code = 0 → ∀ s, s < m.size → (image s).lam ≠ 0 ∧ balance (A (m.acct s)).lam (image s).lam (B' (m.acct s)).lam ≠ 0) :
    Ls.length = m.size ∧
    t.run B = some (if m.cert.code = 0
      then (m.writeBack B' fun s => hostTake (Ls.getD s default) (shift s) (A (m.acct s)) (image s) (B' (m.acct s)), ⟨fin.units.toNat, none⟩)
      else (B', ⟨fin.units.toNat, some m.cert.code⟩)) := by
  obtain ⟨L, hL, -, hlen, hget⟩ := decodeDeltaLensBytes_extractDeltaLensWords_inv hdec
  refine ⟨hlen, ?_⟩
  have hC' : ∀ s, s < m.size → Compared (L s) (shift s) (A (m.acct s)) (B' (m.acct s)) (dirty s) (rest s) :=
    fun s hs => hget s hs ▸ hC s hs
  have hok' : ∀ s, s < m.size → (L s).ok (B' (m.acct s)) (dirty s) (rest s) = true :=
    fun s hs => hget s hs ▸ hok s hs
  have hrun := extractDeltaLens_sound h hm hF hr hA hp hf hL hC' hok' hi live
  rw [hrun]
  by_cases h0 : m.cert.code = 0
  · rw [ite_eq_left h0, ite_eq_left h0]
    congr 2
    exact Member.writeBack_congr fun s hs => by rw [hget s hs]
  · rw [ite_eq_right h0, ite_eq_right h0]

/-- Tape-level counterpart of `decodeAcctLens_ok_hostTake_sound` tying decoded C-ABI lenses
    directly to `DeltaLens.extractDeltaLens_tape`. -/
theorem decodeAcctLens_ok_tape_sound {m : Member} (hm : m.size ≤ 125)
    {A B : Bank} {F : Footprint} {fin : TSt} (hF : footprint m.cert.tape = some F)
    (hr : trun m.Ps m.cert.tape (m.view A) m.cert.tape.ops.toList { vals := m.cert.tape.consts } = some fin)
    (hA : m.fits A = true) (hB : m.fits B = true)
    (hd : ∀ s, s < m.size → (m.cert.shape.acct s).dlen + 8 ≤ 2 ^ 24)
    {shift : Nat → UInt64} {Ls : List AcctLens}
    (hdec : decodeDeltaLensBytes (extractDeltaLensWords m.size (fun s => (m.cert.shape.acct s).dlen) shift (m.view A) F fin) = some Ls)
    {dirty : Nat → UInt64} {rest : Nat → Bool}
    (hC : ∀ s, s < m.size → Compared (Ls.getD s default) (shift s) (A (m.acct s)) (B (m.acct s)) (dirty s) (rest s))
    (hok : ∀ s, s < m.size → (Ls.getD s default).ok (B (m.acct s)) (dirty s) (rest s) = true)
    {image : Nat → AcctSt}
    (hi : ∀ s, s < m.size → image s = readAcct (applyStores (m.view A) fin.stores) (m.view A) s)
    (live : ∀ s, s < m.size → (image s).lam ≠ 0 ∧ balance (A (m.acct s)).lam (image s).lam (B (m.acct s)).lam ≠ 0) :
    Ls.length = m.size ∧
    ∃ M', evalTape m.Ps m.cert.tape (m.view B) = some (M', fin.units) ∧
      ∀ s, s < m.size → readAcct M' (m.view B) s = hostTake (Ls.getD s default) (shift s) (A (m.acct s)) (image s) (B (m.acct s)) := by
  obtain ⟨L, hL, -, hlen, hget⟩ := decodeDeltaLensBytes_extractDeltaLensWords_inv hdec
  have hC' : ∀ s, s < m.size → Compared (L s) (shift s) (A (m.acct s)) (B (m.acct s)) (dirty s) (rest s) :=
    fun s hs => hget s hs ▸ hC s hs
  have hok' : ∀ s, s < m.size → (L s).ok (B (m.acct s)) (dirty s) (rest s) = true :=
    fun s hs => hget s hs ▸ hok s hs
  obtain ⟨M', heval, hread⟩ := extractDeltaLens_tape hm hF hr hA hB hd hL hC' hok' hi live
  exact ⟨hlen, M', heval, fun s hs => by rw [hget s hs]; exact hread s hs⟩

/-! ## C-ABI run packet and full certification export -/

/-- Host run packet supplied alongside certificate words to `trjitt_certify_delta_lens`:
    * `shifts`: optional per-account chunk shifts (empty = canonical `waveStateChunkShift dlen`,
      or one `UInt64` shift per account in `c.shape.accts`);
    * `slots`: initial tape memory slots (`0..n-1` hold `lamports[8] || data[dlen]`, `126` holds keys,
      `127` holds clock/env/cu_limit, `128+i` holds instruction `i` data, etc.). -/
structure RunPacket where
  shifts : Array UInt64
  slots : Array ByteArray
  deriving Inhabited

/-- Memory view over per-slot byte arrays (out-of-range reads return 0). -/
def memOfSlots (slots : Array ByteArray) : Mem := fun a =>
  let b := slots.getD (a / 2 ^ 24) .empty
  let o := a % 2 ^ 24
  if h : o < b.size then b[o] else 0

/-- Parse a little-endian `UInt64`-word `RunPacket`:
    `[version=1, n_shifts, shift_0..shift_{n_shifts-1}, n_slots, (slot, byte_len, ceil(byte_len/8) data words)*]`. -/
def parseRunPacket (w : ByteArray) : Except String RunPacket := (·.1) <$> (go.run { w })
where
  go : RM RunPacket := do
    unless (← rd) = 1 do throw "delta lens run packet version"
    let nShifts ← rdN
    let shifts ← many nShifts rd
    let nSlots ← rdN
    let mut slots : Array ByteArray := Array.replicate 256 .empty
    for _ in List.range nSlots do
      let s ← rdN
      let n ← rdN
      let b ← rdBytes n
      if s < slots.size then
        slots := slots.set! s b
      else
        throw "delta lens slot out of range"
    return { shifts, slots }

/-- Effective chunk shift function chosen by `pkt` for certificate shape `T`. -/
def packetShift (T : FissionCert.Shape) (pkt : RunPacket) (s : Nat) : UInt64 :=
  let dlen := (T.acct s).dlen
  if pkt.shifts.size == T.accts.size then
    pkt.shifts.getD s (waveStateChunkShift dlen)
  else
    waveStateChunkShift dlen

/-- Full C-ABI entrypoint backing `trjitt_certify_delta_lens`:
    * Leading word `0`: certificate refused;
    * Leading word `2`: malformed certificate, malformed `runWords`, or mismatched `n_shifts`;
    * Leading word `1` followed by `[0]`: certificate accepted, but no delta lens extracted;
    * Leading word `1` followed by `[1, n, (lam_lo, lam_hi, reads, writes, n_rooms, (off, lo, hi)*)*]`:
      certificate accepted and proved per-account `AcctLens` array extracted. -/
def certifyDeltaLensWords (Ps : Array Prog) (certWords runWords : ByteArray) : ByteArray :=
  let ok := certifyWords Ps certWords
  if ok ≠ 1 then
    wordsToBytes [ok.toUInt64]
  else
    match parse certWords, parseRunPacket runWords with
    | .ok c, .ok pkt =>
      let n := c.shape.accts.size
      if pkt.shifts.size ≠ 0 && pkt.shifts.size ≠ n then
        wordsToBytes [2]
      else
        let len := fun s => (c.shape.acct s).dlen
        let shift := packetShift c.shape pkt
        let M := c.shape.start (memOfSlots pkt.slots)
        let payload :=
          match footprint c.tape with
          | none => [0]
          | some F =>
            match trun Ps c.tape M c.tape.ops.toList { vals := c.tape.consts } with
            | none => [0]
            | some fin => extractDeltaLensWordList n len shift M F fin
        wordsToBytes (1 :: payload)
    | _, _ => wordsToBytes [2]

/-- **Soundness of the full `certifyDeltaLensWords` C-ABI export.**
    Whenever `certifyDeltaLensWords` returns status `1` and a payload that `decodeLenses` parses to
    `Ls`, the certificate is verified against `Ps` (`certifyFissionTape` + `limitGuarded`), the tape
    has a footprint `F`, runs to `fin` on `c.shape.start (memOfSlots pkt.slots)`, and `Ls` is
    literally the per-account `extractDeltaLens` result (feeding `decodeAcctLens_ok_hostTake_sound`). -/
theorem certifyDeltaLensWords_sound {Ps : Array Prog} {certWords runWords : ByteArray}
    {payload : List UInt64} {Ls : List AcctLens}
    (hout : bytesToWords (certifyDeltaLensWords Ps certWords runWords) = some (1 :: payload))
    (hdec : decodeLenses payload = some Ls) :
    ∃ c pkt F fin L,
      certifyWords Ps certWords = 1 ∧
      parse certWords = .ok c ∧
      certifyFissionTape Ps c = true ∧
      limitGuarded c.tape = true ∧
      parseRunPacket runWords = .ok pkt ∧
      footprint c.tape = some F ∧
      trun Ps c.tape (c.shape.start (memOfSlots pkt.slots)) c.tape.ops.toList { vals := c.tape.consts } = some fin ∧
      extractDeltaLens c.shape.accts.size (fun s => (c.shape.acct s).dlen) (packetShift c.shape pkt)
        (c.shape.start (memOfSlots pkt.slots)) F fin = some L ∧
      Ls = (List.range c.shape.accts.size).map L := by
  unfold certifyDeltaLensWords at hout
  dsimp only at hout
  by_cases hok : certifyWords Ps certWords ≠ 1
  · rw [ite_eq_left hok, bytesToWords_wordsToBytes] at hout
    simp only [Option.some.injEq, List.cons.injEq] at hout
    obtain ⟨-, rfl⟩ := hout
    cases hdec
  · have hok1 : certifyWords Ps certWords = 1 := Classical.byContradiction hok
    rw [ite_eq_right hok] at hout
    obtain ⟨c0, hc0, hcert0, hlim0⟩ := Member.accepted_words hok1
    rw [hc0] at hout
    cases hpkt : parseRunPacket runWords with
    | error _ =>
      rw [hpkt] at hout
      dsimp only at hout
      rw [bytesToWords_wordsToBytes] at hout
      cases hout
    | ok pkt =>
      rw [hpkt] at hout
      dsimp only at hout
      split at hout
      · rw [bytesToWords_wordsToBytes] at hout
        cases hout
      · rw [bytesToWords_wordsToBytes] at hout
        simp only [Option.some.injEq, List.cons.injEq, true_and] at hout
        cases hF : footprint c0.tape with
        | none =>
          rw [hF] at hout
          dsimp only at hout
          subst hout
          cases hdec
        | some F =>
          rw [hF] at hout
          dsimp only at hout
          cases htr : trun Ps c0.tape (c0.shape.start (memOfSlots pkt.slots)) c0.tape.ops.toList { vals := c0.tape.consts } with
          | none =>
            rw [htr] at hout
            dsimp only at hout
            subst hout
            cases hdec
          | some fin =>
            rw [htr] at hout
            dsimp only at hout
            have hdb : decodeDeltaLensBytes
                (extractDeltaLensWords c0.shape.accts.size (fun s => (c0.shape.acct s).dlen)
                  (packetShift c0.shape pkt) (c0.shape.start (memOfSlots pkt.slots)) F fin) = some Ls := by
              unfold decodeDeltaLensBytes extractDeltaLensWords
              rw [bytesToWords_wordsToBytes, Option.bind_some, hout]
              exact hdec
            obtain ⟨L, hL, hLs, -, -⟩ := decodeDeltaLensBytes_extractDeltaLensWords_inv hdb
            exact ⟨c0, pkt, F, fin, L, hok1, hc0, hcert0, hlim0, rfl, hF, htr, hL, hLs⟩

/-! ## Non-vacuous codec witness -/

namespace ExportWitness

private def sampleLens0 : AcctLens :=
  { lam := (1000, 50000), rooms := [(36, 6, none_), (64, 10, 999999)], reads := 0x01, writes := 0x01 }

private def sampleLens1 : AcctLens :=
  { lam := (0, none_), rooms := [], reads := 0x04, writes := 0x04 }

private def sampleMap (s : Nat) : AcctLens :=
  if s = 0 then sampleLens0 else sampleLens1

/-- Non-vacuous executable round-trip witness over real multi-room lenses (unaligned byte 36 + byte 64). -/
theorem sample_codec_roundtrip :
    decodeDeltaLensBytes (wordsToBytes (encodeLenses 2 sampleMap)) = some [sampleLens0, sampleLens1] := by
  decide +kernel

end ExportWitness

#trjitt_verify_axioms waveStateChunkShift_examples
#trjitt_verify_axioms bytesToWords_wordsToBytes
#trjitt_verify_axioms decodeLenses_encodeLenses
#trjitt_verify_axioms decodeDeltaLensBytes_extractDeltaLensWords_some
#trjitt_verify_axioms decodeDeltaLensBytes_extractDeltaLensWords_inv
#trjitt_verify_axioms decodeAcctLens_ok_hostTake_sound
#trjitt_verify_axioms decodeAcctLens_ok_tape_sound
#trjitt_verify_axioms certifyDeltaLensWords_sound
#trjitt_verify_axioms ExportWitness.sample_codec_roundtrip

end Trjitt.Decompile.DeltaLens
