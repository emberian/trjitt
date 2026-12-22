import Trjitt.Backend.Arm64ColdCore
import Trjitt.Backend.X64ColdBroke

/-!
# Fetch and meter of the ARM64 cold stepper

The straight-line parts of one iteration on the symbolic machine. `fetch_run` reads a reference of the stream and leaves the
address of its word, `meter_run` tests the budget and the end mark.
-/

namespace Trjitt.Backend.Arm64Cold

open BitVec
open Trjitt.Sbpf Trjitt.Ir Trjitt.Tactics.FrameSpec Trjitt.Tactics.LnsymSim
open Trjitt.Emit.Arm64Encoder Trjitt.Emit.MemAndCallSim Trjitt.Emit.Arm64Stepper Trjitt.Emit.Arm64BranchFrames
open Trjitt.Backend.Arm64Emit Trjitt.Backend.ColdOp Trjitt.Backend.Arm64IsaLemmas Trjitt.Backend.Arm64ProofBase
open Trjitt.Backend.Arm64HostOracle (HostEnv EnvWf add_toNat)
open Trjitt.Backend.Arm64Driver (ImageAt)
open Trjitt.Backend.Arm64Call (ImageIn)
open Trjitt.Backend.X64ColdSim (RefAt WordAt TokAt upd rhsOf)
open Trjitt.Emit.X64Encoder (byteToU8)
open ZellicX86 (toBytesLE)
open Trjitt.Backend.BitVecBridges

set_option maxHeartbeats 400000
set_option autoImplicit false

/-- What the host holds, read off a run. -/
abbrev On.sy {base : BitVec 64} {img : ByteArray} {i : Nat} {z : Sy} {t : ArmState} (_ : On base img i z t) : Sy := z

/-! ## Reading the image -/

theorem read_image {env : HostEnv} {base : BitVec 64} {img : ByteArray} {M : Memory} (I : ImageAt env base img) (hwf : EnvWf env) (hM : ImageIn env M)
    {n q : Nat} (hn : n ≤ 8) {v : BitVec (n * 8)} (h : CodeBuf.SliceAt img q ((toBytesLE v n).map byteToU8)) :
    Memory.read_bytes n (base + BitVec.ofNat 64 q) M = v := by
  have hfit := I.fits hwf
  obtain ⟨h1, h2⟩ := h
  have hl : ((toBytesLE v n).map byteToU8).length = n := by simp [toBytesLE]
  rw [hl] at h1
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have hj8 : j / 8 < n := by omega
  rw [Memory.getLsbD_read_bytes (by omega), decide_eq_true hj, Bool.true_and, BitVec.add_assoc, ← BitVec.ofNat_add]
  have ha : (base + BitVec.ofNat 64 (q + j / 8)).toNat = base.toNat + (q + j / 8) := add_toNat (by omega)
  rw [hM _ (by rw [ha, I.code]; dsimp only; omega) (by rw [ha, I.code]; dsimp only; omega), I.bytes _ (by omega), h2 (j / 8) (by rw [hl]; exact hj8)]
  simp only [toBytesLE, List.getElem_map, List.getElem_range]
  show ((v >>> (8 * (j / 8))).setWidth 8).getLsbD (j % 8) = _
  rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, decide_eq_true (by omega), Bool.true_and, Nat.div_add_mod]

/-- What a run keeps: every register outside `S`. -/
def Same (S : List (BitVec 5)) (G G' : Regs) : Prop := ∀ rn, rn ∉ S → G' rn = G rn

theorem Same.trans {S : List (BitVec 5)} {G G' G'' : Regs} (h : Same S G G') (h' : Same S G' G'') : Same S G G'' :=
  fun rn hn => (h' rn hn).trans (h rn hn)

theorem Same.mono {S S' : List (BitVec 5)} {G G' : Regs} (h : Same S G G') (hs : ∀ x ∈ S, x ∈ S') : Same S' G G' := fun rn hn => h rn fun hm => hn (hs rn hm)

theorem Same.refl (S : List (BitVec 5)) (G : Regs) : Same S G G := fun _ _ => rfl

theorem Same.up {S : List (BitVec 5)} {G G' : Regs} (h : Same S G G') {rd : BitVec 5} (hd : rd ∈ S) (v : BitVec 64) : Same S G (up G' rd v) := fun rn hn => by
  rw [up_ne _ _ (fun e => hn (by rw [e]; exact hd))]; exact h rn hn

/-- Close a `Same` goal over a run's register writes. -/
macro "same" : tactic => `(tactic| (repeat' (first | exact Same.refl _ _ | (refine Same.up ?_ (by decide) _))))

theorem jcc_ne (a b : BitVec 64) : evalJcc64 .ne (.ofBitVec a) (.ofBitVec b) = !decide (a = b) := by
  show (UInt64.ofBitVec a != UInt64.ofBitVec b) = _
  by_cases h : a = b
  · subst h; simp
  · rw [decide_eq_false h]
    simp only [Bool.not_false, bne_iff_ne, ne_eq]
    exact fun e => h (congrArg UInt64.toBitVec e)

theorem jcc_eq' (a b : BitVec 64) : evalJcc64 .eq (.ofBitVec a) (.ofBitVec b) = decide (a = b) := by
  show (UInt64.ofBitVec a == UInt64.ofBitVec b) = _
  by_cases h : a = b
  · subst h; simp
  · rw [decide_eq_false h, beq_eq_false_iff_ne]
    exact fun e => h (congrArg UInt64.toBitVec e)

section
variable {ver : Version} {env : HostEnv} {base : BitVec 64} {img : ByteArray} {T : UInt32 → Nat} {n i0 : Nat} {P : Par} {z : Sy} {s t : ArmState}

/-- Read off the pieces of a placed segment, at plain positions. -/
macro "pieces" "[" l:ident,* "]" "at" h:ident : tactic => `(tactic|
  simp only [$[$l:ident],*, lat_append, len_append, ws_len, len, L.len, List.length_cons, List.length_nil, Nat.zero_add, Nat.add_zero, Nat.reduceAdd, Nat.add_assoc, _root_.and_assoc] at $h:ident)

theorem half16 {i : Nat} (h : i < 65535) : ((BitVec.ofNat 16 i).setWidth 64) = BitVec.ofNat 64 i := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega

theorem word_index (base : BitVec 64) (j i : Nat) : wordAddr base j + (BitVec.ofNat 64 i <<< (3#6 : BitVec 6).toNat) = base + BitVec.ofNat 64 (4 * j + 8 * i) := by
  unfold wordAddr
  rw [BitVec.add_assoc]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.reducePow, Nat.reduceMod]
  omega

theorem add_lit (base : BitVec 64) (a : Nat) (imm : BitVec 12) : base + BitVec.ofNat 64 a + zeroExtend 64 imm = base + BitVec.ofNat 64 (a + imm.toNat) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add]
  congr 2
  apply BitVec.eq_of_toNat_eq
  have := imm.isLt
  simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]

theorem fetch_run {k : Nat} (I : ImageAt env base img) (hwf : EnvWf env) (hM : ImageIn env z.M) (C : LAt base img T n k (fetchL (lid n) P)) (hk : T (lid n 25) = k + 9)
    {rp rp' i : Nat} (hr : RefAt img rp i rp') (h : On base img k z t) (h1 : z.G 1#5 = base + BitVec.ofNat 64 rp) :
    Go t (fun t' => ∃ G', On base img (T (lid n 25)) ⟨G', noF, z.M⟩ t' ∧ G' 1#5 = base + BitVec.ofNat 64 rp' ∧
      G' 15#5 = base + BitVec.ofNat 64 (4 * T P.pool + 8 * i) ∧ Same [1#5, 13#5, 14#5, 15#5] z.G G') := by
  pieces [fetchL] at C
  obtain ⟨-, c1, c2, c3, c4, c5⟩ := C
  -- the first half word
  have rd16 : ∀ {v : BitVec (2 * 8)}, CodeBuf.SliceAt img rp ((toBytesLE v 2).map byteToU8) →
      setWidth 64 (Memory.read_bytes 2 (z.G 1#5 + zeroExtend 64 0#12 <<< 1) z.M) = setWidth 64 v := fun hs => by
    rw [h1, show (zeroExtend 64 0#12 <<< 1 : BitVec 64) = 0#64 by decide, BitVec.add_zero, read_image I hwf hM (by decide) hs]
  refine Go.trans (h.run _ c1 ⟨trivial, trivial, trivial, trivial, trivial⟩) fun u hu => ?_
  refine Go.trans (hu.bcond (b := evalJcc64 .ne _ _) c2.1 rfl) fun u2 hu2 => ?_
  rw [jcc_ne] at hu2
  -- from the shared end on, with the index in `x13`
  have tail : ∀ {G : Regs} {F : BitVec 4 → Option Bool} {u : ArmState}, On base img (k + 7) ⟨G, F, z.M⟩ u → G 13#5 = BitVec.ofNat 64 i → G 1#5 = base + BitVec.ofNat 64 rp' →
      Same [1#5, 13#5, 14#5, 15#5] z.G G → Go u (fun t' => ∃ G', On base img (T (lid n 25)) ⟨G', noF, z.M⟩ t' ∧ G' 1#5 = base + BitVec.ofNat 64 rp' ∧
      G' 15#5 = base + BitVec.ofNat 64 (4 * T P.pool + 8 * i) ∧ Same [1#5, 13#5, 14#5, 15#5] z.G G') := by
    intro G F u hu e13 e1 hs
    refine Go.trans (hu.adr (by decide) c4.2.1) fun u1 hu1 => ?_
    refine (hu1.run _ c5 ⟨trivial, trivial⟩).mono fun u2 hu2 => ⟨_, hk ▸ hu2.forget, ?_, ?_, ?_⟩
    · exact e1
    · show wordAddr base _ + (G 13#5 <<< _) = _
      rw [e13, word_index]
    · exact ((hs.up (by decide) _).up (by decide) _)
  have e65 : BitVec.partInstall ((0#2 : BitVec 2) ++ 0b0000#4).toNat 16 65535#16 0#64 = BitVec.ofNat 64 65535 := by decide
  rcases hr with ⟨hi, hs, rfl⟩ | ⟨hi, hs, hs', rfl⟩
  · have e := (rd16 hs).trans (half16 hi)
    split at hu2
    · rw [c4.1] at hu2
      refine tail hu2 e ?_ (by same)
      show z.G 1#5 + zeroExtend 64 2#12 = _
      rw [h1]; exact add_lit base rp 2#12
    · rename_i hc
      refine absurd ?_ hc
      rw [Bool.not_eq_true', decide_eq_false_iff_not]
      intro he
      have he : setWidth 64 (Memory.read_bytes 2 (z.G 1#5 + zeroExtend 64 0#12 <<< 1) z.M) = BitVec.partInstall ((0#2 : BitVec 2) ++ 0b0000#4).toNat 16 65535#16 0#64 := he
      rw [e, e65] at he
      have := congrArg BitVec.toNat he
      simp only [BitVec.toNat_ofNat] at this
      omega
  · have e := rd16 hs
    split at hu2
    · rename_i hc
      rw [Bool.not_eq_true', decide_eq_false_iff_not] at hc
      exact absurd (show setWidth 64 (Memory.read_bytes 2 (z.G 1#5 + zeroExtend 64 0#12 <<< 1) z.M) = BitVec.partInstall ((0#2 : BitVec 2) ++ 0b0000#4).toNat 16 65535#16 0#64 from
        e.trans (by decide)) hc
    · refine Go.trans (hu2.run _ c3 ⟨trivial, trivial, trivial⟩) fun u3 hu3 => ?_
      refine tail hu3 ?_ ?_ (by same)
      · show setWidth 64 (Memory.read_bytes 4 (z.G 1#5 + zeroExtend 64 2#12 + zeroExtend 64 0#12 <<< 2) z.M) = _
        rw [h1, add_lit, show (zeroExtend 64 0#12 <<< 2 : BitVec 64) = 0#64 by decide, BitVec.add_zero, show rp + (2#12 : BitVec 12).toNat = rp + 2 from rfl, read_image I hwf hM (n := 4) (by decide) hs']
        apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
      · show z.G 1#5 + zeroExtend 64 2#12 + zeroExtend 64 4#12 = _
        rw [h1, add_lit, add_lit]; rfl

/-! ## The meter -/

theorem jcc_sle (v : Int64) : evalJcc64 .sle (.ofBitVec v.toBitVec) (.ofBitVec (zeroExtend 64 0#12)) = decide (v ≤ 0) := by
  show decide (Int64.ofUInt64 (UInt64.ofBitVec v.toBitVec) ≤ Int64.ofUInt64 (.ofBitVec (zeroExtend 64 0#12))) = _
  rw [show Int64.ofUInt64 (.ofBitVec (zeroExtend 64 0#12)) = 0 from by decide]; rfl

/-- **The meter and the end mark**, outside a slice's replay: `x5` is the word's first byte. Out of compute, or at the end mark, the
    run leaves the loop; else a unit is charged. -/
theorem meter_run {k : Nat} (C : LAt base img T n k (meterL (lid n) P)) (h : On base img k z t) {a : BitVec 64} (ha : z.G 15#5 = a) {op : UInt8}
    (hop : Memory.read_bytes 1 a z.M = op.toBitVec) (hmd : z.G 3#5 ≠ 1#64) {v : Int64} (hv : z.G 12#5 = v.toBitVec) :
    Go t (fun t' => ∃ G', G' 5#5 = op.toBitVec.setWidth 64 ∧
      if v ≤ 0 then On base img (T (lid n 10)) ⟨G', noF, z.M⟩ t' ∧ Same [5#5] z.G G' else
      if op = 0 then On base img (if P.mid.isSome ∧ z.G 3#5 ≠ 0#64 then T (lid n 15) else T (lid n 10)) ⟨G', noF, z.M⟩ t' ∧ Same [5#5] z.G G' else
      On base img (T (lid n 3)) ⟨G', noF, z.M⟩ t' ∧ G' 12#5 = v.toBitVec - 1#64 ∧ Same [5#5, 12#5] z.G G') := by
  pieces [meterL] at C
  obtain ⟨-, c1, c2, c3, c4, c5, c6, c7, c8, -⟩ := C
  have e5 : setWidth 64 (Memory.read_bytes 1 (z.G 15#5 + zeroExtend 64 0#12 <<< 0) z.M) = op.toBitVec.setWidth 64 := by
    rw [ha, show (zeroExtend 64 0#12 <<< 0 : BitVec 64) = 0#64 by decide, BitVec.add_zero, hop]
  have b1 : evalJcc64 .eq (.ofBitVec (z.G 3#5)) (.ofBitVec (zeroExtend 64 1#12)) = false := by rw [jcc_eq']; exact decide_eq_false hmd
  have b2 : evalJcc64 .sle (.ofBitVec (z.G 12#5)) (.ofBitVec (zeroExtend 64 0#12)) = decide (v ≤ 0) := by rw [hv]; exact jcc_sle v
  refine Go.trans (h.run _ c1 ⟨trivial, trivial, trivial⟩) fun u hu => ?_
  refine Go.trans (hu.no c2.1 (congrArg some b1)) fun u2 hu2 => ?_
  refine Go.trans (hu2.run _ c3 ⟨trivial, trivial⟩) fun u3 hu3 => ?_
  by_cases hv0 : v ≤ 0
  · refine (hu3.yes c4.1 (congrArg some (b2.trans (decide_eq_true hv0)))).mono fun u4 hu4 => ⟨hu4.sy.G, e5, ?_⟩
    rw [ite_eq_left hv0]
    exact ⟨hu4.forget, by same⟩
  refine Go.trans (hu3.no c4.1 (congrArg some (b2.trans (decide_eq_false hv0)))) fun u4 hu4 => ?_
  have e0 : op.toBitVec.setWidth 64 = 0#64 ↔ op = 0 := by
    constructor
    · intro h
      have := congrArg BitVec.toNat h
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this
      apply UInt8.toNat_inj.mp
      have h2 := op.toNat_lt
      have : op.toNat % 2 ^ 64 = 0 := this
      show op.toNat = 0; omega
    · rintro rfl; rfl
  by_cases ho : op = 0
  · refine Go.trans (hu4.nzero c4.2.1 (e5.trans (e0.mpr ho))) fun u5 hu5 => ?_
    cases hm : P.mid.isSome with
    | false =>
      rw [hm] at c5
      refine (hu5.b c5.1).mono fun u6 hu6 => ⟨hu6.sy.G, e5, ?_⟩
      rw [ite_eq_right hv0, ite_eq_left ho, ite_eq_right (fun h => by cases h.1)]
      exact ⟨hu6.forget, by same⟩
    | true =>
      rw [hm] at c5
      by_cases h3 : z.G 3#5 = 0#64
      · refine (hu5.zero c5.1 h3).mono fun u6 hu6 => ⟨hu6.sy.G, e5, ?_⟩
        rw [ite_eq_right hv0, ite_eq_left ho, ite_eq_right (fun h => h.2 h3)]
        exact ⟨hu6.forget, by same⟩
      · refine Go.trans (hu5.nonzero c5.1 h3) fun u6 hu6 => ?_
        refine (hu6.b c5.2.1).mono fun u7 hu7 => ⟨hu7.sy.G, e5, ?_⟩
        rw [ite_eq_right hv0, ite_eq_left ho, ite_eq_left ⟨rfl, h3⟩]
        exact ⟨hu7.forget, by same⟩
  · refine Go.trans (hu4.nnonzero c4.2.1 (by rw [show (Sy.G _ 5#5) = _ from e5]; exact fun h => ho (e0.mp h))) fun u5 hu5 => ?_
    rw [c6.1] at hu5
    refine Go.trans (hu5.run _ c7 ⟨trivial, trivial⟩) fun u6 hu6 => ?_
    refine (hu6.b c8.1).mono fun u7 hu7 => ⟨hu7.sy.G, e5, ?_⟩
    rw [ite_eq_right hv0, ite_eq_right ho]
    exact ⟨hu7.forget, by show z.G 12#5 - _ = _; rw [hv]; rfl, by same⟩

end

#trjitt_verify_axioms fetch_run
#trjitt_verify_axioms meter_run

end Trjitt.Backend.Arm64Cold
