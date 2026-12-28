import Trjitt.Backend.Arm64ColdAlu

/-!
# The 32-bit group of the ARM64 cold stepper

`alu32_out` is `alu64_out` for 32-bit operations. Their result leaves the case zero-extended; `fin32` is the shared end behind them.
-/

namespace Trjitt.Backend.Arm64Cold
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

open BitVec
open Trjitt.Sbpf Trjitt.Ir Trjitt.Tactics.FrameSpec Trjitt.Tactics.LnsymSim
open Trjitt.Emit.Arm64Encoder Trjitt.Emit.MemAndCallSim Trjitt.Emit.Arm64Stepper Trjitt.Emit.Arm64BranchFrames
open Trjitt.Backend.Arm64Emit Trjitt.Backend.ColdOp Trjitt.Backend.Arm64IsaLemmas Trjitt.Backend.Arm64ProofBase
open Trjitt.Backend.X64ColdSim (tag64 tag32 Is32 AluFields aluEval)
open Trjitt.Backend.X64OpSimDivMacro (isZero isM1 isMin divVal divOp eval_div)
open Trjitt.Backend.Arm64OpSimDiv (sdiv_ofInt srem_ofInt urem_msub)
open Trjitt.Backend.Arm64OpSimAlu (mod64_eq mod32_eq)
open Trjitt.Backend.BitVecBridges

set_option maxHeartbeats 400000
set_option autoImplicit false

section
variable {base : BitVec 64} {img : ByteArray} {T : UInt32 → Nat} {n : Nat} {G : Regs} {M : Memory} {s t : ArmState}

/-- The shared end of the 32-bit cases: sign extension when the word asks for it. -/
def fin32 (b : Bool) (X : BitVec 64) : BitVec 64 := if b then signExtend 64 (setWidth 32 X) else X

/-- A 32-bit result, extended as asked. -/
def ext32 (b : Bool) (r : UInt32) : UInt64 := if b then sext32To64 (Int32.ofUInt32 r) else r.toUInt64

theorem fin32_val (b : Bool) (r : UInt32) : fin32 b (setWidth 64 r.toBitVec) = (ext32 b r).toBitVec := by
  unfold fin32 ext32
  cases b
  · rfl
  · exact sext_imm r

theorem low (x : UInt64) : setWidth 32 x.toBitVec = x.toUInt32.toBitVec := (BitVecBridges.uint64_toUInt32_toBitVec x).symm

theorem jcc32_eq (a b : BitVec 64) : evalJcc32 .eq (.ofBitVec a) (.ofBitVec b) = decide (setWidth 32 a = setWidth 32 b) := by
  show ((UInt64.ofBitVec a).toUInt32 == (UInt64.ofBitVec b).toUInt32) = _
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
  exact ⟨fun h => by have := congrArg UInt32.toBitVec h; rwa [BitVecBridges.uint64_toUInt32_toBitVec, BitVecBridges.uint64_toUInt32_toBitVec] at this,
    fun h => UInt32.eq_of_toBitVec_eq (by rw [BitVecBridges.uint64_toUInt32_toBitVec, BitVecBridges.uint64_toUInt32_toBitVec]; exact h)⟩

/-- The words of a 32-bit operation that cannot trap. -/
def seq32 : AluOp → List I
  | .add => [addW 10#5 10#5 11#5] | .sub => [subW 10#5 10#5 11#5] | .mul => [mulW 10#5 10#5 11#5] | .or => [orrW 10#5 10#5 11#5]
  | .and => [andW 10#5 10#5 11#5] | .lsh => [lslW 10#5 10#5 11#5] | .rsh => [lsrW 10#5 10#5 11#5] | .neg => [negW 10#5 10#5]
  | .xor => [eorW 10#5 10#5 11#5] | .mov => [movW 10#5 11#5] | .arsh => [asrW 10#5 10#5 11#5]
  | _ => []

def simple32 : AluOp → Bool
  | .div | .mod | .sdiv | .smod | .uhmul | .shmul | .hor64 => false
  | _ => true

theorem ext_flag (ver : Version) (r : UInt32) : (if ver.explicitSignExt then r.toUInt64 else sext32To64 (Int32.ofUInt32 r)) = ext32 (!ver.explicitSignExt) r := by
  unfold ext32; cases ver.explicitSignExt <;> rfl

theorem seq32_val (ver : Version) (imm : Bool) {op : AluOp} (hop : simple32 op = true) (hsub : op = .sub → (imm && ver.swapSubImm) = false)
    {x y : UInt64} (hx : G 10#5 = x.toBitVec) (hy : G 11#5 = y.toBitVec) :
    ∃ u, evalAlu32 ver op imm x y = some u ∧ fin32 (coldAlu32NeedsSext ver op imm) ((exec (seq32 op) ⟨G, noF, M⟩).G 10#5) = u.toBitVec := by
  have key : ∀ {r : UInt32} {X : BitVec 64} {b : Bool}, X = setWidth 64 r.toBitVec → fin32 b X = (ext32 b r).toBitVec := fun h => by rw [h]; exact fin32_val _ _
  cases op <;> simp only [simple32, Bool.false_eq_true] at hop
  case add => exact ⟨_, congrArg some (ext_flag ver _), key (by show setWidth 64 (setWidth 32 (G 10#5) + setWidth 32 (G 11#5)) = _; rw [hx, hy, low, low]; rfl)⟩
  case sub =>
    refine ⟨ext32 (!ver.explicitSignExt) (x.toUInt32 - y.toUInt32), ?_, key (by show setWidth 64 (setWidth 32 (G 10#5) - setWidth 32 (G 11#5)) = _; rw [hx, hy, low, low]; rfl)⟩
    simp only [evalAlu32, hsub rfl]
    exact congrArg some (ext_flag ver _)
  case mul =>
    refine ⟨ext32 (!ver.enablePqr && !ver.explicitSignExt) (x.toUInt32 * y.toUInt32), ?_,
      key (by show setWidth 64 (setWidth 32 (G 10#5) * setWidth 32 (G 11#5)) = _; rw [hx, hy, low, low]; rfl)⟩
    simp only [evalAlu32, ext_flag]
    cases ver.enablePqr <;> rfl
  case or => exact ⟨_, rfl, by show setWidth 64 (setWidth 32 (G 10#5) ||| setWidth 32 (G 11#5)) = _; rw [hx, hy, low, low]; rfl⟩
  case and => exact ⟨_, rfl, by show setWidth 64 (setWidth 32 (G 10#5) &&& setWidth 32 (G 11#5)) = _; rw [hx, hy, low, low]; rfl⟩
  case xor => exact ⟨_, rfl, by show setWidth 64 (setWidth 32 (G 10#5) ^^^ setWidth 32 (G 11#5)) = _; rw [hx, hy, low, low]; rfl⟩
  case neg => exact ⟨_, rfl, by show setWidth 64 (0#32 - setWidth 32 (G 10#5)) = _; rw [hx, low]; rfl⟩
  case mov =>
    refine ⟨ext32 (!imm && ver.explicitSignExt) y.toUInt32, ?_, key (by show setWidth 64 (setWidth 32 (G 11#5)) = _; rw [hy, low])⟩
    simp only [evalAlu32, ext32]
    split <;> rfl
  case lsh =>
    exact ⟨_, rfl, by
      show setWidth 64 (setWidth 32 (G 10#5) <<< ((setWidth 32 (G 11#5)).toNat % 32)) = _
      rw [hx, hy, uint32_shl_and31_toBitVec, mod32_eq]⟩
  case rsh =>
    exact ⟨_, rfl, by
      show setWidth 64 (setWidth 32 (G 10#5) >>> ((setWidth 32 (G 11#5)).toNat % 32)) = _
      rw [hx, hy, uint32_shr_and31_toBitVec, mod32_eq]⟩
  case arsh =>
    exact ⟨_, rfl, by
      show setWidth 64 (BitVec.sshiftRight (setWidth 32 (G 10#5)) ((setWidth 32 (G 11#5)).toNat % 32)) = _
      rw [hx, hy, arsh32_toBitVec, mod32_eq]⟩

theorem zero32 (y : UInt64) : setWidth 64 (setWidth 32 y.toBitVec) = 0#64 ↔ isZero true y = true := by
  show _ ↔ (y.toUInt32 == 0) = true
  rw [low, beq_iff_eq]
  constructor
  · intro h
    apply UInt32.toNat_inj.mp
    have := congrArg BitVec.toNat h
    have h2 := y.toUInt32.toNat_lt
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, UInt32.toNat_toBitVec] at this
    show y.toUInt32.toNat = 0; omega
  · intro h; rw [h]; rfl

theorem ne32 {y : UInt64} (h : isZero true y = false) : setWidth 32 y.toBitVec ≠ 0#32 := fun e => by
  have := (zero32 y).mp (by rw [e]; rfl)
  rw [h] at this; cases this

/-- The division guards of a 32-bit case. -/
theorem guard32 {k : Nat} {z v : UInt32} {x y : UInt64} (hx : G 10#5 = x.toBitVec) (hy : G 11#5 = y.toBitVec) (h : On base img k ⟨G, noF, M⟩ t)
    (C : LAt base img T n k (sdiv32L z v)) :
    Go t (fun t' => ∃ G', Same [13#5] G G' ∧ if isZero true y then On base img (T z) ⟨G', noF, M⟩ t' else
      if isMin true x && isM1 true y then On base img (T v) ⟨G', noF, M⟩ t' else On base img (k + 7) ⟨G', noF, M⟩ t') := by
  pieces [sdiv32L] at C
  obtain ⟨c0, c1, c2, c3, c4, c5⟩ := C
  refine Go.trans (h.run _ c0 ⟨trivial, trivial⟩) fun u0 hu0 => ?_
  have e13 : hu0.sy.G 13#5 = setWidth 64 (setWidth 32 y.toBitVec) := by show setWidth 64 (setWidth 32 (G 11#5)) = _; rw [hy]
  cases h0 : isZero true y with
  | true => exact (hu0.zero c1.1 (e13.trans ((zero32 y).mpr h0))).mono fun u hu => ⟨hu.sy.G, by same, hu.forget⟩
  | false =>
  refine Go.trans (hu0.nonzero c1.1 (fun e => by rw [show Sy.G _ 13#5 = _ from e13, zero32, h0] at e; cases e)) fun u1 hu1 => ?_
  refine Go.trans (hu1.run _ c2 ⟨trivial, trivial⟩) fun u2 hu2 => ?_
  have hm : (setWidth 32 y.toBitVec = -1#32) ↔ isM1 true y = true := by
    show _ ↔ (y.toUInt32 == 0xFFFFFFFF) = true
    rw [low, beq_iff_eq]
    exact ⟨fun h => UInt32.eq_of_toBitVec_eq h, fun h => by rw [h]; rfl⟩
  cases h1 : isM1 true y with
  | true =>
    have b1 : (!decide (setWidth 32 (G 11#5) = -1#32)) = false := by rw [hy, decide_eq_true (hm.mpr h1)]; rfl
    refine Go.trans (hu2.skip (n := 4) (by decide) c3.1 (congrArg some b1)) fun u3 hu3 => ?_
    refine Go.trans (hu3.run _ c4 ⟨trivial, trivial, trivial⟩) fun u4 hu4 => ?_
    have hn : (setWidth 32 x.toBitVec = 0x80000000#32) ↔ isMin true x = true := by
      show _ ↔ (x.toUInt32 == 0x80000000) = true
      rw [low, beq_iff_eq]
      exact ⟨fun h => UInt32.eq_of_toBitVec_eq h, fun h => by rw [h]; rfl⟩
    have b2 : evalJcc32 .eq (.ofBitVec (G 10#5)) (.ofBitVec 0x80000000#64) = isMin true x := by
      rw [jcc32_eq, hx, show setWidth 32 (0x80000000#64) = 0x80000000#32 by decide, Bool.eq_iff_iff, decide_eq_true_iff]; exact hn
    cases h2 : isMin true x with
    | true => exact (hu4.yes c5.1 (congrArg some (b2.trans h2))).mono fun u5 hu5 => ⟨hu5.sy.G, by same, hu5.forget⟩
    | false => exact (hu4.no c5.1 (congrArg some (b2.trans h2))).mono fun u5 hu5 => ⟨hu5.sy.G, by same, hu5.forget⟩
  | false =>
    have b1 : (!decide (setWidth 32 (G 11#5) = -1#32)) = true := by rw [hy, decide_eq_false (fun e => by rw [hm.mp e] at h1; cases h1)]; rfl
    refine (hu2.skip (n := 4) (by decide) c3.1 (congrArg some b1)).mono fun u3 hu3 => ⟨hu3.sy.G, by same, ?_⟩
    rw [Bool.and_false]; exact hu3.forget

/-- The dividing words of a 32-bit case, behind its guards. -/
theorem div32_words (sg q : Bool) {k : Nat} {st z v : UInt32} {x y : UInt64} (hx : G 10#5 = x.toBitVec) (hy : G 11#5 = y.toBitVec) (h0 : isZero true y = false)
    (h : On base img k ⟨G, noF, M⟩ t) (C : LAt base img T n k (ws (if q then [if sg then sdivW 10#5 10#5 11#5 else udivW 10#5 10#5 11#5] else
      [if sg then sdivW 13#5 10#5 11#5 else udivW 13#5 10#5 11#5, msubW 10#5 13#5 11#5 10#5]) ++ [bTo st])) :
    Go t (OutC base img T st z v G M (fin32 false) (some (divVal true sg q x y))) := by
  have hne := ne32 h0
  have lo : ∀ a : BitVec 32, setWidth 32 (setWidth 64 a) = a := fun a => by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth]; have := a.isLt; omega
  cases sg <;> cases q
  · refine (straight _ h C ⟨trivial, trivial, trivial⟩).mono fun u2 hu2 => ⟨hu2.sy.G, hu2, ?_, by same⟩
    show setWidth 64 (setWidth 32 (G 10#5) - setWidth 32 (setWidth 64 (if setWidth 32 (G 11#5) = 0#32 then 0#32 else setWidth 32 (G 10#5) / setWidth 32 (G 11#5))) * setWidth 32 (G 11#5)) = _
    rw [lo, hx, hy, ite_eq_right hne, low, low]; simp only [divVal, ↓reduceIte, Bool.false_eq_true]
    rw [uint32_toUInt64_toBitVec, UInt32.toBitVec_mod, urem_msub]
  · refine (straight _ h C ⟨trivial, trivial⟩).mono fun u2 hu2 => ⟨hu2.sy.G, hu2, ?_, by same⟩
    show setWidth 64 (if setWidth 32 (G 11#5) = 0#32 then 0#32 else setWidth 32 (G 10#5) / setWidth 32 (G 11#5)) = _
    rw [hx, hy, ite_eq_right hne, low, low]; simp only [divVal, ↓reduceIte, Bool.false_eq_true]
    rw [uint32_toUInt64_toBitVec, UInt32.toBitVec_div]
  · refine (straight _ h C ⟨trivial, trivial, trivial⟩).mono fun u2 hu2 => ⟨hu2.sy.G, hu2, ?_, by same⟩
    show setWidth 64 (setWidth 32 (G 10#5) - setWidth 32 (setWidth 64 (if setWidth 32 (G 11#5) = 0#32 then 0#32 else BitVec.sdiv (setWidth 32 (G 10#5)) (setWidth 32 (G 11#5)))) * setWidth 32 (G 11#5)) = _
    rw [lo, hx, hy, ite_eq_right hne, low, low]; simp only [divVal, ↓reduceIte, Bool.false_eq_true]
    rw [uint32_toUInt64_toBitVec]
    exact congrArg (setWidth 64) (srem_ofInt x.toUInt32.toBitVec y.toUInt32.toBitVec)
  · refine (straight _ h C ⟨trivial, trivial⟩).mono fun u2 hu2 => ⟨hu2.sy.G, hu2, ?_, by same⟩
    show setWidth 64 (if setWidth 32 (G 11#5) = 0#32 then 0#32 else BitVec.sdiv (setWidth 32 (G 10#5)) (setWidth 32 (G 11#5))) = _
    rw [hx, hy, ite_eq_right hne, low, low]; simp only [divVal, ↓reduceIte]
    rw [uint32_toUInt64_toBitVec, sdiv_ofInt]; rfl

theorem OutC.after {st z v : UInt32} {G1 : Regs} {fin : BitVec 64 → BitVec 64} {r : Option UInt64} (hs : Same caseRegs G G1)
    (h : OutC base img T st z v G1 M fin r t) : OutC base img T st z v G M fin r t := by
  cases r with
  | some u => obtain ⟨G', a, b, c⟩ := h; exact ⟨G', a, b, hs.trans c⟩
  | none => obtain ⟨G', a, c⟩ := h; exact ⟨G', a, hs.trans c⟩

/-- **A 32-bit operation, from the head of its group.** -/
theorem alu32_out (ver : Version) (imm : Bool) (op : AluOp) (hop : Is32 op) {k : Nat} {st z v : UInt32} {x y : UInt64} (hx : G 10#5 = x.toBitVec) (hy : G 11#5 = y.toBitVec)
    (h : On base img k ⟨G, noF, M⟩ t) (h14 : G 14#5 = byteR (tag32 ver imm op)) (C : LAt base img T n k (casesL n 49 (alu32 st z v))) :
    Go t (OutC base img T st z v G M (fin32 (coldAlu32NeedsSext ver op imm)) (evalAlu32 ver op imm x y)) := by
  refine Go.trans (cases_run _ _ C h h14) fun u hu => ?_
  have go : ∀ {is : List I}, is = seq32 op → simple32 op = true → (op = .sub → (imm && ver.swapSubImm) = false) → pre is ⟨G, noF, M⟩ → (exec is ⟨G, noF, M⟩).M = M →
      Same caseRegs G (exec is ⟨G, noF, M⟩).G → (∃ kb, On base img kb ⟨G, noF, M⟩ u ∧ LAt base img T n kb (ws is ++ [bTo st])) →
      Go u (OutC base img T st z v G M (fin32 (coldAlu32NeedsSext ver op imm)) (evalAlu32 ver op imm x y)) := by
    rintro is rfl hs hsub hp hM hS ⟨kb, hu, C⟩
    obtain ⟨w, e, hv⟩ := seq32_val (M := M) ver imm hs hsub hx hy
    rw [e]
    refine (straight _ hu C hp).mono fun u2 hu2 => ⟨_, ?_, hv, hS⟩
    rwa [hM] at hu2
  -- an unsigned division
  have ud : ∀ (q : Bool) {kb : Nat}, On base img kb ⟨G, noF, M⟩ u → LAt base img T n kb (ws [movW 13#5 11#5] ++ (cz 13#5 z :: (ws (if q then [udivW 10#5 10#5 11#5] else
      [udivW 13#5 10#5 11#5, msubW 10#5 13#5 11#5 10#5]) ++ [bTo st]))) →
      Go u (OutC base img T st z v G M (fin32 false) (if isZero true y then none else some (divVal true false q x y))) := by
    intro q kb hu C
    obtain ⟨c1, c2, c3⟩ := lat_append.mp C
    refine Go.trans (hu.run _ c1 ⟨trivial, trivial⟩) fun u1 hu1 => ?_
    have e13 : hu1.sy.G 13#5 = setWidth 64 (setWidth 32 y.toBitVec) := by show setWidth 64 (setWidth 32 (G 11#5)) = _; rw [hy]
    cases h0 : isZero true y with
    | true => exact (hu1.zero c2 (e13.trans ((zero32 y).mpr h0))).mono fun u hu => ⟨hu.sy.G, .inl hu.forget, by same⟩
    | false =>
      refine Go.trans (hu1.nonzero c2 (fun e => by rw [show Sy.G _ 13#5 = _ from e13, zero32, h0] at e; cases e)) fun u2 hu2 => ?_
      refine (div32_words false q (z := z) (v := v) ((up_ne G _ (by decide)).trans hx) ((up_ne G _ (by decide)).trans hy) h0 hu2.forget (by cases q <;> exact c3)).mono fun u3 h3 =>
        OutC.after (by same) h3
  -- a signed one
  have sd : ∀ (q : Bool) {kb : Nat}, On base img kb ⟨G, noF, M⟩ u → LAt base img T n kb ((sdiv32L z v ++ ws (if q then [sdivW 10#5 10#5 11#5] else
      [sdivW 13#5 10#5 11#5, msubW 10#5 13#5 11#5 10#5])) ++ [bTo st]) →
      Go u (OutC base img T st z v G M (fin32 false) (if isZero true y || (true && isMin true x && isM1 true y) then none else some (divVal true true q x y))) := by
    intro q kb hu C
    rw [List.append_assoc] at C
    obtain ⟨c1, c2⟩ := lat_append.mp C
    refine Go.trans (guard32 hx hy hu c1) fun u1 ⟨G1, hs, hu1⟩ => ?_
    have hs' := hs.mono (S' := caseRegs) (by decide)
    cases h0 : isZero true y with
    | true => rw [h0] at hu1; exact .refl ⟨G1, .inl hu1, hs'⟩
    | false =>
      rw [h0] at hu1
      cases h1 : isMin true x && isM1 true y with
      | true => rw [h1] at hu1; rw [Bool.true_and, h1]; exact .refl ⟨G1, .inr hu1, hs'⟩
      | false =>
        rw [h1] at hu1; rw [Bool.true_and, h1]
        exact (div32_words true q (z := z) (v := v) ((hs _ (by decide)).trans hx) ((hs _ (by decide)).trans hy) h0 hu1 (by cases q <;> exact c2)).mono fun u3 h3 => OutC.after hs' h3
  cases op
  case add => exact go rfl rfl (by simp) ⟨trivial, trivial⟩ rfl (by same) hu
  case mul => exact go rfl rfl (by simp) ⟨trivial, trivial⟩ rfl (by same) hu
  case or => exact go rfl rfl (by simp) ⟨trivial, trivial⟩ rfl (by same) hu
  case and => exact go rfl rfl (by simp) ⟨trivial, trivial⟩ rfl (by same) hu
  case lsh => exact go rfl rfl (by simp) ⟨trivial, trivial⟩ rfl (by same) hu
  case rsh => exact go rfl rfl (by simp) ⟨trivial, trivial⟩ rfl (by same) hu
  case neg => exact go rfl rfl (by simp) ⟨trivial, trivial⟩ rfl (by same) hu
  case xor => exact go rfl rfl (by simp) ⟨trivial, trivial⟩ rfl (by same) hu
  case mov => exact go rfl rfl (by simp) ⟨trivial, trivial⟩ rfl (by same) hu
  case arsh => exact go rfl rfl (by simp) ⟨trivial, trivial⟩ rfl (by same) hu
  case sub =>
    cases hsw : imm && ver.swapSubImm with
    | false =>
      simp only [tag32, hsw] at hu
      exact go rfl rfl (fun _ => hsw) ⟨trivial, trivial⟩ rfl (by same) hu
    | true =>
      simp only [tag32, hsw] at hu
      obtain ⟨kb, hu, C⟩ : ∃ kb, On base img kb ⟨G, noF, M⟩ u ∧ LAt base img T n kb (ws [subW 10#5 11#5 10#5] ++ [bTo st]) := hu
      simp only [evalAlu32, hsw]
      refine (straight _ hu C ⟨trivial, trivial⟩).mono fun u2 hu2 => ⟨_, hu2, ?_, by same⟩
      show fin32 (!ver.explicitSignExt) (setWidth 64 (setWidth 32 (G 11#5) - setWidth 32 (G 10#5))) = _
      rw [hx, hy, low, low, ← UInt32.toBitVec_sub, fin32_val, ext_flag]; rfl
  case div =>
    obtain ⟨kb, hu, C⟩ := hu
    have e := eval_div ver true false true imm x y (by simp)
    rw [show evalAlu32 ver .div imm x y = _ from e, Bool.false_and, Bool.false_and, Bool.or_false]
    exact ud true hu C
  case mod =>
    obtain ⟨kb, hu, C⟩ := hu
    have e := eval_div ver true false false imm x y (by simp)
    rw [show evalAlu32 ver .mod imm x y = _ from e, Bool.false_and, Bool.false_and, Bool.or_false]
    exact ud false hu C
  case sdiv =>
    obtain ⟨kb, hu, C⟩ := hu
    have e := eval_div ver true true true imm x y (by simp)
    rw [show evalAlu32 ver .sdiv imm x y = _ from e]
    exact sd true hu C
  case smod =>
    obtain ⟨kb, hu, C⟩ := hu
    have e := eval_div ver true true false imm x y (by simp)
    rw [show evalAlu32 ver .smod imm x y = _ from e]
    exact sd false hu C
  all_goals exact hop.elim

#trjitt_verify_axioms alu32_out

end

end Trjitt.Backend.Arm64Cold
