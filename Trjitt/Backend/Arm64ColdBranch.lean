import Trjitt.Backend.Arm64ColdJump
import Trjitt.Backend.Arm64ColdParts
import Trjitt.Backend.X64ColdMidBranch

/-!
# Branches in the middle of a block on ARM64

`MidAt` is the part of the stepper that runs from slot to slot, in an image. `ja_word` and `jcc_word` take a decoded branch to the jump with
the slot of its target or the one behind it; `jump_run` is that jump.
-/

namespace Trjitt.Backend.Arm64Cold
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

open BitVec
open Trjitt.Sbpf Trjitt.Ir Trjitt.Tactics.FrameSpec Trjitt.Tactics.LnsymSim
open Trjitt.Emit.Arm64Encoder Trjitt.Emit.MemAndCallSim Trjitt.Emit.Arm64Stepper Trjitt.Emit.Arm64BranchFrames
open Trjitt.Backend.Arm64Emit Trjitt.Backend.Arm64ColdStepper Trjitt.Backend.ColdOp Trjitt.Backend.Arm64IsaLemmas Trjitt.Backend.Arm64ProofBase
open Trjitt.Backend.Arm64HostOracle Trjitt.Backend.Arm64SlowMem Trjitt.Backend.Arm64FrameHost Trjitt.Backend.Arm64ExtStepper
open Trjitt.Backend.Arm64Call (PcEntry)
open Trjitt.Backend.Arm64Driver (ImageAt)
open Trjitt.Backend.Arm64MemCallProofs (AtWord)
open Trjitt.Backend.X64HostOracle (HostLayout HostSide)
open Trjitt.Backend.X64ColdSim (TokAt WordAt RefAt JccWord evalJcc upd rhsOf)
open Trjitt.Backend.BitVecBridges

set_option maxHeartbeats 400000
set_option maxRecDepth 16384
set_option autoImplicit false

section
variable {ver : Version} {env : HostEnv} {sys : SyscallHandler} {H : HostCallContract ver env sys} {g : HostSide} {sp fb lr dep : BitVec 64} {HL : HostLayout} {m : GuestMem}
  {R : Nat → UInt64} {E : Memory} {s t : ArmState}
  {base : BitVec 64} {img : ByteArray} {T : UInt32 → Nat} {n : Nat} {P : Par} {G G' : Regs} {pc : Nat} {md rf cu rd : BitVec 64} {k : Nat} {mc : Arm64ColdMidConfig} {q : Nat} {f : Fields}

/-- The labels behind the mid-block cases. -/
abbrev jumpE (n : Nat) (mc : Arm64ColdMidConfig) : Nat := 81 + midCount mc (lid n)

/-- **The part of the stepper that runs from slot to slot, in an image.** -/
structure MidAt (base : BitVec 64) (img : ByteArray) (T : UInt32 → Nat) (n : Nat) (P : Par) (mc : Arm64ColdMidConfig) : Prop where
  on    : P.mid = some mc
  cases : LAt base img T n (T (lid n 5) + 1 + len (casesL n 28 (alu64 (lid n 7) (lid n 11) (lid n 12))) + len (casesL n 49 (alu32 (lid n 6) (lid n 11) (lid n 12))) +
    len (casesL n 65 (memL (lid n 27) (lid n 7) (lid n 8) (lid n 14) P.tl P.ts))) (midL n 81 mc (lid n))
  taken : ∃ k, LAt base img T n k (takenL (lid n)) ∧ k + len (takenL (lid n)) = T (lid n 15)
  jump  : LAt base img T n (T (lid n 15)) (jumpL (lid n) P mc (jumpE n mc))
  call  : ∃ k, LAt base img T n k (callL mc)
  disp  : LAt base img T n (T (lid n 19)) (dispL (lid n) P mc (jumpE n mc + 2))
  halts : ∃ k, LAt base img T n k (haltsL mc)

theorem taken_len (l : Nat → UInt32) : len (takenL l) = 4 := by kernel_rfl

theorem taken_lab (C : LAt base img T n k (takenL (lid n))) : T (lid n 15) = k + 4 := by
  pieces [takenL] at C
  obtain ⟨-, -, -, -, c, -⟩ := C
  exact c

theorem call_lab (C : LAt base img T n k (callL mc)) : T (lid n 19) = k + len (callL mc) := by
  have e : callL mc = (callA mc ++ (callPushL mc.ver mc.cfg ++ ([.w (encodeBlr 13#5)] ++ ws [popZ 30#5, pop' 30#5 13#5 2#7]))) ++ [.lab 19] := by
    unfold callL callB; simp only [List.append_assoc]
  rw [e] at C ⊢
  rw [len_append]
  exact (lat_append.mp C).2.1

theorem midAt_of (hP : P.mid = some mc) {k0 : Nat} (C : LAt base img T n k0 (coreL n P)) : MidAt base img T n P mc := by
  obtain ⟨-, -, -, -, h⟩ := core_parts C
  obtain ⟨k1, k2, c1, c2, e1⟩ := h mc hP
  obtain ⟨t1, c2⟩ := lat_append.mp c2
  obtain ⟨t2, c2⟩ := lat_append.mp c2
  obtain ⟨t3, c2⟩ := lat_append.mp c2
  obtain ⟨t4, t5⟩ := lat_append.mp c2
  have e15 := taken_lab t1
  have e19 := call_lab t3
  rw [taken_len] at t2 t3 t4 t5 e19
  rw [← e15] at t2 t3 t4 t5 e19
  rw [← e19] at t4 t5
  exact ⟨hP, e1 ▸ c1, ⟨_, t1, by rw [taken_len, e15]⟩, t2, ⟨_, t3⟩, t4, ⟨_, t5⟩⟩

/-! ## To a case behind the memory words -/

/-- From the decoded word to the mid-block cases. -/
theorem to_midcase (C : CoreAt base img T n P) (M : MidAt base img T n P mc) (A : AtOp ver env sp fb lr dep E base img HL m R pc md rf cu rd q f (T (lid n 5) + 1) G t)
    {tag : UInt8} (ht : f.opc &&& coldOpcMask = tag) (hr : 42 ≤ tag.toNat → True)
    (h1 : (alu64 (lid n 7) (lid n 11) (lid n 12)).find? (fun x => x.tag == tag) = none) (h2 : (alu32 (lid n 6) (lid n 11) (lid n 12)).find? (fun x => x.tag == tag) = none)
    (h3 : (memL (lid n 27) (lid n 7) (lid n 8) (lid n 14) P.tl P.ts).find? (fun x => x.tag == tag) = none) :
    G 14#5 = byteR tag ∧ Go t (On base img (T (lid n 5) + 1 + len (casesL n 28 (alu64 (lid n 7) (lid n 11) (lid n 12))) + len (casesL n 49 (alu32 (lid n 6) (lid n 11) (lid n 12))) +
      len (casesL n 65 (memL (lid n 27) (lid n 7) (lid n 8) (lid n 14) P.tl P.ts))) ⟨G, noF, t.mem⟩) := by
  obtain ⟨G0, D⟩ := A.dec
  have h14 : G 14#5 = byteR tag := by rw [D.tag, ht]
  exact ⟨h14, Go.trans (past A.on h14 C.a64 h1) fun u hu => Go.trans (past hu h14 C.a32 h2) fun u2 hu2 => past hu2 h14 C.mem h3⟩

/-- **The pc behind a branch.** Both continuations end at the jump. -/
theorem goto_run (M : MidAt base img T n P mc) (g0 : Ground env sp fb) {F : BitVec 4 → Option Bool} (tk : Bool) {pc' : Nat} (L : Loop env sp fb dep pc md rf cu G) (h1 : G 1#5 = rd)
    (Hd : Held ver env sp fb lr HL m R E t) (hpc : BitVec.ofNat 64 pc' = BitVec.ofNat 64 pc + 1#64 + (if tk then G 8#5 else 0#64))
    (h : On base img (if tk then T (lid n 16) else T (lid n 17)) ⟨G, F, t.mem⟩ t) :
    Go t (Cold ver env sp fb lr dep E base img HL m R pc' md rf cu rd (T (lid n 15))) := by
  obtain ⟨k, C, hk⟩ := M.taken
  rw [taken_len] at hk
  pieces [takenL] at C
  obtain ⟨c0, c1, c2, c3, c4⟩ := C
  cases tk with
  | true =>
    simp only [↓reduceIte] at h hpc
    rw [c0.1] at h
    refine Go.trans (h.run _ c1 ⟨trivial, trivial, trivial⟩) fun u hu => (hu.b c2.1).mono fun u2 hu2 => ?_
    refine Cold.of_on g0 (hu2.weak (z' := ⟨hu.sy.G, noF, u2.mem⟩) (fun _ => rfl) hu2.mem.symm (fun _ _ h => (by cases h))) ⟨L.ctx, ?_, L.md, L.rf, L.cu, L.dep, L.fb, L.sp⟩ h1 (Hd.congr g0 hu2.mem)
    show G 2#5 + zeroExtend 64 1#12 + G 8#5 = _
    rw [L.pc, hpc]; rfl
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, BitVec.add_zero] at h hpc
    rw [c2.2.1] at h
    refine (h.run _ c3 ⟨trivial, trivial⟩).mono fun u hu => ?_
    rw [show T (lid n 15) = _ from c4.1]
    refine Cold.of_on g0 (hu.weak (z' := ⟨hu.sy.G, noF, u.mem⟩) (fun _ => rfl) hu.mem.symm (fun _ _ h => (by cases h))) ⟨L.ctx, ?_, L.md, L.rf, L.cu, L.dep, L.fb, L.sp⟩ h1 (Hd.congr g0 hu.mem)
    show G 2#5 + zeroExtend 64 1#12 = _
    rw [L.pc, hpc]; rfl

/-- The slot a taken branch leads to, as the stepper computes it. -/
theorem target_eq {pc : Nat} {d : Int16} (h : 0 ≤ (pc : Int) + 1 + d.toInt) (hpc : pc < 2 ^ 62) :
    BitVec.ofNat 64 (jumpTargetPc pc d) = BitVec.ofNat 64 pc + 1#64 + (sextInt64 d.toInt).toBitVec := by
  have hd := d.toInt_lt
  have hd' := d.le_toInt
  have e : (sextInt64 d.toInt).toBitVec = BitVec.ofInt 64 d.toInt := by
    unfold sextInt64; rfl
  rw [e]
  apply BitVec.eq_of_toInt_eq
  unfold jumpTargetPc
  rw [show BitVec.ofNat 64 pc + 1#64 + BitVec.ofInt 64 d.toInt = BitVec.ofInt 64 ((pc : Int) + 1 + d.toInt) from by
    rw [BitVec.ofInt_add, BitVec.ofInt_add]; rfl]
  congr 1
  rw [← BitVec.ofInt_natCast]
  congr 1
  omega

/-- **`ja`.** -/
theorem ja_word (C : CoreAt base img T n P) (M : MidAt base img T n P mc) (g0 : Ground env sp fb) {d : Int16} (hf : f = ⟨coldOpcJa, 0, 0, d, 0⟩) (h0 : 0 ≤ (pc : Int) + 1 + d.toInt) (hpc : pc < 2 ^ 62)
    (A : AtOp ver env sp fb lr dep E base img HL m R pc md rf cu rd q f (T (lid n 5) + 1) G t) :
    Go t (Cold ver env sp fb lr dep E base img HL m R (jumpTargetPc pc d) md rf cu rd (T (lid n 15))) := by
  subst hf
  obtain ⟨h14, go⟩ := to_midcase (tag := coldOpcJa) C M A (by show coldOpcJa &&& coldOpcMask = _; decide) (fun _ => trivial) rfl rfl rfl
  obtain ⟨G0, D⟩ := A.dec
  refine Go.trans go fun u hu => ?_
  have c := M.cases
  unfold midL at c
  have := cases_run coldOpcJa _ (lat_append.mp c).1 hu h14
  refine Go.trans this fun u2 h2 => ?_
  obtain ⟨kb, h2, cb⟩ : ∃ kb, On base img kb ⟨G, noF, t.mem⟩ u2 ∧ LAt base img T n kb ([] ++ [bTo (lid n 16)]) := h2
  refine Go.trans (h2.b cb.1) fun u3 h3 => ?_
  refine goto_run M g0 true A.loop A.rd (A.held.congr g0 h3.mem) ?_ (h3.weak (z' := ⟨G, noF, u3.mem⟩) (fun _ => rfl) h3.mem.symm (fun _ _ h => h))
  rw [ite_eq_left rfl, D.off]; exact target_eq h0 hpc

/-! ## Conditions -/

theorem jccConds_find (c : JmpCond) : jccConds.find? (fun x => x.1 == coldJmpCondCode c) = if c = .set then none else some (coldJmpCondCode c, jmpCondToArmCond c) := by
  cases c <;> rfl

/-- **The chain of conditions.** -/
theorem arms_run (w32 : Bool) (c : JmpCond) (hc : c ≠ .set) {taken npast : UInt32} {M : Memory} {x y : UInt64} (h10 : G 10#5 = x.toBitVec) (h11 : G 11#5 = y.toBitVec) (h13 : G 13#5 = byteR (coldJmpCondCode c))
    (l : List (UInt8 × BitVec 4)) : ∀ {e k : Nat} {F : BitVec 4 → Option Bool} {t : ArmState}, LAt base img T n k (jccArms w32 n taken npast e l) → On base img k ⟨G, F, M⟩ t →
      l.find? (fun x => x.1 == coldJmpCondCode c) = some (coldJmpCondCode c, jmpCondToArmCond c) → (∀ x ∈ l, x.1.toNat < 11) →
      Go t (On base img (T (if evalJcc w32 c x y then taken else npast)) ⟨G, noF, M⟩) := by
  induction l with
  | nil => intro _ _ _ _ _ _ h; cases h
  | cons a l ih =>
    intro e k F t C h hf hl
    obtain ⟨code, cc⟩ := a
    unfold jccArms at C
    obtain ⟨C1, C2⟩ := lat_append.mp C
    obtain ⟨c1, c2, c3, c4, c5, c6, -⟩ : LAt base img T n k [.w (cmpI 13#5 (BitVec.ofNat 12 code.toNat)).op, bc Cond.ne (lid n e), .w (if w32 then encodeCmpReg32 10#5 11#5 else encodeCmpReg64 10#5 11#5),
      bc cc taken, bTo npast, .lab e] := C1
    have hcl := hl _ List.mem_cons_self
    have hcc : (coldJmpCondCode c).toNat < 11 := by cases c <;> decide
    refine Go.trans (h.run (T := T) (n := n) [cmpI 13#5 (BitVec.ofNat 12 code.toNat)] ⟨c1, trivial⟩ ⟨trivial, trivial⟩) fun u hu => ?_
    have b : evalJcc64 .ne (.ofBitVec (G 13#5)) (.ofBitVec (zeroExtend 64 (BitVec.ofNat 12 code.toNat))) = !decide (coldJmpCondCode c = code) := by
      rw [jcc_ne, h13]
      congr 1
      refine decide_eq_decide.mpr ⟨fun h => ?_, fun h => ?_⟩
      · have := congrArg BitVec.toNat h
        simp only [byteR, BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this
        apply UInt8.toNat_inj.mp
        have e1 : (coldJmpCondCode c).toBitVec.toNat = (coldJmpCondCode c).toNat := rfl
        rw [e1] at this
        dsimp only at hcl
        omega
      · subst h
        apply BitVec.eq_of_toNat_eq
        simp only [byteR, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
        have e1 : (coldJmpCondCode c).toBitVec.toNat = (coldJmpCondCode c).toNat := rfl
        rw [e1]; omega
    by_cases hx : coldJmpCondCode c = code
    · subst hx
      have ecc : cc = jmpCondToArmCond c := by
        have := hf
        rw [List.find?_cons, show ((coldJmpCondCode c, cc).1 == coldJmpCondCode c) = true from beq_self_eq_true _] at this
        injection this with this
        exact congrArg Prod.snd this
      subst ecc
      refine Go.trans (hu.no c2 (congrArg some (b.trans (by rw [decide_eq_true rfl]; rfl)))) fun u1 hu1 => ?_
      have fin : ∀ {F' : BitVec 4 → Option Bool} {v : ArmState}, F' (jmpCondToArmCond c) = some (evalJcc w32 c x y) → On base img (k + 1 + 1 + 1) ⟨G, F', M⟩ v →
          Go v (On base img (T (if evalJcc w32 c x y then taken else npast)) ⟨G, noF, M⟩) := by
        intro F' v hF hv
        cases hb : evalJcc w32 c x y with
        | true => rw [hb] at hF; exact (hv.yes c4 hF).mono fun w hw => hw.forget
        | false => rw [hb] at hF; exact Go.trans (hv.no c4 hF) fun w hw => (hw.b c5).mono fun w2 hw2 => hw2.forget
      cases w32 with
      | false =>
        refine Go.trans (hu1.run (T := T) (n := n) [cmpR 10#5 11#5] ⟨c3, trivial⟩ ⟨trivial, trivial⟩) fun v hv => fin ?_ hv
        refine (flagsOf_jmp _ hc).trans (congrArg some ?_)
        show evalJcc64 c (.ofBitVec (G 10#5)) (.ofBitVec (G 11#5)) = _
        rw [h10, h11]; rfl
      | true =>
        refine Go.trans (hu1.run (T := T) (n := n) [cmpW 10#5 11#5] ⟨c3, trivial⟩ ⟨trivial, trivial⟩) fun v hv => fin ?_ hv
        refine (flagsOf_jmp _ hc).trans (congrArg some ?_)
        show evalJcc32 c (.ofBitVec (G 10#5)) (.ofBitVec (G 11#5)) = _
        rw [h10, h11]; rfl
    · refine Go.trans (hu.yes c2 (congrArg some (b.trans (by rw [decide_eq_false hx]; rfl)))) fun u1 hu1 => ?_
      rw [c6] at hu1
      refine ih (k := k + 5) C2 hu1 ?_ fun x hx => hl x (List.mem_cons_of_mem _ hx)
      rwa [List.find?_cons, show ((code, cc).1 == coldJmpCondCode c) = false from beq_eq_false_iff_ne.mpr (Ne.symm hx)] at hf

/-- **A conditional branch.** -/
theorem jccL_run (w32 : Bool) (c : JmpCond) {taken npast : UInt32} {M : Memory} {x y : UInt64} {op : UInt8} {e k : Nat} (h5 : G 5#5 = byteR op) (h10 : G 10#5 = x.toBitVec) (h11 : G 11#5 = y.toBitVec)
    (hcode : (if (op &&& coldFlagReg) == 0 then G 7#5 else G 9#5) = byteR (coldJmpCondCode c)) (C : LAt base img T n k (jccL w32 n taken npast e)) {F : BitVec 4 → Option Bool}
    (h : On base img k ⟨G, F, M⟩ t) :
    Go t (fun u => ∃ G', On base img (T (if evalJcc w32 c x y then taken else npast)) ⟨G', noF, M⟩ u ∧ Same [13#5, 14#5] G G') := by
  unfold jccL at C
  obtain ⟨C1, C⟩ := lat_append.mp C
  obtain ⟨C2, C3⟩ := lat_append.mp C
  obtain ⟨C3, C4⟩ := lat_append.mp C3
  rw [ws_len] at C2 C3 C4
  refine Go.trans (h.run jccHead C1 ⟨trivial, trivial, rfl, trivial⟩) fun u hu => ?_
  have e13 : hu.sy.G 13#5 = byteR (coldJmpCondCode c) := by
    have e14 : (evalUbfx64 (.ofBitVec (G 5#5)) 7 1).toBitVec = if (op &&& coldFlagReg) == 0 then 0#64 else 1#64 := by rw [h5]; exact bit7 _
    have b : evalJcc64 .ne (.ofBitVec (evalUbfx64 (.ofBitVec (G 5#5)) 7 1).toBitVec) (.ofBitVec (zeroExtend 64 0#12)) = !((op &&& coldFlagReg) == 0) := by
      rw [jcc_ne, e14]; cases (op &&& coldFlagReg) == 0 <;> decide
    rw [← hcode]
    show (if some (evalJcc64 .ne (.ofBitVec (evalUbfx64 (.ofBitVec (G 5#5)) 7 1).toBitVec) (.ofBitVec (zeroExtend 64 0#12))) = some true then G 9#5 else G 7#5) = _
    rw [b]
    cases (op &&& coldFlagReg) == 0 <;> rfl
  have s1 : Same [13#5, 14#5] G hu.sy.G := by same
  have hu : On base img (k + 3) ⟨hu.sy.G, noF, M⟩ u := hu.forget
  revert hu
  generalize hu.sy.G = G1 at e13 s1
  intro hu
  have x10 : G1 10#5 = x.toBitVec := (s1 _ (by decide)).trans h10
  have x11 : G1 11#5 = y.toBitVec := (s1 _ (by decide)).trans h11
  obtain ⟨c1, c2, c3, c4, c5, c6, -⟩ : LAt base img T n (k + 3) [.w (cmpI 13#5 3#12).op, bc Cond.ne (lid n e), .w (if w32 then encodeTstReg32 10#5 11#5 else encodeTstReg64 10#5 11#5),
    bc Cond.ne taken, bTo npast, .lab e] := C2
  refine Go.trans (hu.run (T := T) (n := n) [cmpI 13#5 3#12] ⟨c1, trivial⟩ ⟨trivial, trivial⟩) fun u1 hu1 => ?_
  have b : evalJcc64 .ne (.ofBitVec (G1 13#5)) (.ofBitVec (zeroExtend 64 3#12)) = !decide (c = .set) := by
    rw [jcc_ne, e13]; cases c <;> decide
  by_cases hc : c = .set
  · subst hc
    refine Go.trans (hu1.no c2 (congrArg some b)) fun u2 hu2 => ?_
    have fin : ∀ {F' : BitVec 4 → Option Bool} {v : ArmState}, F' Cond.ne = some (evalJcc w32 .set x y) → On base img (k + 3 + 1 + 1 + 1) ⟨G1, F', M⟩ v →
        Go v (fun u => ∃ G', On base img (T (if evalJcc w32 .set x y then taken else npast)) ⟨G', noF, M⟩ u ∧ Same [13#5, 14#5] G G') := by
      intro F' v hF hv
      cases hb : evalJcc w32 .set x y with
      | true => rw [hb] at hF; exact (hv.yes c4 hF).mono fun w hw => ⟨_, hw.forget, s1⟩
      | false => rw [hb] at hF; exact Go.trans (hv.no c4 hF) fun w hw => (hw.b c5).mono fun w2 hw2 => ⟨_, hw2.forget, s1⟩
    cases w32 with
    | false =>
      refine Go.trans (hu2.run (T := T) (n := n) [tstR 10#5 11#5] ⟨c3, trivial⟩ ⟨trivial, trivial⟩) fun v hv => fin ?_ hv
      show some (evalJcc64 .set (.ofBitVec (G1 10#5)) (.ofBitVec (G1 11#5))) = _
      rw [x10, x11]; rfl
    | true =>
      refine Go.trans (hu2.run (T := T) (n := n) [tstW 10#5 11#5] ⟨c3, trivial⟩ ⟨trivial, trivial⟩) fun v hv => fin ?_ hv
      show some (evalJcc32 .set (.ofBitVec (G1 10#5)) (.ofBitVec (G1 11#5))) = _
      rw [x10, x11]; rfl
  · refine Go.trans (hu1.yes c2 (congrArg some (b.trans (by rw [decide_eq_false hc]; rfl)))) fun u2 hu2 => ?_
    rw [c6] at hu2
    exact (arms_run w32 c hc x10 x11 e13 jccConds C3 hu2 (by rw [jccConds_find, ite_eq_right hc]) (by decide)).mono fun w hw => ⟨_, hw, s1⟩

end

#trjitt_verify_axioms midAt_of
#trjitt_verify_axioms ja_word
#trjitt_verify_axioms jccL_run

end Trjitt.Backend.Arm64Cold
