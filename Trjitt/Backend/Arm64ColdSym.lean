import Trjitt.Backend.Arm64Sym
import Trjitt.Backend.Arm64ColdProg
import Trjitt.Backend.Arm64CallSlot

/-!
# Running listed code symbolically

A straight run of listed code is `exec` on the symbolic processor of `Arm64Sym`; the branch lemmas take a run from one label to the next.
-/

namespace Trjitt.Backend.Arm64Cold
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

open BitVec
open Trjitt.Sbpf Trjitt.Ir Trjitt.Tactics.FrameSpec Trjitt.Tactics.LnsymSim
open Trjitt.Emit.Arm64Encoder Trjitt.Emit.Arm64Stepper Trjitt.Emit.Arm64BranchFrames Trjitt.Emit.MemAndCallSim
open Trjitt.Backend.Arm64Emit Trjitt.Backend.TargetCfgSim Trjitt.Backend.Arm64MemCallProofs
open Trjitt.Backend.Arm64ProofBase Trjitt.Backend.Arm64SliceSim Trjitt.Backend.Arm64OpSimAlu Trjitt.Backend.Arm64OpSim
open Trjitt.Backend.Arm64Relocation Trjitt.Backend.Arm64BranchHost Trjitt.Backend.Arm64IsaLemmas Trjitt.Backend.Arm64Walk
open Trjitt.Backend.Arm64SlowMem Trjitt.Backend.Arm64ExtStepper Trjitt.Backend.BitVecBridges Trjitt.Backend.Arm64OpSimDiv Trjitt.Backend.Arm64CoreSpecs
open Trjitt.Backend.Arm64ProgramSim (conditionHolds_congr flags_word)

variable {base : BitVec 64} {img : ByteArray} {i : Nat} {z : Sy} {s t : ArmState}

abbrev ws (l : List I) : List L := l.map fun x => .w x.op

theorem ws_len (l : List I) : len (ws l) = l.length := by
  induction l with
  | nil => rfl
  | cons x l ih => simp only [List.map_cons, len, L.len, List.length_cons, ih]; omega

/-- **A straight run.** -/
theorem On.run {T : UInt32 → Nat} {n : Nat} (l : List I) : ∀ {i : Nat} {z : Sy} {t : ArmState}, On base img i z t → LAt base img T n i (ws l) → pre l z →
    Go t (On base img (i + l.length) (exec l z)) := by
  induction l with
  | nil => intro i z t h _ _; exact .refl h
  | cons x l ih =>
    intro i z t h hl hp
    refine Go.trans (.one (x.ok h (hl.1 t h.at'.1) hp.1)) fun u hu => ?_
    have := ih hu hl.2 hp.2
    rwa [show i + 1 + l.length = i + (x :: l).length by simp only [List.length_cons]; omega] at this

/-! ## Branches -/

theorem stepi_adr {rd : BitVec 5} (hrd : rd ≠ 31#5) {j : Nat} (herr : r .ERR s = .None) (hpc : r .PC s = wordAddr base i)
    (hf : fetch_inst (wordAddr base i) s = some (Arm64Emit.encodeAdr rd (BitVec.ofInt 21 (((4 * j : Nat) : Int) - ((4 * i : Nat) : Int)))))
    (h1 : -(2 ^ 18 : Int) ≤ (j : Int) - i) (h2 : (j : Int) - i < 2 ^ 18) :
    stepi_arm64_ext s = w .PC (wordAddr base i + 4#64) (w (.GPR rd) (wordAddr base j) s) := by
  rw [stepi_ext_eq_stepi_of_decode herr hpc hf (Arm64ExtStepper.decode_encodeAdr rd _) ⟨trivial, trivial⟩
    (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h),
    Arm64ExtStepper.stepi_encodeAdr s _ rd _ hrd herr hpc hf]
  have e : wordAddr base i + BitVec.signExtend 64 (BitVec.ofInt 21 (((4 * j : Nat) : Int) - ((4 * i : Nat) : Int))) =
      wordAddr base j := by
    have e1 : BitVec.signExtend 64 (BitVec.ofInt 21 (((4 * j : Nat) : Int) - ((4 * i : Nat) : Int))) =
        BitVec.ofInt 64 (((4 * j : Nat) : Int) - ((4 * i : Nat) : Int)) := by
      apply BitVec.eq_of_toInt_eq
      rw [BitVec.toInt_signExtend_of_le (by omega), BitVec.toInt_ofInt, BitVec.toInt_ofInt]
      rw [Int.bmod_eq_of_le (by omega) (by omega), Int.bmod_eq_of_le (by omega) (by omega)]
    rw [e1]
    unfold wordAddr
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofInt]
    omega
  rw [e]


theorem On.b (o : On base img i z t) {j : Nat} (h : FixIs base img i (encodeB 0#26) fixupB26 j) : Go t (On base img j z) :=
  o.jump (stepSpec_b_patched defaultZoneMap base _ i j h.lo h.hi) rfl ⟨o.at'.2, h.word t o.at'.1⟩ rfl

theorem On.bcond (o : On base img i z t) {j : Nat} {c : BitVec 4} (h : FixIs base img i (encodeBcond c 0#19) fixupBcond19 j) {b : Bool} (hb : z.F c = some b) :
    Go t (On base img (if b then j else i + 1) z) :=
  o.jump (f := fun s => if ConditionHolds c s then j else i + 1) (stepSpec_bcond_patched defaultZoneMap base c i j h.lo h.hi |>.conseq (fun _ h => h)
    (fun s t _ _ _ h => by rw [h]; split <;> first | rfl | exact wordAddr_succ _ _)) rfl ⟨o.at'.2, h.word t o.at'.1⟩ (by rw [o.flg c b hb])

theorem On.cbz (o : On base img i z t) {j : Nat} {d : BitVec 5} (hd : d ≠ 31#5) (h : FixIs base img i (encodeCbz64 d 0#19) fixupCbz64 j) :
    Go t (On base img (if z.G d = 0#64 then j else i + 1) z) :=
  o.jump (f := fun s => if r (.GPR d) s = 0#64 then j else i + 1) (stepSpec_cbz64_patched defaultZoneMap base d hd i j h.lo h.hi |>.conseq (fun _ h => h)
    (fun s t _ _ _ h => by rw [h]; split <;> first | rfl | exact wordAddr_succ _ _)) rfl ⟨o.at'.2, h.word t o.at'.1⟩ (by rw [o.gpr])

theorem On.cbnz (o : On base img i z t) {j : Nat} {d : BitVec 5} (hd : d ≠ 31#5) (h : FixIs base img i (encodeCbnz64 d 0#19) fixupCbnz64 j) :
    Go t (On base img (if z.G d ≠ 0#64 then j else i + 1) z) :=
  o.jump (f := fun s => if r (.GPR d) s ≠ 0#64 then j else i + 1) (stepSpec_cbnz64_patched defaultZoneMap base d hd i j h.lo h.hi |>.conseq (fun _ h => h)
    (fun s t _ _ _ h => by rw [h]; split <;> first | rfl | exact wordAddr_succ _ _)) rfl ⟨o.at'.2, h.word t o.at'.1⟩ (by rw [o.gpr])

/-- `B.c` over the next `n - 1` words. -/
theorem On.skip (o : On base img i z t) {c : BitVec 4} {n : Nat} (hn : n < 2 ^ 18) (h : WordIs base img i (encodeBcond c (BitVec.ofNat 19 n))) {b : Bool}
    (hb : z.F c = some b) : Go t (On base img (if b then i + n else i + 1) z) :=
  o.jump (f := fun s => if ConditionHolds c s then i + n else i + 1) (stepSpec_bcond defaultZoneMap (wordAddr base i) c (BitVec.ofNat 19 n) |>.conseq (fun _ h => h)
    (fun s t _ _ _ h => by rw [h]; split <;> first | exact branch19 base i n hn | exact wordAddr_succ _ _)) rfl ⟨o.at'.2, h t o.at'.1⟩ (by rw [o.flg c b hb])

/-- `CBZ` over the next `n - 1` words. -/
theorem On.skipz (o : On base img i z t) {d : BitVec 5} (hd : d ≠ 31#5) {n : Nat} (hn : n < 2 ^ 18) (h : WordIs base img i (encodeCbz64 d (BitVec.ofNat 19 n))) :
    Go t (On base img (if z.G d = 0#64 then i + n else i + 1) z) :=
  o.jump (f := fun s => if r (.GPR d) s = 0#64 then i + n else i + 1) (stepSpec_cbz64 defaultZoneMap (wordAddr base i) d (BitVec.ofNat 19 n) hd |>.conseq (fun _ h => h)
    (fun s t _ _ _ h => by rw [h]; split <;> first | exact branch19 base i n hn | exact wordAddr_succ _ _)) rfl ⟨o.at'.2, h t o.at'.1⟩ (by rw [o.gpr])

/-- A step that writes `rd` and goes to `j`. -/
theorem On.wrote (o : On base img i z t) {rd : BitVec 5} {v : BitVec 64} {j k : Nat} {u : ArmState} (hrd : rd ≠ 31#5) (run : StepN arm64HostMachine k t u)
    (f : Arm64Frame defaultZoneMap (regBit rd.toNat) 0 t u) (p : r .PC u = wordAddr base j) (hv : r (.GPR rd) u = v) :
    Go t (On base img j ⟨up z.G rd v, z.F, z.M⟩) := by
  refine ⟨k, u, run, f.err, atWord_next o.at' f.prog p, fun rn => ?_, fun c b hc => (flags_word hrd f c).trans (o.flg c b hc), f.mem_eq_of_pure.trans o.mem⟩
  show _ = up z.G rd v rn
  by_cases e : rn = rd
  · subst e; rw [up_self]; exact hv
  · rw [up_ne _ _ e]; exact (f.gpr rn (regBit_disj_of_ne (Ne.symm e))).trans (o.gpr rn)

theorem On.bl (o : On base img i z t) {j : Nat} (h : FixIs base img i (encodeBl 0#26) fixupBl26 j) :
    Go t (On base img j ⟨up z.G 30#5 (wordAddr base (i + 1)), z.F, z.M⟩) := by
  obtain ⟨a, p, v⟩ := (stepSpec_bl_patched defaultZoneMap base _ i j h.lo h.hi).sound t o.err ⟨o.at'.2, h.word t o.at'.1⟩
  exact o.wrote (by decide) (stepN_arm64HostMachine_of_runSteps 1 t) a p v

theorem On.mov (o : On base img i z t) {d : BitVec 5} {u : UInt64} (hd : d ≠ 31#5) (h : MovIs base img i d u) :
    Go t (On base img (i + measureMovImm64Words u) ⟨up z.G d u.toBitVec, z.F, z.M⟩) := by
  obtain ⟨k, u, run, f, a, v⟩ := h hd t o.err o.at'
  exact o.wrote hd run f a.2 v

theorem On.adr (o : On base img i z t) {j : Nat} {d : BitVec 5} (hd : d ≠ 31#5) (h : FixIs base img i (Arm64Emit.encodeAdr d 0#21) fixupAdr21 j) :
    Go t (On base img (i + 1) ⟨up z.G d (wordAddr base j), z.F, z.M⟩) := by
  have hf := h.word t o.at'.1
  rw [patchArm64Word_Adr_eq] at hf
  have h1 := h.lo
  have h2 := h.hi
  rw [show bitsOf fixupAdr21 = 18 by decide] at h1 h2
  have hs := stepi_adr hd o.err o.at'.2 hf h1 h2
  refine o.wrote hd (.succ rfl (.zero _)) ?_ (j := i + 1) ?_ ?_
  · rw [hs]; exact arm64Frame_w_pc_w_gpr _ d hd _ _ o.err
  · rw [hs, r_of_w_same]; exact wordAddr_succ _ _
  · rw [hs, r_of_w_different (by simp), r_of_w_same]

theorem On.ret (o : On base img i z t) (h : WordIs base img i (encodeRet 30#5)) {j : Nat} (hj : z.G 30#5 = wordAddr base j) : Go t (On base img j z) :=
  o.jump (f := fun _ => j) (P := fun s => (r .PC s = wordAddr base i ∧ fetch_inst (wordAddr base i) s = some (encodeRet 30#5)) ∧ r (.GPR 30#5) s = wordAddr base j)
    (stepSpec_ret defaultZoneMap (wordAddr base i) 30#5 |>.conseq (fun _ h => h.1) (fun s t _ h _ e => e.trans h.2)) rfl
    ⟨⟨o.at'.2, h t o.at'.1⟩, (o.gpr _).trans hj⟩ rfl

/-! ### One way at a time -/

theorem On.yes (o : On base img i z t) {j : Nat} {c : BitVec 4} (h : FixIs base img i (encodeBcond c 0#19) fixupBcond19 j) (hb : z.F c = some true) : Go t (On base img j z) :=
  o.bcond h hb

theorem On.no (o : On base img i z t) {j : Nat} {c : BitVec 4} (h : FixIs base img i (encodeBcond c 0#19) fixupBcond19 j) (hb : z.F c = some false) : Go t (On base img (i + 1) z) :=
  o.bcond h hb

theorem On.zero (o : On base img i z t) {j : Nat} {d : BitVec 5} (h : FixIs base img i (encodeCbz64 d 0#19) fixupCbz64 j) (hz : z.G d = 0#64) (hd : d ≠ 31#5 := by decide) : Go t (On base img j z) := by
  have := o.cbz hd h; rwa [ite_eq_left hz] at this

theorem On.nonzero (o : On base img i z t) {j : Nat} {d : BitVec 5} (h : FixIs base img i (encodeCbz64 d 0#19) fixupCbz64 j) (hz : z.G d ≠ 0#64) (hd : d ≠ 31#5 := by decide) :
    Go t (On base img (i + 1) z) := by
  have := o.cbz hd h; rwa [ite_eq_right hz] at this

theorem On.nzero (o : On base img i z t) {j : Nat} {d : BitVec 5} (h : FixIs base img i (encodeCbnz64 d 0#19) fixupCbnz64 j) (hz : z.G d = 0#64) (hd : d ≠ 31#5 := by decide) :
    Go t (On base img (i + 1) z) := by
  have := o.cbnz hd h; rwa [ite_eq_right (fun h => h hz)] at this

theorem On.nnonzero (o : On base img i z t) {j : Nat} {d : BitVec 5} (h : FixIs base img i (encodeCbnz64 d 0#19) fixupCbnz64 j) (hz : z.G d ≠ 0#64) (hd : d ≠ 31#5 := by decide) :
    Go t (On base img j z) := by
  have := o.cbnz hd h; rwa [ite_eq_left hz] at this

#trjitt_verify_axioms On.run
#trjitt_verify_axioms On.adr
#trjitt_verify_axioms On.bcond

end Trjitt.Backend.Arm64Cold
