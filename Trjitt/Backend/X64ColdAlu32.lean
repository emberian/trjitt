import Trjitt.Backend.X64ColdAluAll
import Trjitt.Backend.X64ColdOocSim

/-! # The 32-bit group of the cold stepper -/

namespace Trjitt.Backend.X64ColdSim
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

open BitVec ZellicX86 ZellicX86.Decode Trjitt.Sbpf Trjitt.Ir
open Trjitt.Tactics Trjitt.Tactics.ZellicX86Sim Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Encoder Trjitt.Emit.X64Step Trjitt.Emit.X64Stepper
open Trjitt.Emit.MemAndCallSim
open Trjitt.Backend Trjitt.Backend.BitVecBridges Trjitt.Backend.X64IsaLemmas
open Trjitt.Backend.X64CodeBuf Trjitt.Backend.X64EmitOps Trjitt.Backend.X64Emit
open Trjitt.Backend.X64Proofs Trjitt.Backend.X64ColdStepper Trjitt.Backend.ColdOp
open Trjitt.Backend.X64StoreFault Trjitt.Backend.X64Adequacy
open Trjitt.Backend.X64CallKit Trjitt.Backend.X64OpSimCall
open Trjitt.Backend.X64OpSimAlu32 Trjitt.Backend.X64OpSimAlu32.RegInsn Trjitt.Backend.X64OpSimAluAll
open Trjitt.Backend.X64OpSimDivMacro
open Trjitt.Backend.X64RunKit (FlagInsn)

set_option maxHeartbeats 1000000
set_option maxRecDepth 8192


section

variable {prof : Profile} {a : X64Abi} {img : ByteArray} {lo hi : Nat} {c : Bool} {s0 s : State}
  {k : Nat} {g : Gprs} {F : List Fact} {off : UInt32 → Nat}

/-! ## The 32-bit group -/

/-- The canonical tag of a 32-bit operation. -/
def tag32 (ver : Version) (imm : Bool) : AluOp → UInt8
  | .add => coldOpcAdd32
  | .sub => if imm && ver.swapSubImm then coldOpcSub32Rev else coldOpcSub32
  | .mul => coldOpcMul32
  | .div => coldOpcDiv32
  | .or => coldOpcOr32
  | .and => coldOpcAnd32
  | .lsh => coldOpcLsh32
  | .rsh => coldOpcRsh32
  | .neg => coldOpcNeg32
  | .mod => coldOpcMod32
  | .xor => coldOpcXor32
  | .mov => coldOpcMov32
  | .arsh => coldOpcArsh32
  | .sdiv => coldOpcSdiv32
  | .smod => coldOpcSmod32
  | _ => 0

/-- The version whose register form has no sign extension. -/
def flatVer : AluOp → Version
  | .mov => .v0
  | _ => .v2

def seq32 (prof : Profile) : AluOp → List (RegInsn prof)
  | .lsh => [iMov32rr prof rcx r13, iShift32cl prof .shl r12]
  | .rsh => [iMov32rr prof rcx r13, iShift32cl prof .shr r12]
  | .arsh => [iMov32rr prof rcx r13, iShift32cl prof .sar r12]
  | op => alu32RegSeq prof (flatVer op) op r12 r13

/-- The 32-bit result before the optional sign extension. -/
def raw32 (op : AluOp) (x y : UInt64) : Option UInt64 := evalAlu32 (flatVer op) op false x y

def sextIf (b : Bool) (v : UInt64) : UInt64 := if b then sext32To64 (Int32.ofUInt32 v.toUInt32) else v

theorem shift_seq32 (op : X64ShiftOp) (g : Gprs) :
    (run [iMov32rr prof rcx r13, iShift32cl prof op r12] g).get r12 =
      (run [iMov64rr prof rcx r13, iShift32cl prof op r12] g).get r12 := by
  simp only [run_cons, run_nil, iMov32rr, iMov64rr, iShift32cl, set1, gprs_get_set_self,
    gprs_get_set_ne _ (show (rcx : X64Reg) ≠ r12 by decide), low8]

theorem seq32_val {op : AluOp} (hok : Alu32Pure op) (x y v : UInt64) (hv : raw32 op x y = some v) (g : Gprs)
    (hx : g.get r12 = x.toBitVec) (hy : g.get r13 = y.toBitVec) : (run (seq32 prof op) g).get r12 = v.toBitVec := by
  have h := alu32RegSeq_val prof (flatVer op) hok (7 : Fin 10) r13 x y v hv g hx hy
  cases op <;> first
    | exact h
    | exact (shift_seq32 _ g).trans h

theorem seq32_pre (op : AluOp) (g : Gprs) : Pre (seq32 prof op) g := by
  cases op <;> first
    | trivial
    | exact ⟨trivial, trivial⟩
    | exact ⟨trivial, trivial, trivial⟩

theorem seq32_in (op : AluOp) : Within caseMask (seq32 prof op) := by
  cases op <;> first
    | trivial
    | exact ⟨in_r12, trivial⟩
    | exact ⟨in_rcx, in_r12, trivial⟩

theorem pure32_out (z : RunIn prof a img hi s0) {done dz dv : UInt32} (h : CS a lo hi c s0 k g F s)
    {op : AluOp} (hok : Alu32Pure op) {x y : UInt64} (hx : g.get r12 = x.toBitVec) (hy : g.get r13 = y.toBitVec)
    (hc : ItemsAt img off k (insItems (seq32 prof op) ++ [jm done])) (ht : off done < img.size) :
    ExecReach prof s (Out a lo hi c s0 off done dz dv g F (raw32 op x y)) := by
  cases hv : raw32 op x y with
  | none =>
    obtain ⟨v, e⟩ := alu32Pure_some (flatVer op) hok false x y
    exact absurd (hv.symm.trans e) (by simp)
  | some v => exact seq_out z h _ rfl (seq32_pre op g) (seq32_in op) (seq32_val hok x y v hv g hx hy) hc ht

theorem subRev32_out (z : RunIn prof a img hi s0) {done dz dv : UInt32} (h : CS a lo hi c s0 k g F s) {x y : UInt64}
    (hx : g.get r12 = x.toBitVec) (hy : g.get r13 = y.toBitVec)
    (hc : ItemsAt img off k ([.ins (mov32rr rdx r13), .ins (alu32rr .sub rdx r12), .ins (mov32rr r12 rdx)] ++ [jm done]))
    (ht : off done < img.size) :
    ExecReach prof s (Out a lo hi c s0 off done dz dv g F (some (y.toUInt32 - x.toUInt32).toUInt64)) := by
  refine seq_out z h [iMov32rr prof rdx r13, iAlu32rr prof .sub (by decide) rdx r12, iMov32rr prof r12 rdx] rfl
    ⟨trivial, trivial, trivial, trivial⟩ ⟨in_rdx, in_rdx, in_r12, trivial⟩ ?_ hc ht
  simp only [run_cons, run_nil, iMov32rr, iAlu32rr, set1, gprs_get_set_self, gprs_get_set_ne _ (show rdx ≠ r12 by decide),
    hx, hy, evalX64Alu, X64ColdOoc.setWidth_round, UInt32.toBitVec_toUInt64, UInt32.toBitVec_sub, UInt64.toBitVec_toUInt32]

/-- The value the 32-bit group leaves at its exit, before the optional sign extension. -/
def out32 (ver : Version) (imm : Bool) (op : AluOp) (x y : UInt64) : Option UInt64 :=
  if op = .sub ∧ (imm && ver.swapSubImm) = true then some (y.toUInt32 - x.toUInt32).toUInt64 else raw32 op x y

/-- **The sign extension completes the guest's operation.** -/
theorem out32_sext (ver : Version) (imm : Bool) (op : AluOp) (x y : UInt64) :
    (out32 ver imm op x y).map (sextIf (coldAlu32NeedsSext ver op imm)) = evalAlu32 ver op imm x y := by
  have e : ∀ v : UInt32, v.toUInt64.toUInt32 = v := fun v => by simp
  cases op <;> cases ver <;> cases imm <;>
    simp only [out32, raw32, flatVer, evalAlu32, coldAlu32NeedsSext, sextIf, Version.explicitSignExt, Version.enablePqr,
      Version.swapSubImm, Bool.and_true, Bool.and_false, Bool.true_and, Bool.false_and, Bool.not_true, Bool.not_false,
      Bool.false_eq_true, ↓reduceIte, reduceCtorEq, and_false, false_and, and_true, true_and, _root_.and_self, Option.map_some, Option.map_none, e] <;>
    first
      | rfl
      | (split <;> rfl)
      | (cases sdiv32Checked x.toUInt32 y.toUInt32 <;> rfl)
      | (cases smod32Checked x.toUInt32 y.toUInt32 <;> rfl)

def Is32 : AluOp → Prop
  | .uhmul | .shmul | .hor64 => False
  | _ => True

theorem alu32_run (z : RunIn prof a img hi s0) (h : CS a lo hi c s0 k g F s) {n m : Nat} {fin dz dv : UInt32}
    {ver : Version} {imm : Bool} {op : AluOp} {x y : UInt64} (hop : Is32 op) (hx : g.get r12 = x.toBitVec)
    (hy : g.get r13 = y.toBitVec)
    (hg : g.get rax = BitVec.ofNat 64 (tag32 ver imm op).toNat) (hc : LAt img off n k (alu32L n m fin dz dv))
    (hend : k + codeLen (alu32L n m fin dz dv) < img.size) (ht : off fin < img.size) (hz : off dz < img.size)
    (hv : off dv < img.size) :
    ExecReach prof s (Out a lo hi c s0 off fin dz dv g F (out32 ver imm op x y)) := by
  unfold alu32L at hc hend
  simp only [codeLen_append] at hend
  obtain ⟨hc, c3⟩ := lat_append.mp hc
  obtain ⟨c1, c2⟩ := lat_append.mp hc
  simp only [codeLen_append, ← Nat.add_assoc] at c2 c3 hend
  have hit : ∀ {ys}, (tab32 dz).find? (fun x => x.1 == tag32 ver imm op) = some (tag32 ver imm op, ys) →
      ExecReach prof s (fun s' => ∃ kb, CS a lo hi c s0 kb g F s' ∧ ItemsAt img off kb (ys ++ [jm fin])) := fun hf =>
    cases_hit z h hg hf c1 (by omega)
  have pure : ∀ o : AluOp, Alu32Pure o → (tab32 dz).find? (fun x => x.1 == tag32 ver imm op) =
      some (tag32 ver imm op, insItems (seq32 prof o)) → out32 ver imm op x y = raw32 o x y →
      ExecReach prof s (Out a lo hi c s0 off fin dz dv g F (out32 ver imm op x y)) := fun o ho hf he => by
    refine ExecReach.trans (hit hf) ?_
    rintro s1 ⟨kb, h1, hb⟩
    rw [he]
    exact pure32_out z h1 ho hx hy hb ht
  have udiv : ∀ q, (tab32 dz).find? (fun x => x.1 == tag32 ver imm op) =
      some (tag32 ver imm op, udiv32 (if q then rax else rdx) dz) → out32 ver imm op x y = raw32 (divOp false q) x y →
      ExecReach prof s (Out a lo hi c s0 off fin dz dv g F (out32 ver imm op x y)) := fun q hf he => by
    refine ExecReach.trans (hit hf) ?_
    rintro s1 ⟨kb, h1, hb⟩
    rw [he]
    have e : raw32 (divOp false q) x y = if isZero true y then none else some (divVal true false q x y) := by
      cases q <;> rfl
    rw [e]
    exact udiv_out z h1 true q r13 (Or.inl rfl) hx hy (by cases q <;> exact hb) ht hz
  have past : (tab32 dz).find? (fun x => x.1 == tag32 ver imm op) = none →
      ExecReach prof s (CS a lo hi c s0 (k + codeLen (casesL n fin m (tab32 dz))) g F) := fun hf =>
    cases_miss z h hg hf c1 (by omega)
  have nosub : op ≠ .sub → out32 ver imm op x y = raw32 op x y := fun hne => by
    unfold out32; rw [ite_eq_right (fun h => hne h.1)]
  cases op with
  | add => exact pure .add trivial rfl (nosub (by decide))
  | mul => exact pure .mul trivial rfl (nosub (by decide))
  | or => exact pure .or trivial rfl (nosub (by decide))
  | and => exact pure .and trivial rfl (nosub (by decide))
  | lsh => exact pure .lsh trivial rfl (nosub (by decide))
  | rsh => exact pure .rsh trivial rfl (nosub (by decide))
  | neg => exact pure .neg trivial rfl (nosub (by decide))
  | xor => exact pure .xor trivial rfl (nosub (by decide))
  | mov => exact pure .mov trivial rfl (nosub (by decide))
  | arsh => exact pure .arsh trivial rfl (nosub (by decide))
  | div => exact udiv true rfl (nosub (by decide))
  | mod => exact udiv false rfl (nosub (by decide))
  | uhmul => exact hop.elim
  | shmul => exact hop.elim
  | hor64 => exact hop.elim
  | sub =>
    cases hs : imm && ver.swapSubImm with
    | false =>
      refine pure .sub trivial ?_ ?_
      · simp only [tag32, hs]; rfl
      · unfold out32; rw [ite_eq_right (by simp [hs])]
    | true =>
      have e : tag32 ver imm .sub = coldOpcSub32Rev := by simp only [tag32, hs, ↓reduceIte]
      refine ExecReach.trans (hit (by rw [e]; rfl)) ?_
      rintro s1 ⟨kb, h1, hb⟩
      have he : out32 ver imm .sub x y = some (y.toUInt32 - x.toUInt32).toUInt64 := by
        unfold out32; rw [ite_eq_left ⟨rfl, hs⟩]
      rw [he]
      exact subRev32_out z h1 hx hy hb ht
  | sdiv =>
    refine ExecReach.trans (past rfl) fun s1 h1 => ExecReach.mono
      (sdiv_run z h1 hg c2 (by omega) ht hz hv hx hy) fun s2 h2 => ?_
    rw [show tag32 ver imm .sdiv = coldOpcSdiv32 from rfl, ite_eq_left rfl] at h2
    have := eval_div .v2 true true true false x y (by simp)
    simp only [↓reduceIte, Bool.true_and] at this
    rw [nosub (by decide), show raw32 .sdiv x y = _ from this]
    exact h2
  | smod =>
    refine ExecReach.trans (past rfl) fun s1 h1 => ExecReach.trans
      (sdiv_run z h1 hg c2 (by omega) ht hz hv hx hy) fun s2 h2 => ?_
    rw [show tag32 ver imm .smod = coldOpcSmod32 from rfl, ite_eq_right (by decide)] at h2
    refine ExecReach.mono (sdiv_run z h2 hg c3 (by omega) ht hz hv hx hy) fun s3 h3 => ?_
    rw [show tag32 ver imm .smod = coldOpcSmod32 from rfl, ite_eq_left rfl] at h3
    have := eval_div .v2 true true false false x y (by simp)
    simp only [↓reduceIte, Bool.true_and] at this
    rw [nosub (by decide), show raw32 .smod x y = _ from this]
    exact h3

theorem alu32_pass (z : RunIn prof a img hi s0) (h : CS a lo hi c s0 k g F s) {n m : Nat} {fin dz dv : UInt32}
    {t : UInt8} (h48 : 48 < t.toNat ∨ t.toNat < 33) {x y : UInt64} (hx : g.get r12 = x.toBitVec)
    (hy : g.get r13 = y.toBitVec)
    (hg : g.get rax = BitVec.ofNat 64 t.toNat) (hc : LAt img off n k (alu32L n m fin dz dv))
    (hend : k + codeLen (alu32L n m fin dz dv) < img.size) (ht : off fin < img.size) (hz : off dz < img.size)
    (hv : off dv < img.size) :
    ExecReach prof s (CS a lo hi c s0 (k + codeLen (alu32L n m fin dz dv)) g F) := by
  unfold alu32L at hc hend ⊢
  simp only [codeLen_append] at hend ⊢
  obtain ⟨hc, c3⟩ := lat_append.mp hc
  obtain ⟨c1, c2⟩ := lat_append.mp hc
  simp only [codeLen_append, ← Nat.add_assoc] at c2 c3 hend ⊢
  refine ExecReach.trans (cases_miss z h hg ?_ c1 (by omega)) fun s1 h1 => ?_
  · exact find_none 33 48 rfl (by omega)
  refine ExecReach.trans (sdiv_run z h1 hg c2 (by omega) ht hz hv hx hy) fun s2 h2 => ?_
  rw [ite_eq_right (fun e => by rw [e] at h48; exact absurd h48 (by decide))] at h2
  refine ExecReach.mono (sdiv_run z h2 hg c3 (by omega) ht hz hv hx hy) fun s3 h3 => ?_
  rw [ite_eq_right (fun e => by rw [e] at h48; exact absurd h48 (by decide))] at h3
  exact h3

#trjitt_verify_axioms alu32_run
#trjitt_verify_axioms alu32_pass
#trjitt_verify_axioms out32_sext

end

end Trjitt.Backend.X64ColdSim
