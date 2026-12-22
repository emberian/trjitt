import Trjitt.Backend.X64SymSelect
import Trjitt.Backend.X64SymWide
import Trjitt.Ir.OperandWf

/-!
# Every macro that computes in registers

`RegMacro.Ok` is the set of all macros but the window pairs and the comparison of two keys, with the operands the guest's instructions can
express. `macro_guest` is what the guest does at one, next to the run of its code, and `macro_span` the step of both.
-/

namespace Trjitt.Backend.RegMacro

open ZellicX86
open Trjitt.Sbpf Trjitt.Ir
open Trjitt.Tactics Trjitt.Tactics.ZellicX86Sim Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Encoder Trjitt.Emit.X64Step Trjitt.Emit.X64Stepper Trjitt.Emit.MemAndCallSim
open Trjitt.Backend Trjitt.Backend.X64IsaLemmas Trjitt.Backend.X64CodeBuf
open Trjitt.Backend.X64EmitOps Trjitt.Backend.X64Emit Trjitt.Backend.X64Proofs
open Trjitt.Backend.TargetCfgSim Trjitt.Backend.CodeSep Trjitt.Backend.X64Rel Trjitt.Backend.X64SliceSim
open Trjitt.Backend.X64OpSim Trjitt.Backend.X64OpSimMacro Trjitt.Backend.X64RunKit Trjitt.Backend.X64SymRun
open Trjitt.Backend.Arm64SliceSim (stepPackedIr_hot)

/-- What the code of a macro asks of its constants. -/
def constOk (k : MacroKind) (a0 a1 : UInt32) : Bool := match k with
  | .rot64Imm => decide (1 ≤ a0.toNat) && decide (a0.toNat < 64)
  | .rot32Imm => decide (1 ≤ a0.toNat) && decide (a0.toNat < 32)
  | .sextShift64 => a0 == 8 || a0 == 16 || a0 == 32
  | .ubfx64 => decide (a0.toNat < 64) && (decide (0 < a1.toNat) && decide (a1.toNat < 64))
  | .shiftAdd64 => decide (a0.toNat < 64)
  | .constUdiv64 | .constUdiv32 => a1 != 0
  | .pubkeyEqBranch | .winLoadPair64 | .winStorePair64 => false
  | _ => true

/-- A macro that computes in registers. -/
inductive Ok : IrOpView → Prop
  | mk (k : MacroKind) (sp ct ca r0 r1 r2 r3 : UInt8) (a0 a1 : UInt32) (h1 : macroOperandOk k ct ca r0 r1 r2 r3 a0 = true) (h2 : constOk k a0 a1 = true) :
      Ok (.macroOp k sp ct ca r0 r1 r2 r3 a0 a1)

theorem Ok.meta {op : IrOpView} (h : Ok op) : op.slotStride = op.slotSpan ∧ 1 ≤ opCuMax op ∧ opCuMax op ≤ 256 := by
  cases h with
  | mk k sp ct ca =>
    refine ⟨rfl, Nat.le_trans (decodeMacroCu_pos ct) (Nat.le_max_left _ _), ?_⟩
    have := cu_lt ct; have := cu_lt ca
    show max (decodeMacroCu ct) (decodeMacroCu ca) ≤ 256; omega

/-- The outcome the price follows. A fixed price is that of the outcome `true`. -/
def verdict (vm : VmState) (k : MacroKind) (r0 r1 r2 : UInt8) (a0 a1 : UInt32) : Bool := match k with
  | .csel64 => cselTaken vm r1 a0 a1
  | .boolCset64 => csetTaken vm r1 r2 a0 a1
  | .satSub64 => decide (vm.getReg r1 ≥ vm.getReg r2)
  | .uMin64 => decide (vm.getReg r1 < vm.getReg r2)
  | .uMax64 => decide (vm.getReg r1 > vm.getReg r2)
  | .u128Add => decide (vm.getReg r0 + vm.getReg r2 ≥ vm.getReg r2)
  | .u128Sub => decide (vm.getReg r0 ≥ vm.getReg r2)
  | _ => true

/-- The price of an outcome. -/
def price (ct ca : UInt8) (t : Bool) : Nat := if t then decodeMacroCu ct else decodeMacroCu ca

theorem price_pos (ct ca : UInt8) (t : Bool) : 1 ≤ price ct ca t := macroCost_pos ct ca t
theorem price_le (ct ca : UInt8) (t : Bool) : price ct ca t ≤ max (decodeMacroCu ct) (decodeMacroCu ca) := macroCost_le ct ca t

/-- The instruction behind slot `pc` is a comparison of two registers. -/
def nextJcc (ir : PackedIrProg) (pc : Nat) : Bool := match ir.getSlot (pc + 1) with
  | .jcc64Reg _ _ _ _ => true
  | _ => false

/-- Where the guest stands when `i` units take it into a macro at `pc`. -/
def stopAt (k : MacroKind) (span ct : Nat) (jcc t : Bool) (pc i : Nat) : Nat := match k with
  | .csel64 | .boolCset64 | .uMin64 | .uMax64 => if span == 4 && t then pc + 3 else pc + i
  | .satSub64 => if span == 4 && ct == 2 && t then pc + 3 else pc + i
  | .u128Add => if jcc && t && i == 2 then pc + 3 else pc + i
  | .u128Sub => match t, jcc with
    | true, true => if i == 2 then pc + 3 else pc + i
    | true, false => if i == 1 then pc + 2 else if i == 2 then pc + 3 else pc + i
    | false, _ => pc + i
  | _ => pc + i

/-- A guest that cannot pay stops inside the macro, or right behind it. -/
theorem stopAt_le {k : MacroKind} {span ct : Nat} {jcc t : Bool} {pc i : Nat} (h : i < span) : stopAt k span ct jcc t pc i ≤ pc + span := by
  unfold stopAt
  cases k <;> cases t <;> cases jcc <;> simp only [Bool.and_true, Bool.true_and, Bool.false_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte] <;>
    (repeat' split) <;> simp_all <;> omega

/-! ## The registers behind a macro -/

theorem holds_set {vm : VmState} {G0 G : Gprs} {d : Fin 10} {v : UInt64} (hsz : 11 ≤ vm.regs.size) (H : Holds vm G0) (hv : G.get (hostReg d) = v.toBitVec)
    (hk : ∀ j, j ≠ d → G.get (hostReg j) = G0.get (hostReg j)) : Holds (vm.setReg d.val.toUInt8 v) G := fun j => by
  by_cases e : j = d
  · subst e
    rw [hv, vmState_getReg_setReg_self]
    have := fin10_lt10 j; omega
  · rw [hk j e, H j, vmState_getReg_setReg_ne _ _ _ _ (fun h => e ((by decide : ∀ i j : Fin 10, (i.val.toUInt8 : UInt8) = j.val.toUInt8 → i = j) _ _ h))]

/-- The run of a macro's code: the registers of `vmR`, and the change of the outcome on the meter. -/
def Runs (prof : Profile) (vm vmR : VmState) (k : MacroKind) (ct ca r0 r1 r2 r3 : UInt8) (a0 a1 : UInt32) (t : Bool) : Prop :=
  ∀ (b : CodeBuf) (G0 : Gprs), Holds vm G0 → ∃ G Φ, Sym prof (vm.getReg 10) G0 b (emitX64MacroStraightLine b k ct ca r0 r1 r2 r3 a0 a1).1 G Φ ∧ Holds vmR G ∧
    G.get x64Cu = G0.get x64Cu + BitVec.ofNat 64 (change ct ca t)

section
variable {prof : Profile} {vm : VmState} {k : MacroKind} {ct ca r1 r2 r3 : UInt8} {a0 a1 : UInt32} {d : Fin 10} {v : UInt64}

theorem Runs.of_pays {t : Bool} (hsz : 11 ≤ vm.regs.size) (h : Pays prof vm (fun b => (emitX64MacroStraightLine b k ct ca d.val.toUInt8 r1 r2 r3 a0 a1).1) d v ct ca t) :
    Runs prof vm (vm.setReg d.val.toUInt8 v) k ct ca d.val.toUInt8 r1 r2 r3 a0 a1 t := fun b G0 H => by
  obtain ⟨G, Φ, S, h1, h2, h3⟩ := h b G0 H
  exact ⟨G, Φ, S, holds_set hsz H h1 fun j hj => h2 _ (host_inj hj) (X64Proofs.hostReg_ne_x64Cu j) (host_scratch j), h3⟩

theorem Runs.of_writes (hc : decodeMacroCu ca ≤ decodeMacroCu ct) (hsz : 11 ≤ vm.regs.size)
    (h : Writes prof vm (fun b => (emitX64MacroStraightLine b k ct ca d.val.toUInt8 r1 r2 r3 a0 a1).1) d v) :
    Runs prof vm (vm.setReg d.val.toUInt8 v) k ct ca d.val.toUInt8 r1 r2 r3 a0 a1 true := fun b G0 H => by
  obtain ⟨G, Φ, S, h1, h2⟩ := h b G0 H
  refine ⟨G, Φ, S, holds_set hsz H h1 fun j hj => h2 _ (host_inj hj) (host_scratch j), ?_⟩
  rw [h2 _ (Ne.symm (X64Proofs.hostReg_ne_x64Cu d)) cu_scratch, show change ct ca true = 0 by unfold change; simp only [↓reduceIte]; omega]
  exact (BitVec.add_zero _).symm

theorem Runs.of_two {hi : Fin 10} {w : UInt64} {t : Bool} (hne : d ≠ hi) (hsz : 11 ≤ vm.regs.size)
    (h : PaysTwo prof vm (fun b => (emitX64MacroStraightLine b k ct ca d.val.toUInt8 hi.val.toUInt8 r2 r3 a0 a1).1) d hi v w ct ca t) :
    Runs prof vm ((vm.setReg d.val.toUInt8 v).setReg hi.val.toUInt8 w) k ct ca d.val.toUInt8 hi.val.toUInt8 r2 r3 a0 a1 t := fun b G0 H => by
  obtain ⟨G, Φ, S, h1, h2, h3, h4⟩ := h b G0 H
  have H1 : Holds (vm.setReg d.val.toUInt8 v) (G.set (hostReg hi) (G0.get (hostReg hi))) := holds_set hsz H (by rw [gprs_get_set_ne _ (host_inj (Ne.symm hne)), h1]) fun j hj => by
    by_cases e : j = hi
    · subst e; exact gprs_get_set_self _ _ _
    · rw [gprs_get_set_ne _ (host_inj (Ne.symm e)), h3 _ (host_inj hj) (host_inj e) (X64Proofs.hostReg_ne_x64Cu j) (host_scratch j)]
  exact ⟨G, Φ, S, holds_set (by simpa [VmState.setReg] using hsz) H1 h2 fun j hj => (gprs_get_set_ne _ (host_inj (Ne.symm hj)) _).symm, h4⟩

end

theorem fin_of {r : UInt8} (h : wregOk r = true) : ∃ d : Fin 10, r = d.val.toUInt8 :=
  ⟨⟨r.toNat, by simpa [wregOk] using h⟩, (reg_fin (by simpa [wregOk] using h)).symm⟩

theorem lt_of {r : UInt8} (h : rregOk r = true) : r.toNat < 11 := by simpa [rregOk] using h

/-- **The guest at such a macro, next to its code.** -/
theorem macro_guest (prof : Profile) {k : MacroKind} {sp ct ca r0 r1 r2 r3 : UInt8} {a0 a1 : UInt32} (h1 : macroOperandOk k ct ca r0 r1 r2 r3 a0 = true)
    (h2 : constOk k a0 a1 = true) {ir : PackedIrProg} {sys : SyscallHandler} {st : PackedIrState}
    (hop : ir.getSlot st.vm.pc = .macroOp k sp ct ca r0 r1 r2 r3 a0 a1) (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hsz : 11 ≤ st.vm.regs.size) : ∃ (f : Nat → Nat) (next : PackedIrState) (vmR : VmState),
      stepPackedIr ir sys st = stepMacroCond { st with coldMidBlock := false } (price ct ca (verdict st.vm k r0 r1 r2 a0 a1)) f next ∧
      (∀ i, f i = stopAt k (if sp == 0 then 1 else sp.toNat) (decodeMacroCu ct) (nextJcc ir st.vm.pc) (verdict st.vm k r0 r1 r2 a0 a1) st.vm.pc i) ∧
      SpanSucc st next (price ct ca (verdict st.vm k r0 r1 r2 a0 a1)) vmR ∧ next.vm.pc = st.vm.pc + (if sp == 0 then 1 else sp.toNat) ∧
      Runs prof st.vm vmR k ct ca r0 r1 r2 r3 a0 a1 (verdict st.vm k r0 r1 r2 a0 a1) := by
  have hstep := stepPackedIr_hot (sys := sys) hcu hpc hcold hop
  have one : ∀ {d : Fin 10} {v : UInt64} {f : Nat → Nat}, r0 = d.val.toUInt8 →
      stepPackedIr ir sys st = stepMacroCond { st with coldMidBlock := false } (price ct ca (verdict st.vm k r0 r1 r2 a0 a1)) f
        (wroteSpan st d.val.toUInt8 v (st.vm.pc + (if sp == 0 then 1 else sp.toNat)) (price ct ca (verdict st.vm k r0 r1 r2 a0 a1))) →
      (∀ i, f i = stopAt k (if sp == 0 then 1 else sp.toNat) (decodeMacroCu ct) (nextJcc ir st.vm.pc) (verdict st.vm k r0 r1 r2 a0 a1) st.vm.pc i) →
      Runs prof st.vm (st.vm.setReg d.val.toUInt8 v) k ct ca d.val.toUInt8 r1 r2 r3 a0 a1 (verdict st.vm k r0 r1 r2 a0 a1) → _ := fun {d v f} e a b c =>
    (⟨f, _, _, a, b, spanSucc_wroteSpan (fin10_ne10 d), rfl, by rw [e]; rw [e] at c; exact c⟩ : ∃ (f : Nat → Nat) (next : PackedIrState) (vmR : VmState),
      stepPackedIr ir sys st = stepMacroCond { st with coldMidBlock := false } (price ct ca (verdict st.vm k r0 r1 r2 a0 a1)) f next ∧
      (∀ i, f i = stopAt k (if sp == 0 then 1 else sp.toNat) (decodeMacroCu ct) (nextJcc ir st.vm.pc) (verdict st.vm k r0 r1 r2 a0 a1) st.vm.pc i) ∧
      SpanSucc st next (price ct ca (verdict st.vm k r0 r1 r2 a0 a1)) vmR ∧ next.vm.pc = st.vm.pc + (if sp == 0 then 1 else sp.toNat) ∧
      Runs prof st.vm vmR k ct ca r0 r1 r2 r3 a0 a1 (verdict st.vm k r0 r1 r2 a0 a1))
  cases k <;> simp only [macroOperandOk, constOk, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne, ne_eq, Bool.false_eq_true] at h1 h2
  case rot64Imm =>
    obtain ⟨d, rfl⟩ := fin_of h1.1.1
    exact one rfl (hstep.trans rfl) (fun _ => rfl) (.of_writes h1.2 hsz (writes_rot64 prof st.vm ct ca d (lt_of h1.1.2) r2 r3 a0 a1 h2.1 h2.2))
  case rot32Imm =>
    obtain ⟨d, rfl⟩ := fin_of h1.1.1
    exact one rfl (hstep.trans rfl) (fun _ => rfl) (.of_writes h1.2 hsz (writes_rot32 prof st.vm ct ca d (lt_of h1.1.2) r2 r3 a0 a1 h2.1 h2.2))
  case sextShift64 =>
    obtain ⟨d, rfl⟩ := fin_of h1.1.1
    exact one rfl (hstep.trans rfl) (fun _ => rfl) (.of_writes h1.2 hsz (writes_sext prof st.vm ct ca d (lt_of h1.1.2) r2 r3 a0 a1 (or_assoc.mp h2)))
  case ubfx64 =>
    obtain ⟨d, rfl⟩ := fin_of h1.1.1
    exact one rfl (hstep.trans rfl) (fun _ => rfl) (.of_writes h1.2 hsz (writes_ubfx prof st.vm ct ca d (lt_of h1.1.2) r2 r3 a0 a1 h2.1 h2.2.1 h2.2.2))
  case leaImm64 =>
    obtain ⟨d, rfl⟩ := fin_of h1.1.1
    exact one rfl (hstep.trans rfl) (fun _ => rfl) (.of_writes h1.2 hsz (writes_lea prof st.vm ct ca d (lt_of h1.1.2) r2 r3 a0 a1))
  case zextShift64 =>
    obtain ⟨d, rfl⟩ := fin_of h1.1.1.1
    have W := writes_zext prof st.vm ct ca d (lt_of h1.1.1.2) r2 r3 a0 a1 (or_assoc.mp h1.2)
    rcases h1.2 with (h | h) | h <;> subst h <;> exact one rfl (hstep.trans rfl) (fun _ => rfl) (.of_writes h1.1.2 hsz W)
  case shiftAdd64 =>
    obtain ⟨d, rfl⟩ := fin_of h1.1.1.1
    exact one rfl (hstep.trans rfl) (fun _ => rfl) (.of_writes h1.2 hsz (writes_shiftAdd prof st.vm ct ca d (lt_of h1.1.1.2) r3 a0 a1 (lt_of h1.1.2) h2))
  case constUdiv64 =>
    obtain ⟨d, rfl⟩ := fin_of h1.1
    have W := writes_udiv64 prof st.vm ct ca d r2 r3 a0 a1 r1 h2
    refine one (f := fun i => st.vm.pc + i) rfl ?_ (fun _ => rfl) (.of_writes h1.2 hsz W)
    have hz : (divisor64 a0 a1 == 0) = false := beq_eq_false_iff_ne.mpr (divisor64_ne h2)
    rw [hstep]
    unfold divisor64 at hz ⊢
    simp only [stepOpView, stepMacroOp, hz, Bool.false_eq_true, ↓reduceIte]
    rfl
  case constUdiv32 =>
    obtain ⟨d, rfl⟩ := fin_of h1.1
    have W := writes_udiv32 prof st.vm ct ca d r2 r3 a0 a1 r1 h2
    refine one (f := fun i => st.vm.pc + i) rfl ?_ (fun _ => rfl) (.of_writes h1.2 hsz W)
    have hz : (a1 == 0) = false := beq_eq_false_iff_ne.mpr h2
    rw [hstep]
    simp only [stepOpView, stepMacroOp, hz, Bool.false_eq_true, ↓reduceIte]
    rfl
  case csel64 =>
    obtain ⟨d, rfl⟩ := fin_of h1.1.1.1.1
    exact one rfl (hstep.trans rfl) (fun _ => rfl) (.of_pays hsz (pays_csel prof st.vm ct ca a0 a1 d (lt_of h1.1.1.1.2)
      (h1.2.imp id fun h => by rw [u32_and_ff_toUInt8] at h; exact lt_of h) (lt_of h1.1.1.2) (lt_of h1.1.2)))
  case boolCset64 =>
    obtain ⟨d, rfl⟩ := fin_of h1.1.1
    exact one rfl (hstep.trans rfl) (fun _ => rfl) (.of_pays hsz (pays_cset prof st.vm ct ca a0 a1 d (lt_of h1.1.2) (h1.2.imp id lt_of) r3))
  case satSub64 =>
    obtain ⟨d, rfl⟩ := fin_of h1.1.1
    refine one (f := fun i => stopAt .satSub64 (if sp == 0 then 1 else sp.toNat) (decodeMacroCu ct) (nextJcc ir st.vm.pc) (decide (st.vm.getReg r1 ≥ st.vm.getReg r2)) st.vm.pc i) rfl ?_ (fun _ => rfl) (.of_pays hsz (pays_satSub prof st.vm ct ca d (lt_of h1.1.2) (lt_of h1.2) r3 a0 a1))
    rw [hstep]; unfold price verdict stopAt; dsimp only; rw [ite_decide]; rfl
  case uMin64 =>
    obtain ⟨d, rfl⟩ := fin_of h1.1.1
    refine one (f := fun i => stopAt .uMin64 (if sp == 0 then 1 else sp.toNat) (decodeMacroCu ct) (nextJcc ir st.vm.pc) (decide (st.vm.getReg r1 < st.vm.getReg r2)) st.vm.pc i) rfl ?_ (fun _ => rfl) (.of_pays hsz (pays_min prof st.vm ct ca d (lt_of h1.1.2) (lt_of h1.2) r3 a0 a1))
    rw [hstep]; unfold price verdict stopAt; dsimp only; rw [ite_decide]; rfl
  case uMax64 =>
    obtain ⟨d, rfl⟩ := fin_of h1.1.1
    refine one (f := fun i => stopAt .uMax64 (if sp == 0 then 1 else sp.toNat) (decodeMacroCu ct) (nextJcc ir st.vm.pc) (decide (st.vm.getReg r1 > st.vm.getReg r2)) st.vm.pc i) rfl ?_ (fun _ => rfl) (.of_pays hsz (pays_max prof st.vm ct ca d (lt_of h1.1.2) (lt_of h1.2) r3 a0 a1))
    rw [hstep]; unfold price verdict stopAt; dsimp only; rw [ite_decide]; rfl
  case u128Add =>
    obtain ⟨lo, rfl⟩ := fin_of h1.1.1.1.1
    obtain ⟨hi, rfl⟩ := fin_of h1.1.1.1.2
    have hne : lo ≠ hi := fun e => h1.1.1.2 (by rw [e])
    refine ⟨fun i => stopAt .u128Add (if sp == 0 then 1 else sp.toNat) (decodeMacroCu ct) (nextJcc ir st.vm.pc) (decide (st.vm.getReg lo.val.toUInt8 + st.vm.getReg r2 ≥ st.vm.getReg r2)) st.vm.pc i,
      _, _, ?_, fun _ => rfl, spanSucc_setReg2 (v1 := st.vm.getReg lo.val.toUInt8 + st.vm.getReg r2) (fin10_ne10 lo) (fin10_ne10 hi), rfl, .of_two hne hsz (pays_add prof st.vm ct ca hne (lt_of h1.1.2) (lt_of h1.2) a0 a1)⟩
    rw [hstep]; unfold price verdict stopAt nextJcc; dsimp only; rw [ite_decide]; rfl
  case u128Sub =>
    obtain ⟨lo, rfl⟩ := fin_of h1.1.1.1.1
    obtain ⟨hi, rfl⟩ := fin_of h1.1.1.1.2
    have hne : lo ≠ hi := fun e => h1.1.1.2 (by rw [e])
    refine ⟨fun i => stopAt .u128Sub (if sp == 0 then 1 else sp.toNat) (decodeMacroCu ct) (nextJcc ir st.vm.pc) (decide (st.vm.getReg lo.val.toUInt8 ≥ st.vm.getReg r2)) st.vm.pc i,
      _, _, ?_, fun _ => rfl, spanSucc_setReg2 (v1 := st.vm.getReg lo.val.toUInt8 - st.vm.getReg r2) (fin10_ne10 lo) (fin10_ne10 hi), rfl, .of_two hne hsz (pays_sub prof st.vm ct ca hne (lt_of h1.1.2) (lt_of h1.2) a0 a1)⟩
    rw [hstep]; rfl

theorem reg_kind {k : MacroKind} {a0 a1 : UInt32} (h : constOk k a0 a1 = true) : X64OpSimMacro.RegMacro k := by
  cases k <;> first | trivial | cases h

/-- **The step of such a macro** at the bytes `emitX64Op` appends for it, for a guest who can pay the outcome that occurs. The host has the rest
    of the dearer price back. -/
theorem macro_span (a : X64Arch) (base : Addr) {k : MacroKind} {sp ct ca r0 r1 r2 r3 : UInt8} {a0 a1 : UInt32} (h1 : macroOperandOk k ct ca r0 r1 r2 r3 a0 = true)
    (h2 : constOk k a0 a1 = true) {b cb : CodeBuf} {offs : Array UInt32} {tid : UInt32} {tk : EmitTasks} {plan : MachPlan} {bmax cuB : Nat}
    {w0 w1 slow : Bool} {redirect : Option (UInt32 × Bool)} {n : Nat} {ir : PackedIrProg} {sys : SyscallHandler} {st : PackedIrState} {ms : X64Arch.MachineState}
    (hop : ir.getSlot st.vm.pc = .macroOp k sp ct ca r0 r1 r2 r3 a0 a1) (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (h10 : SrcOk a.profile.feat ms.1 st.vm 10) (hfund : ((price ct ca (verdict st.vm k r0 r1 r2 a0 a1) : Nat) : Int) ≤ st.vm.cu.toInt)
    (hrel : X64Boundary ms.1 st (n + opCuMax (ir.getSlot st.vm.pc))) (hw : CodeBufFixupsWf b) (wf : X64RelaxFixupsWf cb)
    (ext : X64Ext (emitX64Op ir plan ⟨tk, b⟩ st.vm.pc (ir.getSlot st.vm.pc) bmax cuB w0 w1 slow redirect).cb cb)
    (hat : X64At a.profile.feat base (finalizeX64CodeBuf cb offs tid).1 (x64RemapOff cb offs b.bytes.size) ms.1) :
    SpanStep a (Quiet a.profile.feat) base (finalizeX64CodeBuf cb offs tid).1 ir sys st ms (price ct ca (verdict st.vm k r0 r1 r2 a0 a1)) n
      (st.vm.pc + (ir.getSlot st.vm.pc).slotSpan)
      (x64RemapOff cb offs (emitX64Op ir plan ⟨tk, b⟩ st.vm.pc (ir.getSlot st.vm.pc) bmax cuB w0 w1 slow redirect).cb.bytes.size) := by
  obtain ⟨f, next, vmR, g1, -, g3, g4, g5⟩ := macro_guest a.profile h1 h2 (sys := sys) hop hcu hpc hcold hrel.1.2.1
  obtain ⟨G, Φ, S, k1, k2⟩ := g5 b ms.1.cpu.gpr hrel.1.2.2
  have guest := guest_cond_of_eq g1 (price_pos _ _ _) hfund
  rw [hop, emitX64Op_regMacro (reg_kind h2)] at ext ⊢
  rw [hop] at hrel
  have := span_of_sym a base (n := n) (offs := offs) (tid := tid) (emitX64MacroStraightLine b k ct ca r0 r1 r2 r3 a0 a1).2.1 (emitX64MacroStraightLine b k ct ca r0 r1 r2 r3 a0 a1).2.2 w0 w1
    (mx := max (decodeMacroCu ct) (decodeMacroCu ca)) hrel (price_le _ _ _) guest g3 h10 S k1 k2 hw wf ext hat
  rw [g4] at this
  exact this

#trjitt_verify_axioms macro_guest
#trjitt_verify_axioms macro_span

end Trjitt.Backend.RegMacro
