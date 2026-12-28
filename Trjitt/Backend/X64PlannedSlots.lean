import Trjitt.Backend.X64PlannedSlices
import Trjitt.Backend.X64MacroTotal

/-!
# The rules of the simulation, slot by slot and slice by slice

What the vector plan says (`X64Xmm.SlotRule`, `X64Xmm.SliceRule`) and what the slicer puts into a slice (`Held`) give the rules the simulation asks for: `simple_of` for an ordinary
slot, `guarded_ok` for a slice behind window checks, `pubkey_ok` for a comparison of keys.
-/

namespace Trjitt.Backend.X64PlannedCover
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

open Trjitt.Sbpf Trjitt.Ir
open Trjitt.Backend Trjitt.Backend.TargetCfgSim Trjitt.Backend.PlanFlow Trjitt.Backend.MachPlanSliceProofs Trjitt.Backend.Reach
open Trjitt.Backend.X64DriverTotal Trjitt.Backend.X64Emit Trjitt.Backend.X64EmitOps Trjitt.Backend.FrameGuest Trjitt.Backend.X64ReturnSites
open Trjitt.Backend.X64BlockRun Trjitt.Backend.X64CoverCheck Trjitt.Backend.X64ProgramSim Trjitt.Backend.ColdOp
open Trjitt.Backend.X64ColdRepair Trjitt.Backend.X64XmmProofs Trjitt.Backend.X64PlannedSlices
open Trjitt.Backend.MachPlanWindowProofs (branches)
open Trjitt.Backend.X64Xmm (SlotRule HeadRule SliceRule Told covers_spec maskOf framesOf guardList)
open Trjitt.Backend.X64Safe (fastOf)
open Trjitt.Backend.X64ColdBroke (runTakes runTakes_yes takes_any)

variable {ir : PackedIrProg}

/-! ## 1. Operations -/

/-- A frame slot the program stores to without a check. -/
def Kept (ir : PackedIrProg) (off : Int16) : Prop := fastOf ir = true ∧ frameFits ir.cfg.stackFrameSize .b8 off = true

theorem frame_ok {w : MemWidth} {off : Int16} (h : ir.version.manualStackFrameBump = false ∧ -(ir.cfg.stackFrameSize : Int) ≤ off.toInt ∧ off.toInt + (w.bytes.toNat : Int) ≤ 0) :
    fastOf ir = true ∧ frameFits ir.cfg.stackFrameSize w off = true :=
  ⟨by show (!ir.version.manualStackFrameBump) = true; rw [h.1]; rfl, by unfold frameFits; rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]; exact h.2⟩

theorem kept_of (wf : TargetIrWf ir) {q : Nat} {src : Reg} {off : Int16} (hq : q < ir.numSlots) (h : ir.getSlot q = .fastFrameStoreReg .b8 src off) : Kept ir off := by
  have := wf.frames q hq; rw [h] at this; exact frame_ok this

theorem home_b {xmm : X64Xmm.Plan} {q : Nat} {w : MemWidth} {d : Reg} {off : Int16} (h : FrameHome xmm q (.fastFrameLoad w d off) ∨ FrameHome xmm q (.fastFrameStoreReg w d off)) :
    frameHomeB xmm q w = true := by
  cases w <;> first | rfl | (rcases h with h | h <;> exact beq_iff_eq.mpr h)

theorem wreg_of {r : Reg} (h : rregOk r = true) (h' : (r != 10) = true) : wregOk r = true := by
  have h1 : r.toNat < 11 := by simpa [rregOk] using h
  have h2 : r.toNat ≠ 10 := fun e => bne_iff_ne.mp h' (UInt8.toNat_inj.mp e)
  show decide (r.toNat < 10) = true
  rw [decide_eq_true_eq]; omega

theorem low8 (x : UInt32) : (x &&& 0xFF).toUInt8 = x.toUInt8 := by
  apply UInt8.toNat_inj.mp
  rw [UInt32.toNat_toUInt8, UInt32.toNat_toUInt8, UInt32.toNat_and, show (0xFF : UInt32).toNat = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod]

/-- **An operation certificates are carried across** is one the simulation knows, behind the guards `gs`. `acc`: so is a window access. -/
theorem known (wf : TargetIrWf ir) {xmm : X64Xmm.Plan} {gs : List WindowGuardPlan} {q : Nat} (hq : q < ir.numSlots) (hc : carries (ir.getSlot q) = true)
    (hb : branches (ir.getSlot q) = false) (home : FrameHome xmm q (ir.getSlot q))
    (acc : (ir.getSlot q).isAccess = true → GuardedOp ir (fastOf ir) ir.cfg.stackFrameSize xmm gs q (ir.getSlot q)) :
    Behind ir (fastOf ir) ir.cfg.stackFrameSize xmm gs q (ir.getSlot q) := by
  have hw := wf.operands q hq
  have hf := wf.frames q hq
  suffices guardOpB ir (fastOf ir) ir.cfg.stackFrameSize xmm gs q (ir.getSlot q) = true ∨ trapB (ir.getSlot q) = true ∨ GuardedOp ir (fastOf ir) ir.cfg.stackFrameSize xmm gs q (ir.getSlot q) by
    rcases this with h | h | h
    · exact .inl (guardOpB_sound wf.toPackedIrWf hw h)
    · exact .inr (trapB_sound hw h)
    · exact .inl h
  generalize ir.getSlot q = op at *
  cases op with
  | alu64Imm a d imm =>
    have h1 : wregOk d = true := by
      simp only [IrOpView.operandOk, Bool.or_eq_true, Bool.and_eq_true] at hw
      exact hw.resolve_right fun h => bne_iff_ne.mp hc (beq_iff_eq.mp h.1.1)
    cases ht : trapsOnDiv a with
    | false => left; show (wregOk d && (!trapsOnDiv a || _)) = true; rw [h1, ht]; rfl
    | true => right; left; show (wregOk d && trapsOnDiv a) = true; rw [h1, ht]; rfl
  | alu32Imm a d imm =>
    cases ht : trapsOnDiv a with
    | false => left; show (!trapsOnDiv a || _) = true; rw [ht]; rfl
    | true => right; left; exact ht
  | alu64Reg a | alu32Reg a =>
    cases ht : trapsOnDiv a with
    | false => left; show (!trapsOnDiv a) = true; rw [ht]; rfl
    | true => right; left; exact ht
  | ldx w d src off => right; left; exact (Bool.and_eq_true_iff.mp hw).1
  | endian | lddw | nop => exact .inl rfl
  | fastFrameLoad w d off =>
    obtain ⟨h1, h2⟩ := frame_ok hf
    left; show (fastOf ir && frameFits _ w off && frameHomeB xmm q w) = true
    rw [h1, h2, home_b (.inl home)]; rfl
  | fastFrameStoreReg w d off =>
    obtain ⟨h1, h2⟩ := frame_ok hf
    left; show (fastOf ir && frameFits _ w off && frameHomeB xmm q w) = true
    rw [h1, h2, home_b (.inr home)]; rfl
  | fastFrameStoreImm w off imm =>
    obtain ⟨h1, h2⟩ := frame_ok hf
    left; show (fastOf ir && frameFits _ w off) = true
    rw [h1, h2]; rfl
  | fastWinLoad | fastWinStoreReg | fastWinStoreImm => exact .inr (.inr (acc rfl))
  | macroOp k sp ct ca r0 r1 r2 r3 a0 a1 =>
    cases k with
    | winLoadPair64 | winStorePair64 => exact .inr (.inr (acc rfl))
    | rot32Imm | satSub64 | u128Add | u128Sub | pubkeyEqBranch => cases hc
    | csel64 =>
      left
      simp only [carries, Bool.and_eq_true, Bool.or_eq_true] at hc
      simp only [IrOpView.operandOk, macroOperandOk, macroArgsOk, Bool.and_eq_true] at hw
      obtain ⟨⟨⟨c1, c2⟩, c3⟩, c4⟩ := hc
      obtain ⟨⟨⟨⟨⟨⟨w0, w1⟩, w2⟩, w3⟩, -⟩, -⟩, -, w4⟩ := hw
      have e : (a0 >>> 16 &&& 0xFF).toUInt8 = (a0 >>> 16).toUInt8 := low8 _
      rw [e] at w4
      have h4 : (((a0 >>> 8) &&& 1) == 1 || decide ((a0 >>> 16).toUInt8.toNat < 10)) = true :=
        Bool.or_eq_true_iff.mpr (c4.imp id fun h => wreg_of w4 h)
      show (false || ((wregOk r0 && (wregOk r1 && (wregOk r2 && (wregOk r3 && _)))) || _)) = true
      rw [w0, wreg_of w1 c1, wreg_of w2 c2, wreg_of w3 c3, h4]; rfl
    | _ =>
      left
      simp only [carries, Bool.and_eq_true] at hc
      simp only [IrOpView.operandOk, macroOperandOk, macroArgsOk, Bool.and_eq_true] at hw
      unfold guardOpB
      simp only [fixedB, forkB, quotB, Bool.false_or, Bool.or_false, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at *
      grind [wreg_of]
  | _ => first | (cases hb; done) | (cases hc; done)

/-- **An ordinary slot**: no window access and no comparison of keys. -/
theorem plain_slot (wf : TargetIrWf ir) {xmm : X64Xmm.Plan} {q : Nat} (hq : q < ir.numSlots) (ha : (ir.getSlot q).isAccess = false) (hk : (ir.getSlot q).isKey = false)
    (home : FrameHome xmm q (ir.getSlot q)) : SlotOk (fastOf ir) ir.cfg.stackFrameSize xmm q (ir.getSlot q) := by
  have hw := wf.operands q hq
  have hf := wf.frames q hq
  refine slotB_sound hw ?_
  generalize ir.getSlot q = op at *
  cases op with
  | alu64Imm op d imm =>
    have hw : (wregOk d || (d == 10 && op == .add && ir.version.manualStackFrameBump)) = true := hw
    show (wregOk d || (!(!ir.version.manualStackFrameBump) && (op == .add && d == 10))) = true
    simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_not] at hw ⊢
    exact hw.imp id fun h => ⟨h.2, h.1.2, h.1.1⟩
  | frameBump d =>
    have hf : ir.version.manualStackFrameBump = true := hf
    show (!(!ir.version.manualStackFrameBump)) = true
    rw [hf]; rfl
  | fastFrameLoad w d off =>
    obtain ⟨h1, h2⟩ := frame_ok hf
    show (fastOf ir && frameFits _ w off && frameHomeB xmm q w) = true
    rw [h1, h2, home_b (.inl home)]; rfl
  | fastFrameStoreReg w d off =>
    obtain ⟨h1, h2⟩ := frame_ok hf
    show (fastOf ir && frameFits _ w off && frameHomeB xmm q w) = true
    rw [h1, h2, home_b (.inr home)]; rfl
  | fastFrameStoreImm w off imm =>
    obtain ⟨h1, h2⟩ := frame_ok hf
    show (fastOf ir && frameFits _ w off) = true
    rw [h1, h2]; rfl
  | macroOp k => exact X64MacroTotal.slotB_macro_total (by cases k <;> first | rfl | (cases ha; done) | (cases hk; done)) hw
  | _ => first | rfl | cases ha

theorem span_of (wf : TargetIrWf ir) {q : Nat} (hq : q < ir.numSlots) : (ir.getSlot q).slotStride = (ir.getSlot q).slotSpan := by
  have hw := wf.operands q hq
  cases ir.getSlot q with
  | macroOp k sp => exact X64ColdMacro.span_eq k sp _ _ _ _ _ _ _ _
  | _ => rfl

/-! ## 2. The vector plan at a slot -/

theorem SlotRule.mono {P : Int16 → Prop} {op : IrOpView} {x : UInt8} {N N' D : List Cert} (h : SlotRule P op x N D) (hN : ∀ c ∈ N, c ∈ N') : SlotRule P op x N' D :=
  ⟨h.carried, h.range, fun c hc => (h.pass c hc).imp (fun h => ⟨hN c h.1, h.2⟩) id,
    h.use.imp id fun h => ⟨h.1, h.2.imp id fun ⟨d, o, h1, h2, h3⟩ => ⟨d, o, h1, h2, hN _ h3⟩⟩⟩

theorem passes_of {P : Int16 → Prop} {xmm : X64Xmm.Plan} {q : Nat} {op : IrOpView} {N D cs' : List Cert} (R : SlotRule P op (X64Xmm.hint xmm q).frame N D) (h : ∀ c ∈ cs', c ∈ D) :
    Passes xmm q op N cs' := fun c hc => by
  rcases R.pass c (h c hc) with ⟨h1, h2, h3⟩ | ⟨h0, src, off, rfl, rfl⟩
  · refine .inl ⟨h1, h2, fun d hd => ?_⟩
    unfold madeAt at hd
    split at hd
    · split at hd
      · cases hd
      · rename_i h0
        cases hd
        exact h3 (fun e => h0 (beq_iff_eq.mpr e)) _ _ rfl
    · cases hd
  · right
    show (if _ then _ else _) = _
    rw [ite_eq_right (by rwa [beq_iff_eq])]

theorem use_of (wf : TargetIrWf ir) {xmm : X64Xmm.Plan} {q : Nat} (hq : q < ir.numSlots) {N D : List Cert} (R : SlotRule (Kept ir) (ir.getSlot q) (X64Xmm.hint xmm q).frame N D) :
    FrameHome xmm q (ir.getSlot q) ∨ MirrorOp (fastOf ir) ir.cfg.stackFrameSize xmm N q (ir.getSlot q) := by
  have hf := wf.frames q hq
  have lt10 : ∀ {r : Reg}, r < 10 → wregOk r = true := fun {r} h => decide_eq_true (UInt8.lt_iff_toNat_lt.mp h)
  rcases R.use with h0 | ⟨hx, ⟨src, off, e, hs⟩ | ⟨dst, off, e, hd, hc⟩⟩
  · left
    unfold FrameHome
    split <;> first | exact h0 | trivial
  · right
    rw [e] at hf ⊢
    obtain ⟨h1, h2⟩ := frame_ok hf
    obtain ⟨f, rfl⟩ := fin_reg (lt10 hs)
    exact .store f off h1 h2 ⟨hx.1, by omega⟩
  · right
    rw [e] at hf ⊢
    obtain ⟨h1, h2⟩ := frame_ok hf
    obtain ⟨f, rfl⟩ := fin_reg (lt10 hd)
    exact .load f off h1 h2 (fun h => by rw [h] at hx; exact absurd hx.1 (by decide)) hc

variable {plan : MachPlan} {i : Nat}

/-- **An ordinary slot of a covered block.** -/
theorem simple_of (wf : TargetIrWf ir) {q : Nat} (hq : q < ir.numSlots) (ha : (ir.getSlot q).isAccess = false) (hk : (ir.getSlot q).isKey = false) {D : List Cert}
    (R : SlotRule (Kept ir) (ir.getSlot q) (hintAt ir plan q).frame (certsAt ir plan q) D) (hD : ∀ c ∈ certsAt ir plan (q + (ir.getSlot q).slotStride), c ∈ D) :
    Simple ir plan (fastOf ir) (SlotQ ir plan (fastOf ir)) q := by
  have hp := passes_of R hD
  rcases use_of wf hq R with home | m
  · refine .inl ⟨plain_slot wf hq ha hk home, ?_⟩
    rcases R.carried with h | h
    · exact .inl (List.eq_nil_iff_forall_not_mem.mpr fun c hc => by have := hD c hc; rw [h] at this; cases this)
    · refine .inr ⟨?_, hp⟩
      cases hb : branches (ir.getSlot q) with
      | true => exact .inr (.inl (branchyB_sound (wf.operands q hq) (by revert hb; cases ir.getSlot q <;> first | exact fun _ => rfl | exact fun h => nomatch h)))
      | false => exact (known (gs := []) wf hq h hb home fun h' => by rw [ha] at h'; cases h').imp id .inr
  · exact .inr ⟨m, by rw [m.meta.1] at hp; exact hp⟩

/-! ## 3. A slice behind window checks -/

/-- An operation that writes through a window. -/
def writesWin : IrOpView → Bool
  | .fastWinStoreReg .. | .fastWinStoreImm .. | .macroOp .winStorePair64 .. => true
  | _ => false

theorem writes_access {op : IrOpView} (h : writesWin op = true) : op.isAccess = true := by
  cases op with
  | macroOp k => cases k <;> first | rfl | (cases h; done)
  | _ => first | rfl | (cases h; done)

/-- No copy of a frame slot outlives one. -/
theorem writes_drops {op : IrOpView} (h : writesWin op = true) (off : Int16) : X64Xmm.keptOp off op = false := by
  unfold X64Xmm.keptOp
  rw [Bool.and_eq_false_iff]
  right
  cases op with
  | macroOp k => cases k <;> first | rfl | (cases h; done)
  | _ => first | rfl | (cases h; done)

/-- **What slice `sl` holds behind the guards of kind `k`**, whatever the vector plan. -/
structure Held (ir : PackedIrProg) (sl : MachSlice) (k : SliceKind) : Prop where
  ops    : ∀ q, Strides ir sl.startPc.toNat q → q < sl.endPc.toNat → carries (ir.getSlot q) = true ∧ branches (ir.getSlot q) = false
  access : ∀ xmm q, Strides ir sl.startPc.toNat q → q < sl.endPc.toNat → (ir.getSlot q).isAccess = true →
    GuardedOp ir (fastOf ir) ir.cfg.stackFrameSize xmm (guardsOf k) q (ir.getSlot q)
  head   : (ir.getSlot sl.startPc.toNat).isAccess = true
  bases  : ∀ g ∈ guardsOf k, ∀ q, Strides ir sl.startPc.toNat q → q + (ir.getSlot q).slotStride < sl.endPc.toNat → (ir.getSlot q).defRegMask &&& IrOpView.regBit g.baseReg = 0
  good   : ∀ g ∈ guardsOf k, (g.winSlot = 0 ∨ g.winSlot = 1) ∧ g.baseReg.toNat < 11 ∧ 0 < g.span.toNat ∧ g.span.toNat < 2 ^ 31
  differ : ∀ a b, k = .guarded2 a b → a.winSlot ≠ b.winSlot
  writes : ∀ g, k = .guarded1 g → g.writable = true → ∃ q, Strides ir sl.startPc.toNat q ∧ q < sl.endPc.toNat ∧ writesWin (ir.getSlot q) = true

theorem serves_of {N : List Cert} {u : X64Xmm.Use} {g : WindowGuardPlan} (h : Told N u g) : u.xmm = 0 ∨ Serves N u g := by
  refine h.imp id fun ⟨w, hw, hc, hu⟩ => ?_
  obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := covers_spec hc
  subst hu
  refine ⟨w.g.minOff, w.g.span, w.g.writable, ?_, fun hw => c2.trans hw, (g.minOff.toInt - w.g.minOff.toInt).toNat, by omega, ?_, by omega⟩
  · rw [← c1]; exact hw
  · show (g.minOff - w.g.minOff).toInt = _; rw [c7]; omega

/-- **The guards of a slice.** -/
theorem headOk_of {sl : MachSlice} {k : SliceKind} (hk : slKind ir plan i sl = k) {g0 : WindowGuardPlan} {g1 : Option WindowGuardPlan}
    (e : k = match (motive := Option WindowGuardPlan → SliceKind) g1 with | none => .guarded1 g0 | some g => .guarded2 g0 g)
    (good : ∀ g ∈ guardsOf k, (g.winSlot = 0 ∨ g.winSlot = 1) ∧ g.baseReg.toNat < 11 ∧ 0 < g.span.toNat ∧ g.span.toNat < 2 ^ 31)
    (differ : ∀ a b, k = .guarded2 a b → a.winSlot ≠ b.winSlot) {D : List Cert} (R : HeadRule (guardsOf k) (hintAt ir plan sl.startPc.toNat) (certsAt ir plan sl.startPc.toNat) D) :
    HeadOk ir plan i sl g0 g1 := by
  have eg : guardsOf k = guardPair g0 g1 := by rw [e]; cases g1 <;> rfl
  rw [eg] at R good
  exact
    { kind := hk.trans e
      differ := fun g h => by subst h; exact differ g0 g e
      first := serves_of (R.first g0 rfl)
      second := fun g h => by subst h; exact serves_of (R.second g rfl)
      save0 := R.save0.imp id fun h => ⟨⟨h.1.1, by omega⟩, h.2⟩
      save1 := R.save1.imp id fun h => ⟨⟨h.1.1, by omega⟩, h.2⟩
      apart := R.apart
      slot := fun g h => (good g h).1, base := fun g h => (good g h).2.1, span := fun g h => (good g h).2.2 }

/-- What is needed behind the guards is there. -/
theorem behind_guards {gs : List WindowGuardPlan} {h : X64Xmm.Hint} {N D : List Cert} (R : HeadRule gs h N D) : ∀ c ∈ D, c ∈ behindGuards h gs N := fun c hc => by
  unfold behindGuards
  rw [List.mem_append]
  rcases R.pass c hc with ⟨h1, h2, h3⟩ | ⟨g, hg, h1, h2⟩
  · exact .inl (List.mem_filter.mpr ⟨h1, by rw [Bool.and_eq_true, bne_iff_ne, bne_iff_ne]; exact ⟨h2, h3⟩⟩)
  · refine .inr (List.mem_flatMap.mpr ⟨g, hg, ?_⟩)
    unfold savedCert saveOf
    rw [ite_eq_right (by rwa [beq_iff_eq]), h2]; exact List.mem_singleton_self _

theorem mask_bit : ∀ (x : UInt8), 7 ≤ x.toNat ∧ x.toNat ≤ 12 → ∀ m : UInt16, cleared (m ||| (1 <<< x.toUInt16)) [7, 8, 9, 10, 11, 12] (xreg x) = true := by
  intro x hx m
  have hx' : x = 7 ∨ x = 8 ∨ x = 9 ∨ x = 10 ∨ x = 11 ∨ x = 12 := by
    have : x.toNat = 7 ∨ x.toNat = 8 ∨ x.toNat = 9 ∨ x.toNat = 10 ∨ x.toNat = 11 ∨ x.toNat = 12 := by omega
    rcases this with h | h | h | h | h | h
    · exact .inl (UInt8.toNat_inj.mp h)
    · exact .inr (.inl (UInt8.toNat_inj.mp h))
    · exact .inr (.inr (.inl (UInt8.toNat_inj.mp h)))
    · exact .inr (.inr (.inr (.inl (UInt8.toNat_inj.mp h))))
    · exact .inr (.inr (.inr (.inr (.inl (UInt8.toNat_inj.mp h)))))
    · exact .inr (.inr (.inr (.inr (.inr (UInt8.toNat_inj.mp h)))))
  unfold cleared
  have own : ∀ c : UInt16, (m ||| c) &&& c = c := fun c => by
    apply UInt16.toBitVec_inj.mp
    rw [UInt16.toBitVec_and, UInt16.toBitVec_or]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, BitVec.toNat_or]
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, Nat.testBit_or]
    cases Nat.testBit m.toBitVec.toNat i <;> cases Nat.testBit c.toBitVec.toNat i <;> rfl
  have bit : ∀ i : Nat, i ∈ [7, 8, 9, 10, 11, 12] → clearSlot (m ||| (1 <<< (i.toUInt8).toUInt16)) i = true := by
    intro i hi
    unfold clearSlot
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      rw [bne_iff_ne]
      first
        | exact fun h => absurd ((own ((1 : UInt16) <<< 7)).symm.trans h) (by decide)
        | exact fun h => absurd ((own ((1 : UInt16) <<< 8)).symm.trans h) (by decide)
        | exact fun h => absurd ((own ((1 : UInt16) <<< 9)).symm.trans h) (by decide)
        | exact fun h => absurd ((own ((1 : UInt16) <<< 10)).symm.trans h) (by decide)
        | exact fun h => absurd ((own ((1 : UInt16) <<< 11)).symm.trans h) (by decide)
        | exact fun h => absurd ((own ((1 : UInt16) <<< 12)).symm.trans h) (by decide)
  rcases hx' with rfl | rfl | rfl | rfl | rfl | rfl <;> refine List.any_eq_true.mpr ⟨_, ?_, Bool.and_eq_true_iff.mpr ⟨bit _ ?_, beq_iff_eq.mpr rfl⟩⟩ <;> simp

theorem or_comm16 (a b : UInt16) : a ||| b = b ||| a := by apply UInt16.toBitVec_inj.mp; simp [BitVec.or_comm]
theorem or_assoc16 (a b c : UInt16) : a ||| b ||| c = a ||| (b ||| c) := by apply UInt16.toBitVec_inj.mp; simp [BitVec.or_assoc]

theorem mask_mem {x : UInt8} {b : Reg} {m : Int32} {s : UInt32} {w : Bool} (hx : 7 ≤ x.toNat ∧ x.toNat ≤ 12) : ∀ {cs : List Cert}, .win x b m s w ∈ cs →
    cleared (maskOf cs) [7, 8, 9, 10, 11, 12] (xreg x) = true := by
  have key : ∀ {cs : List Cert}, .win x b m s w ∈ cs → ∃ r, maskOf cs = r ||| (1 <<< x.toUInt16) := by
    intro cs
    induction cs with
    | nil => exact fun h => by cases h
    | cons c l ih =>
      intro h
      rcases List.mem_cons.mp h with rfl | h
      · exact ⟨maskOf l, or_comm16 _ _⟩
      · obtain ⟨r, e⟩ := ih h
        cases c with
        | win y => exact ⟨(1 <<< y.toUInt16) ||| r, by show _ ||| maskOf l = _; rw [e, or_assoc16]⟩
        | slot => exact ⟨r, e⟩
  intro cs h
  obtain ⟨r, e⟩ := key h
  rw [e]; exact mask_bit x hx r

theorem mem_frames {f : X64Xmm.Frame} {cs : List Cert} : f ∈ framesOf cs ↔ .slot f.xmm f.off ∈ cs := by
  unfold framesOf
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨c, hc, h⟩
    cases c with
    | win => cases h
    | slot x off => cases h; exact hc
  · exact fun h => ⟨_, h, rfl⟩

theorem xreg_ne' {a b : UInt8} (ha : a.toNat < 16) (hb : b.toNat < 16) (h : a ≠ b) : xreg a ≠ xreg b := fun e => by
  have := congrArg Fin.val e
  change a.toNat % 16 = b.toNat % 16 at this
  exact h (UInt8.toNat_inj.mp (by omega))

/-- The last reload of a register decides. -/
theorem reload_last {y : Fin 16} {off : Int16} : ∀ {l : List X64Xmm.Frame} {o : Option Int16}, (∀ f ∈ l, y = xreg f.xmm → f.off = off) → ((∃ f ∈ l, y = xreg f.xmm) ∨ o = some off) →
    l.foldl (fun v f => if y = xreg f.xmm then some f.off else v) o = some off
  | [], _, _, h => h.elim (fun ⟨_, h, _⟩ => by cases h) id
  | f :: l, o, h1, h2 => by
    rw [List.foldl_cons]
    refine reload_last (fun g hg => h1 g (List.mem_cons_of_mem _ hg)) ?_
    by_cases e : y = xreg f.xmm
    · right; rw [ite_eq_left e, h1 f List.mem_cons_self e]
    · rw [ite_eq_right e]
      rcases h2 with ⟨g, hg, h⟩ | h
      · rcases List.mem_cons.mp hg with rfl | hg
        · exact absurd h e
        · exact .inl ⟨g, hg, h⟩
      · exact .inr h

section Slice
variable {blk : MachBlock} {sl : MachSlice} {k : SliceKind} {D E : List Cert}

/-- **The repair behind a replay makes every certificate good again.** -/
theorem mended_of (R : SliceRule ir (Kept ir) blk { sl with kind := k } (hintAt ir plan) (certsAt ir plan) D E) {c : Cert} (hc : c ∈ E) :
    mended (hintAt ir plan sl.startPc.toNat) c = true ∧ (7 ≤ c.reg.toNat ∧ c.reg.toNat < 16) := by
  have r1 := R.clears; have r2 := R.loads
  dsimp only at r1 r2
  cases c with
  | win x b m s w =>
    have hx := R.wins _ _ _ _ _ hc
    refine ⟨?_, ⟨hx.1, by show x.toNat < 16; omega⟩⟩
    show (cleared _ _ _ && List.all _ _) = true
    rw [r1, mask_mem hx hc, Bool.true_and, r2, List.all_eq_true]
    intro f hf
    have h2 := R.copies _ _ (mem_frames.mp hf)
    rw [bne_iff_ne]
    refine xreg_ne' (by omega) (by omega) fun e => ?_
    rw [e] at h2; omega
  | slot x off =>
    have hx := R.copies _ _ hc
    refine ⟨?_, ⟨by show 7 ≤ x.toNat; omega, by show x.toNat < 16; omega⟩⟩
    show (List.foldl _ none (hintAt ir plan sl.startPc.toNat).repair == some off) = true
    rw [r2, beq_iff_eq]
    refine reload_last (fun f hf e => ?_) (.inl ⟨⟨off, x⟩, mem_frames.mpr hc, rfl⟩)
    have h1 := mem_frames.mp hf
    have h2 := R.copies _ _ h1
    have e' : x = f.xmm := Decidable.byContradiction fun h => xreg_ne' (by omega) (by omega) h e
    have := R.one _ h1 _ hc e'.symm
    injection this

/-- The certificates of the slots of a slice, those behind its guards in front of the first. -/
theorem slot_inner (R : SliceRule ir (Kept ir) blk { sl with kind := k } (hintAt ir plan) (certsAt ir plan) D E) {gs : List WindowGuardPlan} (eg : guardList k = gs)
    {q : Nat} (h1 : Strides ir sl.startPc.toNat q) (h2 : q < sl.endPc.toNat) : ∃ D' : List Cert,
      SlotRule (Kept ir) (ir.getSlot q) (hintAt ir plan q).frame (innerCerts ir plan sl gs q) D' ∧ (∀ c ∈ certsAt ir plan (q + (ir.getSlot q).slotStride), c ∈ D') ∧
        ∀ x b m sp wr, .win x b m sp wr ∈ D' → .win x b m sp wr ∈ E := by
  obtain ⟨D', w1, w2⟩ := R.slots q h1 h2
  refine ⟨D', SlotRule.mono w1 fun c hc => ?_, w2⟩
  unfold innerCerts
  dsimp only at hc
  split at hc
  · rename_i e
    rw [ite_eq_left e, e]
    have := behind_guards R.guards c hc
    subst eg; exact this
  · rename_i e; rw [ite_eq_right e]; exact hc

theorem inner_next {gs : List WindowGuardPlan} {q : Nat} (h1 : Strides ir sl.startPc.toNat q) :
    innerCerts ir plan sl gs (q + (ir.getSlot q).slotStride) = certsAt ir plan (q + (ir.getSlot q).slotStride) := by
  have := h1.le; have := (ir.getSlot q).slotStride_pos
  unfold innerCerts; rw [ite_eq_right (by omega)]

/-- **The replay of a slice**: the shared stepper takes it, or the emitter writes an unguarded copy. -/
theorem replay_of (wf : TargetIrWf ir) (T : Held ir sl k) {e : Nat} (he : e ≤ sl.endPc.toNat) (hn : e ≤ ir.numSlots) (hs : Strides ir sl.startPc.toNat e) :
    (runTakes ir sl.startPc.toNat e 0 = true ∧ ∀ q, sl.startPc.toNat ≤ q → q < e → X64ColdMacro.MacroIn ir e q) ∨
      (runTakes ir sl.startPc.toNat e 0 = false ∧ ∀ q, Strides ir sl.startPc.toNat q → q < e → Pairless (ir.getSlot q) ∨ ∃ i t, X64ColdMacro.PairAt ir q i t) := by
  have pairs : ∀ q, Strides ir sl.startPc.toNat q → q < e → (X64ColdMacro.inTurn (ir.getSlot q) = true ∧ Pairless (ir.getSlot q)) ∨ ∃ i t, X64ColdMacro.PairAt ir q i t := fun q h1 h2 => by
    obtain ⟨c1, c2⟩ := T.ops q h1 (by omega)
    generalize hop : ir.getSlot q = op at c1 c2
    cases op with
    | macroOp k =>
      cases k with
      | winLoadPair64 => exact .inr (X64MacroTotal.pairAt_of_tails wf (by omega) hop (.inl rfl))
      | winStorePair64 => exact .inr (X64MacroTotal.pairAt_of_tails wf (by omega) hop (.inr rfl))
      | pubkeyEqBranch => cases c1
      | _ => exact .inl ⟨rfl, trivial⟩
    | _ => exact .inl ⟨rfl, trivial⟩
  cases h : runTakes ir sl.startPc.toNat e 0 with
  | true =>
    exact .inl ⟨rfl, replays_whole wf.toPackedIrWf wf.operands hn hs (fun q h1 h2 => ⟨(T.ops q h1 (by omega)).2, (pairs q h1 h2).imp And.left id⟩) (runTakes_yes h).1⟩
  | false => exact .inr ⟨rfl, fun q h1 h2 => (pairs q h1 h2).imp And.right id⟩

/-- Behind the only access of a slice stand operations of one slot that are none. -/
theorem rest_of {s e : Nat} (h : loneHead ir s e = true) : s + 1 < e ∧ (ir.getSlot s).slotStride = 1 ∧ (ir.getSlot s).maxCu = 1 ∧ (∀ a b c d, ir.getSlot s ≠ .macroOp .winStorePair64 a b c d 0 0 0 0 0) ∧
    ∀ q, s < q → q < e → (ir.getSlot q).isAccess = false ∧ (ir.getSlot q).isKey = false ∧ (ir.getSlot q).slotStride = 1 := by
  have rest : ∀ (n pc : Nat), X64Xmm.plainSuffix ir pc n = true → ∀ q, pc ≤ q → q < pc + n → (ir.getSlot q).isAccess = false ∧ (ir.getSlot q).isKey = false ∧ (ir.getSlot q).slotStride = 1 := by
    intro n
    induction n with
    | zero => exact fun _ _ q h1 h2 => by omega
    | succ n ih =>
      intro pc h q h1 h2
      unfold X64Xmm.plainSuffix at h
      split at h
      all_goals first
        | (cases h; done)
        | (rename_i hs
           by_cases e : q = pc
           · rw [e, hs]; exact ⟨rfl, rfl, rfl⟩
           · exact ih (pc + 1) h q (by omega) (by omega))
  unfold loneHead X64Xmm.singletonHead at h
  rw [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h1, h2⟩ := h
  split at h2
  all_goals first
    | (cases h2; done)
    | (rename_i hs
       rw [hs]
       exact ⟨h1, rfl, rfl, (fun _ _ _ _ h => nomatch h), fun q h3 h4 => rest _ _ h2 q (by omega) (by omega)⟩)

/-- **A slice behind its guards is covered.** -/
theorem guarded_ok (wf : TargetIrWf ir) (hk : slKind ir plan i sl = k) (hp : k ≠ .plain) (hlt : sl.startPc.toNat < sl.endPc.toNat) (hs : Strides ir sl.startPc.toNat sl.endPc.toNat)
    (hn : sl.endPc.toNat ≤ ir.numSlots) (T : Held ir sl k) (R : SliceRule ir (Kept ir) ((drvInp plan).block i) { sl with kind := k } (hintAt ir plan) (certsAt ir plan) D E)
    (edge : slRoute ir plan i sl ≠ none → EdgeOk ir plan i sl (guardsOf k)) (bare : slBody ir plan i sl ≠ none → innerCerts ir plan sl (guardsOf k) sl.startPc.toNat = []) :
    SliceOk ir plan i (fastOf ir) (SlotQ ir plan (fastOf ir)) sl := by
  have eg : guardList k = guardsOf k := by cases k <;> rfl
  have G : HeadRule (guardsOf k) (hintAt ir plan sl.startPc.toNat) (certsAt ir plan sl.startPc.toNat) D := by rw [← eg]; exact R.guards
  have st : ∀ q, Strides ir sl.startPc.toNat q → q < sl.endPc.toNat → (ir.getSlot q).slotStride = (ir.getSlot q).slotSpan := fun q _ h => span_of wf (by omega)
  have lin : ∀ e, linearDeoptEnd ir sl.startPc.toNat e = e := fun e => by
    unfold linearDeoptEnd
    split
    · rename_i h; have := T.head; rw [h] at this; cases this
    · rfl
  have rep : ∀ f ∈ (hintAt ir plan sl.startPc.toNat).repair, fastOf ir = true ∧ f.xmm.toNat < 16 ∧ frameFits ir.cfg.stackFrameSize .b8 f.off = true := fun f hf => by
    have r2 := R.loads
    dsimp only at r2
    rw [r2] at hf
    have h2 := R.copies _ _ (mem_frames.mp hf)
    exact ⟨h2.1.1, by omega, h2.1.2⟩
  -- the operations up to `e`
  have ops : ∀ e, e ≤ sl.endPc.toNat → ∀ q, Strides ir sl.startPc.toNat q → q < e →
      (Behind ir (fastOf ir) ir.cfg.stackFrameSize (drvXmm ir (drvInp plan)) (guardsOf k) q (ir.getSlot q) ∨
        MirrorOp (fastOf ir) ir.cfg.stackFrameSize (drvXmm ir (drvInp plan)) (innerCerts ir plan sl (guardsOf k) q) q (ir.getSlot q)) ∧
      Passes (drvXmm ir (drvInp plan)) q (ir.getSlot q) (innerCerts ir plan sl (guardsOf k) q) (innerCerts ir plan sl (guardsOf k) (q + (ir.getSlot q).slotStride)) := fun e he q h1 h2 => by
    obtain ⟨D', w1, w2, -⟩ := slot_inner R eg h1 (by omega)
    obtain ⟨c1, c2⟩ := T.ops q h1 (by omega)
    refine ⟨(use_of wf (by omega) w1).imp (fun home => known wf (by omega) c1 c2 home fun ha => T.access _ q h1 (by omega) ha) id, ?_⟩
    rw [inner_next h1]; exact passes_of w1 w2
  -- a slice with guards up to its end
  have whole : ∀ {g0 : WindowGuardPlan} {g1 : Option WindowGuardPlan}, k = (match (motive := Option WindowGuardPlan → SliceKind) g1 with | none => .guarded1 g0 | some g => .guarded2 g0 g) →
      guardStop ir plan i g1 sl = sl.endPc.toNat → (g1 = none → headOnly ir plan i sl = true → False) →
      (g1 = none → slBody ir plan i sl = none → slRoute ir plan i sl = none → (hintAt ir plan sl.startPc.toNat).first.xmm = 0 → sl.endPc.toNat = sl.startPc.toNat + 1 →
        X64Xmm.singletonHeadFits ir ((drvInp plan).block i) sl g0 = false) → SliceOk ir plan i (fastOf ir) (SlotQ ir plan (fastOf ir)) sl := fun {g0 g1} e hstop hho hnf => by
    have eg' : guardsOf k = guardPair g0 g1 := by rw [e]; cases g1 <;> rfl
    have O := ops _ (Nat.le_refl _)
    rw [eg'] at O edge bare
    refine .guarded g0 g1 ?_ fun q h1 h2 => by rw [hstop] at h1; have := h1.le; omega
    exact
      { toHeadOk := headOk_of hk e T.good T.differ G
        edge := edge, bare := bare
        head := fun h1 h2 => (hho h1 h2).elim
        notFit := fun h1 h2 h3 h4 h5 => hnf h1 h2 h3 h4 (by rw [← hstop]; exact h5)
        lt := by rw [hstop]; exact hlt
        le := by rw [hstop]; exact Nat.le_refl _
        lands := by rw [hstop]; exact hs
        ops := fun q h1 h2 => (O q h1 (by rw [← hstop]; exact h2)).1
        bases := fun g hg q h1 h2 => T.bases g (by rw [eg']; exact hg) q h1 (by rw [← hstop]; exact h2)
        scan := fun q h1 h2 => by rw [hstop] at h2 ⊢; exact scan_sees st h1 h2
        passes := fun q h1 h2 => (O q h1 (by rw [← hstop]; exact h2)).2
        mend := fun c hc => by rw [hstop] at hc; exact mended_of R (R.last c hc)
        repair := rep
        linear := lin _
        replay := by rw [hstop]; exact replay_of wf T (Nat.le_refl _) hn hs }
  cases hk' : k with
  | plain => exact absurd hk' hp
  | guarded2 g0 g1 =>
    exact whole (g0 := g0) (g1 := some g1) hk' rfl (fun h => nomatch h) (fun h => nomatch h)
  | guarded1 g =>
    have egk : guardsOf k = [g] := by rw [hk']; rfl
    -- the rest behind the only access
    have rest : loneHead ir sl.startPc.toNat sl.endPc.toNat = true → ∀ q, Strides ir (sl.startPc.toNat + 1) q → q < sl.endPc.toNat → Simple ir plan (fastOf ir) (SlotQ ir plan (fastOf ir)) q := fun hl q h1 h2 => by
      obtain ⟨-, r2, -, -, r3⟩ := rest_of hl
      have hq := h1.le
      obtain ⟨a1, a2, -⟩ := r3 q (by omega) h2
      obtain ⟨D', w1, w2, -⟩ := R.slots q (.step (by rw [show (ir.getSlot sl.startPc.toNat).slotStride = 1 from r2]; exact h1)) h2
      dsimp only at w1
      rw [ite_eq_right (by omega)] at w1
      exact simple_of wf (by omega) a1 a2 w1 w2
    have access1 : ∀ {q}, Strides ir sl.startPc.toNat q → q < sl.endPc.toNat → loneHead ir sl.startPc.toNat sl.endPc.toNat = true ∨ sl.endPc.toNat = sl.startPc.toNat + 1 → (ir.getSlot q).isAccess = true → q = sl.startPc.toNat :=
      fun {q} h1 h2 h3 h4 => Decidable.byContradiction fun hne => by
        have := h1.le
        rcases h3 with h3 | h3
        · have := ((rest_of h3).2.2.2.2 q (by omega) h2).1; rw [h4] at this; cases this
        · omega
    -- the first slot
    obtain ⟨D', w1, w2, w3⟩ := slot_inner R eg (.refl _) hlt
    by_cases hlone : (hintAt ir plan sl.startPc.toNat).first.xmm = 0 ∧ slBody ir plan i sl = none ∧ slRoute ir plan i sl = none ∧
        (((hintAt ir plan sl.startPc.toNat).repair.isEmpty && loneHead ir sl.startPc.toNat sl.endPc.toNat) || sl.startPc.toNat + 1 == sl.endPc.toNat) = true ∧
        X64Xmm.singletonHeadFits ir ((drvInp plan).block i) sl g = true
    · -- a lone access
      obtain ⟨l1, l2, l3, l4, l5⟩ := hlone
      have hform : loneHead ir sl.startPc.toNat sl.endPc.toNat = true ∨ sl.endPc.toNat = sl.startPc.toNat + 1 := by
        rcases Bool.or_eq_true_iff.mp l4 with h | h
        · exact .inl (Bool.and_eq_true_iff.mp h).2
        · exact .inr (beq_iff_eq.mp h).symm
      have hfit := l5
      unfold X64Xmm.singletonHeadFits at hfit
      simp only [Bool.and_eq_true] at hfit
      obtain ⟨-, hfit⟩ := hfit
      have hw := wf.operands _ (show sl.startPc.toNat < ir.numSlots by omega)
      have hacc := T.access (drvXmm ir (drvInp plan)) _ (.refl _) hlt T.head
      rw [egk] at hacc
      have hwr : g.writable = true → writesWin (ir.getSlot sl.startPc.toNat) = true := fun h => by
        obtain ⟨q, h1, h2, h3⟩ := T.writes g hk' h
        have : q = sl.startPc.toNat := access1 h1 h2 hform (writes_access h3)
        rw [← this]; exact h3
      have one : (ir.getSlot sl.startPc.toNat).slotStride = 1 := by
        split at hfit <;> first | (rename_i h; rw [h]; rfl) | cases hfit
      have hs0 : g.winSlot = 0 := by
        split at hfit <;> first | (simp only [Bool.and_eq_true, beq_iff_eq] at hfit; exact hfit.1.1.1.1.2) | cases hfit
      have hop : loneOpB g (ir.getSlot sl.startPc.toNat) = true := by
        split at hfit
        · rename_i ws w d base off dl hop
          rw [hop] at hw hwr ⊢
          simp only [Bool.and_eq_true, beq_iff_eq] at hfit
          simp only [IrOpView.operandOk, Bool.and_eq_true] at hw
          obtain ⟨⟨⟨⟨⟨f1, f2⟩, f3⟩, f4⟩, f5⟩, f6⟩ := hfit
          have hnw : g.writable = false := Bool.eq_false_iff.mpr fun h => nomatch hwr h
          simp only [loneOpB, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true']
          exact ⟨⟨⟨⟨⟨⟨⟨f1, f3⟩, hw.1.2⟩, hw.2⟩, f5⟩, f6⟩, f4.symm⟩, hnw⟩
        · rename_i ws w base src off dl hop
          rw [hop] at hw hacc ⊢
          simp only [Bool.and_eq_true, beq_iff_eq] at hfit
          simp only [IrOpView.operandOk, Bool.and_eq_true] at hw
          obtain ⟨⟨⟨⟨⟨f1, f2⟩, f3⟩, f4⟩, f5⟩, f6⟩ := hfit
          have hyw : g.writable = true := by
            cases hacc with
            | storeReg g' hg' => rw [← List.mem_singleton.mp hg']; assumption
            | alu h => cases h
            | fusedOp h => cases h
            | fork h => cases h
            | quot h => cases h
          simp only [loneOpB, Bool.and_eq_true, beq_iff_eq]
          exact ⟨⟨⟨⟨⟨⟨⟨f1, f3⟩, hw.2⟩, hw.1.2⟩, f5⟩, f6⟩, f4.symm⟩, hyw⟩
        · rename_i ws w base off dl imm hop
          rw [hop] at hw hacc ⊢
          simp only [Bool.and_eq_true, beq_iff_eq] at hfit
          simp only [IrOpView.operandOk, Bool.and_eq_true] at hw
          obtain ⟨⟨⟨⟨⟨f1, f2⟩, f3⟩, f4⟩, f5⟩, f6⟩ := hfit
          have hyw : g.writable = true := by
            cases hacc with
            | storeImm g' hg' => rw [← List.mem_singleton.mp hg']; assumption
            | alu h => cases h
            | fusedOp h => cases h
            | fork h => cases h
            | quot h => cases h
          simp only [loneOpB, Bool.and_eq_true, beq_iff_eq]
          exact ⟨⟨⟨⟨⟨⟨f1, f3⟩, hw.2⟩, f5⟩, f6⟩, f4.symm⟩, hyw⟩
        · cases hfit
      have hs1 : (hintAt ir plan sl.startPc.toNat).save1 = 0 := G.save1.resolve_right fun ⟨_, g', hg', e⟩ => by
        rw [egk, List.mem_singleton] at hg'; rw [hg', hs0] at e; exact absurd e (by decide)
      refine .lone g ⟨l2, l3, hk.trans hk', l1, ?_, hs1, l4, l5, loneOpB_sound hop, fun c hc => ?_⟩ fun q h1 h2 => ?_
      · rcases G.save0 with h | h
        · show (hintAt ir plan sl.startPc.toNat).save0.toNat < 16; rw [h]; decide
        · exact Nat.lt_of_le_of_lt h.1.2 (by decide)
      · rw [one] at w2
        have hc' := w2 c hc
        obtain ⟨D'', z1, z2, -⟩ := R.slots _ (.refl _) hlt
        dsimp only at z1 z2
        rw [ite_eq_left rfl] at z1
        rw [one] at z2
        have nostore : ∀ src off, ir.getSlot sl.startPc.toNat ≠ .fastFrameStoreReg .b8 src off := fun _ _ h => by have := T.head; rw [h] at this; cases this
        rcases z1.pass c (z2 c hc) with ⟨p1, p2, -⟩ | ⟨-, _, _, e, -⟩
        · refine ⟨p2, (z1.range c (z2 c hc)).1, ?_⟩
          have pass := G.pass c p1
          rw [egk] at pass
          split
          · rename_i hgw
            -- a store: only its own pointer
            have hns : ∀ x off, c ≠ .slot x off := fun x off e => by
              rw [e] at p2
              change X64Xmm.keptOp off _ = true at p2
              rw [writes_drops (hwr hgw) off] at p2; cases p2
            have own := (R.probe g hk' l1 hgw c p1).resolve_left fun ⟨x, off, e⟩ => hns x off e
            rcases pass with ⟨-, n1, n2⟩ | ⟨g', hg', n1, n2⟩
            · exact (own.elim n1 n2).elim
            · unfold behindGuards
              refine List.mem_append.mpr (.inr (List.mem_flatMap.mpr ⟨g', hg', ?_⟩))
              unfold savedCert saveOf
              rw [ite_eq_right (by rwa [beq_iff_eq]), n2]; exact List.mem_singleton_self _
          · have := behind_guards G c p1
            rwa [egk] at this
        · exact absurd e (nostore _ _)
      · rcases hform with h | h
        · exact rest h q h1 h2
        · have := h1.le; omega
    · -- guarded up to the end, or its first access alone
      cases hho : headOnly ir plan i sl with
      | false =>
        have hstop : guardStop ir plan i none sl = sl.endPc.toNat := by unfold guardStop; rw [hho]; rfl
        refine whole (g0 := g) (g1 := none) hk' hstop (fun _ h => by rw [hho] at h; cases h) fun _ h1 h2 h3 h4 => ?_
        exact Bool.eq_false_iff.mpr fun h => hlone ⟨h3, h1, h2, by rw [h4, beq_self_eq_true, Bool.or_true], h⟩
      | true =>
        have hstop : guardStop ir plan i none sl = sl.startPc.toNat + 1 := by unfold guardStop; rw [hho]; rfl
        have hh := hho
        unfold headOnly at hh
        simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hh
        obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hh
        obtain ⟨r1, r2, r3, -, -⟩ := rest_of h4
        have O := ops _ (Nat.le_refl _)
        rw [egk] at O
        have first : ∀ q, Strides ir sl.startPc.toNat q → q < sl.startPc.toNat + 1 → q = sl.startPc.toNat := fun q h _ => by have := h.le; omega
        have hs' : Strides ir sl.startPc.toNat (sl.startPc.toNat + 1) := by have := Strides.snoc (ir := ir) (.refl sl.startPc.toNat); rwa [r2] at this
        have nfit : (hintAt ir plan sl.startPc.toNat).first.xmm = 0 → X64Xmm.singletonHeadFits ir ((drvInp plan).block i) sl g = false := fun h =>
          Bool.eq_false_iff.mpr fun h' => hlone ⟨h, h2, h1, by rw [h3, h4]; rfl, h'⟩
        refine .guarded g none ?_ fun q h5 h6 => rest h4 q (by rw [hstop] at h5; exact h5) h6
        exact
          { toHeadOk := headOk_of hk hk' T.good T.differ G
            edge := fun h => absurd h1 h, bare := fun h => absurd h2 h
            head := fun _ _ => r3
            notFit := fun _ _ _ h _ => nfit h
            lt := by rw [hstop]; omega
            le := by rw [hstop]; omega
            lands := by rw [hstop]; exact hs'
            ops := fun q h5 h6 => by
              rw [hstop] at h6; have e := first q h5 h6; exact (O q h5 (by omega)).1
            bases := fun g' hg' q h5 h6 => by
              rw [hstop] at h6; have := h5.le; have := (ir.getSlot q).slotStride_pos; omega
            scan := fun q h5 h6 => by
              rw [hstop] at h6 ⊢; exact scan_sees (fun q h7 h8 => st q h7 (by omega)) h5 h6
            passes := fun q h5 h6 => by
              rw [hstop] at h6; exact (O q h5 (by omega)).2
            mend := fun c hc => by
              rw [hstop] at hc
              obtain ⟨D'', z1, z2, z3⟩ := R.slots _ (.refl _) hlt
              dsimp only at z1 z2
              rw [ite_eq_left rfl] at z1
              rw [r2] at z2
              have hc' := z2 c hc
              cases c with
              | win x b m s w => exact mended_of R (z3 _ _ _ _ _ hc')
              | slot x off =>
                exfalso
                rcases z1.pass _ hc' with ⟨p1, -, -⟩ | ⟨-, _, _, e, -⟩
                · refine R.single g hk' h4 ?_ _ p1 x off rfl
                  by_cases h0 : (hintAt ir plan sl.startPc.toNat).first.xmm = 0
                  · exact .inr (nfit h0)
                  · exact .inl h0
                · have := T.head; rw [e] at this; cases this
            repair := rep
            linear := lin _
            replay := by rw [hstop]; exact replay_of wf T (by omega) (by omega) hs' }

end Slice

#trjitt_verify_axioms known
#trjitt_verify_axioms simple_of
#trjitt_verify_axioms guarded_ok

end Trjitt.Backend.X64PlannedCover
