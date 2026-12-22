import Trjitt.Backend.X64ColdSim
import Trjitt.Backend.X64WindowCache
import Trjitt.Backend.ColdPath
import Trjitt.Ir.FrameBounds

/-!
# Macros on the cold path

The optimizer fuses a few instructions into one macro slot and leaves the tail instructions in the slots behind it. The cold stepper runs
the instructions one at a time. `MacroAt` is a macro whose words, from its own slot and from its tail, are what the macro does: the same
state behind them, or a halt the C caller cannot tell apart. `macroB` decides it from the slots.
-/

namespace Trjitt.Backend.X64ColdMacro

open Trjitt.Sbpf Trjitt.Ir
open Trjitt.Backend Trjitt.Backend.BitVecBridges Trjitt.Backend.ColdOp Trjitt.Backend.X64ColdSim Trjitt.Backend.X64BlockRun
open Trjitt.Backend.X64OpSim (natMax1_idem)

set_option maxHeartbeats 1000000

/-! ## Halts -/

/-- The guest's next step halts, within its first unit or later. -/
inductive HaltsAt (p : PackedIrProg) (sys : SyscallHandler) (code : ExitCode) (vm : VmState) (st : PackedIrState) : Prop
  | now (h : stepPackedIr p sys st = .halt code vm)
  | span (d : Nat) (sh : Nat → VmState) (h : stepPackedIr p sys st = .haltSpan d code vm sh)

/-- Two final states the C caller cannot tell apart. -/
def Alike (code : ExitCode) (vm vm' : VmState) : Prop :=
  vm'.pc = vm.pc ∧ vm'.cu = vm.cu ∧ (code = .ok → vm'.getReg 0 = vm.getReg 0)

theorem Alike.refl (code : ExitCode) (vm : VmState) : Alike code vm vm := ⟨rfl, rfl, fun _ => rfl⟩

/-! ## Words -/

/-- The slots from `pc` on have these words, one slot each. -/
def WordsAt (p : PackedIrProg) : Nat → List Token → Prop
  | _, [] => True
  | pc, tok :: rest => pc < p.numSlots ∧ decodeColdIrSlot p pc false = .ok (1, some tok) ∧ WordsAt p (pc + 1) rest

/-- What the words from the guest's slot did, against the guest's one step of cost `n`. -/
def Matches (p : PackedIrProg) (sys : SyscallHandler) (n : Nat) (t : PackedIrState) : PackedStepOutcome → Prop
  | .cont s1 => ∃ t1, Took p sys n t t1 ∧ SameVm s1 t1 ∧ s1.vm.pc = t.vm.pc + n
  | .halt code vm => ∃ vm', HaltsAt p sys code vm' t ∧ Alike code vm vm'
  | _ => False

/-- **A macro at slot `pc` that is its `n` words.** -/
structure MacroAt (p : PackedIrProg) (pc : Nat) (toks : List Token) : Prop where
  pos    : 0 < toks.length
  words  : WordsAt p pc toks
  valid  : ∀ t ∈ toks, ColdTok p.version t
  /-- Each word goes on to the next slot. -/
  moves  : ∀ t ∈ toks, ∀ (sys : SyscallHandler) (s : PackedIrState), s.coldMidBlock = false → Moved s.vm.pc 1 s (stepToken p sys t s false)
  stride : (p.getSlot pc).slotStride = toks.length
  cost   : (p.getSlot pc).maxCu = toks.length
  sem    : ∀ (sys : SyscallHandler) {s t : PackedIrState}, SameVm s t → t.vm.pc = pc → 11 ≤ t.vm.regs.size → Cacheless p t →
    Matches p sys toks.length t (runToks p sys toks s)

/-- One instruction, or a macro inside `[·, last)`. -/
def MacroIn (p : PackedIrProg) (last q : Nat) : Prop :=
  unitSlot (p.getSlot q) = true ∨ ∃ toks, MacroAt p q toks ∧ q + toks.length ≤ last

/-! ## Words that write one register -/

/-- The state behind a word that writes `v` to `d`. -/
def wrote1 (vm : VmState) (d : Reg) (v : UInt64) : VmState := { vm.setReg d v with cu := vm.cu - 1, pc := vm.pc + 1 }

/-- The word writes `f` of the state to `d` and goes on to the next slot. -/
def Sets (p : PackedIrProg) (d : Reg) (tok : Token) (f : VmState → UInt64) : Prop :=
  ∀ (sys : SyscallHandler) (s : PackedIrState), s.coldMidBlock = false → ¬ s.vm.cu ≤ 0 →
    ∃ s', stepToken p sys tok s false = .cont s' ∧ s'.vm = wrote1 s.vm d (f s.vm) ∧ s'.coldMidBlock = false

theorem sets_imm {p : PackedIrProg} {op : AluOp} {d : Reg} {imm : Int32} {f : UInt64 → UInt64} {tok : Token} (hd : d.toNat < 11)
    (he : encodeColdInsn p.version (.alu64Imm op d imm) = some tok) (hf : ∀ a, evalAlu64 p.version op true a (sext32To64 imm) = some (f a)) :
    Sets p d tok fun vm => f (vm.getReg d) := by
  intro sys s hc hz
  have hr : FitsNibbles (.alu64Imm op d imm) := RegsIn.fits (i := .alu64Imm op d imm) hd he
  rw [token_step p sys tok hc hz, decode_encodeColdInsn _ _ hr he]
  simp only [IrOpView.ofInsn, stepOpView]
  have e : evalAlu64 p.version op true (({ s.vm with cu := s.vm.cu - 1 } : VmState).getReg d) (sext32To64 imm) = some (f (s.vm.getReg d)) := hf _
  rw [e]
  exact ⟨_, rfl, rfl, rfl⟩

theorem sets_imm32 {p : PackedIrProg} {op : AluOp} {d : Reg} {imm : Int32} {f : UInt64 → UInt64} {tok : Token} (hd : d.toNat < 11)
    (he : encodeColdInsn p.version (.alu32Imm op d imm) = some tok) (hf : ∀ a, evalAlu32 p.version op true a (sext32To64 imm) = some (f a)) :
    Sets p d tok fun vm => f (vm.getReg d) := by
  intro sys s hc hz
  have hr : FitsNibbles (.alu32Imm op d imm) := RegsIn.fits (i := .alu32Imm op d imm) hd he
  rw [token_step p sys tok hc hz, decode_encodeColdInsn _ _ hr he]
  simp only [IrOpView.ofInsn, stepOpView]
  have e : evalAlu32 p.version op true (({ s.vm with cu := s.vm.cu - 1 } : VmState).getReg d) (sext32To64 imm) = some (f (s.vm.getReg d)) := hf _
  rw [e]
  exact ⟨_, rfl, rfl, rfl⟩

theorem sets_mov {p : PackedIrProg} {d r : Reg} {tok : Token} (hd : d.toNat < 11) (hr : r.toNat < 11)
    (he : encodeColdInsn p.version (.alu64Reg .mov d r) = some tok) : Sets p d tok fun vm => vm.getReg r := by
  intro sys s hc hz
  have hr : FitsNibbles (.alu64Reg .mov d r) := RegsIn.fits (i := .alu64Reg .mov d r) ⟨hd, hr⟩ he
  rw [token_step p sys tok hc hz, decode_encodeColdInsn _ _ hr he]
  exact ⟨_, rfl, rfl, rfl⟩

/-- What a list of such words leaves behind. -/
def after (d : Reg) : VmState → List (VmState → UInt64) → VmState
  | vm, [] => vm
  | vm, f :: fs => after d (wrote1 vm d (f vm)) fs

/-- What it leaves in the register. -/
def final (d : Reg) : VmState → List (VmState → UInt64) → UInt64
  | vm, [] => vm.getReg d
  | vm, [f] => f vm
  | vm, f :: fs => final d (wrote1 vm d (f vm)) fs

theorem wrote1_get {vm : VmState} {d : Reg} (v : UInt64) (h : d.toNat < vm.regs.size) : (wrote1 vm d v).getReg d = v :=
  vmState_getReg_setReg_self vm d v h

theorem sub_ofInt_succ (cu : Int64) (n : Nat) : cu - 1 - Int64.ofInt (n : Int) = cu - Int64.ofInt ((n + 1 : Nat) : Int) := by
  apply Int64.toBitVec_inj.mp
  show cu.toBitVec - 1#64 - BitVec.ofInt 64 (n : Int) = cu.toBitVec - BitVec.ofInt 64 ((n + 1 : Nat) : Int)
  rw [BitVec.ofInt_natCast, BitVec.ofInt_natCast]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

/-- The words together write the last value, once. -/
theorem after_eq {d : Reg} : ∀ (fs : List (VmState → UInt64)) (vm : VmState), fs ≠ [] →
    after d vm fs = { vm.setReg d (final d vm fs) with cu := vm.cu - Int64.ofInt (fs.length : Int), pc := vm.pc + fs.length }
  | [], _, h => absurd rfl h
  | [f], vm, _ => rfl
  | f :: g :: fs, vm, _ => by
    rw [after, after_eq (g :: fs) _ (by simp)]
    show _ = ({ vm.setReg d (final d (wrote1 vm d (f vm)) (g :: fs)) with cu := _, pc := _ } : VmState)
    generalize final d (wrote1 vm d (f vm)) (g :: fs) = v
    unfold wrote1 VmState.setReg
    simp only [VmState.mk.injEq, and_true, true_and]
    refine ⟨?_, by simp only [List.length_cons]; omega, by rw [sub_ofInt_succ, List.length_cons (a := f)]⟩
    simp only [Array.set!_eq_setIfInBounds, Array.setIfInBounds_setIfInBounds]

theorem cu_step {cu : Int64} (h : ¬ cu ≤ 0) : (cu - 1).toInt = cu.toInt - 1 ∧ 0 < cu.toInt := by
  rw [Int64.le_iff_toInt_le, Int64.toInt_zero] at h
  have hge : (1 : Int64) ≤ cu := Int64.le_iff_toInt_le.mpr (by rw [show (1 : Int64).toInt = 1 by decide]; omega)
  exact ⟨by rw [Int64.toInt_sub_of_le _ _ (by decide) hge, show (1 : Int64).toInt = 1 by decide], by omega⟩

/-- **A run of such words**: to its end, or as far as the units go. -/
theorem run_sets {p : PackedIrProg} (sys : SyscallHandler) {d : Reg} : ∀ (l : List (Token × (VmState → UInt64))),
    (∀ x ∈ l, Sets p d x.1 x.2) → ∀ (s : PackedIrState), s.coldMidBlock = false →
    ((l.length : Int) ≤ s.vm.cu.toInt → ∃ s', runToks p sys (l.map Prod.fst) s = .cont s' ∧ s'.vm = after d s.vm (l.map Prod.snd) ∧
      s'.coldMidBlock = false) ∧
    (s.vm.cu.toInt < l.length → l ≠ [] → ∃ vm, runToks p sys (l.map Prod.fst) s = .halt .outOfCompute vm ∧
      vm.pc = s.vm.pc + s.vm.cu.toInt.toNat ∧ vm.cu = if s.vm.cu ≤ 0 then s.vm.cu else 0)
  | [], _ => fun s hc => ⟨fun _ => ⟨_, rfl, rfl, hc⟩, fun _ h => absurd rfl h⟩
  | x :: l, h => fun s hc => by
    by_cases hz : s.vm.cu ≤ 0
    · have hz' : s.vm.cu.toInt ≤ 0 := by rw [Int64.le_iff_toInt_le] at hz; exact hz
      refine ⟨fun hf => by rw [List.length_cons] at hf; omega, fun _ _ => ⟨s.vm, ?_, by omega, by rw [ite_eq_left hz]⟩⟩
      rw [List.map_cons, runToks]
      unfold stepToken; rw [ite_eq_left hz]
    · obtain ⟨s1, e1, e2, e3⟩ := h x List.mem_cons_self sys s hc hz
      obtain ⟨c1, c2⟩ := cu_step hz
      have ec : s1.vm.cu = s.vm.cu - 1 := by rw [e2]; rfl
      have ep : s1.vm.pc = s.vm.pc + 1 := by rw [e2]; rfl
      obtain ⟨i1, i2⟩ := run_sets sys l (fun y hy => h y (List.mem_cons_of_mem _ hy)) s1 e3
      rw [ec, c1] at i1 i2
      rw [List.map_cons, List.map_cons, runToks, e1]
      dsimp only
      refine ⟨fun hf => ?_, fun hlt _ => ?_⟩
      · rw [List.length_cons] at hf
        obtain ⟨s', r1, r2, r3⟩ := i1 (by omega)
        exact ⟨s', r1, by rw [r2, e2]; rfl, r3⟩
      · rw [List.length_cons] at hlt
        by_cases hl : l = []
        · subst hl; simp only [List.length_nil] at hlt; omega
        obtain ⟨vm, r1, r2, r3⟩ := i2 (by omega) hl
        refine ⟨vm, r1, by rw [r2, ep]; omega, ?_⟩
        rw [r3, ite_eq_right hz]
        split
        · rename_i h0
          rw [Int64.le_iff_toInt_le, c1, Int64.toInt_zero] at h0
          exact Int64.toInt_inj.mp (by rw [c1, Int64.toInt_zero]; omega)
        · rfl

/-! ## Macros of one register -/

/-- **A fixed-price macro that writes what its words write.** -/
theorem matches_fixed {p : PackedIrProg} (sys : SyscallHandler) {d : Reg} {l : List (Token × (VmState → UInt64))} (hne : l ≠ [])
    (hl : ∀ x ∈ l, Sets p d x.1 x.2) {s t next : PackedIrState} (h : SameVm s t) (hpc : t.vm.pc < p.numSlots)
    (hg : ¬ t.vm.cu ≤ 0 → stepPackedIr p sys t = stepMacroFixed { t with coldMidBlock := false } l.length next)
    (hn : next.vm = { t.vm.setReg d (final d t.vm (l.map Prod.snd)) with cu := t.vm.cu - Int64.ofInt (l.length : Int), pc := t.vm.pc + l.length })
    (hc : next.coldMidBlock = false) : Matches p sys l.length t (runToks p sys (l.map Prod.fst) s) := by
  obtain ⟨h1, h2, h3⟩ := h
  have hpos : 1 ≤ l.length := List.length_pos_iff.mpr hne
  have hmax : Nat.max 1 l.length = l.length := Nat.max_eq_right hpos
  obtain ⟨r1, r2⟩ := run_sets sys l hl s h2
  rw [h1] at r1 r2
  by_cases hf : (l.length : Int) ≤ t.vm.cu.toInt
  · obtain ⟨s', e1, e2, e3⟩ := r1 hf
    rw [e1]
    have hz : ¬ t.vm.cu ≤ 0 := by rw [Int64.le_iff_toInt_le]; show ¬ t.vm.cu.toInt ≤ 0; omega
    have ev : s'.vm = next.vm := by
      rw [e2, after_eq _ _ (by simpa using hne), hn]; simp only [List.length_map]
    refine ⟨next, ?_, ⟨ev, e3, hc⟩, by rw [ev, hn]⟩
    unfold Took
    rw [hg hz]
    exact X64OpSim.stepMacroFixed_funded _ _ hpos _ hf
  · obtain ⟨vm, e1, e2, e3⟩ := r2 (by omega) hne
    rw [e1]
    by_cases hz : t.vm.cu ≤ 0
    · rw [ite_eq_left hz] at e3
      have hz' : t.vm.cu.toInt ≤ 0 := by rw [Int64.le_iff_toInt_le] at hz; exact hz
      exact ⟨t.vm, .now (stepPackedIr_cu_le_zero p sys t hz), by rw [e2]; omega, e3.symm, fun h => by cases h⟩
    · rw [ite_eq_right hz] at e3
      have hst := hg hz
      unfold stepMacroFixed stepMacroCond at hst
      dsimp only at hst
      rw [hmax, ite_eq_left (by omega)] at hst
      refine ⟨{ t.vm with cu := 0, pc := t.vm.pc + t.vm.cu.toInt.toNat }, ?_, e2.symm, e3.symm, fun h => by cases h⟩
      split at hst
      · exact .now hst
      · exact .span _ _ hst

/-! ## The check -/

/-- The instruction whose immediate is a shift by `64 - a`. -/
abbrev up (a : UInt32) : Int32 := Int32.ofUInt32 (64 - a)

/-- Slot `q` is this instruction. -/
def isImm (p : PackedIrProg) (q : Nat) (op : AluOp) (d : Reg) (imm : Int32) : Bool :=
  match p.getSlot q with
  | .alu64Imm op' d' imm' => decide (op' = op) && (decide (d' = d) && decide (imm' = imm))
  | _ => false

theorem isImm_sound {p : PackedIrProg} {q : Nat} {op : AluOp} {d : Reg} {imm : Int32} (h : isImm p q op d imm = true) :
    p.getSlot q = .alu64Imm op d imm := by
  unfold isImm at h
  split at h
  · rename_i e
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h; exact e
  · cases h

/-- The fixed-price macros of one register whose tail slots are intact, with the instructions they are. -/
def macroInsns (p : PackedIrProg) (pc : Nat) : List Insn :=
  match p.getSlot pc with
  | .macroOp .leaImm64 2 2 2 d s _ _ a _ => if isImm p (pc + 1) .add d (Int32.ofUInt32 a) then [.alu64Reg .mov d s, .alu64Imm .add d (Int32.ofUInt32 a)] else []
  | .macroOp .zextShift64 2 2 2 d s _ _ a _ =>
    if d == s && isImm p (pc + 1) .rsh d (up a) then [.alu64Imm .lsh d (up a), .alu64Imm .rsh d (up a)] else []
  | .macroOp .zextShift64 3 3 3 d s _ _ a _ =>
    if isImm p (pc + 1) .lsh d (up a) && isImm p (pc + 2) .rsh d (up a) then
      [.alu64Reg .mov d s, .alu64Imm .lsh d (up a), .alu64Imm .rsh d (up a)] else []
  | .macroOp .sextShift64 2 2 2 d s _ _ a _ =>
    if (a == 8 || a == 16 || a == 32) && (d == s && isImm p (pc + 1) .arsh d (up a)) then
      [.alu64Imm .lsh d (up a), .alu64Imm .arsh d (up a)] else []
  | .macroOp .sextShift64 3 3 3 d s _ _ a _ =>
    if (a == 8 || a == 16 || a == 32) && (isImm p (pc + 1) .lsh d (up a) && isImm p (pc + 2) .arsh d (up a)) then
      [.alu64Reg .mov d s, .alu64Imm .lsh d (up a), .alu64Imm .arsh d (up a)] else []
  | .macroOp .ubfx64 3 3 3 d s _ _ a w =>
    if decide (a.toNat < 64) && (decide (w.toNat < 32) && (isImm p (pc + 1) .rsh d (Int32.ofUInt32 a) &&
        isImm p (pc + 2) .and d (Int32.ofUInt32 ((1 <<< w) - 1)))) then
      [.alu64Reg .mov d s, .alu64Imm .rsh d (Int32.ofUInt32 a), .alu64Imm .and d (Int32.ofUInt32 ((1 <<< w) - 1))] else []
  | .macroOp .ubfx64 2 2 2 d s _ _ a w =>
    if d == s && (decide (a.toNat < 64) && (decide (w.toNat < 32) && isImm p (pc + 1) .and d (Int32.ofUInt32 ((1 <<< w) - 1)))) then
      [.alu64Imm .rsh d (Int32.ofUInt32 a), .alu64Imm .and d (Int32.ofUInt32 ((1 <<< w) - 1))] else []
  | .macroOp .constUdiv64 1 1 1 d _ _ _ a b =>
    if (a &&& 2 != 0) == p.version.enablePqr && b != 0 then [.alu64Imm (if a &&& 1 == 1 then .mod else .div) d (Int32.ofUInt32 b)] else []
  | .macroOp .constUdiv32 1 1 1 d _ _ _ a b => if b != 0 then [.alu32Imm (if a &&& 1 == 1 then .mod else .div) d (Int32.ofUInt32 b)] else []
  | _ => []

theorem step_macro {p : PackedIrProg} (sys : SyscallHandler) {t : PackedIrState} {k : MacroKind} {sp ct ca r0 r1 r2 r3 : UInt8} {a0 a1 : UInt32}
    (hs : p.getSlot t.vm.pc = .macroOp k sp ct ca r0 r1 r2 r3 a0 a1) (lt : t.vm.pc < p.numSlots) (hc : t.coldMidBlock = false) (hz : ¬ t.vm.cu ≤ 0) :
    stepPackedIr p sys t = stepMacroOp p { t with coldMidBlock := false } k sp ct ca r0 r1 r2 r3 a0 a1 := by
  rw [packed_step p sys hc hz lt, hs]
  have e : ({ t with coldMidBlock := false } : PackedIrState) = t := by rw [← hc]
  rw [e]; rfl

theorem shift_amount {a : UInt32} (h : a = 8 ∨ a = 16 ∨ a = 32) : sext32To64 (up a) &&& 63 = 64 - a.toUInt64 ∧ sext32To64 (up a) = 64 - a.toUInt64 := by
  rcases h with rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

/-- The zero extension of `zextShift64`. -/
def zextOf (a : UInt32) (x : UInt64) : UInt64 := match a with | 8 => x &&& 0xFF | 16 => x &&& 0xFFFF | _ => zext32 x

theorem or3 {a : UInt32} (h : (a = 8 ∨ a = 16) ∨ a = 32) : a = 8 ∨ a = 16 ∨ a = 32 := or_assoc.mp h

theorem zext_val {a : UInt32} (h : a = 8 ∨ a = 16 ∨ a = 32) (x : UInt64) :
    (x <<< (sext32To64 (up a) &&& 63)) >>> (sext32To64 (up a) &&& 63) = zextOf a x := by
  rcases h with rfl | rfl | rfl
  · exact sbpf_zext8_eq_shl56_shr56 x
  · exact sbpf_zext16_eq_shl48_shr48 x
  · refine (sbpf_zext32_eq_shl32_shr32 x).trans ?_
    apply UInt64.eq_of_toBitVec_eq
    change _ = (zext32 x).toBitVec
    rw [zext32_toBitVec, uint32_toUInt64_toBitVec, uint64_toUInt32_toBitVec]

theorem sext_val {a : UInt32} (h : a = 8 ∨ a = 16 ∨ a = 32) (x : UInt64) :
    arsh64 (x <<< (sext32To64 (up a) &&& 63)) (sext32To64 (up a)) = arsh64 (x <<< UInt64.ofNat (64 - a.toNat)) (UInt64.ofNat (64 - a.toNat)) := by
  rcases h with rfl | rfl | rfl <;> rfl

theorem ubfx_val {a w : UInt32} (ha : a.toNat < 64) (hw : w.toNat < 32) (x : UInt64) :
    (x >>> (sext32To64 (Int32.ofUInt32 a) &&& 63)) &&& sext32To64 (Int32.ofUInt32 ((1 <<< w) - 1)) = evalUbfx64 x a.toNat w.toNat := by
  have h1 : ∀ k : Fin 64, sext32To64 (Int32.ofUInt32 k.val.toUInt32) &&& 63 = UInt64.ofNat k.val := by decide
  have h2 : ∀ k : Fin 32, sext32To64 (Int32.ofUInt32 ((1 <<< k.val.toUInt32) - 1)) = (1 <<< UInt64.ofNat k.val) - 1 := by decide
  have e1 := h1 ⟨a.toNat, ha⟩
  have e2 := h2 ⟨w.toNat, hw⟩
  have r : ∀ x : UInt32, x.toNat.toUInt32 = x := fun x => by simp
  simp only [r] at e1 e2
  rw [e1, e2]; rfl

theorem flag_bit (a : UInt32) : (((a >>> 1) &&& 1) == 1) = ((a &&& 2) != 0) := by
  have h : ∀ x : BitVec 32, (((x >>> 1) &&& 1) == 1) = ((x &&& 2) != 0) := by
    intro x
    rw [Bool.eq_iff_iff]
    simp only [beq_iff_eq, bne_iff_ne, ne_eq]
    have e1 : (x >>> 1) &&& 1 = 1 ↔ x.getLsbD 1 = true := by
      constructor
      · intro h; have := congrArg (fun y => y.getLsbD 0) h; simpa using this
      · intro h; apply BitVec.eq_of_getLsbD_eq; intro i hi
        rcases Nat.eq_zero_or_pos i with rfl | h0
        · simpa using h
        · simp [show i ≠ 0 by omega, BitVec.getLsbD_one]
    have e2 : x &&& 2 = 0 ↔ x.getLsbD 1 = false := by
      constructor
      · intro h; have := congrArg (fun y => y.getLsbD 1) h; simpa using this
      · intro h; apply BitVec.eq_of_getLsbD_eq; intro i hi
        by_cases h1 : i = 1
        · subst h1
          rw [BitVec.getLsbD_and, h]; simp
        · have : (2#32).getLsbD i = false := by
            rw [show (2#32) = BitVec.twoPow 32 1 from rfl, BitVec.getLsbD_twoPow]; simp; omega
          simp [this]
    rw [e1, e2]; simp
  exact (h a.toBitVec : _)

theorem zext_imm (b : UInt32) : zext32 (sext32To64 (Int32.ofUInt32 b)) = b.toUInt64 := by
  apply UInt64.eq_of_toBitVec_eq
  rw [zext32_toBitVec, sext32To64_toBitVec, uint32_toUInt64_toBitVec]
  congr 1
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_signExtend]
  simp [hi, show i < 64 by omega]
  rfl

theorem zext_imm_ne {b : UInt32} (h : b ≠ 0) : b.toUInt64 ≠ 0 ∧ sext32To64 (Int32.ofUInt32 b) ≠ 0 := by
  constructor <;> intro e
  · exact h (by have := congrArg UInt64.toUInt32 e; simpa using this)
  · have := zext_imm b; rw [e, show zext32 0 = 0 by decide] at this
    exact h (by have := congrArg UInt64.toUInt32 this; simpa using this.symm)

/-- The words of such a macro, when its instructions have words. -/
def fixedToks (p : PackedIrProg) (pc : Nat) : Option (List Token) :=
  if (macroInsns p pc).isEmpty then none else (macroInsns p pc).mapM (encodeColdInsn p.version)

section Kinds
variable {p : PackedIrProg} {pc : Nat} {d s r2 r3 : UInt8} {a a1 : UInt32}

theorem tail_word {i : Insn} {tok : Token} {k : Nat} (hw : PackedIrWf p) (hs : p.getSlot k = IrOpView.ofInsn i)
    (ha : ∃ op d imm, i = .alu64Imm op d imm) (he : encodeColdInsn p.version i = some tok) :
    k < p.numSlots ∧ decodeColdIrSlot p k false = .ok (1, some tok) := by
  obtain ⟨op, d, imm, rfl⟩ := ha
  have lt : k < p.numSlots := by
    refine Classical.byContradiction fun hn => ?_
    rw [slot_beyond hw (Nat.le_of_not_lt hn)] at hs; cases hs
  refine ⟨lt, ?_⟩
  unfold decodeColdIrSlot
  rw [ite_eq_right (by omega), hs]
  show Except.ok (1, encodeColdInsn p.version (.alu64Imm op d imm)) = _
  rw [he]

macro "head_dec" hs:ident lt:ident hn:term : tactic => `(tactic| (
  unfold decodeColdIrSlot
  rw [ite_eq_right (Nat.not_le.mpr $lt), $hs:ident]
  exact (ite_eq_left (by
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨by decide, by decide⟩, $hn⟩))))

theorem dec_lea (hs : p.getSlot pc = .macroOp .leaImm64 2 2 2 d s r2 r3 a a1) (lt : pc < p.numSlots) (hn : pc + 2 ≤ p.numSlots) :
    decodeColdIrSlot p pc false = .ok (1, encodeColdInsn p.version (.alu64Reg .mov d s)) := by head_dec hs lt hn
theorem dec_zext2 (hs : p.getSlot pc = .macroOp .zextShift64 2 2 2 d s r2 r3 a a1) (lt : pc < p.numSlots) (hn : pc + 2 ≤ p.numSlots) :
    decodeColdIrSlot p pc false = .ok (1, encodeColdInsn p.version (.alu64Imm .lsh d (up a))) := by head_dec hs lt hn
theorem dec_zext3 (hs : p.getSlot pc = .macroOp .zextShift64 3 3 3 d s r2 r3 a a1) (lt : pc < p.numSlots) (hn : pc + 3 ≤ p.numSlots) :
    decodeColdIrSlot p pc false = .ok (1, encodeColdInsn p.version (.alu64Reg .mov d s)) := by head_dec hs lt hn
theorem dec_sext2 (hs : p.getSlot pc = .macroOp .sextShift64 2 2 2 d s r2 r3 a a1) (lt : pc < p.numSlots) (hn : pc + 2 ≤ p.numSlots) :
    decodeColdIrSlot p pc false = .ok (1, encodeColdInsn p.version (.alu64Imm .lsh d (up a))) := by head_dec hs lt hn
theorem dec_sext3 (hs : p.getSlot pc = .macroOp .sextShift64 3 3 3 d s r2 r3 a a1) (lt : pc < p.numSlots) (hn : pc + 3 ≤ p.numSlots) :
    decodeColdIrSlot p pc false = .ok (1, encodeColdInsn p.version (.alu64Reg .mov d s)) := by head_dec hs lt hn
theorem dec_ubfx (hs : p.getSlot pc = .macroOp .ubfx64 3 3 3 d s r2 r3 a a1) (lt : pc < p.numSlots) (hn : pc + 3 ≤ p.numSlots) :
    decodeColdIrSlot p pc false = .ok (1, encodeColdInsn p.version (.alu64Reg .mov d s)) := by head_dec hs lt hn
theorem dec_ubfx2 (hs : p.getSlot pc = .macroOp .ubfx64 2 2 2 d s r2 r3 a a1) (lt : pc < p.numSlots) (hn : pc + 2 ≤ p.numSlots) :
    decodeColdIrSlot p pc false = .ok (1, encodeColdInsn p.version (.alu64Imm .rsh d (Int32.ofUInt32 a))) := by head_dec hs lt hn
theorem dec_udiv (hs : p.getSlot pc = .macroOp .constUdiv64 1 1 1 d s r2 r3 a a1) (lt : pc < p.numSlots)
    (hv : ((a &&& 2) != 0) = p.version.enablePqr) :
    decodeColdIrSlot p pc false = .ok (1, encodeColdInsn p.version (.alu64Imm (if a &&& 1 == 1 then .mod else .div) d (Int32.ofUInt32 a1))) := by
  unfold decodeColdIrSlot
  rw [ite_eq_right (Nat.not_le.mpr lt), hs]
  refine (ite_eq_left (by simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨⟨by decide, by decide⟩, lt⟩)).trans ?_
  show (match (if ((a &&& 2) != 0) == p.version.enablePqr then
      some (Insn.alu64Imm (if a &&& 1 == 1 then .mod else .div) d (Int32.ofUInt32 a1)) else none) with
    | some insn => Except.ok (1, encodeColdInsn p.version insn)
    | none => .ok (1, none)) = _
  rw [hv, beq_self_eq_true, ite_eq_left rfl]
theorem dec_udiv32 (hs : p.getSlot pc = .macroOp .constUdiv32 1 1 1 d s r2 r3 a a1) (lt : pc < p.numSlots) :
    decodeColdIrSlot p pc false = .ok (1, encodeColdInsn p.version (.alu32Imm (if a &&& 1 == 1 then .mod else .div) d (Int32.ofUInt32 a1))) := by
  unfold decodeColdIrSlot
  rw [ite_eq_right (Nat.not_le.mpr lt), hs]
  exact ite_eq_left (by simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨⟨by decide, by decide⟩, lt⟩)

theorem sets_moves {l : List (Token × (VmState → UInt64))} (sets : ∀ x ∈ l, Sets p d x.1 x.2) : ∀ t ∈ l.map Prod.fst,
    ∀ (sys : SyscallHandler) (s : PackedIrState), s.coldMidBlock = false → Moved s.vm.pc 1 s (stepToken p sys t s false) := by
  intro t ht sys s hc
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ht
  by_cases hz : s.vm.cu ≤ 0
  · unfold stepToken; rw [ite_eq_left hz]; exact moved_halt
  · obtain ⟨s', e, ev, -⟩ := sets x hx sys s hc hz
    rw [e]; exact moved_cont hz (by rw [ev]; rfl) (by rw [ev]; rfl)

/-- The shape every fixed macro has. -/
theorem MacroAt.of {d : Reg} (l : List (Token × (VmState → UInt64))) (hne : l ≠ []) (hd : d.toNat < 11) (lt : pc < p.numSlots)
    (words : WordsAt p pc (l.map Prod.fst)) (valid : ∀ t ∈ l.map Prod.fst, ColdTok p.version t)
    (shape : (p.getSlot pc).slotStride = l.length ∧ (p.getSlot pc).maxCu = l.length) (sets : ∀ x ∈ l, Sets p d x.1 x.2)
    (guest : ∀ (sys : SyscallHandler) {t : PackedIrState}, t.vm.pc = pc → t.coldMidBlock = false → d.toNat < t.vm.regs.size → ¬ t.vm.cu ≤ 0 →
      ∃ v, v = final d t.vm (l.map Prod.snd) ∧ stepPackedIr p sys t = stepMacroFixed { t with coldMidBlock := false } l.length
        (PackedIrState.setReg { t with vm := { t.vm with cu := t.vm.cu - Int64.ofInt (l.length : Int) }, coldMidBlock := false } d v (t.vm.pc + l.length))) :
    MacroAt p pc (l.map Prod.fst) := by
  refine ⟨by rw [List.length_map]; exact List.length_pos_iff.mpr hne, words, valid, sets_moves sets, by rw [List.length_map]; exact shape.1,
    by rw [List.length_map]; exact shape.2, fun sys {s t} h hpc hsz _ => ?_⟩
  rw [List.length_map]
  have hc := h.2.2
  refine matches_fixed sys hne sets 
    (next := PackedIrState.setReg { t with vm := { t.vm with cu := t.vm.cu - Int64.ofInt (l.length : Int) }, coldMidBlock := false } d (final d t.vm (l.map Prod.snd)) (t.vm.pc + l.length)) h (by rw [hpc]; exact lt) (fun hz => ?_) rfl rfl
  obtain ⟨v, rfl, e⟩ := guest sys hpc hc (by omega) hz
  exact e

theorem toks2 {ver : Version} {i j : Insn} {toks : List Token} (h : [i, j].mapM (encodeColdInsn ver) = some toks) :
    ∃ a b, toks = [a, b] ∧ encodeColdInsn ver i = some a ∧ encodeColdInsn ver j = some b := by
  cases h1 : encodeColdInsn ver i <;> cases h2 : encodeColdInsn ver j <;> simp [List.mapM_cons, h1, h2] at h
  exact ⟨_, _, h.symm, rfl, rfl⟩

theorem toks3 {ver : Version} {i j k : Insn} {toks : List Token} (h : [i, j, k].mapM (encodeColdInsn ver) = some toks) :
    ∃ a b c, toks = [a, b, c] ∧ encodeColdInsn ver i = some a ∧ encodeColdInsn ver j = some b ∧ encodeColdInsn ver k = some c := by
  cases h1 : encodeColdInsn ver i <;> cases h2 : encodeColdInsn ver j <;> cases h3 : encodeColdInsn ver k <;> simp [List.mapM_cons, h1, h2, h3] at h
  exact ⟨_, _, _, h.symm, rfl, rfl, rfl⟩

theorem toks1 {ver : Version} {i : Insn} {toks : List Token} (h : [i].mapM (encodeColdInsn ver) = some toks) :
    ∃ a, toks = [a] ∧ encodeColdInsn ver i = some a := by
  cases h1 : encodeColdInsn ver i <;> simp [List.mapM_cons, h1] at h
  exact ⟨_, h.symm, rfl⟩

theorem operands {n : Nat} {v : Version} {k : MacroKind} {sp ct ca : UInt8} (hk : k = .leaImm64 ∨ k = .zextShift64 ∨ k = .sextShift64 ∨ k = .ubfx64)
    (h : (IrOpView.macroOp k sp ct ca d s r2 r3 a a1).operandOk v n pc = true) : d.toNat < 11 ∧ s.toNat < 11 ∧ (k = .zextShift64 → a = 8 ∨ a = 16 ∨ a = 32) := by
  rcases hk with rfl | rfl | rfl | rfl <;>
    simp only [IrOpView.operandOk, macroOperandOk, wregOk, rregOk, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  · exact ⟨by omega, by omega, fun h => by cases h⟩
  · refine ⟨by omega, by omega, fun _ => ?_⟩
    rcases h.1.1.2 with (h | h) | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr h)
  · exact ⟨by omega, by omega, fun h => by cases h⟩
  · exact ⟨by omega, by omega, fun h => by cases h⟩

/-- **The check is sound.** -/
theorem fixed_sound (hw : PackedIrWf p) (hop : OperandWf p) (lt : pc < p.numSlots) {toks : List Token} (h : fixedToks p pc = some toks) :
    MacroAt p pc toks := by
  have ho := hop pc lt
  unfold fixedToks at h
  generalize hl : macroInsns p pc = l at h
  unfold macroInsns at hl
  have no : ∀ {P : Prop}, [] = l → P := fun e => by subst e; cases h
  split at hl <;> try exact no hl
  · -- `lea`
    rename_i d s r2 r3 a a1 hs
    split at hl
    case isFalse => exact no hl
    rename_i h1
    subst hl
    replace h := (ite_eq_right (by simp)).symm.trans h
    replace h1 := isImm_sound h1
    rw [hs] at ho
    obtain ⟨hd, hr, -⟩ := operands (.inl rfl) ho
    obtain ⟨t1, t2, rfl, e1, e2⟩ := toks2 h
    obtain ⟨l1, w1⟩ := tail_word hw h1 ⟨_, _, _, rfl⟩ e2
    refine MacroAt.of (d := d) [(t1, fun vm => vm.getReg s), (t2, fun vm => vm.getReg d + sext32To64 (Int32.ofUInt32 a))] (by simp) hd lt
      ⟨lt, by rw [dec_lea hs lt l1, e1], l1, w1, trivial⟩ ?_ ?_ ?_ ?_
    · intro t ht; simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      · exact .insn (i := .alu64Reg .mov d s) ⟨hd, hr⟩ e1
      · exact .insn (i := .alu64Imm .add d _) hd e2
    · rw [hs]; exact ⟨rfl, rfl⟩
    · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact sets_mov hd hr e1
      · exact sets_imm (f := fun x => x + sext32To64 (Int32.ofUInt32 a)) hd e2 fun _ => rfl
    · intro sys t hpc hc hsz hz
      subst hpc
      refine ⟨t.vm.getReg s + sext32To64 (Int32.ofUInt32 a), ?_, step_macro sys hs lt hc hz⟩
      simp only [List.map_cons, List.map_nil, final]
      rw [wrote1_get _ hsz]
  · -- `zext`, in place
    rename_i d s r2 r3 a a1 hs
    split at hl
    case isFalse => exact no hl
    rename_i h1
    subst hl
    replace h := (ite_eq_right (by simp)).symm.trans h
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h1
    obtain ⟨rfl, h1⟩ := h1
    replace h1 := isImm_sound h1
    rw [hs] at ho
    obtain ⟨hd, -, hz⟩ := operands (.inr (.inl rfl)) ho
    have ha := hz rfl
    obtain ⟨t1, t2, rfl, e1, e2⟩ := toks2 h
    obtain ⟨l1, w1⟩ := tail_word hw h1 ⟨_, _, _, rfl⟩ e2
    refine MacroAt.of (d := d) [(t1, fun vm => vm.getReg d <<< (sext32To64 (up a) &&& 63)), (t2, fun vm => vm.getReg d >>> (sext32To64 (up a) &&& 63))] (by simp) hd lt
      ⟨lt, by rw [dec_zext2 hs lt l1, e1], l1, w1, trivial⟩ ?_ ?_ ?_ ?_
    · intro t ht; simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      · exact .insn (i := .alu64Imm .lsh d _) hd e1
      · exact .insn (i := .alu64Imm .rsh d _) hd e2
    · rw [hs]; exact ⟨rfl, rfl⟩
    · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact sets_imm (f := fun x => x <<< (sext32To64 (up a) &&& 63)) hd e1 fun _ => rfl
      · exact sets_imm (f := fun x => x >>> (sext32To64 (up a) &&& 63)) hd e2 fun _ => rfl
    · intro sys t hpc hc hsz hz
      subst hpc
      refine ⟨_, ?_, step_macro sys hs lt hc hz⟩
      simp only [List.map_cons, List.map_nil, final]
      rw [wrote1_get _ hsz]
      exact (zext_val ha _).symm
  · -- `zext` of another register
    rename_i d s r2 r3 a a1 hs
    split at hl
    case isFalse => exact no hl
    rename_i h1
    subst hl
    replace h := (ite_eq_right (by simp)).symm.trans h
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h1
    obtain ⟨h1, h2⟩ := h1
    replace h1 := isImm_sound h1
    replace h2 := isImm_sound h2
    rw [hs] at ho
    obtain ⟨hd, hr, hz⟩ := operands (.inr (.inl rfl)) ho
    have ha := hz rfl
    obtain ⟨t1, t2, t3, rfl, e1, e2, e3⟩ := toks3 h
    obtain ⟨l1, w1⟩ := tail_word hw h1 ⟨_, _, _, rfl⟩ e2
    obtain ⟨l2, w2⟩ := tail_word hw h2 ⟨_, _, _, rfl⟩ e3
    refine MacroAt.of (d := d) [(t1, fun vm => vm.getReg s), (t2, fun vm => vm.getReg d <<< (sext32To64 (up a) &&& 63)), (t3, fun vm => vm.getReg d >>> (sext32To64 (up a) &&& 63))] (by simp) hd lt
      ⟨lt, by rw [dec_zext3 hs lt l2, e1], l1, w1, l2, w2, trivial⟩ ?_ ?_ ?_ ?_
    · intro t ht; simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      · exact .insn (i := .alu64Reg .mov d s) ⟨hd, hr⟩ e1
      · exact .insn (i := .alu64Imm .lsh d _) hd e2
      · exact .insn (i := .alu64Imm .rsh d _) hd e3
    · rw [hs]; exact ⟨rfl, rfl⟩
    · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact sets_mov hd hr e1
      · exact sets_imm (f := fun x => x <<< (sext32To64 (up a) &&& 63)) hd e2 fun _ => rfl
      · exact sets_imm (f := fun x => x >>> (sext32To64 (up a) &&& 63)) hd e3 fun _ => rfl
    · intro sys t hpc hc hsz hz
      subst hpc
      refine ⟨_, ?_, step_macro sys hs lt hc hz⟩
      simp only [List.map_cons, List.map_nil, final]
      rw [wrote1_get _ (by show _ < (wrote1 _ _ _).regs.size; simpa [wrote1, VmState.setReg] using hsz), wrote1_get _ hsz]
      exact (zext_val ha _).symm
  · -- `sext`, in place
    rename_i d s r2 r3 a a1 hs
    split at hl
    case isFalse => exact no hl
    rename_i h1
    subst hl
    replace h := (ite_eq_right (by simp)).symm.trans h
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h1
    obtain ⟨ha, rfl, h1⟩ := h1
    replace h1 := isImm_sound h1
    rw [hs] at ho
    obtain ⟨hd, -, hz⟩ := operands (.inr (.inr <| .inl rfl)) ho
    replace ha : a = 8 ∨ a = 16 ∨ a = 32 := by exact or3 ha
    obtain ⟨t1, t2, rfl, e1, e2⟩ := toks2 h
    obtain ⟨l1, w1⟩ := tail_word hw h1 ⟨_, _, _, rfl⟩ e2
    refine MacroAt.of (d := d) [(t1, fun vm => vm.getReg d <<< (sext32To64 (up a) &&& 63)), (t2, fun vm => arsh64 (vm.getReg d) (sext32To64 (up a)))] (by simp) hd lt
      ⟨lt, by rw [dec_sext2 hs lt l1, e1], l1, w1, trivial⟩ ?_ ?_ ?_ ?_
    · intro t ht; simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      · exact .insn (i := .alu64Imm .lsh d _) hd e1
      · exact .insn (i := .alu64Imm .arsh d _) hd e2
    · rw [hs]; exact ⟨rfl, rfl⟩
    · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact sets_imm (f := fun x => x <<< (sext32To64 (up a) &&& 63)) hd e1 fun _ => rfl
      · exact sets_imm (f := fun x => arsh64 x (sext32To64 (up a))) hd e2 fun _ => rfl
    · intro sys t hpc hc hsz hz
      subst hpc
      refine ⟨_, ?_, step_macro sys hs lt hc hz⟩
      simp only [List.map_cons, List.map_nil, final]
      rw [wrote1_get _ hsz]
      exact (sext_val ha _).symm
  · -- `sext` of another register
    rename_i d s r2 r3 a a1 hs
    split at hl
    case isFalse => exact no hl
    rename_i h1
    subst hl
    replace h := (ite_eq_right (by simp)).symm.trans h
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h1
    obtain ⟨ha, h1, h2⟩ := h1
    replace h1 := isImm_sound h1
    replace h2 := isImm_sound h2
    rw [hs] at ho
    obtain ⟨hd, hr, hz⟩ := operands (.inr (.inr (.inl rfl))) ho
    replace ha : a = 8 ∨ a = 16 ∨ a = 32 := by exact or3 ha
    obtain ⟨t1, t2, t3, rfl, e1, e2, e3⟩ := toks3 h
    obtain ⟨l1, w1⟩ := tail_word hw h1 ⟨_, _, _, rfl⟩ e2
    obtain ⟨l2, w2⟩ := tail_word hw h2 ⟨_, _, _, rfl⟩ e3
    refine MacroAt.of (d := d) [(t1, fun vm => vm.getReg s), (t2, fun vm => vm.getReg d <<< (sext32To64 (up a) &&& 63)), (t3, fun vm => arsh64 (vm.getReg d) (sext32To64 (up a)))] (by simp) hd lt
      ⟨lt, by rw [dec_sext3 hs lt l2, e1], l1, w1, l2, w2, trivial⟩ ?_ ?_ ?_ ?_
    · intro t ht; simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      · exact .insn (i := .alu64Reg .mov d s) ⟨hd, hr⟩ e1
      · exact .insn (i := .alu64Imm .lsh d _) hd e2
      · exact .insn (i := .alu64Imm .arsh d _) hd e3
    · rw [hs]; exact ⟨rfl, rfl⟩
    · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact sets_mov hd hr e1
      · exact sets_imm (f := fun x => x <<< (sext32To64 (up a) &&& 63)) hd e2 fun _ => rfl
      · exact sets_imm (f := fun x => arsh64 x (sext32To64 (up a))) hd e3 fun _ => rfl
    · intro sys t hpc hc hsz hz
      subst hpc
      refine ⟨_, ?_, step_macro sys hs lt hc hz⟩
      simp only [List.map_cons, List.map_nil, final]
      rw [wrote1_get _ (by show _ < (wrote1 _ _ _).regs.size; simpa [wrote1, VmState.setReg] using hsz), wrote1_get _ hsz]
      exact (sext_val ha _).symm
  · -- `ubfx` of another register
    rename_i d s r2 r3 a w hs
    split at hl
    case isFalse => exact no hl
    rename_i h1
    subst hl
    replace h := (ite_eq_right (by simp)).symm.trans h
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h1
    obtain ⟨ha, hb, h1, h2⟩ := h1
    replace h1 := isImm_sound h1
    replace h2 := isImm_sound h2
    rw [hs] at ho
    obtain ⟨hd, hr, hz⟩ := operands (.inr (.inr (.inr rfl))) ho
    obtain ⟨t1, t2, t3, rfl, e1, e2, e3⟩ := toks3 h
    obtain ⟨l1, w1⟩ := tail_word hw h1 ⟨_, _, _, rfl⟩ e2
    obtain ⟨l2, w2⟩ := tail_word hw h2 ⟨_, _, _, rfl⟩ e3
    refine MacroAt.of (d := d) [(t1, fun vm => vm.getReg s), (t2, fun vm => vm.getReg d >>> (sext32To64 (Int32.ofUInt32 a) &&& 63)), (t3, fun vm => vm.getReg d &&& sext32To64 (Int32.ofUInt32 ((1 <<< w) - 1)))] (by simp) hd lt
      ⟨lt, by rw [dec_ubfx hs lt l2, e1], l1, w1, l2, w2, trivial⟩ ?_ ?_ ?_ ?_
    · intro t ht; simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      · exact .insn (i := .alu64Reg .mov d s) ⟨hd, hr⟩ e1
      · exact .insn (i := .alu64Imm .rsh d _) hd e2
      · exact .insn (i := .alu64Imm .and d _) hd e3
    · rw [hs]; exact ⟨rfl, rfl⟩
    · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact sets_mov hd hr e1
      · exact sets_imm (f := fun x => x >>> (sext32To64 (Int32.ofUInt32 a) &&& 63)) hd e2 fun _ => rfl
      · exact sets_imm (f := fun x => x &&& sext32To64 (Int32.ofUInt32 ((1 <<< w) - 1))) hd e3 fun _ => rfl
    · intro sys t hpc hc hsz hz
      subst hpc
      refine ⟨_, ?_, step_macro sys hs lt hc hz⟩
      simp only [List.map_cons, List.map_nil, final]
      rw [wrote1_get _ (by show _ < (wrote1 _ _ _).regs.size; simpa [wrote1, VmState.setReg] using hsz), wrote1_get _ hsz]
      exact (ubfx_val ha hb _).symm
  · -- `ubfx`, in place
    rename_i d s r2 r3 a w hs
    split at hl
    case isFalse => exact no hl
    rename_i h1
    subst hl
    replace h := (ite_eq_right (by simp)).symm.trans h
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h1
    obtain ⟨rfl, ha, hb, h1⟩ := h1
    replace h1 := isImm_sound h1
    rw [hs] at ho
    obtain ⟨hd, -, -⟩ := operands (.inr (.inr (.inr rfl))) ho
    obtain ⟨t1, t2, rfl, e1, e2⟩ := toks2 h
    obtain ⟨l1, w1⟩ := tail_word hw h1 ⟨_, _, _, rfl⟩ e2
    refine MacroAt.of (d := d) [(t1, fun vm => vm.getReg d >>> (sext32To64 (Int32.ofUInt32 a) &&& 63)), (t2, fun vm => vm.getReg d &&& sext32To64 (Int32.ofUInt32 ((1 <<< w) - 1)))] (by simp) hd lt
      ⟨lt, by rw [dec_ubfx2 hs lt l1, e1], l1, w1, trivial⟩ ?_ ?_ ?_ ?_
    · intro t ht; simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      · exact .insn (i := .alu64Imm .rsh d _) hd e1
      · exact .insn (i := .alu64Imm .and d _) hd e2
    · rw [hs]; exact ⟨rfl, rfl⟩
    · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact sets_imm (f := fun x => x >>> (sext32To64 (Int32.ofUInt32 a) &&& 63)) hd e1 fun _ => rfl
      · exact sets_imm (f := fun x => x &&& sext32To64 (Int32.ofUInt32 ((1 <<< w) - 1))) hd e2 fun _ => rfl
    · intro sys t hpc hc hsz hz
      subst hpc
      refine ⟨_, ?_, step_macro sys hs lt hc hz⟩
      simp only [List.map_cons, List.map_nil, final]
      rw [wrote1_get _ hsz]
      exact (ubfx_val ha hb _).symm
  · -- a constant quotient or remainder
    rename_i d r1 r2 r3 a b hs
    split at hl
    case isFalse => exact no hl
    rename_i h1
    subst hl
    replace h := (ite_eq_right (by simp)).symm.trans h
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at h1
    obtain ⟨h2, h3⟩ := h1
    rw [hs] at ho
    have hd : d.toNat < 11 := by
      simp only [IrOpView.operandOk, macroOperandOk, wregOk, Bool.and_eq_true, decide_eq_true_eq] at ho; omega
    obtain ⟨t1, rfl, e1⟩ := toks1 h
    let k : UInt64 := if ((a >>> 1) &&& 1) == 1 then b.toUInt64 else sext32To64 (Int32.ofUInt32 b)
    have hk : k ≠ 0 := by
      show (if _ then _ else _) ≠ _
      split
      · exact (zext_imm_ne h3).1
      · exact (zext_imm_ne h3).2
    refine MacroAt.of (d := d) [(t1, fun vm => if a &&& 1 == 1 then vm.getReg d % k else vm.getReg d / k)] (by simp) hd lt ⟨lt, by rw [dec_udiv hs lt h2, e1], trivial⟩ ?_ ?_ ?_ ?_
    · intro t ht; simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at ht
      subst ht; exact .insn (i := .alu64Imm _ d _) hd e1
    · rw [hs]; exact ⟨rfl, rfl⟩
    · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      subst hx
      refine sets_imm (f := fun x => if a &&& 1 == 1 then x % k else x / k) hd e1 fun x => ?_
      have ek : (if (true && p.version.enablePqr) = true then zext32 (sext32To64 (Int32.ofUInt32 b)) else sext32To64 (Int32.ofUInt32 b)) = k := by
        rw [Bool.true_and, ← h2, zext_imm, ← flag_bit]
      have ez : (k == 0) = false := beq_eq_false_iff_ne.mpr hk
      cases a &&& 1 == 1 <;> simp only [Bool.false_eq_true, ↓reduceIte, evalAlu64] <;> rw [ek, ez] <;> rfl
    · intro sys t hpc hc hsz hz
      subst hpc
      refine ⟨_, rfl, (step_macro sys hs lt hc hz).trans ?_⟩
      show (if (k == 0) = true then _ else stepMacroFixed _ 1 (PackedIrState.setReg _ d (if (a &&& 1 == 1) = true then t.vm.getReg d % k else t.vm.getReg d / k) _)) = _
      rw [ite_eq_right (by rw [beq_iff_eq]; exact hk)]; rfl
  · -- the same in 32 bits
    rename_i d r1 r2 r3 a b hs
    split at hl
    case isFalse => exact no hl
    rename_i h3
    subst hl
    replace h := (ite_eq_right (by simp)).symm.trans h
    rw [bne_iff_ne] at h3
    rw [hs] at ho
    have hd : d.toNat < 11 := by
      simp only [IrOpView.operandOk, macroOperandOk, wregOk, Bool.and_eq_true, decide_eq_true_eq] at ho; omega
    obtain ⟨t1, rfl, e1⟩ := toks1 h
    have eb : (sext32To64 (Int32.ofUInt32 b)).toUInt32 = b := X64OpSimAlu32.sext32_toUInt32 _
    have ez : (b == 0) = false := beq_eq_false_iff_ne.mpr h3
    refine MacroAt.of (d := d) [(t1, fun vm => (if a &&& 1 == 1 then (vm.getReg d).toUInt32 % b else (vm.getReg d).toUInt32 / b).toUInt64)] (by simp) hd lt ⟨lt, by rw [dec_udiv32 hs lt, e1], trivial⟩ ?_ ?_ ?_ ?_
    · intro t ht; simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at ht
      subst ht; exact .insn (i := .alu32Imm _ d _) hd e1
    · rw [hs]; exact ⟨rfl, rfl⟩
    · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      subst hx
      refine sets_imm32 (f := fun x => (if a &&& 1 == 1 then x.toUInt32 % b else x.toUInt32 / b).toUInt64) hd e1 fun x => ?_
      cases a &&& 1 == 1 <;> simp only [Bool.false_eq_true, ↓reduceIte, evalAlu32, eb, ez]
    · intro sys t hpc hc hsz hz
      subst hpc
      refine ⟨_, rfl, (step_macro sys hs lt hc hz).trans ?_⟩
      show (if (b == 0) = true then _ else stepMacroFixed _ 1 (PackedIrState.setReg _ d (UInt32.toUInt64 (if (a &&& 1 == 1) = true then _ else _)) _)) = _
      rw [ez]; rfl

/-! ## The paired load -/

/-- The two loads of a `winLoadPair64` in a program that caches no window. The first must not write the base of the second. -/
def pairInsns (p : PackedIrProg) (pc : Nat) : Option (Insn × Insn) :=
  match p.getSlot pc with
  | .macroOp .winLoadPair64 2 2 2 _ r1 r2 _ _ _ => match p.getSlot (pc + 1) with
    | .fastWinLoad _ .b8 t base off _ =>
      if t == r2 && (r1 != base && (decide ((Int16.ofInt (off.toInt - 8)).toInt = off.toInt - 8) && windowlessB p)) then
        some (.ldx .b8 r1 base (Int16.ofInt (off.toInt - 8)), .ldx .b8 r2 base off) else none
    | _ => none
  | _ => none

/-- Their words. -/
def pairToks (p : PackedIrProg) (pc : Nat) : Option (List Token) :=
  match pairInsns p pc with
  | some (i, j) => [i, j].mapM (encodeColdInsn p.version)
  | none => none

theorem slot_ne_lt (hw : PackedIrWf p) {k : Nat} (h : p.getSlot k ≠ .empty) : k < p.numSlots :=
  Classical.byContradiction fun hn => h (slot_beyond hw (Nat.le_of_not_lt hn))

/-- A load word, on a state with units. -/
theorem ldx_word (sys : SyscallHandler) {w : MemWidth} {d b : Reg} {off : Int16} {tok : Token} (hd : d.toNat < 11) (hb : b.toNat < 11)
    (he : encodeColdInsn p.version (.ldx w d b off) = some tok) {s : PackedIrState} (hc : s.coldMidBlock = false) (hz : ¬ s.vm.cu ≤ 0) :
    stepToken p sys tok s false = match s.vm.mem.loadWithCfg p.cfg w (s.vm.getReg b + sextInt64 off.toInt) with
      | none => .halt .accessViolation (loadFaultVm p.cfg { s.vm with cu := s.vm.cu - 1 } w (s.vm.getReg b + sextInt64 off.toInt))
      | some v => .cont (PackedIrState.setReg { s with vm := { s.vm with cu := s.vm.cu - 1 }, coldMidBlock := false } d v (s.vm.pc + 1)) := by
  have hr : FitsNibbles (.ldx w d b off) := RegsIn.fits (i := .ldx w d b off) ⟨hd, hb⟩ he
  rw [token_step p sys tok hc hz, decode_encodeColdInsn _ _ hr he]
  rfl

theorem cu_two (cu : Int64) : cu - 1 - 1 = cu - 2 := by
  apply Int64.toBitVec_inj.mp
  show cu.toBitVec - 1#64 - 1#64 = cu.toBitVec - 2#64
  bv_omega

/-- **A paired load is its two loads.** -/
theorem pair_sound (hw : PackedIrWf p) (hop : OperandWf p) (lt : pc < p.numSlots) {toks : List Token} (h : pairToks p pc = some toks) :
    MacroAt p pc toks := by
  have ho := hop pc lt
  unfold pairToks at h
  cases hl : pairInsns p pc with
  | none => rw [hl] at h; cases h
  | some ij =>
  obtain ⟨i, j⟩ := ij
  rw [hl] at h
  obtain ⟨t1, t2, rfl, e1, e2⟩ := toks2 h
  clear h
  unfold pairInsns at hl
  split at hl
  case h_2 => cases hl
  rename_i ws r1 r2 r3 a0 a1 hs
  split at hl
  case h_2 => cases hl
  rename_i ws' t base off dt ht
  split at hl
  case isFalse => cases hl
  rename_i hq
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, decide_eq_true_eq] at hq
  obtain ⟨rfl, hne, hoff, hwl⟩ := hq
  have hn := windowlessB_sound hw hwl
  simp only [Option.some.injEq, Prod.mk.injEq] at hl
  obtain ⟨rfl, rfl⟩ := hl
  have lt2 := slot_ne_lt hw (k := pc + 1) (by rw [ht]; simp)
  have ho2 := hop _ lt2
  rw [hs] at ho; rw [ht] at ho2
  have rg : r1.toNat < 11 ∧ t.toNat < 11 ∧ base.toNat < 11 := by
    simp only [IrOpView.operandOk, macroOperandOk, wregOk, rregOk, winSlotOk, Bool.and_eq_true, decide_eq_true_eq] at ho ho2
    omega
  obtain ⟨g1, g2, g3⟩ := rg
  have w1 : decodeColdIrSlot p pc false = .ok (1, some t1) := by
    unfold decodeColdIrSlot
    rw [ite_eq_right (Nat.not_le.mpr lt), hs]
    dsimp only
    have e0 : Int16.ofInt off.toInt = off := Int16.ofInt_toInt _
    have ec : ((Int16.ofInt (off.toInt - 8)).toInt == off.toInt - 8 && (Int16.ofInt off.toInt).toInt == off.toInt) = true := by
      simp only [Bool.and_eq_true, beq_iff_eq]; exact ⟨hoff, by rw [e0]⟩
    show (match p.getSlot (pc + 1) with
      | .fastWinLoad _ .b8 _ base off _ => if ((Int16.ofInt (off.toInt - 8)).toInt == off.toInt - 8 && (Int16.ofInt off.toInt).toInt == off.toInt) then
          (if false = true then _ else Except.ok (1, some (packColdWord (coldOpcLdx8 ||| coldFlagReg) r1 base (Int16.ofInt (off.toInt - 8)) 0, none))) else _
      | _ => _) = _
    rw [ht]
    dsimp only
    rw [ite_eq_left ec, ite_eq_right (by decide), ← e1]; rfl
  have w2 : decodeColdIrSlot p (pc + 1) false = .ok (1, some t2) := by
    unfold decodeColdIrSlot
    rw [ite_eq_right (Nat.not_le.mpr lt2), ht]
    dsimp only
    have e0 : Int16.ofInt off.toInt = off := Int16.ofInt_toInt _
    rw [e0, ite_eq_left (by simp), e2]; rfl
  have mv : ∀ {d b : Reg} {o : Int16} {tok : Token}, d.toNat < 11 → b.toNat < 11 → encodeColdInsn p.version (.ldx .b8 d b o) = some tok →
      ∀ (sys : SyscallHandler) (s : PackedIrState), s.coldMidBlock = false → Moved s.vm.pc 1 s (stepToken p sys tok s false) := fun hd hb he sys s hc => by
    by_cases hz : s.vm.cu ≤ 0
    · unfold stepToken; rw [ite_eq_left hz]; exact moved_halt
    · rw [ldx_word sys hd hb he hc hz]
      split
      · exact moved_halt
      · exact moved_cont hz rfl rfl
  refine ⟨by simp, ⟨lt, w1, lt2, w2, trivial⟩, fun t ht => ?_, fun t ht => ?_, by rw [hs]; rfl, by rw [hs]; rfl, fun sys {s t'} hsm hpc hsz hca => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · exact .insn (i := .ldx .b8 _ _ _) ⟨g1, g3⟩ e1
    · exact .insn (i := .ldx .b8 _ _ _) ⟨g2, g3⟩ e2
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · exact mv g1 g3 e1
    · exact mv g2 g3 e2
  · subst hpc
    obtain ⟨hv, hc1, hc2⟩ := hsm
    show Matches p sys 2 t' (runToks p sys [t1, t2] s)
    by_cases hz : t'.vm.cu ≤ 0
    · rw [runToks]; unfold stepToken; rw [hv, ite_eq_left hz]
      exact ⟨t'.vm, .now (stepPackedIr_cu_le_zero p sys t' hz), rfl, rfl, fun _ => rfl⟩
    · have hstep := (packed_step p sys hc2 hz lt).trans ((congrArg (fun op => stepOpView p sys op t' false) hs).trans (pair_plain (hca.getWin hn ws) ht sys))
      obtain ⟨cu1, cup⟩ := cu_step hz
      rw [runToks, ldx_word sys g1 g3 e1 hc1 (by rw [hv]; exact hz), hv, hoff]
      cases hl1 : t'.vm.mem.loadWithCfg p.cfg .b8 (t'.vm.getReg base + sextInt64 (off.toInt - 8)) with
      | none =>
        rw [hl1] at hstep
        exact ⟨_, .now hstep, rfl, rfl, fun h => by cases h⟩
      | some v1 =>
        rw [hl1] at hstep
        unfold pairOut at hstep
        dsimp only at hstep ⊢
        by_cases h2 : t'.vm.cu.toInt < 2
        · rw [ite_eq_left h2] at hstep
          have h0 : t'.vm.cu - 1 = 0 := Int64.toInt_inj.mp (by rw [cu1, Int64.toInt_zero]; omega)
          rw [runToks]; unfold stepToken
          rw [ite_eq_left (by show t'.vm.cu - 1 ≤ 0; rw [h0]; decide)]
          exact ⟨_, .now hstep, rfl, h0.symm, fun h => by cases h⟩
        · rw [ite_eq_right h2] at hstep
          have hz1 : ¬ t'.vm.cu - 1 ≤ 0 := by rw [Int64.le_iff_toInt_le, cu1]; show ¬ _ ≤ (0 : Int); omega
          have hb : (t'.vm.setReg r1 v1).getReg base = t'.vm.getReg base := vmState_getReg_setReg_ne _ _ _ _ (Ne.symm hne)
          rw [runToks, ldx_word sys g2 g3 e2 rfl (by exact hz1)]
          have hb' : VmState.getReg (PackedIrState.setReg { s with vm := { t'.vm with cu := t'.vm.cu - 1 }, coldMidBlock := false } r1 v1 (t'.vm.pc + 1)).vm base =
            t'.vm.getReg base := hb
          have hm' : (PackedIrState.setReg { s with vm := { t'.vm with cu := t'.vm.cu - 1 }, coldMidBlock := false } r1 v1 (t'.vm.pc + 1)).vm.mem = t'.vm.mem := rfl
          rw [hb', hm']
          cases hl2 : t'.vm.mem.loadWithCfg p.cfg .b8 (t'.vm.getReg base + sextInt64 off.toInt) with
          | none =>
            rw [hl2] at hstep; dsimp only at hstep
            unfold stepMacroFaultAt at hstep
            rw [ite_eq_right (by show ¬ t'.vm.cu.toInt < _; omega), ite_eq_right (by decide)] at hstep
            exact ⟨_, .span _ _ hstep, rfl, (cu_two _).symm, fun h => by cases h⟩
          | some v2 =>
            rw [hl2] at hstep; dsimp only at hstep
            refine ⟨_, .inr ⟨_, hstep, by decide⟩, ⟨?_, rfl, hc2⟩, rfl⟩
            simp only [PackedIrState.setReg, PackedIrState.setReg2, VmState.setReg, cu_two]

/-! ## The paired store -/

/-- The two stores of a `winStorePair64` in a program that caches no window. -/
def storePairInsns (p : PackedIrProg) (pc : Nat) : Option (Insn × Insn) :=
  match p.getSlot pc with
  | .macroOp .winStorePair64 2 2 2 _ r1 r2 _ _ _ => match p.getSlot (pc + 1) with
    | .fastWinStoreReg _ .b8 base t off _ =>
      if t == r2 && (decide ((Int16.ofInt (off.toInt - 8)).toInt = off.toInt - 8) && windowlessB p) then
        some (.stx .b8 base r1 (Int16.ofInt (off.toInt - 8)), .stx .b8 base r2 off) else none
    | _ => none
  | _ => none

/-- Their words. -/
def storePairToks (p : PackedIrProg) (pc : Nat) : Option (List Token) :=
  match storePairInsns p pc with
  | some (i, j) => [i, j].mapM (encodeColdInsn p.version)
  | none => none

/-- A store word, on a state with units. -/
theorem stx_word (sys : SyscallHandler) {w : MemWidth} {b r : Reg} {off : Int16} {tok : Token} (hb : b.toNat < 11) (hr : r.toNat < 11)
    (he : encodeColdInsn p.version (.stx w b r off) = some tok) {s : PackedIrState} (hc : s.coldMidBlock = false) (hz : ¬ s.vm.cu ≤ 0) :
    stepToken p sys tok s false = match s.vm.mem.storeWithCfg p.cfg w (s.vm.getReg b + sextInt64 off.toInt) (s.vm.getReg r) with
      | none => .halt .accessViolation (storeFaultVm p.cfg { s.vm with cu := s.vm.cu - 1 } w (s.vm.getReg b + sextInt64 off.toInt))
      | some m => .cont { s with vm := { s.vm with cu := s.vm.cu - 1, mem := m, pc := s.vm.pc + 1 }, coldMidBlock := false } := by
  have hf : FitsNibbles (.stx w b r off) := RegsIn.fits (i := .stx w b r off) ⟨hb, hr⟩ he
  rw [token_step p sys tok hc hz, decode_encodeColdInsn _ _ hf he]
  rfl

/-- **A paired store is its two stores.** A fault of the second leaves the first in memory. -/
theorem storePair_sound (hw : PackedIrWf p) (hop : OperandWf p) (lt : pc < p.numSlots) {toks : List Token} (h : storePairToks p pc = some toks) :
    MacroAt p pc toks := by
  have ho := hop pc lt
  unfold storePairToks at h
  cases hl : storePairInsns p pc with
  | none => rw [hl] at h; cases h
  | some ij =>
  obtain ⟨i, j⟩ := ij
  rw [hl] at h
  obtain ⟨t1, t2, rfl, e1, e2⟩ := toks2 h
  clear h
  unfold storePairInsns at hl
  split at hl
  case h_2 => cases hl
  rename_i ws r1 r2 r3 a0 a1 hs
  split at hl
  case h_2 => cases hl
  rename_i ws' base t off dt ht
  split at hl
  case isFalse => cases hl
  rename_i hq
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hq
  obtain ⟨rfl, hoff, hwl⟩ := hq
  have hn := windowlessB_sound hw hwl
  simp only [Option.some.injEq, Prod.mk.injEq] at hl
  obtain ⟨rfl, rfl⟩ := hl
  have lt2 := slot_ne_lt hw (k := pc + 1) (by rw [ht]; simp)
  have ho2 := hop _ lt2
  rw [hs] at ho; rw [ht] at ho2
  have rg : r1.toNat < 11 ∧ t.toNat < 11 ∧ base.toNat < 11 := by
    simp only [IrOpView.operandOk, macroOperandOk, wregOk, rregOk, winSlotOk, Bool.and_eq_true, decide_eq_true_eq] at ho ho2
    omega
  obtain ⟨g1, g2, g3⟩ := rg
  have w1 : decodeColdIrSlot p pc false = .ok (1, some t1) := by
    unfold decodeColdIrSlot
    rw [ite_eq_right (Nat.not_le.mpr lt), hs]
    dsimp only
    have e0 : Int16.ofInt off.toInt = off := Int16.ofInt_toInt _
    have ec : ((Int16.ofInt (off.toInt - 8)).toInt == off.toInt - 8 && (Int16.ofInt off.toInt).toInt == off.toInt) = true := by
      simp only [Bool.and_eq_true, beq_iff_eq]; exact ⟨hoff, by rw [e0]⟩
    show (match p.getSlot (pc + 1) with
      | .fastWinStoreReg _ .b8 base _ off _ => if ((Int16.ofInt (off.toInt - 8)).toInt == off.toInt - 8 && (Int16.ofInt off.toInt).toInt == off.toInt) then
          (if false = true then _ else Except.ok (1, some (packColdWord (coldOpcSt8 ||| coldFlagReg) base r1 (Int16.ofInt (off.toInt - 8)) 0, none))) else _
      | _ => _) = _
    rw [ht]
    dsimp only
    rw [ite_eq_left ec, ite_eq_right (by decide), ← e1]; rfl
  have w2 : decodeColdIrSlot p (pc + 1) false = .ok (1, some t2) := by
    unfold decodeColdIrSlot
    rw [ite_eq_right (Nat.not_le.mpr lt2), ht]
    dsimp only
    have e0 : Int16.ofInt off.toInt = off := Int16.ofInt_toInt _
    rw [e0, ite_eq_left (by simp), e2]; rfl
  have mv : ∀ {r : Reg} {o : Int16} {tok : Token}, r.toNat < 11 → encodeColdInsn p.version (.stx .b8 base r o) = some tok →
      ∀ (sys : SyscallHandler) (s : PackedIrState), s.coldMidBlock = false → Moved s.vm.pc 1 s (stepToken p sys tok s false) := fun hr he sys s hc => by
    by_cases hz : s.vm.cu ≤ 0
    · unfold stepToken; rw [ite_eq_left hz]; exact moved_halt
    · rw [stx_word sys g3 hr he hc hz]
      split
      · exact moved_halt
      · exact moved_cont hz rfl rfl
  refine ⟨by simp, ⟨lt, w1, lt2, w2, trivial⟩, fun t ht => ?_, fun t ht => ?_, by rw [hs]; rfl, by rw [hs]; rfl, fun sys {s t'} hsm hpc hsz hca => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · exact .insn (i := .stx .b8 _ _ _) ⟨g3, g1⟩ e1
    · exact .insn (i := .stx .b8 _ _ _) ⟨g3, g2⟩ e2
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · exact mv g1 e1
    · exact mv g2 e2
  · subst hpc
    obtain ⟨hv, hc1, hc2⟩ := hsm
    show Matches p sys 2 t' (runToks p sys [t1, t2] s)
    by_cases hz : t'.vm.cu ≤ 0
    · rw [runToks]; unfold stepToken; rw [hv, ite_eq_left hz]
      exact ⟨t'.vm, .now (stepPackedIr_cu_le_zero p sys t' hz), rfl, rfl, fun _ => rfl⟩
    · have hstep := (packed_step p sys hc2 hz lt).trans ((congrArg (fun op => stepOpView p sys op t' false) hs).trans (storePair_plain (hca.getWin hn ws) ht sys))
      obtain ⟨cu1, cup⟩ := cu_step hz
      rw [runToks, stx_word sys g3 g1 e1 hc1 (by rw [hv]; exact hz), hv, hoff]
      unfold storePairOut at hstep
      cases hl1 : t'.vm.mem.storeWithCfg p.cfg .b8 (t'.vm.getReg base + sextInt64 (off.toInt - 8)) (t'.vm.getReg r1) with
      | none =>
        rw [hl1] at hstep
        exact ⟨_, .now hstep, rfl, rfl, fun h => by cases h⟩
      | some m1 =>
        rw [hl1] at hstep
        dsimp only at hstep ⊢
        by_cases h2 : t'.vm.cu.toInt < 2
        · rw [ite_eq_left h2] at hstep
          have h0 : t'.vm.cu - 1 = 0 := Int64.toInt_inj.mp (by rw [cu1, Int64.toInt_zero]; omega)
          rw [runToks]; unfold stepToken
          rw [ite_eq_left (by show t'.vm.cu - 1 ≤ 0; rw [h0]; decide)]
          exact ⟨_, .now hstep, rfl, h0.symm, fun h => by cases h⟩
        · rw [ite_eq_right h2] at hstep
          have hz1 : ¬ t'.vm.cu - 1 ≤ 0 := by rw [Int64.le_iff_toInt_le, cu1]; show ¬ _ ≤ (0 : Int); omega
          rw [runToks, stx_word sys g3 g2 e2 rfl (by exact hz1)]
          dsimp only
          show Matches p sys 2 t' (match (match m1.storeWithCfg p.cfg .b8 (t'.vm.getReg base + sextInt64 off.toInt) (t'.vm.getReg t) with
            | none => _ | some m => _ : PackedStepOutcome) with | .cont u => runToks p sys [] u | o => o)
          cases hl2 : m1.storeWithCfg p.cfg .b8 (t'.vm.getReg base + sextInt64 off.toInt) (t'.vm.getReg t) with
          | none =>
            rw [hl2] at hstep; dsimp only at hstep
            unfold stepMacroFaultAt at hstep
            rw [ite_eq_right (by show ¬ t'.vm.cu.toInt < _; omega), ite_eq_right (by decide)] at hstep
            exact ⟨_, .span _ _ hstep, rfl, (cu_two _).symm, fun h => by cases h⟩
          | some m2 =>
            rw [hl2] at hstep; dsimp only at hstep
            refine ⟨_, .inr ⟨_, hstep, by decide⟩, ⟨?_, rfl, hc2⟩, rfl⟩
            simp only [cu_two]

/-- **A pair that is its two accesses**, the first of them `i`: no window is cached, both offsets fit, and a load does not write the base
    register of the second. -/
def PairAt (p : PackedIrProg) (pc : Nat) (i : Insn) (toks : Token × Token) : Prop :=
  ∃ j, (pairInsns p pc = some (i, j) ∨ storePairInsns p pc = some (i, j)) ∧ encodeColdInsn p.version i = some toks.1 ∧
    encodeColdInsn p.version j = some toks.2

/-- Whether slot `pc` is such a pair. -/
def pairAtB (p : PackedIrProg) (pc : Nat) : Bool := (pairInsns p pc).isSome || (storePairInsns p pc).isSome

theorem pairAtB_sound {pc : Nat} (h : pairAtB p pc = true) : ∃ i t, PairAt p pc i t := by
  unfold pairAtB at h
  cases h1 : pairInsns p pc with
  | some ij =>
    obtain ⟨i, j⟩ := ij
    have hx := h1
    unfold pairInsns at hx
    (repeat' split at hx) <;> cases hx
    exact ⟨_, (_, _), _, .inl h1, rfl, rfl⟩
  | none =>
    cases h2 : storePairInsns p pc with
    | none => rw [h1, h2] at h; cases h
    | some ij =>
      obtain ⟨i, j⟩ := ij
      have hx := h2
      unfold storePairInsns at hx
      (repeat' split at hx) <;> cases hx
      exact ⟨_, (_, _), _, .inr h2, rfl, rfl⟩

/-- The words of a macro. -/
def macroToks (p : PackedIrProg) (pc : Nat) : Option (List Token) := (fixedToks p pc).or ((pairToks p pc).or (storePairToks p pc))

/-- **The check is sound.** -/
theorem macro_sound (hw : PackedIrWf p) (hop : OperandWf p) (lt : pc < p.numSlots) {toks : List Token} (h : macroToks p pc = some toks) :
    MacroAt p pc toks := by
  rcases Option.or_eq_some_iff.mp h with h | ⟨-, h⟩
  · exact fixed_sound hw hop lt h
  rcases Option.or_eq_some_iff.mp h with h | ⟨-, h⟩
  · exact pair_sound hw hop lt h
  · exact storePair_sound hw hop lt h

end Kinds

#trjitt_verify_axioms macro_sound

end Trjitt.Backend.X64ColdMacro
