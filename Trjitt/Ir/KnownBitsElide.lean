-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Ir.PassBase
import Trjitt.Ir.MacroLiveness

/-!
# Known bits and dominating comparisons

Propagate three masks over r0..r9 and one false comparison on the linear
fallthrough path. A separate bit tracks whether both windows are empty.
All facts are about the original slots, even when rewriting a branch.
-/

set_option autoImplicit false
namespace Trjitt.Ir.KnownBitsElide

open Trjitt.Sbpf IrOpView

private structure Facts where
  zeroHigh32 : UInt16 := 0
  zero : UInt16 := 0
  one : UInt16 := 0
  cmp : UInt64 := 0
  clean : Bool := false

@[inline] private def hit (m : UInt16) (d : Reg) : Bool :=
  decide (d.toNat < 10) && (m &&& regBit d) != 0

@[inline] private def put (m : UInt16) (d : Reg) (yes : Bool) : UInt16 :=
  if yes then m ||| regBit d else m &&& ~~~regBit d

-- Tag 1 denotes a register comparison, tag 2 a comparison against zero.
@[inline] private def key (tag : UInt8) (c : JmpCond) (d s : Reg) : UInt64 :=
  packLo tag (jmpCondToU8 c) d s 0 0

@[inline] private def write (f : Facts) (d : Reg) (hi z o : Bool) : Facts :=
  ⟨put f.zeroHigh32 d hi, put f.zero d z, put f.one d o,
   if byte2 f.cmp == d || byte3 f.cmp == d then 0 else f.cmp, f.clean⟩

@[inline] private def aluNarrow (ver : Version) (imm : Bool) : AluOp → Bool
  | .add | .sub | .mul => ver.explicitSignExt
  | .mov => imm || !ver.explicitSignExt
  | .or | .and | .lsh | .rsh | .neg | .xor | .div | .mod => true
  | _ => false

@[inline] private def transfer (ver : Version) (f : Facts) : IrOpView → Facts
  | .alu64Imm a d v =>
    if a == .mov then write f d (decide (sext32To64 v < 4294967296)) (v == 0) (v == 1)
    else write f d ((a == .and && decide (sext32To64 v < 4294967296)) || (a == .rsh && decide (32 ≤ (sext32To64 v &&& 63)))) false false
  | .alu64Reg a d s =>
    if a == .mov then write f d (hit f.zeroHigh32 s) (hit f.zero s) (hit f.one s)
    else write f d false false false
  | .alu32Imm a d _ => write f d (aluNarrow ver true a) false false
  | .alu32Reg a d _ => write f d (aluNarrow ver false a) false false
  | .ldx w d .. | .fastFrameLoad w d .. | .fastWinLoad _ w d .. => write f d (w != .b8) false false
  | .endian _ d => write f d false false false
  | .stx .. | .stImm .. | .fastFrameStoreReg .. | .fastFrameStoreImm ..
  | .fastWinStoreReg .. | .fastWinStoreImm .. | .nop .. => f
  | .checkedWindow .. => { f with clean := false }
  | .jcc64Reg c d s _ => { f with cmp := key 1 c d s, clean := true }
  | .jcc64Imm c d _ i => { f with cmp := if i == 0 then key 2 c d 0 else 0, clean := true }
  | .jcc32Reg .. | .jcc32Imm .. => { f with clean := true }
  | .ja .. | .callImm .. | .callSyscall .. | .callReg .. | .exit => { clean := true }
  | _ => {}

private def Small (v : UInt64) := v.toNat < 2^32

private def Test (tag : UInt8) (v : VmState) (c : JmpCond) (d s : Reg) : Bool :=
  evalJcc64 c (v.getReg d) (if tag == 1 then v.getReg s else 0)

private def CmpTrue (x : UInt64) (v : VmState) : Prop :=
  x ≠ 0 → Test (byte0 x) v (jmpCondOfU8 (byte1 x)) (byte2 x) (byte3 x) = false

private def Clear (st : PackedIrState) := st.win0 = none ∧ st.win1 = none

private structure Holds (f : Facts) (st : PackedIrState) : Prop where
  hi : ∀ d, hit f.zeroHigh32 d → Small (st.vm.getReg d)
  z : ∀ d, hit f.zero d → st.vm.getReg d = 0
  o : ∀ d, hit f.one d → st.vm.getReg d = 1
  cmp : CmpTrue f.cmp st.vm
  clean : f.clean → Clear st

private theorem blank {st : PackedIrState} {cl : Bool} (h : cl → Clear st) :
    Holds { clean := cl } st := by
  refine ⟨?_, ?_, ?_, fun hn => False.elim (hn rfl), h⟩ <;> simp [hit]

private theorem empty (st : PackedIrState) : Holds {} st := blank (by simp)

private theorem read_put (m : UInt16) (d r : Reg) (b : Bool) (h : hit (put m d b) r) :
    (r = d ∧ b) ∨ (r ≠ d ∧ hit m r) := by
  simp only [hit, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at h ⊢
  have hr : r.toNat < 11 := by omega
  by_cases he : r = d
  · subst d
    cases b
    · have hh := (regBit_ne_zero_iff r _ hr).mp h.2
      simp [put, UInt16.toBitVec_and, UInt16.toBitVec_not, BitVec.getLsbD_and, BitVec.getLsbD_not,
        show r.toNat < 16 by omega] at hh
      have hb : (regBit r).toBitVec.getLsbD r.toNat = true := by
        unfold Trjitt.Ir.regBit IrOpView.regBit
        rw [ite_eq_left hr]
        change (1#16 <<< (r.toNat % 16)).getLsbD r.toNat = true
        rw [Nat.mod_eq_of_lt (show r.toNat < 16 by omega), BitVec.getLsbD_shiftLeft]
        simp [show r.toNat < 16 by omega]
      exact absurd (hb.symm.trans hh.2) (by decide)
    · exact .inl ⟨rfl,rfl⟩
  refine .inr ⟨he,h.1,?_⟩
  cases b
  · exact (regBit_test_and_not_def r d m hr he).mp h.2
  · rcases (regBit_test_or m (regBit d) r hr).mp h.2 with h' | h'
    · exact h'
    · have hn := (regBit_test_and_not_def r d (regBit d) hr he).mpr h'
      rw [regBit_ne_zero_iff r _ hr] at hn
      simp [UInt16.toBitVec_and, UInt16.toBitVec_not, BitVec.getLsbD_and, BitVec.getLsbD_not,
        show r.toNat < 16 by omega] at hn

private theorem Holds.move {f : Facts} {st u : PackedIrState} (h : Holds f st)
    (hr : u.vm.regs = st.vm.regs) (hw : Clear st → Clear u) : Holds f u := by
  have he : ∀ d, u.vm.getReg d = st.vm.getReg d := fun d => by simp [VmState.getReg, hr]
  refine ⟨fun d t => he d ▸ h.hi d t, fun d t => (he d).trans (h.z d t),
    fun d t => (he d).trans (h.o d t), ?_, fun b => hw (h.clean b)⟩
  intro hn
  simpa only [Test, he] using h.cmp hn

private theorem Holds.set {f : Facts} {st : PackedIrState} (h : Holds f st)
    (wf : RegsWf st.vm) (d : Reg) (v : UInt64) (pc : Nat) (hi z o : Bool)
    (hh : hi → Small v) (hz : z → v = 0) (ho : o → v = 1) :
    Holds (write f d hi z o)
      ({ st with vm := { st.vm with cu := st.vm.cu - 1 }, coldMidBlock := false }.setReg d v pc) := by
  have produce (m : UInt16) (b : Bool) (P : UInt64 → Prop) (hm : ∀ r, hit m r → P (st.vm.getReg r))
      (hb : b → P v) (r : Reg) (hr : hit (put m d b) r) : P ((st.vm.setReg d v).getReg r) := by
    rcases read_put m d r b hr with ⟨rfl,hb'⟩ | ⟨hn,hm'⟩
    · have : r.toNat < 10 := (Bool.and_eq_true_iff.mp hr).1 |> of_decide_eq_true
      rw [vmState_getReg_setReg_self _ _ _ (by unfold RegsWf at wf; omega)]
      exact hb hb'
    · rw [vmState_getReg_setReg_ne _ _ _ _ hn]; exact hm _ hm'
  refine ⟨produce _ _ Small h.hi hh, produce _ _ (· = 0) h.z hz, produce _ _ (· = 1) h.o ho, ?_, ?_⟩
  · change CmpTrue (if byte2 f.cmp == d || byte3 f.cmp == d then 0 else f.cmp) (st.vm.setReg d v)
    split
    · exact fun hn => False.elim (hn rfl)
    · rename_i hn
      simp at hn
      intro hnz
      simp only [Test, vmState_getReg_setReg_ne _ _ _ _ hn.1, vmState_getReg_setReg_ne _ _ _ _ hn.2]
      exact h.cmp hnz
  · intro b
    obtain ⟨w0,w1⟩ := h.clean b
    simp [Clear, PackedIrState.setReg, w0, w1, PackedIrState.invalidateWin]

private theorem small32 (v : UInt32) : Small v.toUInt64 := by
  unfold Small
  rw [UInt32.toNat_toUInt64]
  exact v.toBitVec.isLt

private theorem narrow_sound (ver : Version) (imm : Bool) (a : AluOp) (x y v : UInt64)
    (hv : evalAlu32 ver a imm x y = some v) (h : aluNarrow ver imm a) : Small v := by
  cases a <;> simp [aluNarrow] at h
  all_goals
    simp only [evalAlu32] at hv
    repeat' split at hv
    all_goals first | cases hv; exact small32 _ | (simp_all; done) | (cases ver <;> simp_all [Version.explicitSignExt])

private theorem high_shr (x b : UInt64) (hl : 32 ≤ (b &&& 63).toNat) :
    Small (x >>> (b &&& 63)) := by
  unfold Small
  rw [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
  have hu : (b &&& 63).toNat ≤ 63 := by rw [UInt64.toNat_and]; exact Nat.and_le_right
  rw [Nat.mod_eq_of_lt (show (b &&& 63).toNat < 64 by omega)]
  apply (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))).mpr
  exact Nat.lt_of_lt_of_le x.toBitVec.isLt
    (Nat.mul_le_mul_left (2^32) (Nat.pow_le_pow_right (n:=2) (by decide) hl))

private theorem high_and (x b : UInt64) (h : b.toNat < 4294967296) : Small (x &&& b) := by
  unfold Small
  rw [UInt64.toNat_and]
  exact Nat.lt_of_le_of_lt (Nat.and_le_right) h

private theorem read_small (r : MemRegion) (w : MemWidth) (off : Nat) (hw : w != .b8) :
    Small (readRegionBytes r w off) := by
  cases w
  · simp [readRegionBytes, Small]; exact Nat.lt_trans (UInt8.toNat_lt _) (by decide)
  · simp [readRegionBytes, Small]; exact Nat.lt_trans (UInt16.toNat_lt _) (by decide)
  · exact small32 _
  · cases hw

private theorem load_small {v : UInt64} {w : MemWidth} {m : GuestMem} {a : UInt64}
    (hw : w != .b8) (h : m.load w a = some v) : Small v := by
  unfold GuestMem.load at h
  dsimp only at h
  cases hs0 : m.stack.offsetOf a w.bytes
  case some off =>
    rw [hs0] at h
    cases w <;> cases h
    · exact read_small m.stack .b1 off hw
    · exact read_small m.stack .b2 off hw
    · exact read_small m.stack .b4 off hw
    · cases hw
  rw [hs0] at h; dsimp only at h
  cases hs1 : m.input.offsetOf a w.bytes
  case some off =>
    rw [hs1] at h
    cases w <;> cases h
    · exact read_small m.input .b1 off hw
    · exact read_small m.input .b2 off hw
    · exact read_small m.input .b4 off hw
    · cases hw
  rw [hs1] at h; dsimp only at h
  cases hs2 : m.heap.offsetOf a w.bytes
  case some off =>
    rw [hs2] at h
    cases w <;> cases h
    · exact read_small m.heap .b1 off hw
    · exact read_small m.heap .b2 off hw
    · exact read_small m.heap .b4 off hw
    · cases hw
  rw [hs2] at h; dsimp only at h
  cases hs3 : m.rodata.offsetOf a w.bytes
  case some off =>
    rw [hs3] at h
    cases w <;> cases h
    · exact read_small m.rodata .b1 off hw
    · exact read_small m.rodata .b2 off hw
    · exact read_small m.rodata .b4 off hw
    · cases hw
  rw [hs3] at h; dsimp only at h
  unfold loadExtRegions at h
  repeat' split at h
  all_goals first | (cases h; done) | (cases h; exact read_small _ _ _ hw)

private theorem loaded {v : UInt64} {w : MemWidth} {m : GuestMem} {a : UInt64} {cfg : AgaveConfig}
    (hw : w != .b8) (h : m.loadWithCfg cfg w a = some v) : Small v := by
  unfold GuestMem.loadWithCfg at h
  split at h
  · exact load_small hw h
  dsimp only at h
  repeat' split at h
  all_goals first
    | (cases h; done)
    | (cases h; exact read_small _ _ _ hw)
    | (unfold loadExtRegions at h; repeat' split at h
       all_goals first | (cases h; done) | (cases h; exact read_small _ _ _ hw))

private theorem win_small {v : UInt64} {w : MemWidth} {vm : VmState} {win : Option LiveWindow}
    {r : Reg} {off : Int16} {delta : UInt16}
    (hw : w != .b8) (h : execFastWinLoad vm win w r off delta = some v) : Small v := by
  unfold execFastWinLoad at h
  repeat' split at h
  all_goals first | exact load_small hw h | (cases h; exact read_small _ _ _ hw)

@[inline] private def opposite : JmpCond → JmpCond
  | .eq => .ne | .ne => .eq | .lt => .ge | .ge => .lt | .gt => .le | .le => .gt
  | .slt => .sge | .sge => .slt | .sgt => .sle | .sle => .sgt | .set => .set

-- 0 unknown, 1 fallthrough, 2 taken.
@[inline] private def select (b : Bool) : UInt8 := if b then 2 else 1

@[inline] private def compareKey (cmp : UInt64) (tag : UInt8) (c : JmpCond) (d s : Reg) : UInt8 :=
  if cmp == key tag c d s then 1
  else if cmp == key tag (opposite c) d s then 2 else 0

@[inline] private def resolve (f : Facts) (c : JmpCond) (d : Reg) (i : Int32) : UInt8 :=
  if hit f.zero d then select (evalJcc64 c 0 (sext32To64 i))
  else if hit f.one d then select (evalJcc64 c 1 (sext32To64 i))
  else if i == 0 then compareKey f.cmp 2 c d 0
  else if hit f.zeroHigh32 d && decide (sext32To64 i ≥ 4294967296) then
    match c with
    | .eq | .gt | .ge => 1
    | .ne | .lt | .le => 2
    | _ => 0
  else 0

private theorem compare_sound {f : Facts} {st : PackedIrState} (h : Holds f st)
    (tag : UInt8) (ht : tag ≠ 0) (c : JmpCond) (d s : Reg)
    (hn : compareKey f.cmp tag c d s ≠ 0) :
    compareKey f.cmp tag c d s = select (Test tag st.vm c d s) := by
  have val (k : JmpCond) (he : f.cmp = key tag k d s) : Test tag st.vm k d s = false := by
    have ne : f.cmp ≠ 0 := by
      intro he'
      have hh := congrArg byte0 (he.symm.trans he')
      rw [key, byte0_packLo] at hh
      exact ht hh
    simpa only [he,key,byte0_packLo,byte1_packLo,byte2_packLo,byte3_packLo,jmpCondOfU8_toU8] using h.cmp ne
  unfold compareKey at hn ⊢
  split
  · rename_i e; rw [val c (eq_of_beq e)]; rfl
  · rename_i e
    split
    · rename_i e'
      have hne : c ≠ .set := by intro he; subst c; exact e e'
      have hv := val (opposite c) (eq_of_beq e')
      have he : Test tag st.vm (opposite c) d s = !Test tag st.vm c d s := by
        unfold Test
        have inv := jmpCond_invert_evalJcc64 c (st.vm.getReg d) (if tag == 1 then st.vm.getReg s else 0)
        cases c <;> first | contradiction | exact inv
      rw [he] at hv
      simp at hv; rw [hv]; rfl
    · simp_all
private theorem resolve_sound {f : Facts} {st : PackedIrState} (h : Holds f st)
    (c : JmpCond) (d : Reg) (i : Int32) (hn : resolve f c d i ≠ 0) :
    resolve f c d i = select (evalJcc64 c (st.vm.getReg d) (sext32To64 i)) := by
  unfold resolve at hn ⊢
  split
  · rename_i e; rw [h.z d e]
  · rename_i e
    rw [ite_eq_right e] at hn
    split
    · rename_i eo; rw [h.o d eo]
    · rename_i eo
      rw [ite_eq_right eo] at hn
      split
      · rename_i ei
        rw [ite_eq_left ei] at hn
        have : i = 0 := eq_of_beq ei
        subst i
        exact compare_sound h 2 (by decide) c d 0 hn
      · rename_i ei
        rw [ite_eq_right ei] at hn
        split
        · rename_i eh
          rw [ite_eq_left eh] at hn
          obtain ⟨hv,hi⟩ := Bool.and_eq_true_iff.mp eh
          have lt : st.vm.getReg d < sext32To64 i := Nat.lt_of_lt_of_le (h.hi d hv) (show sext32To64 i ≥ 4294967296 from of_decide_eq_true hi)
          generalize st.vm.getReg d = x at lt ⊢
          generalize sext32To64 i = y at lt ⊢
          have l : x.toNat < y.toNat := lt
          have ne : x ≠ y := by intro hxy; subst y; omega
          have le : x ≤ y := Nat.le_of_lt l
          have ng : ¬ y ≤ x := Nat.not_le_of_gt l
          have nt : ¬ y < x := Nat.not_lt_of_ge (Nat.le_of_lt l)
          cases c <;> first | exact False.elim (hn rfl) | simp [select,evalJcc64,ne,lt,le,ng,nt,GT.gt,GE.ge]
        · simp_all

-- When a cached window might survive, ja 0 is the exact clearing fallthrough.
@[inline] private def branch (code : UInt8) (cl : Bool) (off : Int16) : Option IrOpView :=
  if code == 0 then none
  else if code == 2 then some (.ja off)
  else if cl then some (.nop 1) else some (.ja 0)

@[inline] private def patch (ver : Version) (f : Facts) : IrOpView → Option IrOpView
  | .jcc64Imm c d off i => branch (resolve f c d i) f.clean off
  | .jcc64Reg c d s off => branch (compareKey f.cmp 1 c d s) f.clean off
  | .alu32Reg .mov d s =>
    if f.clean && !ver.explicitSignExt && d == s && hit f.zeroHigh32 d then some (.nop 1) else none
  | _ => none

private theorem step_nop (p : PackedIrProg) (sys : SyscallHandler) (st : PackedIrState)
    (hc : ¬st.vm.cu ≤ 0) :
    stepOpView p sys (.nop 1) st false =
      .cont { st with vm := { st.vm with pc := st.vm.pc + 1, cu := st.vm.cu - 1 }, coldMidBlock := false } := by
  have h : ¬st.vm.cu.toInt < 1 := by rw [Int64.le_iff_toInt_le, Int64.toInt_zero] at hc; omega
  simp only [stepOpView, stepMacroFixed, stepMacroCond, IrOpView.slotSpan, Bool.false_and]
  change (if st.vm.cu.toInt < 1 then _ else _) = _
  rw [ite_eq_right h]; rfl

private theorem branch_eq (p : PackedIrProg) (sys : SyscallHandler) (st : PackedIrState)
    (hc : ¬st.vm.cu ≤ 0) (cl : Bool) (hw : cl → Clear st) (off : Int16)
    (b : Bool) (out : IrOpView) (e : branch (select b) cl off = some out) :
    stepOpView p sys out st false =
      .cont (.clearWins { st.vm with pc := if b then jumpTargetPc st.vm.pc off else st.vm.pc + 1,
                                     cu := st.vm.cu - 1 }) := by
  cases b
  · cases cl
    · cases e
      simp [stepOpView, jumpTargetPc, show (0 : Int16).toInt = 0 by rfl]
    · cases e
      obtain ⟨h0,h1⟩ := hw rfl
      rw [step_nop _ _ _ hc]
      simp [PackedIrState.clearWins,h0,h1]
  · cases e; rfl

private theorem patch_sound (p : PackedIrProg) (sys : SyscallHandler) (st : PackedIrState)
    (hc : ¬st.vm.cu ≤ 0) (wf : RegsWf st.vm) (f : Facts) (hf : Holds f st)
    (op out : IrOpView) (e : patch p.version f op = some out) :
    stepOpView p sys out st false = stepOpView p sys op st false := by
  cases op with
  | jcc64Imm c d off i =>
    simp only [patch] at e
    by_cases hn : resolve f c d i = 0
    · rw [hn] at e; cases e
    rw [resolve_sound hf c d i hn] at e
    exact branch_eq _ _ _ hc _ hf.clean _ _ _ e
  | jcc64Reg c d s off =>
    simp only [patch] at e
    by_cases hn : compareKey f.cmp 1 c d s = 0
    · rw [hn] at e; cases e
    rw [compare_sound hf 1 (by decide) c d s hn] at e
    exact branch_eq _ _ _ hc _ hf.clean _ _ _ e
  | alu32Reg a d s =>
    cases a <;> try cases e
    simp only [patch] at e
    split at e
    · rename_i he
      cases e
      simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at he
      obtain ⟨⟨⟨cl,ver⟩,rfl⟩,hd⟩ := he
      have hz : (st.vm.getReg d).toUInt32.toUInt64 = st.vm.getReg d := by
        apply UInt64.toNat_inj.mp
        rw [UInt32.toNat_toUInt64, UInt64.toNat_toUInt32, Nat.mod_eq_of_lt (hf.hi d hd)]
      have hl : d.toNat < 10 := of_decide_eq_true (Bool.and_eq_true_iff.mp hd).1
      have hs : st.vm.regs.set! d.toNat (st.vm.getReg d) = st.vm.regs := by
        have hd' : d.toNat < st.vm.regs.size := by unfold RegsWf at wf; omega
        apply Array.ext
        · exact array_set_bang_size _ _ _
        intro j hj hk
        rw [← getElem!_pos _ j hj, ← getElem!_pos _ j hk]
        by_cases he : d.toNat = j
        · subst j; exact getElem_bang_set_bang_self _ _ _ hd'
        · exact getElem_bang_set_bang_ne _ _ _ _ he
      obtain ⟨h0,h1⟩ := hf.clean cl
      rw [step_nop _ _ _ hc]
      change _ = stepOpView _ _ (.alu32Reg .mov d d) _ _
      simp [stepOpView, evalAlu32, ver, IrOpView.slotSpan, PackedIrState.setReg, VmState.setReg,
        h0,h1,PackedIrState.invalidateWin,VmState.getReg] at hz hs ⊢
      rw [hz,hs]
    · cases e
  | _ => cases e

/-! A forward jump deposits a barrier before its destination is scanned.
Backward jumps have to land on an existing leader. A wide operation fences
off its interior and the next fact state, including the two slots a macro
can consult for replay. No prepass or per-PC fact slab is needed. -/

@[inline] private def target (n pc : Nat) : IrOpView → Nat
  | .ja off | .jcc64Imm _ _ off _ | .jcc64Reg _ _ _ off
  | .jcc32Imm _ _ off _ | .jcc32Reg _ _ _ off => jumpTargetPc pc off
  | .callImm t => t.toNat
  | .fusedCmpBranch _ _ _ _ _ _ off .. => jumpTargetPc (pc+1) off
  | .macroOp .pubkeyEqBranch sp _ _ _ _ _ _ _ a =>
    ((pc : Int) + ((if sp == 0 then 1 else sp.toNat : Nat) : Int) + (Int16.ofUInt16 a.toUInt16).toInt).toNat
  | _ => n

@[inline] private def fence (pc lim : Nat) : IrOpView → Nat
  | .lddw .. | .fusedCmpBranch .. => max lim (pc + 2)
  | .macroOp _ sp .. => max lim (pc + max 3 sp.toNat)
  | _ => lim

@[inline] private def atPc (p : PackedIrProg) (pc lim : Nat) (bs : BitSet) (f : Facts) : Facts :=
  if pc ≤ lim then {}
  else if bs.test pc || rawTextIsCallOpcode p (pc-1) then { clean := f.clean }
  else f

@[inline] private def emit (acc : PackedIrProg) (pc : Nat) (edit : Option IrOpView) : PackedIrProg :=
  match edit with
  | some op => acc.setSlot pc op
  | none => acc

private def scan (p : PackedIrProg) : Nat → Nat → Nat → BitSet → Facts → PackedIrProg → Option PackedIrProg
  | 0, _, _, _, _, acc => some acc
  | fuel+1, pc, lim, bs, f, acc =>
    let op := p.getSlot pc
    let t := target p.numSlots pc op
    if t ≤ pc && !p.isLeader t then none
    else
      let x := atPc p pc lim bs f
      let bs' := if t < p.numSlots then bs.set t else bs
      scan p fuel (pc+1) (fence pc lim op) bs' (transfer p.version x op) (emit acc pc (patch p.version x op))

/-- A final conditional can fall off the end. Rewriting it to an explicit
zero-displacement jump would violate the backend's in-range target rule. -/
@[inline] private def endsOpen (p : PackedIrProg) : Bool :=
  match p.getSlot (p.numSlots - 1) with
  | .jcc64Imm .. | .jcc64Reg .. => true
  | _ => false

/-- Use 32-bit byte offsets only for programs whose 16-byte slab fits. -/
def run (p : PackedIrProg) : PackedIrProg :=
  if p.slots.size = 16 * p.numSlots ∧ (p.numSlots+7)/8 ≤ p.leaders.bytes.size ∧
      p.numSlots < 2^28 ∧ p.rawText.size = 8 * p.numSlots ∧ endsOpen p = false then
    (scan p p.numSlots 0 0 (p.leaders.set p.entryPc) {} p).getD p
  else p

-- All of Trace is erased. It gives the simulation a name for the incoming facts.
private structure Trace where
  lim : Nat
  bs : BitSet
  prev : Facts

private def Trace.here (s : Trace) (p : PackedIrProg) (pc : Nat) := atPc p pc s.lim s.bs s.prev

private def trace (p : PackedIrProg) : Nat → Trace
  | 0 => ⟨0,p.leaders.set p.entryPc,{}⟩
  | pc+1 =>
    let s := trace p pc
    let op := p.getSlot pc
    let t := target p.numSlots pc op
    ⟨fence pc s.lim op, if t < p.numSlots then s.bs.set t else s.bs, transfer p.version (s.here p pc) op⟩

private def facts (p : PackedIrProg) (pc : Nat) := (trace p pc).here p pc

private def result (p : PackedIrProg) (pc : Nat) :=
  (patch p.version (facts p pc) (p.getSlot pc)).getD (p.getSlot pc)

private theorem edit_ok {v : Version} {f : Facts} {op u : IrOpView}
    (h : patch v f op = some u) : (u = .nop 1 ∨ ∃ off, u = .ja off) ∧ op ≠ .empty := by
  constructor
  · cases op <;> simp only [patch,branch] at h <;> try contradiction
    all_goals repeat' split at h
    all_goals first | contradiction | (cases h; simp)
  · intro he; subst op; cases h

private structure Built (p q : PackedIrProg) (k : Nat) : Prop where
  hdr : ProgHeaderEq q p
  slot : ∀ i, q.getSlot i = if i < k then result p i else p.getSlot i
  back : ∀ i, i < k → target p.numSlots i (p.getSlot i) ≤ i →
    p.isLeader (target p.numSlots i (p.getSlot i))

private theorem built_next {p q : PackedIrProg} {pc : Nat} (b : Built p q pc)
    (sz : p.slots.size = 16 * p.numSlots) (hp : pc < p.numSlots)
    (hb : ¬(decide (target p.numSlots pc (p.getSlot pc) ≤ pc) && !p.isLeader (target p.numSlots pc (p.getSlot pc))) = true) :
    Built p (emit q pc (patch p.version (facts p pc) (p.getSlot pc))) (pc+1) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold emit; split
    · exact b.hdr.setSlot _ _
    · exact b.hdr
  · intro i
    by_cases ei : pc = i
    · subst i
      rw [ite_eq_left (by omega),result]
      cases h : patch p.version (facts p pc) (p.getSlot pc) with
      | none => simpa [emit] using b.slot pc
      | some op =>
        have wf : op.WellFormed := by
          rcases (edit_ok h).1 with rfl | ⟨_,rfl⟩ <;> trivial
        exact PackedIrProg.getSlot_setSlot_self q pc op (by rw [b.hdr.slotsSz_eq,sz]; omega) wf
    · have hi : i < pc+1 ↔ i < pc := by omega
      unfold emit; split <;> simp only [PackedIrProg.getSlot_setSlot_ne _ _ _ _ ei, b.slot,hi]
  · intro i hi ht
    by_cases e : i = pc
    · subst i; simpa [ht] using hb
    exact b.back i (by omega) ht

private theorem scan_spec (p : PackedIrProg) (sz : p.slots.size = 16 * p.numSlots) :
    ∀ fuel pc q out, pc + fuel = p.numSlots → Built p q pc →
    scan p fuel pc (trace p pc).lim (trace p pc).bs (trace p pc).prev q = some out →
    Built p out p.numSlots
  | 0, pc, q, out, hp, b, h => by
    simp only [scan,Option.some.injEq] at h; subst out; simpa [← hp] using b
  | fuel+1, pc, q, out, hp, b, h => by
    rw [scan] at h; dsimp only at h
    split at h
    · cases h
    · rename_i hb
      exact scan_spec p sz fuel (pc+1) _ out (by omega) (built_next b sz (by omega) hb) h

private theorem trace_mono (p : PackedIrProg) {i j : Nat} (le : i ≤ j) (t : Nat) :
    ((trace p i).bs.test t → (trace p j).bs.test t) ∧ (trace p i).lim ≤ (trace p j).lim := by
  induction le with
  | refl => exact ⟨id,Nat.le_refl _⟩
  | @step j _ ih =>
    rw [trace]; dsimp only
    constructor
    · intro h; split
      · exact BitSet.test_set_mono _ _ _ (ih.1 h)
      · exact ih.1 h
    · apply Nat.le_trans ih.2
      unfold fence; split <;> omega

private theorem trace_size (p : PackedIrProg) (i : Nat) : (trace p i).bs.bytes.size = p.leaders.bytes.size := by
  induction i with
  | zero => exact BitSet.size_set _ _
  | succ i ih => rw [trace]; dsimp only; split <;> simp only [BitSet.size_set,ih]

private def Stop (p : PackedIrProg) (t : Nat) : Prop :=
  t < p.numSlots → (trace p t).bs.test t = true ∨ rawTextIsCallOpcode p (t-1) = true

private theorem stop_leader {p : PackedIrProg} {t : Nat} (h : p.isLeader t) : Stop p t :=
  fun _ => .inl ((trace_mono p (Nat.zero_le _) t).1 (BitSet.test_set_mono _ _ _ h))

private theorem stop_entry (p : PackedIrProg) (hs : (p.numSlots+7)/8 ≤ p.leaders.bytes.size) :
    Stop p p.entryPc :=
  fun ht => .inl ((trace_mono p (Nat.zero_le _) _).1 (BitSet.test_set_self p.leaders p.entryPc (by omega)))

private theorem stop_target {p q : PackedIrProg} (b : Built p q p.numSlots)
    (hs : (p.numSlots+7)/8 ≤ p.leaders.bytes.size) {i : Nat} (hi : i < p.numSlots) :
    Stop p (target p.numSlots i (p.getSlot i)) := by
  let t := target p.numSlots i (p.getSlot i)
  by_cases he : t ≤ i
  · exact stop_leader (b.back i hi he)
  intro ht
  refine .inl ((trace_mono p (show i+1 ≤ t by omega) t).1 ?_)
  rw [trace]; dsimp only; rw [ite_eq_left ht]
  exact BitSet.test_set_self _ _ (by rw [trace_size]; omega)

private theorem wide {p : PackedIrProg} {i t : Nat} (hi : i < t)
    (ht : t ≤ fence i (trace p i).lim (p.getSlot i)) : facts p t = {} := by
  have lim := (trace_mono p (show i+1 ≤ t from hi) 0).2
  rw [trace] at lim; dsimp only at lim
  exact ite_eq_left (Nat.le_trans ht lim)

private theorem Built.emp {p q : PackedIrProg} (b : Built p q p.numSlots) (i : Nat) :
    (q.getSlot i == .empty) = (p.getSlot i == .empty) := by
  rw [b.slot]; split
  · unfold result
    cases h : patch p.version (facts p i) (p.getSlot i) with
    | none => rfl
    | some op =>
      obtain ⟨he,hn⟩ := edit_ok h
      generalize p.getSlot i = a at hn ⊢
      rcases he with rfl | ⟨_,rfl⟩ <;> cases a <;> first | rfl | contradiction
  · rfl

private theorem Built.protected {p q : PackedIrProg} (b : Built p q p.numSlots)
    {i j : Nat} (hj : i < j) (hk : j ≤ fence i (trace p i).lim (p.getSlot i)) :
    q.getSlot j = p.getSlot j := by
  rw [b.slot]; split
  · have hw : facts p j = {} := wide hj hk
    rw [result,hw]
    have kn (tag : UInt8) (ht : tag ≠ 0) (c : JmpCond) (d s : Reg) : (0 == key tag c d s) = false := by
      apply beq_eq_false_iff_ne.mpr
      intro e
      have hb := congrArg byte0 e.symm
      rw [key,byte0_packLo] at hb
      exact ht hb
    have cz (tag : UInt8) (ht : tag ≠ 0) (c : JmpCond) (d s : Reg) : compareKey 0 tag c d s = 0 := by
      simp [compareKey,kn tag ht]
    cases p.getSlot j with
    | jcc64Imm c d off v =>
      simp [patch,resolve,hit,cz 2 (by decide),branch]
    | jcc64Reg c d s off => simp [patch,cz 1 (by decide),branch]
    | alu32Reg a d s => cases a <;> rfl
    | _ => rfl
  · rfl

private theorem Built.tails {p q : PackedIrProg} (b : Built p q p.numSlots) (i : Nat)
    (h : ∃ k sp ct ca r0 r1 r2 r3 a0 a1, p.getSlot i = .macroOp k sp ct ca r0 r1 r2 r3 a0 a1) :
    q.getSlot (i+1) = p.getSlot (i+1) ∧ q.getSlot (i+3) = p.getSlot (i+3) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,he⟩ := h
  have hsame (j : Nat) (hj : i < j) (hk : j ≤ i+3) : q.getSlot j = p.getSlot j :=
    b.protected hj (by rw [he]; simp only [fence]; omega)
  exact ⟨hsame _ (by omega) (by omega), hsame _ (by omega) (by omega)⟩

private theorem Built.step {p q : PackedIrProg} (b : Built p q p.numSlots) (sys : SyscallHandler)
    (st : PackedIrState) (hc : ¬st.vm.cu ≤ 0) (wf : RegsWf st.vm) (hp : st.vm.pc < p.numSlots)
    (hf : Holds (facts p st.vm.pc) st) :
    stepOpView q sys (q.getSlot st.vm.pc) st false = stepOpView p sys (p.getSlot st.vm.pc) st false := by
  rw [b.slot,ite_eq_left hp,result]
  cases h : patch p.version (facts p st.vm.pc) (p.getSlot st.vm.pc) with
  | none => exact stepOpView_congr_prog _ _ _ _ _ _ b.hdr b.emp (b.tails _)
  | some op =>
    refine Eq.trans (stepOpView_congr_prog q p sys op st false b.hdr b.emp ?_) (patch_sound _ _ _ hc wf _ hf _ _ h)
    rintro ⟨_,_,_,_,_,_,_,_,_,_,he⟩
    rcases (edit_ok h).1 with rfl | ⟨_,rfl⟩ <;> cases he

private def Ready (p : PackedIrProg) (pc : Nat) : Prop :=
  ∀ u : PackedIrState, u.vm.pc = pc → Clear u → u.vm.pc < p.numSlots → Holds (facts p u.vm.pc) u

private def Frames (p : PackedIrProg) (a : Array CallFrame) : Prop :=
  ∀ f ∈ a, Ready p f.returnPc

private def Safe (p : PackedIrProg) (st : PackedIrState) : Prop :=
  Frames p st.vm.frames ∧
  (st.coldMidBlock → Clear st) ∧
  ((st.coldMidBlock = false ∨ p.isLeader st.vm.pc) → st.vm.pc < p.numSlots → Holds (facts p st.vm.pc) st)

private theorem Stop.ready {p : PackedIrProg} {t : Nat} (h : Stop p t) : Ready p t := by
  intro u he w ht
  subst t
  have stop := h ht
  unfold facts Trace.here atPc
  split
  · exact empty _
  · rw [ite_eq_left (Bool.or_eq_true_iff.mpr stop)]
    exact blank fun _ => w

private theorem Safe.arrive {p : PackedIrProg} {u : PackedIrState}
    (fr : Frames p u.vm.frames) (w : Clear u)
    (h : u.coldMidBlock = false → Ready p u.vm.pc) : Safe p u :=
  ⟨fr,fun _ => w,fun he => he.elim h (fun hl => (stop_leader hl).ready) u rfl w⟩

private theorem Safe.next {p : PackedIrProg} {st u : PackedIrState}
    (fr : Frames p st.vm.frames) (he : u.vm.frames = st.vm.frames) (hc : u.coldMidBlock = false)
    (hn : u.vm.pc = st.vm.pc+1)
    (h : Holds (transfer p.version (facts p st.vm.pc) (p.getSlot st.vm.pc)) u) : Safe p u := by
  refine ⟨he ▸ fr,fun hw => by simp [hc] at hw,fun _ _ => ?_⟩
  rw [hn]
  unfold facts Trace.here atPc
  split
  · exact empty _
  · split
    · exact blank h.clean
    · exact h

private def Keeps (P : PackedIrState → Prop) : PackedStepOutcome → Prop
  | .cont u | .contSpan _ u _ => P u
  | _ => True

private theorem keeps_cond {P : PackedIrState → Prop} {s u : PackedIrState} {n : Nat} {f : Nat → Nat}
    (h : P u) : Keeps P (stepMacroCond s n f u) := by
  unfold stepMacroCond; dsimp only
  repeat' split
  all_goals first | exact trivial | exact h

private theorem keeps_fault {P : PackedIrState → Prop} {s : PackedIrState} {n : Nat}
    {c : ExitCode} {v : VmState} {f : Nat → GuestMem} : Keeps P (stepMacroFaultAt s n c v f) := by
  unfold stepMacroFaultAt; dsimp only
  repeat' split
  all_goals trivial

private theorem frames_pop {p : PackedIrProg} {a : Array CallFrame} (h : Frames p a) :
    Frames p a.pop := by
  intro f hf
  rw [← Array.mem_toList_iff, Array.toList_pop] at hf
  exact h _ (Array.mem_toList_iff.mp (List.dropLast_subset _ hf))

private theorem frames_back {p : PackedIrProg} {a : Array CallFrame} (h : Frames p a) (hp : 0 < a.size) :
    Ready p a.back!.returnPc := by
  apply h
  unfold Array.back!
  rw [getElem!_pos a _ (by omega)]
  exact Array.getElem_mem _

private theorem frames_push {p : PackedIrProg} {a : Array CallFrame} (h : Frames p a)
    {f : CallFrame} (ht : Ready p f.returnPc) : Frames p (a.push f) := by
  intro g hg
  rcases Array.mem_push.mp hg with hg | rfl
  · exact h _ hg
  · exact ht

-- A hot return address immediately follows a call, which has no outgoing facts.
private theorem stop_return {p : PackedIrProg} {pc : Nat}
    (h : transfer p.version (facts p pc) (p.getSlot pc) = { clean := true }) :
    Ready p (pc+1) := by
  intro u he hw _
  rw [he]
  unfold facts Trace.here atPc
  split
  · exact empty _
  · split
    · exact blank fun _ => hw
    · change Holds (transfer p.version (facts p pc) (p.getSlot pc)) u
      rw [h]; exact blank fun _ => hw

-- Reuse the raw call characterization from StackAliasFold (private there).
private theorem decodeAtWithMode_call_rawOpcode_sa (ver : Version) (rawText : ByteArray)
    (pc : Nat) (perm : Bool) (insn : Insn)
    (hdec : decodeAtWithMode ver rawText pc perm = .ok insn)
    (hcall : (∃ tgt, insn = .callImm tgt) ∨ (∃ r, insn = .callReg r)) :
    8 * pc < rawText.size ∧
      (rawText.get! (8 * pc) = 0x85 ∨ rawText.get! (8 * pc) = 0x8d) := by
  unfold decodeAtWithMode at hdec
  dsimp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at hdec
  cases hr : readRawWord rawText pc with
  | none => rw [hr] at hdec; cases hdec
  | some w =>
    rw [hr] at hdec; unfold readRawWord at hr; dsimp only at hr
    split at hr
    · rename_i hle
      injection hr with hw
      have hoff : 8 * pc < rawText.size := by omega
      have hopc : rawText.get! (8 * pc) = w.opc := by
        have hcomm : pc * 8 = 8 * pc := Nat.mul_comm pc 8
        rw [← hw]; dsimp only; rw [hcomm]
      refine ⟨hoff, ?_⟩
      rw [hopc]; dsimp only at hdec
      split at hdec
      all_goals first
        | (left; assumption)
        | (right; assumption)
        | (rcases hcall with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> (repeat (first | split at hdec | cases hdec)))
    · cases hr

private theorem cold {p : PackedIrProg} {sys : SyscallHandler} (hsys : SyscallPcWf sys)
    (st : PackedIrState) (wf : RegsWf st.vm) (fr : Frames p st.vm.frames) (hw : Clear st)
    (i : Insn) (hd : decodeAtWithMode p.version p.rawText st.vm.pc p.version.staticSyscalls = .ok i) :
    Keeps (Safe p) (stepOpView p sys (.ofInsn i) st true) := by
  have ret (hi : (∃ t, i = .callImm t) ∨ (∃ r, i = .callReg r)) : Ready p (st.vm.pc + 1) := by
    apply Stop.ready; intro _
    obtain ⟨h1,h2⟩ := decodeAtWithMode_call_rawOpcode_sa _ _ _ _ _ hd hi
    right; simp [rawTextIsCallOpcode,h1,h2]
  have go {u : PackedIrState} (hf : Frames p u.vm.frames) (w : Clear u)
      (hc : u.coldMidBlock = !p.isLeader u.vm.pc) : Safe p u :=
    Safe.arrive hf w fun h => (stop_leader (by rw [hc] at h; simpa using h)).ready
  obtain ⟨w0,w1⟩ := hw
  cases i with
  | callImm t =>
    simp only [IrOpView.ofInsn,stepOpView]; repeat' split
    all_goals first | exact trivial | exact go (frames_push fr (ret (.inl ⟨_,rfl⟩))) ⟨rfl,rfl⟩ rfl
  | callReg r =>
    simp only [IrOpView.ofInsn,stepOpView]; repeat' split
    all_goals first | exact trivial | exact go (frames_push fr (ret (.inr ⟨_,rfl⟩))) ⟨rfl,rfl⟩ rfl
  | callSyscall x =>
    simp only [IrOpView.ofInsn,stepOpView]; split
    · rename_i vm he
      have hf := (hsys x { st.vm with cu := st.vm.cu-1,pc := st.vm.pc+1 } _ wf he).2.2
      exact go (show Frames p vm.frames from hf ▸ fr) ⟨rfl,rfl⟩ rfl
    · trivial
  | exit =>
    simp only [IrOpView.ofInsn,stepOpView]; split
    · exact go (frames_pop fr) ⟨rfl,rfl⟩ rfl
    · trivial
  | _ =>
    simp only [IrOpView.ofInsn,stepOpView]
    repeat' split
    all_goals first
      | exact trivial
      | exact go fr (by simp [Clear,PackedIrState.setReg,PackedIrState.clearWins,w0,w1,PackedIrState.invalidateWin]) rfl

set_option maxHeartbeats 600000 in
private theorem hot_macro {p : PackedIrProg} {st : PackedIrState} (hc : st.coldMidBlock = false)
    (sys : SyscallHandler) (fr : Frames p st.vm.frames) (k : MacroKind) (sp ct ca r0 r1 r2 r3 : UInt8) (a0 a1 : UInt32)
    (hop : p.getSlot st.vm.pc = .macroOp k sp ct ca r0 r1 r2 r3 a0 a1)
    (ht : Stop p (target p.numSlots st.vm.pc (.macroOp k sp ct ca r0 r1 r2 r3 a0 a1))) :
    Keeps (Safe p) (stepMacroOp p st k sp ct ca r0 r1 r2 r3 a0 a1) := by
  let n := if sp == 0 then 1 else sp.toNat
  have hn : 1 ≤ n ∧ n ≤ max 3 sp.toNat := by
    unfold n; split
    · omega
    · rename_i hh
      have : sp.toNat ≠ 0 := fun e => hh (beq_iff_eq.mpr (UInt8.toNat_inj.mp e))
      omega
  have fall {u : PackedIrState} (h : u.vm.pc = st.vm.pc + n) (hf : u.vm.frames = st.vm.frames)
      (hot : u.coldMidBlock = st.coldMidBlock) : Safe p u := by
    refine ⟨hf ▸ fr,fun e => by simp [hot,hc] at e,fun _ _ => ?_⟩
    rw [h,wide (i:=st.vm.pc) (by omega) (by rw [hop]; simp only [fence]; omega)]
    exact empty _
  by_cases hk : k = .pubkeyEqBranch
  · subst k
    have jump {u : PackedIrState}
        (h : u.vm.pc = ((st.vm.pc : Int) + (n : Int) + (Int16.ofUInt16 a1.toUInt16).toInt).toNat)
        (hf : u.vm.frames = st.vm.frames) (w : Clear u) : Safe p u :=
      Safe.arrive (hf ▸ fr) w fun _ => by rw [h]; exact ht.ready
    unfold stepMacroOp; dsimp only
    unfold n at fall jump
    generalize (if (sp == 0) = true then 1 else sp.toNat) = stride at fall jump ⊢
    repeat' split
    all_goals first
      | exact trivial
      | exact keeps_fault
      | exact keeps_cond (jump rfl rfl ⟨rfl,rfl⟩)
      | exact keeps_cond (fall rfl rfl hc.symm)
  · have ni : ∀ t, p.getSlot st.vm.pc ≠ .callImm t := by rw [hop]; intro _ h; cases h
    have ns : ∀ t, p.getSlot st.vm.pc ≠ .callSyscall t := by rw [hop]; intro _ h; cases h
    have nr : ∀ t, p.getSlot st.vm.pc ≠ .callReg t := by rw [hop]; intro _ h; cases h
    have nx : p.getSlot st.vm.pc ≠ .exit := by rw [hop]; intro; contradiction
    have flow := fun u => stepOpView_hasFlowEdge p sys st u _ rfl ni ns nr nx
    have frames := fun u => stepOpView_nonCall_preserves_frames_and_cold p sys _ (st':=u) hc ni ns nr nx
    have fe (v : Nat) : HasFlowEdge p st.vm.pc v → v = st.vm.pc + n := by
      rw [HasFlowEdge,hop]; cases k <;> first | contradiction | exact id
    simp only [hop,stepOpView] at flow frames
    unfold Keeps; split
    all_goals first
      | exact trivial
      | (rename_i u h; exact fall (fe _ ((flow u).1 h)) ((frames u).1 h).2 (((frames u).1 h).1.trans hc.symm))
      | (rename_i e u sv h; exact fall (fe _ ((flow u).2 e sv h)) ((frames u).2 e sv h).2 (((frames u).2 e sv h).1.trans hc.symm))

private theorem Holds.branch {f : Facts} {s : PackedIrState} (hf : Holds f s)
    (cmp : UInt64) (hc : CmpTrue cmp s.vm) :
    Holds { f with cmp := cmp, clean := true }
      (.clearWins { s.vm with pc := s.vm.pc+1, cu := s.vm.cu-1 }) :=
  ⟨hf.hi,hf.z,hf.o,hc,fun _ => ⟨rfl,rfl⟩⟩

private theorem alu_eq {a b : AluOp} (h : (a == b) = true) : a = b := by
  exact (show ∀ x y : AluOp, (x == y) = true → x = y from by intro x y; cases x <;> cases y <;> decide) a b h

set_option maxHeartbeats 500000 in
private theorem hot {p q : PackedIrProg} (b : Built p q p.numSlots)
    (hs : (p.numSlots+7)/8 ≤ p.leaders.bytes.size) {sys : SyscallHandler} (hsys : SyscallPcWf sys)
    (st : PackedIrState) (wf : RegsWf st.vm) (fr : Frames p st.vm.frames) (hc : st.coldMidBlock = false)
    (hp : st.vm.pc < p.numSlots) (hf : Holds (facts p st.vm.pc) st) :
    Keeps (Safe p) (stepOpView p sys (p.getSlot st.vm.pc) st false) := by
  have ht := stop_target b hs hp
  have jump {u : PackedIrState} (he : u.vm.pc = target p.numSlots st.vm.pc (p.getSlot st.vm.pc))
      (hw : Clear u) (hu : Frames p u.vm.frames) : Safe p u :=
    Safe.arrive hu hw fun _ => by rw [he]; exact ht.ready
  have fall {u : PackedIrState} (h : Holds (transfer p.version (facts p st.vm.pc) (p.getSlot st.vm.pc)) u)
      (hn : u.vm.pc = st.vm.pc + 1) (he : u.vm.frames = st.vm.frames) (hu : u.coldMidBlock = false) :
      Safe p u := Safe.next fr he hu hn h
  have ret := @stop_return p st.vm.pc
  generalize hop : p.getSlot st.vm.pc = op at ht jump fall ret ⊢
  cases op with
  | macroOp k sp ct ca r0 r1 r2 r3 a0 a1 => exact hot_macro hc sys fr _ _ _ _ _ _ _ _ _ _ hop ht
  | empty => trivial
  | ja => exact jump rfl ⟨rfl,rfl⟩ fr
  | callImm t =>
    simp only [stepOpView]; repeat' split
    all_goals first | exact trivial | exact jump rfl ⟨rfl,rfl⟩ (frames_push fr (ret rfl))
  | callReg r =>
    simp only [stepOpView]; repeat' split
    all_goals first | exact trivial | exact Safe.arrive (frames_push fr (ret rfl)) ⟨rfl,rfl⟩ (fun h => (stop_leader (by simpa [PackedIrState.clearWins] using h)).ready)
  | callSyscall x =>
    simp only [stepOpView]; split
    · rename_i vm he
      have hh := (hsys x { st.vm with cu := st.vm.cu-1,pc := st.vm.pc+1 } _ wf he).2
      exact Safe.arrive (show Frames p vm.frames from hh.2 ▸ fr) ⟨rfl,rfl⟩
        (fun _ => by change Ready p vm.pc; rw [hh.1]; exact ret rfl)
    · trivial
  | exit =>
    simp only [stepOpView]; split
    · rename_i h
      exact Safe.arrive (frames_pop fr) ⟨rfl,rfl⟩ fun _ => frames_back fr h
    · trivial
  | jcc64Reg c d s off =>
    simp only [stepOpView, IrOpView.slotSpan, Bool.false_and]
    split
    · exact jump rfl ⟨rfl,rfl⟩ fr
    · rename_i he
      refine fall (hf.branch (key 1 c d s) ?_) rfl rfl rfl
      intro _
      simp only [key,byte0_packLo,byte1_packLo,byte2_packLo,byte3_packLo,jmpCondOfU8_toU8]
      exact Bool.eq_false_iff.mpr he
  | jcc64Imm c d off i =>
    simp only [stepOpView, IrOpView.slotSpan, Bool.false_and]
    split
    · exact jump rfl ⟨rfl,rfl⟩ fr
    · rename_i he
      refine fall (hf.branch (if i == 0 then key 2 c d 0 else 0) ?_) rfl rfl rfl
      split
      · rename_i hi; obtain rfl := eq_of_beq hi
        intro _
        simp only [key,byte0_packLo,byte1_packLo,byte2_packLo,byte3_packLo,jmpCondOfU8_toU8]
        exact Bool.eq_false_iff.mpr he
      · exact fun h => False.elim (h rfl)
  | jcc32Imm | jcc32Reg =>
    simp only [stepOpView, IrOpView.slotSpan, Bool.false_and]
    split
    · exact jump rfl ⟨rfl,rfl⟩ fr
    · exact fall (hf.branch _ hf.cmp) rfl rfl rfl
  | alu64Imm a d i =>
    simp only [stepOpView,IrOpView.slotSpan,Bool.false_and]
    split
    · trivial
    · rename_i v he
      refine fall ?_ rfl rfl rfl
      simp only [transfer]
      split
      · rename_i e; obtain rfl := alu_eq e
        cases he
        apply hf.set wf
        · intro h; exact (show sext32To64 i < 4294967296 from of_decide_eq_true h)
        · intro h; obtain rfl := eq_of_beq h; rfl
        · intro h; obtain rfl := eq_of_beq h; rfl
      · apply hf.set wf
        · intro h
          rcases Bool.or_eq_true_iff.mp h with h|h
          · obtain ⟨ha,hv⟩ := Bool.and_eq_true_iff.mp h
            obtain rfl := alu_eq ha
            cases he; exact high_and _ _ (show sext32To64 i < 4294967296 from of_decide_eq_true hv)
          · obtain ⟨ha,hv⟩ := Bool.and_eq_true_iff.mp h
            obtain rfl := alu_eq ha
            cases he; exact high_shr _ _ (show 32 ≤ (sext32To64 i &&& 63) from of_decide_eq_true hv)
        · simp
        · simp
  | alu64Reg a d s =>
    simp only [stepOpView,IrOpView.slotSpan,Bool.false_and]
    split
    · trivial
    · refine fall ?_ rfl rfl rfl
      simp only [transfer]; split
      · rename_i he e; obtain rfl := alu_eq e
        cases he
        exact hf.set wf _ _ _ _ _ _ (hf.hi _) (hf.z _) (hf.o _)
      · apply hf.set wf <;> simp
  | alu32Imm | alu32Reg =>
    simp only [stepOpView,IrOpView.slotSpan,Bool.false_and]; split
    · trivial
    · rename_i he
      refine fall ?_ rfl rfl rfl
      simp only [transfer]; apply hf.set wf
      · exact narrow_sound _ _ _ _ _ _ he
      · simp
      · simp
  | endian =>
    refine fall ?_ rfl rfl rfl
    simp only [transfer]; apply hf.set wf <;> simp
  | ldx | fastFrameLoad | fastWinLoad =>
    simp only [stepOpView,IrOpView.slotSpan,Bool.false_and]
    repeat' split
    all_goals first
      | exact trivial
      | (refine fall ?_ rfl rfl rfl
         simp only [transfer]; apply hf.set wf
         · rename_i he
           intro hw
           try split at he
           all_goals first | exact loaded hw he | exact win_small hw he
         · simp
         · simp)
  | checkedWindow =>
    simp only [stepOpView,PackedIrState.setWin]; split <;>
      exact fall ⟨hf.hi,hf.z,hf.o,hf.cmp,by simp [transfer]⟩ rfl rfl rfl
  | frameBump => exact fall (empty _) rfl rfl rfl
  | stx | stImm | fastFrameStoreReg | fastFrameStoreImm | fastWinStoreReg | fastWinStoreImm =>
    simp only [stepOpView]; split
    · trivial
    · exact fall (hf.move rfl id) rfl rfl rfl
  | nop c => exact keeps_cond (fall (hf.move rfl id) rfl rfl rfl)
  | lddw | fusedCmpBranch =>
    have wideNext {u : PackedIrState} (he : u.vm.pc = st.vm.pc+2) (hfr : u.vm.frames = st.vm.frames)
        (hhot : u.coldMidBlock = false) : Safe p u := by
      refine ⟨hfr ▸ fr,by simp [hhot],fun _ _ => ?_⟩
      rw [he,wide (i:=st.vm.pc) (by omega) (by rw [hop]; simp only [fence]; omega)]
      exact empty _
    simp only [stepOpView]
    first
      | exact wideNext rfl rfl rfl
      | (split
         · exact trivial
         · split
           · exact trivial
           · refine Safe.arrive fr ⟨rfl,rfl⟩ (fun _ => ?_)
             dsimp only [PackedIrState.clearWins]
             repeat' split
             all_goals first
               | exact ht.ready
               | (intro u he _ _
                  rw [he,wide (i:=st.vm.pc) (by simp [IrOpView.slotSpan]) (by rw [hop]; simp only [IrOpView.slotSpan,fence]; omega)]
                  exact empty _))

private theorem regs {sys : SyscallHandler} (hsys : SyscallPcWf sys) (p : PackedIrProg)
    (st : PackedIrState) (wf : RegsWf st.vm) :
    Keeps (fun u => RegsWf u.vm) (stepPackedIr p sys st) := by
  have step (op : IrOpView) (s : PackedIrState) (c : Bool) (hw : RegsWf s.vm) :
      Keeps (fun u => RegsWf u.vm) (stepOpView p sys op s c) := by
    cases h : stepOpView p sys op s c with
    | cont u => exact (stepOpView_preserves_regsWf p sys hsys op c hw).1 h
    | contSpan e u sv => exact (stepOpView_preserves_regsWf p sys hsys op c hw).2 e sv h
    | _ => trivial
  unfold stepPackedIr; dsimp only
  repeat' split
  all_goals first | exact trivial | exact step _ _ _ wf

private theorem Built.sound {p q : PackedIrProg} (b : Built p q p.numSlots)
    (hs : (p.numSlots+7)/8 ≤ p.leaders.bytes.size) (sys : SyscallHandler) (hsys : SyscallPcWf sys)
    (fuel : Nat) (vm : VmState) (entry : EntryState p vm) :
    OutcomeObsEq (packedSemantics.runFuel q sys fuel vm) (packedSemantics.runFuel p sys fuel vm) := by
  let R := fun a s : PackedIrState => a = s ∧ RegsWf s.vm ∧ Safe p s
  apply runFuel_obsEq_of_stepRel R (fun _ _ h => congrArg PackedIrState.vm h.1)
  · rintro s _ ⟨rfl,wf,safe⟩
    obtain ⟨fr,cl,hsafe⟩ := safe
    have he : stepPackedIr q sys s = stepPackedIr p sys s ∧ Keeps (Safe p) (stepPackedIr p sys s) := by
      unfold stepPackedIr
      rw [b.hdr.numSlots_eq,b.hdr.isLeader_eq,b.emp,b.hdr.version_eq,b.hdr.rawText_eq]
      split; · exact ⟨rfl,trivial⟩
      split; · exact ⟨rfl,trivial⟩
      rename_i hc hp
      have lt : s.vm.pc < p.numSlots := by omega
      split
      · rename_i coldState
        split; · exact ⟨rfl,trivial⟩
        split
        · rename_i i hd
          exact ⟨stepOpView_congr_prog _ _ _ _ _ _ b.hdr b.emp
            (fun ⟨_,_,_,_,_,_,_,_,_,_,h⟩ => by cases i <;> cases h),
            cold hsys s wf fr (cl (Bool.and_eq_true_iff.mp coldState).1) i hd⟩
        · exact ⟨rfl,trivial⟩
      · rename_i hotState
        have hf := hsafe (by cases h : s.coldMidBlock <;> simp_all [h]) lt
        let u := { s with coldMidBlock := false }
        have hu : Holds (facts p u.vm.pc) u := hf.move rfl id
        exact ⟨b.step sys u hc wf lt hu,hot b hs hsys u wf fr rfl lt hu⟩
    rw [he.1]
    have r := regs hsys p s wf
    have h := he.2
    cases e : stepPackedIr p sys s <;> rw [e] at h r
    · exact ⟨rfl,r,h⟩
    · exact ⟨rfl,⟨rfl,r,h⟩,fun _ => rfl⟩
    · exact ⟨rfl,rfl⟩
    · exact ⟨rfl,rfl,rfl,fun _ => rfl⟩
  · refine ⟨rfl,entry.regsWf,Safe.arrive ?_ ⟨rfl,rfl⟩ (fun _ => ?_)⟩
    · change Frames p vm.frames
      rw [entry.frames]; simp [Frames]
    · change Ready p vm.pc
      rw [entry.pc]; exact (stop_entry p hs).ready

private theorem run_spec (p : PackedIrProg) : Built p (run p) p.numSlots ∨ run p = p := by
  unfold run; split
  · rename_i hs
    cases h : scan p p.numSlots 0 0 (p.leaders.set p.entryPc) {} p with
    | none => exact .inr rfl
    | some q => exact .inl (scan_spec p hs.1 _ 0 p q (by omega)
        ⟨.refl _,fun _ => by simp,fun _ h => by omega⟩ h)
  · exact .inr rfl

/-- Every interior slot of a macro stays available for replay. -/
theorem inside (p : PackedIrProg) (i j : Nat) {kind sp ct ca r0 r1 r2 r3 a0 a1}
    (he : p.getSlot i = .macroOp kind sp ct ca r0 r1 r2 r3 a0 a1)
    (hj : i < j) (hk : j ≤ i + sp.toNat) : (run p).getSlot j = p.getSlot j := by
  rcases run_spec p with b | e
  · exact b.protected hj (by rw [he]; simp only [fence]; omega)
  · rw [e]

inductive Edit : IrOpView → IrOpView → Prop where
  | keep (op) : Edit op op
  | mov (d s) : Edit (.nop 1) (.alu32Reg .mov d s)
  | imm (c d off i u) (h : u = .nop 1 ∨ u = .ja off ∨ u = .ja 0) :
      Edit u (.jcc64Imm c d off i)
  | reg (c d s off u) (h : u = .nop 1 ∨ u = .ja off ∨ u = .ja 0) :
      Edit u (.jcc64Reg c d s off)

/-- The operand and branch alternatives of the scan, independent of facts. -/
theorem slots (p : PackedIrProg) (i : Nat) : Edit ((run p).getSlot i) (p.getSlot i) := by
  rcases run_spec p with b | e
  · rw [b.slot]; split
    · unfold result
      generalize p.getSlot i = op
      cases op with
      | alu32Reg a d s =>
        cases a <;> simp only [patch] <;> try exact .keep _
        split <;> first | exact .keep _ | exact .mov _ _
      | jcc64Imm | jcc64Reg =>
        simp only [patch, branch]
        repeat' split
        all_goals first | exact .keep _ | exact .imm _ _ _ _ _ (by simp) | exact .reg _ _ _ _ _ (by simp)
      | _ => exact .keep _
    · exact .keep _
  · rw [e]; exact .keep _

theorem final_edit (p : PackedIrProg) :
    (run p).getSlot (p.numSlots - 1) = p.getSlot (p.numSlots - 1) ∨
      (run p).getSlot (p.numSlots - 1) = .nop 1 := by
  by_cases h : endsOpen p = false
  · have e := slots p (p.numSlots - 1)
    unfold endsOpen at h
    generalize p.getSlot (p.numSlots - 1) = op at h e ⊢
    generalize (run p).getSlot (p.numSlots - 1) = u at e ⊢
    cases e <;> first | exact .inl rfl | exact .inr rfl | cases h
  · rw [show run p = p from ite_eq_right (fun hu => h hu.2.2.2.2)]
    exact .inl rfl

#trjitt_verify_axioms final_edit
#trjitt_verify_axioms inside
#trjitt_verify_axioms slots

theorem header (p : PackedIrProg) : ProgHeaderEq (run p) p := by
  rcases run_spec p with b | e
  · exact b.hdr
  · rw [e]; exact .refl _
/-! Lower the scan to scalar loop parameters. The decoder laws below allow
reading just the fields consumed by each tag, including noncanonical words. -/

@[inline] private def destWord (n pc : Nat) (lo hi : UInt64) : Nat :=
  let off := Int16.ofUInt16 (half2 lo)
  match byte0 lo with
  | 10 | 11 | 12 | 13 | 14 => jumpTargetPc pc off
  | 15 => (word0 hi).toNat
  | 28 => jumpTargetPc (pc+1) off
  | t =>
    if t ≥ 29 then
      target n pc (.macroOp (MacroKind.ofU8 (byte1 lo)) (byte2 lo) ((byte3 lo) &&& 15) ((byte3 lo) >>> 4)
        (half2 lo).toUInt8 ((half2 lo) >>> 8).toUInt8 (half3 lo).toUInt8 ((half3 lo) >>> 8).toUInt8 (word0 hi) (word1 hi))
    else n

@[inline] private def fenceWord (pc lim : Nat) (lo : UInt64) : Nat :=
  match byte0 lo with
  | 6 | 28 => max lim (pc + 2)
  | t => if t ≥ 29 then max lim (pc + max 3 (byte2 lo).toNat) else lim

@[inline] private def editWord (ver : Version) (f : Facts) (lo hi : UInt64) : Option IrOpView :=
  let off := Int16.ofUInt16 (half2 lo)
  let d := byte2 lo
  let s := byte3 lo
  match byte0 lo with
  | 4 => patch ver f (.alu32Reg (aluOpOfU8 (byte1 lo)) d s)
  | 11 => branch (resolve f (jmpCondOfU8 (byte1 lo)) d (Int32.ofUInt32 (word0 hi))) f.clean off
  | 12 => branch (compareKey f.cmp 1 (jmpCondOfU8 (byte1 lo)) d s) f.clean off
  | _ => none

-- Inline this continuation so that the transfer never allocates a tuple.
private abbrev More := UInt16 → UInt16 → UInt16 → UInt64 → Bool → Option ByteArray

@[inline] private def send (next : More) (f : Facts) :=
  next f.zeroHigh32 f.zero f.one f.cmp f.clean

@[inline] private def drive (ver : Version) (f : Facts) (lo hi : UInt64) (next : More) : Option ByteArray :=
  let d := byte2 lo
  let s := byte3 lo
  let k := byte1 lo
  match byte0 lo with
  | 1 => send next (transfer ver f (.alu64Imm (aluOpOfU8 k) d (Int32.ofUInt32 (word0 hi))))
  | 2 => send next (transfer ver f (.alu64Reg (aluOpOfU8 k) d s))
  | 3 => send next (write f d (aluNarrow ver true (aluOpOfU8 k)) false false)
  | 4 => send next (write f d (aluNarrow ver false (aluOpOfU8 k)) false false)
  | 5 => send next (write f d false false false)
  | 7 | 21 => send next (write f d (memWidthOfU8 k != .b8) false false)
  | 25 => send next (write f d (memWidthOfU8 (k >>> 1) != .b8) false false)
  | 8 | 9 | 19 | 22 | 23 | 26 | 27 => send next f
  | 10 | 15 | 16 | 17 | 18 => send next ({ clean := true })
  | 11 => send next ({ f with cmp := if Int32.ofUInt32 (word0 hi) == 0 then key 2 (jmpCondOfU8 k) d 0 else 0, clean := true })
  | 12 => send next ({ f with cmp := key 1 (jmpCondOfU8 k) d s, clean := true })
  | 13 | 14 => send next ({ f with clean := true })
  | 24 => send next ({ f with clean := false })
  | _ => send next {}

private theorem words (next : More) (n pc lim : Nat) (ver : Version) (f : Facts) (lo hi : UInt64) :
    destWord n pc lo hi = target n pc (decodeSlot lo hi) ∧
    fenceWord pc lim lo = fence pc lim (decodeSlot lo hi) ∧
    editWord ver f lo hi = patch ver f (decodeSlot lo hi) ∧
    drive ver f lo hi next = send next (transfer ver f (decodeSlot lo hi)) := by
  unfold decodeSlot destWord fenceWord editWord drive
  dsimp only
  generalize byte0 lo = t
  match hx : t.toNat with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 =>
    have e : UInt8.ofNat t.toNat = t := UInt8.ofNat_toNat
    rw [hx] at e
    rw [← e]
    exact ⟨rfl,rfl,rfl,rfl⟩
  | m+29 =>
    have ht : t ≥ 29 := by change 29 ≤ t.toNat; omega
    repeat' first
      | (rename_i e; rw [e] at ht; exact absurd ht (by decide))
      | (exact ⟨rfl,rfl,rfl,rfl⟩)
      | (split; all_goals try contradiction)


@[inline] private def mark (b : ByteArray) (t : Nat) : ByteArray :=
  let j := t / 8
  if j < b.size then b.set! j (b.get! j ||| (1 : UInt8) <<< (t%8).toUInt8) else b

private theorem mark_eq (bs : BitSet) (t : Nat) : mark bs.bytes t = (bs.set t).bytes := by
  cases bs; unfold mark BitSet.set; dsimp only; split <;> rfl

@[inline] private def replaceWord (b : ByteArray) (pc : Nat) (lo : UInt64) : ByteArray :=
  let i := 16 * pc
  if i+16 ≤ b.size then writeU64LE (writeU64LE b i lo) (i+8) 0 else b

@[inline] private def emitDecision (b : ByteArray) (pc : Nat) (code : UInt8) (cl : Bool) (off : Int16) : ByteArray :=
  if code == 0 then b
  else if code == 2 then replaceWord b pc (packLo 10 0 0 0 off.toUInt16 0)
  else replaceWord b pc (if cl then 275 else 10)

@[noinline] private def editIf (ver : Version) (b : ByteArray) (pc : Nat)
    (h z o : UInt16) (cmp : UInt64) (cl : Bool) (lo hi : UInt64) : ByteArray :=
  let d := byte2 lo
  let s := byte3 lo
  let c := jmpCondOfU8 (byte1 lo)
  let off := Int16.ofUInt16 (half2 lo)
  match byte0 lo with
  | 11 => emitDecision b pc (resolve ⟨h,z,o,cmp,cl⟩ c d (Int32.ofUInt32 (word0 hi))) cl off
  | 12 => emitDecision b pc (compareKey cmp 1 c d s) cl off
  | 4 =>
    match aluOpOfU8 (byte1 lo) with
    | .mov => if cl && !ver.explicitSignExt && d == s && hit h d then replaceWord b pc 275 else b
    | _ => b
  | _ => b

@[inline] private def editBytes (ver : Version) (b : ByteArray) (pc : Nat)
    (h z o : UInt16) (cmp : UInt64) (cl : Bool) (lo hi : UInt64) : ByteArray :=
  match byte0 lo with
  | 4 => if cl && h != 0 then editIf ver b pc h z o cmp cl lo hi else b
  | 11 => if cmp == 0 && (h ||| z ||| o) == 0 then b else editIf ver b pc h z o cmp cl lo hi
  | 12 => if cmp == 0 then b else editIf ver b pc h z o cmp cl lo hi
  | _ => b

private theorem decision_eq (p : PackedIrProg) (pc : Nat) (code : UInt8) (cl : Bool) (off : Int16) :
    emitDecision p.slots pc code cl off = (emit p pc (branch code cl off)).slots := by
  unfold emitDecision branch
  split
  · rfl
  split
  · simp only [emit,PackedIrProg.setSlot,replaceWord,encodeSlot]; split <;> rfl
  cases cl <;> simp only [emit,PackedIrProg.setSlot,replaceWord,encodeSlot,Bool.false_eq_true, ↓reduceIte] <;> split <;> rfl

private theorem cmp_nil (tag : UInt8) (ht : tag ≠ 0) (c : JmpCond) (d s : Reg) :
    compareKey 0 tag c d s = 0 := by
  have kn (a : JmpCond) : (0 == key tag a d s) = false := by
    apply beq_eq_false_iff_ne.mpr
    intro e
    have hb := congrArg byte0 e.symm
    rw [key,byte0_packLo] at hb
    exact ht hb
  simp [compareKey,kn]

private theorem edits_eq (p : PackedIrProg) (ver : Version) (pc : Nat) (f : Facts) (lo hi : UInt64) :
    editBytes ver p.slots pc f.zeroHigh32 f.zero f.one f.cmp f.clean lo hi =
      (emit p pc (editWord ver f lo hi)).slots := by
  unfold editBytes editWord editIf; dsimp only
  generalize byte0 lo = t
  split
  · split
    · cases aluOpOfU8 (byte1 lo) <;> try rfl
      simp only [patch]; split
      · simp only [emit,PackedIrProg.setSlot,replaceWord,encodeSlot]; split <;> rfl
      · rfl
    · rename_i hn
      cases aluOpOfU8 (byte1 lo) <;> try rfl
      simp only [patch]; split
      · rename_i hm
        simp only [Bool.and_eq_true] at hm
        obtain ⟨⟨⟨h,_⟩,_⟩,hh⟩ := hm
        apply False.elim; apply hn
        have hz : f.zeroHigh32 ≠ 0 := by intro he; simp [hit,he] at hh
        simp [hz,h]
      · rfl
  · split
    · rename_i hn
      simp at hn
      simp [resolve,hn,hn.1,hn.2.1.1,hn.2.1.2,hn.2.2,hit,cmp_nil 2 (by decide),branch,emit]
    · exact decision_eq _ _ _ _ _
  · split
    · rename_i he
      rw [eq_of_beq he,cmp_nil 1 (by decide)]; rfl
    · exact decision_eq _ _ _ _ _
  · rfl

@[inline] private def bitsAt (b : @& ByteArray) (pc : UInt32) : Bool :=
  let j := (pc / 8).toNat
  ((b.get! j >>> (pc % 8).toUInt8) &&& 1) == 1

@[inline] private def called (b : @& ByteArray) (pc : UInt32) : Bool :=
  let j := ((pc - 1) * 8).toNat
  b.get! j == 0x85 || b.get! j == 0x8d

private theorem empty_byte (b : ByteArray) (i : Nat) (hn : ¬i < b.size) : b.get! i = 0 := by
  change b.data[i]! = 0
  rw [getElem!_neg b.data i hn]
  rfl

private theorem bitsAt_eq {i : Nat} (h : i < 2^28) (bs : BitSet) :
    bitsAt bs.bytes i.toUInt32 = bs.test i := by
  have eq : i.toUInt32.toNat = i := by exact Nat.mod_eq_of_lt (Nat.lt_trans h (show (2:Nat)^28 < 2^32 by decide))
  have e8 : (i.toUInt32 % 8).toUInt8 = (i % 8).toUInt8 := by
    apply UInt8.toNat_inj.mp; rw [UInt32.toNat_toUInt8,UInt32.toNat_mod,eq]; rfl
  unfold bitsAt BitSet.test
  rw [e8,UInt32.toNat_div,eq]
  change (((bs.bytes.get! (i/8) >>> (i%8).toUInt8) &&& 1) == 1) = _
  dsimp only
  split
  · rfl
  · rename_i hh; rw [empty_byte _ _ hh]; simp

private theorem called_eq {i : Nat} (h : i < 2^28) (p : PackedIrProg) (hp : 0 < i) :
    called p.rawText i.toUInt32 = rawTextIsCallOpcode p (i-1) := by
  have eq : i.toUInt32.toNat = i := by exact Nat.mod_eq_of_lt (Nat.lt_trans h (show (2:Nat)^28 < 2^32 by decide))
  have es : ((i.toUInt32 - 1) * 8).toNat = 8 * (i-1) := by
    rw [UInt32.toNat_mul,UInt32.toNat_sub_of_le _ _ (by rw [UInt32.le_iff_toNat_le,eq]; exact hp),eq]
    change ((i - 1) * 8) % (2^32) = _
    rw [Nat.mod_eq_of_lt (by omega),Nat.mul_comm]
  unfold called rawTextIsCallOpcode; rw [es]; dsimp only; split
  · rfl
  · rename_i hh; rw [empty_byte _ _ hh]; rfl

private theorem wordsAt {p : PackedIrProg} {i : Nat}
    (sz : p.slots.size = 16 * p.numSlots) (n : p.numSlots < 2^28) (h : i < p.numSlots) :
    FastByteSlab.baReadU64LE p.slots (i.toUInt32 * 16).toNat = (p.getSlotRaw i).1 ∧
    FastByteSlab.baReadU64LE p.slots (i.toUInt32 * 16 + 8).toNat = (p.getSlotRaw i).2 := by
  have eq : i.toUInt32.toNat = i := by exact Nat.mod_eq_of_lt (Nat.lt_trans (Nat.lt_trans h n) (show (2:Nat)^28 < 2^32 by decide))
  have e : (i.toUInt32 * 16).toNat = 16 * i := by
    rw [UInt32.toNat_mul,eq]; change (i*16) % (2^32) = _
    rw [Nat.mod_eq_of_lt (by omega),Nat.mul_comm]
  rw [UInt32.toNat_add,e, PackedIrProg.getSlotRaw_eq_fast]
  unfold PackedIrProg.getSlotRawFast
  simp only [show 16*i + 16 ≤ p.slots.size by omega,↓reduceIte]
  refine ⟨trivial,?_⟩
  change FastByteSlab.baReadU64LE p.slots ((16*i+8) % (2^32)) = _
  rw [Nat.mod_eq_of_lt (by omega)]

@[inline] private def jump32 (pc : Nat) (off : Int16) : Nat :=
  ((Int32.ofInt pc + 1 + off.toInt32).toInt).toNat

private theorem jump32_eq {pc : Nat} (hp : pc ≤ 2^28) (off : Int16) :
    jump32 pc off = jumpTargetPc pc off := by
  have lo := Int16.le_toInt off
  have hi := Int16.toInt_lt off
  unfold jump32 jumpTargetPc
  rw [Int32.toInt_add,Int32.toInt_add]
  simp only [Int32.toInt_ofInt, Int16.toInt_toInt32, Int32.toInt_one]
  have p0 : (pc : Int).bmod Int32.size = pc := by
    rw [show Int32.size = 2^32 by decide]
    exact Int.bmod_eq_of_le (by omega) (by omega)
  have p1 : ((pc : Int)+1).bmod (2^32) = pc+1 := Int.bmod_eq_of_le (by omega) (by omega)
  rw [p0,p1,Int.bmod_eq_of_le (by omega) (by omega)]

@[inline] private def jumpDest (n pc : Nat) (lo hi : UInt64) :=
  let tag := byte0 lo
  match tag with
  | 10 | 11 | 12 | 13 | 14 => jump32 pc (Int16.ofUInt16 (half2 lo))
  | 28 => jump32 (pc+1) (Int16.ofUInt16 (half2 lo))
  | _ => destWord n pc lo hi

private theorem jumpDest_eq {pc : Nat} (hp : pc < 2^28) (n : Nat) (lo hi : UInt64) :
    jumpDest n pc lo hi = destWord n pc lo hi := by
  unfold jumpDest; dsimp only; split
  all_goals first | rfl | (rename_i e; rw [jump32_eq (by omega)]; unfold destWord; rw [e]; rfl)

-- A non-control slot has no extra mark. Keep the target arithmetic,
-- backward-edge check and bit insertion out of the common data path.
@[inline] private def mark32 (b : ByteArray) (t : UInt32) : ByteArray :=
  let j := (t / 8).toNat
  if j < b.size then b.set! j (b.get! j ||| (1 : UInt8) <<< (t % 8).toUInt8) else b

private theorem mark32_eq (b : ByteArray) (t : Nat) (h : t < 2^28) :
    mark32 b t.toUInt32 = mark b t := by
  have ht : t.toUInt32.toNat = t := Nat.mod_eq_of_lt (Nat.lt_trans h (show (2:Nat)^28 < 2^32 by decide))
  have e8 : (t.toUInt32 % 8).toUInt8 = (t % 8).toUInt8 := by
    apply UInt8.toNat_inj.mp; rw [UInt32.toNat_toUInt8,UInt32.toNat_mod,ht]; rfl
  unfold mark32 mark
  rw [e8,UInt32.toNat_div,ht]; rfl

@[noinline] private def landing (p : @& PackedIrProg) (pc : Nat) (lo hi : UInt64)
    (marks : ByteArray) : ByteArray :=
  let t := jumpDest p.numSlots pc lo hi
  if t < p.numSlots then
    if t ≤ pc && !bitsAt p.leaders.bytes t.toUInt32 then ByteArray.empty
    else mark32 marks t.toUInt32
  else marks

private theorem landing_eq (p : PackedIrProg) (pc : Nat) (hp : pc < p.numSlots)
    (hs : p.numSlots < 2^28) (lo hi : UInt64) (marks : ByteArray) :
    landing p pc lo hi marks =
    let t := destWord p.numSlots pc lo hi
    if t ≤ pc && !p.isLeader t then ByteArray.empty else if t < p.numSlots then mark marks t else marks := by
  unfold landing; dsimp only; rw [jumpDest_eq (Nat.lt_trans hp hs)]
  generalize destWord p.numSlots pc lo hi = t
  by_cases h : t < p.numSlots
  · simp only [h,↓reduceIte,bitsAt_eq (Nat.lt_trans h hs) p.leaders,mark32_eq _ _ (Nat.lt_trans h hs)]
    rfl
  · have he : ¬ t ≤ pc := by omega
    simp [he,h]

@[inline] private def visit (p : @& PackedIrProg) (pc : Nat) (lo hi : UInt64)
    (marks : ByteArray) : ByteArray :=
  let tag := byte0 lo
  if (10 ≤ tag && tag ≤ 15) || 28 ≤ tag then landing p pc lo hi marks else marks

private theorem visit_eq (p : PackedIrProg) (pc : Nat) (hp : pc < p.numSlots) (hs : pc < 2^28) (lo hi : UInt64)
    (marks : ByteArray) : visit p pc lo hi marks = landing p pc lo hi marks := by
  unfold visit; dsimp only; split
  · rfl
  · rename_i no
    have ht : destWord p.numSlots pc lo hi = p.numSlots := by
      unfold destWord; dsimp only
      simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,not_or] at no
      have low : ¬byte0 lo ≥ 29 := by change ¬ (29:UInt8).toNat ≤ (byte0 lo).toNat; have : ¬ (28:Nat) ≤ (byte0 lo).toNat := no.2; change ¬ (29:Nat) ≤ (byte0 lo).toNat; omega
      split <;> first
        | (rename_i e; rw [e] at no; exact False.elim (no.1 (by decide)))
        | (rename_i e; rw [e] at no; exact False.elim (no.2 (by decide)))
        | exact ite_eq_right low
    simp [landing,jumpDest_eq hs,ht,Nat.not_le_of_gt hp]

@[noinline] private def wideEnd (pc lim : UInt32) (lo : UInt64) : UInt32 :=
  (fenceWord pc.toNat lim.toNat lo).toUInt32

@[inline] private def boundary (pc lim : UInt32) (lo : UInt64) : UInt32 :=
  if byte0 lo == 6 || 28 ≤ byte0 lo then wideEnd pc lim lo else lim

private theorem boundary_eq (pc lim : UInt32) (lo : UInt64) :
    boundary pc lim lo = (fenceWord pc.toNat lim.toNat lo).toUInt32 := by
  unfold boundary; split
  · rfl
  · rename_i he
    simp only [Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq,not_or] at he
    have h : ¬byte0 lo ≥ 29 := by
      have h : ¬28 ≤ (byte0 lo).toNat := he.2
      change ¬29 ≤ (byte0 lo).toNat; omega
    unfold fenceWord; split
    · rename_i e; exact False.elim (he.1 e)
    · rename_i e; rw [e] at he; exact False.elim (he.2 (by decide))
    · rw [ite_eq_right h]; exact UInt32.ofNat_toNat.symm

private theorem fence_small (pc lim : Nat) (hp : pc < 2^28) (hl : lim < 2^32) (op : IrOpView) :
    fence pc lim op < 2^32 := by
  unfold fence; split
  · omega
  · omega
  · rename_i sp _ _ _ _ _ _ _ _
    have : sp.toNat < 256 := sp.toBitVec.isLt
    omega
  · exact hl

private def rapid (p : @& PackedIrProg) (stop idx lim : UInt32)
    (marks : ByteArray) (h z o : UInt16) (cmp : UInt64) (cl : Bool) (slots : ByteArray) : Option ByteArray :=
  if idx ≥ stop then some slots else
    let pc := idx.toNat
    let lo := FastByteSlab.baReadU64LE p.slots (idx * 16).toNat
    let hi := FastByteSlab.baReadU64LE p.slots (idx * 16 + 8).toNat
    let wipe := decide (idx ≤ lim) || bitsAt marks idx || called p.rawText idx
    let marks' := visit p pc lo hi marks
    if marks'.size == 0 then none
    else
      let f := Facts.mk (if wipe then 0 else h) (if wipe then 0 else z) (if wipe then 0 else o)
        (if wipe then 0 else cmp) (if idx ≤ lim then false else cl)
      let slots' := editBytes p.version slots pc f.zeroHigh32 f.zero f.one f.cmp f.clean lo hi
      drive p.version f lo hi fun h' z' o' c' w' =>
        rapid p stop (idx+1) (boundary idx lim lo) marks' h' z' o' c' w' slots'
termination_by stop.toNat - idx.toNat
decreasing_by
  have hs := UInt32.toNat_lt stop
  have hlt : idx.toNat < stop.toNat := by
    apply Nat.lt_of_not_ge
    intro he; exact (by assumption : ¬idx ≥ stop) he
  rw [UInt32.toNat_add,show (1:UInt32).toNat = 1 by rfl,Nat.mod_eq_of_lt (by omega)]
  omega

private theorem rapid_eq (p : PackedIrProg) (sz : p.slots.size = 16 * p.numSlots) (n : p.numSlots < 2^28) :
    ∀ fuel (pc : Nat) lim (bs : BitSet) (f : Facts) slots,
    pc + fuel ≤ p.numSlots → (p.numSlots+7)/8 ≤ bs.bytes.size → lim < 2^32 → (rapid p (pc+fuel).toUInt32 pc.toUInt32 lim.toUInt32 bs.bytes f.zeroHigh32 f.zero f.one f.cmp f.clean slots).map (fun b => { p with slots := b }) =
      scan p fuel pc lim bs f { p with slots := slots }
  | 0, pc, _, _, _, _, _, _, _ => by rw [rapid,ite_eq_left (show pc.toUInt32 ≥ (pc+0).toUInt32 from Nat.le_refl _)]; rfl
  | fuel+1, pc, lim, bs, f, slots, hpc, hbs, hl => by
    have hs : ¬pc.toUInt32 ≥ (pc+(fuel+1)).toUInt32 := by
      change ¬(pc+(fuel+1)) % (2^32) ≤ pc % (2^32)
      rw [Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]
      omega
    rw [rapid, ite_eq_right hs, scan,show pc+(fuel+1) = pc+1+fuel by omega]
    dsimp only
    have hp : pc < p.numSlots := by omega
    have h32 := Nat.lt_trans hp n
    obtain ⟨el,eh⟩ := wordsAt sz n hp
    have et : pc.toUInt32.toNat = pc := by exact Nat.mod_eq_of_lt (Nat.lt_trans h32 (show (2:Nat)^28 < 2^32 by decide))
    have en : pc.toUInt32 + 1 = (pc+1).toUInt32 := by apply UInt32.toNat_inj.mp; rw [UInt32.toNat_add,et]; rfl
    have wipe : (decide (pc ≤ lim) || bs.test pc || called p.rawText pc.toUInt32) =
        (decide (pc ≤ lim) || bs.test pc || rawTextIsCallOpcode p (pc-1)) := by
      by_cases h : pc = 0
      · subst pc; simp
      · rw [called_eq h32 p (by omega)]
    have elm : lim.toUInt32.toNat = lim := Nat.mod_eq_of_lt hl
    have cmp : (pc.toUInt32 ≤ lim.toUInt32) = (pc ≤ lim) := by rw [propext UInt32.le_iff_toNat_le,et,elm]
    rw [el,eh,boundary_eq,et,elm,en,bitsAt_eq h32 bs]
    simp only [cmp,wipe]
    let lo := (p.getSlotRaw pc).1
    let hi := (p.getSlotRaw pc).2
    let x := atPc p pc lim bs f
    have laws := fun k => words k p.numSlots pc lim p.version x lo hi
    obtain ⟨hd,hf,he,_⟩ := laws (fun _ _ _ _ _ => none)
    change destWord _ _ _ _ = target _ _ (p.getSlot pc) at hd
    rw [visit_eq _ _ hp h32,landing_eq p pc hp n]; dsimp only; rw [hd]
    by_cases hbad : (decide (target p.numSlots pc (p.getSlot pc) ≤ pc) && !p.isLeader (target p.numSlots pc (p.getSlot pc))) = true
    · rw [ite_eq_left hbad,ite_eq_left hbad]; rfl
    · have ok (t : Nat) : ((if t < p.numSlots then mark bs.bytes t else bs.bytes).size == 0) = false := by
        rw [mark_eq]; split <;> simp only [BitSet.size_set,beq_eq_false_iff_ne] <;> omega
      simp only [hbad,Bool.false_eq_true,↓reduceIte,ok]
      have xf : x = Facts.mk
          (if decide (pc ≤ lim) || bs.test pc || rawTextIsCallOpcode p (pc-1) then 0 else f.zeroHigh32)
          (if decide (pc ≤ lim) || bs.test pc || rawTextIsCallOpcode p (pc-1) then 0 else f.zero)
          (if decide (pc ≤ lim) || bs.test pc || rawTextIsCallOpcode p (pc-1) then 0 else f.one)
          (if decide (pc ≤ lim) || bs.test pc || rawTextIsCallOpcode p (pc-1) then 0 else f.cmp)
          (if pc ≤ lim then false else f.clean) := by
        unfold x atPc; split <;> rename_i e <;> simp [e] <;> split <;> rfl
      have hn : ∀ k, drive p.version x lo hi k = send k (transfer p.version x (p.getSlot pc)) :=
        fun k => (laws k).2.2.2
      conv at he => lhs; rw [xf]
      conv at hn => intro k; lhs; rw [xf]
      have ed := edits_eq { p with slots := slots } p.version pc x lo hi
      rw [xf] at ed
      dsimp only at ed
      rw [ed,he,hf,hn]
      let op := p.getSlot pc
      let t := target p.numSlots pc op
      let bs' := if t < p.numSlots then bs.set t else bs
      let q := emit { p with slots := slots } pc (patch p.version x op)
      have hq : { p with slots := q.slots } = q := by
        unfold q emit; split
        · unfold PackedIrProg.setSlot; dsimp only; repeat' split <;> rfl
        · rfl
      have eq := rapid_eq p sz n fuel (pc+1) (fence pc lim op) bs' (transfer p.version x op) q.slots (by omega)
        (by unfold bs'; split; · rw [BitSet.size_set]; exact hbs
            exact hbs) (fence_small pc lim h32 hl op)
      rw [hq] at eq
      have bytes : bs'.bytes = if t < p.numSlots then (bs.set t).bytes else bs.bytes := by
        unfold bs'; split <;> rfl
      rw [bytes] at eq
      rw [← mark_eq] at eq
      unfold op at eq
      exact eq

private def fastRun (p : PackedIrProg) : PackedIrProg :=
  if p.slots.size = 16 * p.numSlots ∧ (p.numSlots+7)/8 ≤ p.leaders.bytes.size ∧
      p.numSlots < 2^28 ∧ p.rawText.size = 8 * p.numSlots ∧ endsOpen p = false then
    let bs := p.leaders.set p.entryPc
    ((rapid p (0+p.numSlots).toUInt32 0 0 bs.bytes 0 0 0 0 false p.slots).map (fun b => { p with slots := b })).getD p
  else p

@[csimp] private theorem run_fast : run = fastRun := by
  funext p
  unfold fastRun; split
  · rename_i h
    rw [run,ite_eq_left h]
    exact congrArg (fun x : Option PackedIrProg => x.getD p)
      (rapid_eq p h.1 h.2.2.1 _ 0 0 (p.leaders.set p.entryPc) {} p.slots (by omega)
        (by rw [BitSet.size_set]; exact h.2.1) (by decide)).symm
  · rename_i h; rw [run,ite_eq_right h]
#trjitt_verify_axioms run_fast

/-- A single forward scan with no global CFG and no executable proof obligations. -/
def knownBitsElide : VerifiedPackedPass packedSemantics.runFuel where
  name := "knownBitsElide"
  run := run
  entryPc_eq := fun p => (header p).entryPc_eq
  wf := fun p => (header p).wf
  sound := by
    intro p sys hs fuel vm he
    unfold run; split
    · rename_i sz
      cases h : scan p p.numSlots 0 0 (p.leaders.set p.entryPc) {} p with
      | none => exact OutcomeObsEq.refl _
      | some q => exact (scan_spec p sz.1 _ 0 p q (by omega)
          ⟨.refl _,fun _ => by simp,fun _ h => by omega⟩ h).sound sz.2.1 sys hs fuel vm he
    · exact OutcomeObsEq.refl _

#trjitt_verify_axioms knownBitsElide
#trjitt_verify_axioms header

/-! Non-vacuity and entry barriers. -/
private def sample (v : Version) (ops : List IrOpView) : PackedIrProg :=
  let n := ops.length
  let p : PackedIrProg := {
    version := v
    entryPc := 0
    numSlots := n
    slots := zeroByteArray (16*n)
    leaders := (BitSet.empty n).set 0
    rawText := zeroByteArray (8*n) }
  ops.zipIdx.foldl (fun q (op,pc) => q.setSlot pc op) p

private def exampleProg := sample .v0 [
  .jcc64Reg .lt 2 3 7,
  .jcc64Reg .lt 2 3 6,
  .jcc64Reg .ge 2 3 5,
  .ldx .b4 4 2 0,
  .alu32Reg .mov 4 4,
  .alu64Imm .mov 1 0,
  .jcc64Imm .eq 1 1 0,
  .alu64Imm .mov 1 1,
  .jcc64Imm .eq 1 0 1,
  .exit ]

set_option maxRecDepth 8192 in
theorem fires :
    (run exampleProg).getSlot 1 = .nop 1 ∧
    (run exampleProg).getSlot 2 = .ja 5 ∧
    (run exampleProg).getSlot 4 = .nop 1 ∧
    (run exampleProg).getSlot 6 = .ja 1 ∧
    (run exampleProg).getSlot 8 = .jcc64Imm .eq 1 0 1 := by decide

theorem sign_and_kill :
    (run (sample .v2 [.jcc64Reg .lt 2 3 2,.ldx .b4 2 4 0,.alu32Reg .mov 2 2,.exit])).getSlot 2 =
      .alu32Reg .mov 2 2 ∧
    (run (sample .v0 [.jcc64Reg .lt 2 3 2,.ldx .b4 2 4 0,.jcc64Reg .lt 2 3 0,.exit])).getSlot 2 =
      .jcc64Reg .lt 2 3 0 := by decide

#trjitt_verify_axioms fires
#trjitt_verify_axioms sign_and_kill

end Trjitt.Ir.KnownBitsElide
