import Trjitt.AxiomGate
import Trjitt.Ir.PackedSem
import Trjitt.Ir.SlotSpecMem

/-!
# Marker-tracking concrete prefix evaluation (`Trjitt.Ir.SlotSpec`)

`cstepOp` executes one canonical sBPF operation on the frozen *template* state while tracking
which registers and memory bytes may differ in an actual call (`Marks`). It refuses to step
(`none`) whenever the operation's control flow, access address or fault behaviour could depend
on a marked value, at a syscall, at an indirect call and at program exit.

`cstepOp_sound` is the non-interference theorem: every actual state related to the template by
`PrefixRel` takes the same step in the real `stepOpView` semantics, lands on the same pc with
the same call stack, and is again related to the stepped template.
-/

namespace Trjitt.Ir.SlotSpec

open Trjitt.Sbpf

/-! ## 1. Marks and the relation between an actual and the template state -/

/-- One marker byte per register (16 entries) and per stack, heap and input byte.
    `0` means the actual value is known to equal the template value. -/
structure Marks where
  regs  : ByteArray
  stack : ByteArray
  heap  : ByteArray
  input : ByteArray
  deriving Inhabited

namespace Marks

@[inline] def reg (T : Marks) (r : Reg) : Bool := T.regs.get! r.toNat != 0

def setReg (T : Marks) (r : Reg) (x : Bool) : Marks :=
  { T with regs := T.regs.set! r.toNat (if x then 1 else 0) }

/-- In-place twin of `setReg`. -/
def setRegFast (T : Marks) (r : Reg) (x : Bool) : Marks :=
  match T with
  | ⟨regs, st, hp, inp⟩ => ⟨regs.set! r.toNat (if x then 1 else 0), st, hp, inp⟩

@[csimp] theorem setReg_eq_fast : @setReg = @setRegFast := by
  funext T r x; cases T; rfl

@[inline] def region (T : Marks) : MemRegionId → ByteArray
  | .stack  => T.stack
  | .input  => T.input
  | .heap   => T.heap
  | .rodata => ByteArray.empty

def markRegion (T : Marks) (rid : MemRegionId) (off : Nat) (w : MemWidth) (x : Bool) :
    Marks :=
  match rid with
  | .stack  => { T with stack := markBytes T.stack off w (if x then 1 else 0) }
  | .input  => { T with input := markBytes T.input off w (if x then 1 else 0) }
  | .heap   => { T with heap := markBytes T.heap off w (if x then 1 else 0) }
  | .rodata => T

/-- In-place twin of `markRegion`. -/
def markRegionFast (T : Marks) (rid : MemRegionId) (off : Nat) (w : MemWidth) (x : Bool) :
    Marks :=
  match T with
  | ⟨regs, st, hp, inp⟩ =>
    match rid with
    | .stack  => ⟨regs, markBytes st off w (if x then 1 else 0), hp, inp⟩
    | .input  => ⟨regs, st, hp, markBytes inp off w (if x then 1 else 0)⟩
    | .heap   => ⟨regs, st, markBytes hp off w (if x then 1 else 0), inp⟩
    | .rodata => ⟨regs, st, hp, inp⟩

@[csimp] theorem markRegion_eq_fast : @markRegion = @markRegionFast := by
  funext T rid off w x; cases T; cases rid <;> rfl

theorem reg_setReg_self (T : Marks) (r : Reg) (x : Bool) (h : r.toNat < T.regs.size) :
    (T.setReg r x).reg r = x := by
  simp only [reg, setReg, get!_set!, h, and_self, ↓reduceIte]
  cases x <;> rfl

theorem reg_setReg_ne (T : Marks) (r r' : Reg) (x : Bool) (hne : r' ≠ r) :
    (T.setReg r x).reg r' = T.reg r' := by
  have hn : ¬ (r.toNat = r'.toNat ∧ r.toNat < T.regs.size) := fun h =>
    hne (UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h.1.symm))
  simp only [reg, setReg, get!_set!, hn, ↓reduceIte]

end Marks

/-- Register files of equal length agreeing on every unmarked register. -/
structure RegsRel (T : Marks) (sr tr : Array UInt64) : Prop where
  size   : sr.size = tr.size
  wf     : 11 ≤ tr.size
  mkSize : T.regs.size = 16
  vals   : ∀ r : Reg, T.reg r = false → sr[r.toNat]! = tr[r.toNat]!

theorem RegsRel.set {T : Marks} {sr tr : Array UInt64} (h : RegsRel T sr tr) (dst : Reg)
    (hd : dst.toNat < 11) (va vt : UInt64) (x : Bool) (hv : x = false → va = vt) :
    RegsRel (T.setReg dst x) (sr.set! dst.toNat va) (tr.set! dst.toNat vt) where
  size := by rw [array_set_bang_size, array_set_bang_size]; exact h.size
  wf := by rw [array_set_bang_size]; exact h.wf
  mkSize := by simp only [Marks.setReg, ByteArray.size_set!]; exact h.mkSize
  vals := by
    intro r hr
    by_cases hrd : r = dst
    · subst hrd
      rw [Marks.reg_setReg_self T r x (by rw [h.mkSize]; omega)] at hr
      rw [getElem_bang_set_bang_self sr r.toNat va (by have := h.size; have := h.wf; omega),
          getElem_bang_set_bang_self tr r.toNat vt (by have := h.wf; omega)]
      exact hv hr
    · rw [Marks.reg_setReg_ne T dst r x hrd] at hr
      have hn : dst.toNat ≠ r.toNat := fun hh =>
        hrd (UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hh.symm))
      rw [getElem_bang_set_bang_ne sr dst.toNat r.toNat va hn,
          getElem_bang_set_bang_ne tr dst.toNat r.toNat vt hn]
      exact h.vals r hr

/-- Memories of the same shape agreeing off the marked bytes; `rodata` is identical and there
    are no external subregions. -/
structure MemRel (T : Marks) (a t : GuestMem) : Prop where
  stack  : RegionRel T.stack a.stack t.stack
  input  : RegionRel T.input a.input t.input
  heap   : RegionRel T.heap a.heap t.heap
  rodata : a.rodata = t.rodata
  extA   : a.extRegions = #[]
  extT   : t.extRegions = #[]

/-- The actual state `s` follows the template `t`: same pc and call stack, registers and
    memory equal off the marks. Compute units are deliberately unconstrained. -/
structure PrefixRel (T : Marks) (s t : VmState) : Prop where
  pc     : s.pc = t.pc
  frames : s.frames = t.frames
  regs   : RegsRel T s.regs t.regs
  mem    : MemRel T s.mem t.mem

theorem MemRel.setReg {T : Marks} {a t : GuestMem} (h : MemRel T a t) (r : Reg) (x : Bool) :
    MemRel (T.setReg r x) a t :=
  ⟨h.stack, h.input, h.heap, h.rodata, h.extA, h.extT⟩

theorem MemRel.locate_eq {T : Marks} {a t : GuestMem} (h : MemRel T a t) (cfg : AgaveConfig)
    (len addr : UInt64) : locate cfg a len addr = locate cfg t len addr :=
  locate_congr cfg a t len addr ⟨h.stack.vaddr, h.stack.size⟩ ⟨h.input.vaddr, h.input.size⟩
    ⟨h.heap.vaddr, h.heap.size⟩ ⟨by rw [h.rodata], by rw [h.rodata]⟩

/-- A located template load succeeds in the actual memory too, with the same value when no
    byte of the access is marked. -/
theorem MemRel.load {T : Marks} {a t : GuestMem} (h : MemRel T a t) (cfg : AgaveConfig)
    (w : MemWidth) (addr : UInt64) (rid : MemRegionId) (o : Nat)
    (hl : locate cfg t w.bytes addr = some (rid, o)) :
    ∃ va, a.loadWithCfg cfg w addr = some va ∧
      (anyMarked (T.region rid) o w = false → va = readRegionBytes (getRegion t rid) w o) := by
  refine ⟨readRegionBytes (getRegion a rid) w o, ?_, ?_⟩
  · rw [loadWithCfg_eq_locate cfg a w addr h.extA, h.locate_eq, hl]; rfl
  · intro hm
    have hb := locate_bound cfg t w.bytes addr rid o hl
    cases rid with
    | stack  => exact h.stack.read_eq w o hb hm
    | input  => exact h.input.read_eq w o hb hm
    | heap   => exact h.heap.read_eq w o hb hm
    | rodata => show readRegionBytes a.rodata w o = readRegionBytes t.rodata w o; rw [h.rodata]

theorem RegionRel.store {mk : ByteArray} {a t : MemRegion} (h : RegionRel mk a t)
    (off : Nat) (w : MemWidth) (va vt : UInt64) (x : Bool) (hv : x = false → va = vt) :
    RegionRel (markBytes mk off w (if x then 1 else 0))
      { a with data := writeBytesLE a.data off w va }
      { t with data := writeBytesLE t.data off w vt } := by
  cases x with
  | false => rw [hv rfl]; exact h.store_same off w vt
  | true => exact h.store_diff off w va vt

/-- A located template store succeeds in the actual memory too; the written bytes are marked
    exactly when the stored values may differ. -/
theorem MemRel.store {T : Marks} {a t : GuestMem} (h : MemRel T a t) (cfg : AgaveConfig)
    (w : MemWidth) (addr va vt : UInt64) (x : Bool) (hv : x = false → va = vt)
    (rid : MemRegionId) (o : Nat) (m' : GuestMem)
    (hl : locate cfg t w.bytes addr = some (rid, o)) (hs : storeAt t rid o w vt = some m') :
    ∃ ma', a.storeWithCfg cfg w addr va = some ma' ∧ MemRel (T.markRegion rid o w x) ma' m' := by
  rw [storeWithCfg_eq_locate cfg a w addr va h.extA, h.locate_eq, hl]
  cases rid with
  | stack =>
    simp only [storeAt] at hs
    split at hs
    · rename_i hw
      injection hs with hs; subst hs
      have hwa : a.stack.writable = true := h.stack.writable.trans hw
      refine ⟨{ a with stack := { a.stack with data := writeBytesLE a.stack.data o w va } },
        by simp only [Option.bind, storeAt, hwa, ↓reduceIte], ?_⟩
      exact ⟨h.stack.store o w va vt x hv, h.input, h.heap, h.rodata, h.extA, h.extT⟩
    · cases hs
  | input =>
    simp only [storeAt] at hs
    split at hs
    · rename_i hw
      injection hs with hs; subst hs
      have hwa : a.input.writable = true := h.input.writable.trans hw
      refine ⟨{ a with input := { a.input with data := writeBytesLE a.input.data o w va } },
        by simp only [Option.bind, storeAt, hwa, ↓reduceIte], ?_⟩
      exact ⟨h.stack, h.input.store o w va vt x hv, h.heap, h.rodata, h.extA, h.extT⟩
    · cases hs
  | heap =>
    simp only [storeAt] at hs
    split at hs
    · rename_i hw
      injection hs with hs; subst hs
      have hwa : a.heap.writable = true := h.heap.writable.trans hw
      refine ⟨{ a with heap := { a.heap with data := writeBytesLE a.heap.data o w va } },
        by simp only [Option.bind, storeAt, hwa, ↓reduceIte], ?_⟩
      exact ⟨h.stack, h.input, h.heap.store o w va vt x hv, h.rodata, h.extA, h.extT⟩
    · cases hs
  | rodata => simp only [storeAt] at hs; cases hs

/-! ## 2. ALU non-interference -/

/-- 64-bit ALU operations that never fault. -/
def aluTotal64 : AluOp → Bool
  | .div | .mod | .sdiv | .smod => false
  | _ => true

/-- 32-bit ALU operations that never fault. -/
def aluTotal32 : AluOp → Bool
  | .div | .mod | .sdiv | .smod | .uhmul | .shmul | .hor64 => false
  | _ => true

theorem evalAlu64_total (ver : Version) (op : AluOp) (isImm : Bool) (a b : UInt64)
    (h : aluTotal64 op = true) : ∃ v, evalAlu64 ver op isImm a b = some v := by
  cases op <;> simp only [aluTotal64, Bool.false_eq_true] at h <;> simp only [evalAlu64] <;>
    first
      | exact ⟨_, rfl⟩
      | (split <;> exact ⟨_, rfl⟩)

theorem evalAlu32_total (ver : Version) (op : AluOp) (isImm : Bool) (a b : UInt64)
    (h : aluTotal32 op = true) : ∃ v, evalAlu32 ver op isImm a b = some v := by
  cases op <;> simp only [aluTotal32, Bool.false_eq_true] at h <;> simp only [evalAlu32] <;>
    first
      | exact ⟨_, rfl⟩
      | (split <;> exact ⟨_, rfl⟩)

theorem evalAlu64_mov (ver : Version) (isImm : Bool) (a a' b : UInt64) :
    evalAlu64 ver .mov isImm a b = evalAlu64 ver .mov isImm a' b := rfl

theorem evalAlu32_mov (ver : Version) (isImm : Bool) (a a' b : UInt64) :
    evalAlu32 ver .mov isImm a b = evalAlu32 ver .mov isImm a' b := rfl

/-- `mov` ignores its destination operand. -/
def isMovOp : AluOp → Bool
  | .mov => true
  | _ => false

theorem isMovOp_eq {op : AluOp} (h : isMovOp op = true) : op = .mov := by
  cases op <;> first | rfl | cases h

/-- Shared ALU step: with `tin` the "result may differ" flag, the actual evaluation succeeds
    and agrees with the template whenever `tin` is clear. -/
theorem alu_ni (eval : UInt64 → UInt64 → Option UInt64) (isMov total : Bool)
    (hmov : isMov = true → ∀ a a' b, eval a b = eval a' b)
    (htot : total = true → ∀ a b, ∃ v, eval a b = some v)
    (aS aT bS bT : UInt64) (tA tB : Bool)
    (ha : tA = false → aS = aT) (hb : tB = false → bS = bT)
    (v : UInt64) (hT : eval aT bT = some v)
    (hok : ((((!isMov) && tA) || tB) && !total) = false) :
    ∃ va, eval aS bS = some va ∧ ((((!isMov) && tA) || tB) = false → va = v) := by
  cases htin : (((!isMov) && tA) || tB) with
  | false =>
    simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, Bool.not_eq_false'] at htin
    obtain ⟨hA, hB⟩ := htin
    refine ⟨v, ?_, fun _ => rfl⟩
    rw [hb hB]
    rcases hA with hA | hA
    · rw [hmov hA aS aT bT]; exact hT
    · rw [ha hA]; exact hT
  | true =>
    rw [htin] at hok
    simp only [Bool.true_and, Bool.not_eq_false'] at hok
    obtain ⟨va, hva⟩ := htot hok aS bS
    exact ⟨va, hva, fun h => by cases h⟩

/-! ## 3. Syscall models -/

/-- A model of the syscalls the prefix may step through: given the syscall hash, the template
    state the handler would receive and the marks, it returns the template state and marks
    after the call, or `none` to end the prefix there. A model may be optimistic about
    conditions under which the real handler halts (compute budget, alignment, overlap): it is
    only consulted for runs in which the handler continues. -/
abbrev SysModel := UInt32 → VmState → Marks → Option (VmState × Marks)

/-- `M` is sound for the handler `sys`: whenever the handler continues from a state related
    to the template, its result is related to the model's result. -/
def SysModel.Sound (M : SysModel) (sys : SyscallHandler) : Prop :=
  ∀ (h : UInt32) (s t : VmState) (T : Marks) (t' : VmState) (T' : Marks),
    PrefixRel T s t → M h t T = some (t', T') → ∀ s', sys h s = .cont s' → PrefixRel T' s' t'

/-- The model that steps through no syscall. It is sound for every handler. -/
def SysModel.stop : SysModel := fun _ _ _ => none

theorem SysModel.stop_sound (sys : SyscallHandler) : SysModel.stop.Sound sys :=
  fun _ _ _ _ _ _ _ h => by cases h

/-! ## 4. The concrete prefix step -/

/-- One template step with marker propagation. `none` means "stop the prefix here". -/
def cstepOp (M : SysModel) (P : PackedIrProg) (op : IrOpView) (t : VmState) (T : Marks) :
    Option (VmState × Marks) :=
  match op with
  | .alu64Imm aop dst imm =>
    if dst.toNat < 11 then
      match evalAlu64 P.version aop true (t.getReg dst) (sext32To64 imm) with
      | none => none
      | some v =>
        if ((((!(isMovOp aop)) && T.reg dst) || false) && !aluTotal64 aop) then none
        else some ({ t.setReg dst v with pc := t.pc + 1 },
                   T.setReg dst (((!(isMovOp aop)) && T.reg dst) || false))
    else none
  | .alu64Reg aop dst src =>
    if dst.toNat < 11 then
      match evalAlu64 P.version aop false (t.getReg dst) (t.getReg src) with
      | none => none
      | some v =>
        if ((((!(isMovOp aop)) && T.reg dst) || T.reg src) && !aluTotal64 aop) then none
        else some ({ t.setReg dst v with pc := t.pc + 1 },
                   T.setReg dst (((!(isMovOp aop)) && T.reg dst) || T.reg src))
    else none
  | .alu32Imm aop dst imm =>
    if dst.toNat < 11 then
      match evalAlu32 P.version aop true (t.getReg dst) (sext32To64 imm) with
      | none => none
      | some v =>
        if ((((!(isMovOp aop)) && T.reg dst) || false) && !aluTotal32 aop) then none
        else some ({ t.setReg dst v with pc := t.pc + 1 },
                   T.setReg dst (((!(isMovOp aop)) && T.reg dst) || false))
    else none
  | .alu32Reg aop dst src =>
    if dst.toNat < 11 then
      match evalAlu32 P.version aop false (t.getReg dst) (t.getReg src) with
      | none => none
      | some v =>
        if ((((!(isMovOp aop)) && T.reg dst) || T.reg src) && !aluTotal32 aop) then none
        else some ({ t.setReg dst v with pc := t.pc + 1 },
                   T.setReg dst (((!(isMovOp aop)) && T.reg dst) || T.reg src))
    else none
  | .endian k dst =>
    if dst.toNat < 11 then
      some ({ t.setReg dst (evalEndian k (t.getReg dst)) with pc := t.pc + 1 },
            T.setReg dst (T.reg dst))
    else none
  | .lddw dst imm64 =>
    if dst.toNat < 11 then
      some ({ t.setReg dst imm64 with pc := t.pc + 2 }, T.setReg dst false)
    else none
  | .ldx w dst src off =>
    if dst.toNat < 11 ∧ T.reg src = false then
      match locate P.cfg t.mem w.bytes (t.getReg src + sextInt64 off.toInt) with
      | none => none
      | some (rid, o) =>
        some ({ t.setReg dst (readRegionBytes (getRegion t.mem rid) w o) with pc := t.pc + 1 },
              T.setReg dst (anyMarked (T.region rid) o w))
    else none
  | .stx w dst src off =>
    if T.reg dst = false then
      match locate P.cfg t.mem w.bytes (t.getReg dst + sextInt64 off.toInt) with
      | none => none
      | some (rid, o) =>
        match storeAt t.mem rid o w (t.getReg src) with
        | none => none
        | some m' => some ({ t with mem := m', pc := t.pc + 1 }, T.markRegion rid o w (T.reg src))
    else none
  | .stImm w dst off imm =>
    if T.reg dst = false then
      match locate P.cfg t.mem w.bytes (t.getReg dst + sextInt64 off.toInt) with
      | none => none
      | some (rid, o) =>
        match storeAt t.mem rid o w (sext32To64 imm) with
        | none => none
        | some m' => some ({ t with mem := m', pc := t.pc + 1 }, T.markRegion rid o w false)
    else none
  | .ja off => some ({ t with pc := jumpTargetPc t.pc off }, T)
  | .jcc64Imm c dst off imm =>
    if T.reg dst = false then
      some ({ t with pc := if evalJcc64 c (t.getReg dst) (sext32To64 imm)
                           then jumpTargetPc t.pc off else t.pc + 1 }, T)
    else none
  | .jcc64Reg c dst src off =>
    if T.reg dst = false ∧ T.reg src = false then
      some ({ t with pc := if evalJcc64 c (t.getReg dst) (t.getReg src)
                           then jumpTargetPc t.pc off else t.pc + 1 }, T)
    else none
  | .jcc32Imm c dst off imm =>
    if T.reg dst = false then
      some ({ t with pc := if evalJcc32 c (t.getReg dst) (sext32To64 imm)
                           then jumpTargetPc t.pc off else t.pc + 1 }, T)
    else none
  | .jcc32Reg c dst src off =>
    if T.reg dst = false ∧ T.reg src = false then
      some ({ t with pc := if evalJcc32 c (t.getReg dst) (t.getReg src)
                           then jumpTargetPc t.pc off else t.pc + 1 }, T)
    else none
  | .callImm tgtU32 =>
    if tgtU32.toNat ≥ P.numSlots || P.getSlot tgtU32.toNat == .empty then none
    else if t.frames.size + 1 ≥ P.cfg.maxCallDepth then none
    else if T.reg 6 = false ∧ T.reg 7 = false ∧ T.reg 8 = false ∧ T.reg 9 = false ∧
            T.reg 10 = false then
      let frame : CallFrame := {
        savedR6 := t.getReg 6, savedR7 := t.getReg 7, savedR8 := t.getReg 8,
        savedR9 := t.getReg 9, savedR10 := t.getReg 10, returnPc := t.pc + 1 }
      some ({ t.setReg 10 (t.getReg 10 + callFrameBump P.version P.cfg) with
                frames := t.frames.push frame, pc := tgtU32.toNat },
            T.setReg 10 false)
    else none
  | .callSyscall h => M h { t with pc := t.pc + 1 } T
  | .exit =>
    if t.frames.size > 0 then
      let frame := t.frames.back!
      let vm' := t.setReg 6 frame.savedR6
        |>.setReg 7 frame.savedR7
        |>.setReg 8 frame.savedR8
        |>.setReg 9 frame.savedR9
        |>.setReg 10 frame.savedR10
      some ({ vm' with frames := t.frames.pop, pc := frame.returnPc },
            ((((T.setReg 6 false).setReg 7 false).setReg 8 false).setReg 9 false).setReg 10 false)
    else none
  | _ => none

/-- In-place twin of `cstepOp`: the template state is taken apart first, so its register
    file and memory regions stay uniquely referenced and every update is destructive. -/
def cstepOpFast (M : SysModel) (P : PackedIrProg) (op : IrOpView) (t : VmState) (T : Marks) :
    Option (VmState × Marks) :=
  match t with
  | ⟨regs, pc, cu, frames, mem, fv, fl, fk, rd, rp⟩ =>
    match op with
    | .alu64Imm aop dst imm =>
      if dst.toNat < 11 then
        match evalAlu64 P.version aop true (regs[dst.toNat]!) (sext32To64 imm) with
        | none => none
        | some v =>
          if ((((!(isMovOp aop)) && T.reg dst) || false) && !aluTotal64 aop) then none
          else some (⟨regs.set! dst.toNat v, pc + 1, cu, frames, mem, fv, fl, fk, rd, rp⟩,
                     T.setReg dst (((!(isMovOp aop)) && T.reg dst) || false))
      else none
    | .alu64Reg aop dst src =>
      if dst.toNat < 11 then
        match evalAlu64 P.version aop false (regs[dst.toNat]!) (regs[src.toNat]!) with
        | none => none
        | some v =>
          if ((((!(isMovOp aop)) && T.reg dst) || T.reg src) && !aluTotal64 aop) then none
          else some (⟨regs.set! dst.toNat v, pc + 1, cu, frames, mem, fv, fl, fk, rd, rp⟩,
                     T.setReg dst (((!(isMovOp aop)) && T.reg dst) || T.reg src))
      else none
    | .alu32Imm aop dst imm =>
      if dst.toNat < 11 then
        match evalAlu32 P.version aop true (regs[dst.toNat]!) (sext32To64 imm) with
        | none => none
        | some v =>
          if ((((!(isMovOp aop)) && T.reg dst) || false) && !aluTotal32 aop) then none
          else some (⟨regs.set! dst.toNat v, pc + 1, cu, frames, mem, fv, fl, fk, rd, rp⟩,
                     T.setReg dst (((!(isMovOp aop)) && T.reg dst) || false))
      else none
    | .alu32Reg aop dst src =>
      if dst.toNat < 11 then
        match evalAlu32 P.version aop false (regs[dst.toNat]!) (regs[src.toNat]!) with
        | none => none
        | some v =>
          if ((((!(isMovOp aop)) && T.reg dst) || T.reg src) && !aluTotal32 aop) then none
          else some (⟨regs.set! dst.toNat v, pc + 1, cu, frames, mem, fv, fl, fk, rd, rp⟩,
                     T.setReg dst (((!(isMovOp aop)) && T.reg dst) || T.reg src))
      else none
    | .endian k dst =>
      if dst.toNat < 11 then
        some (⟨regs.set! dst.toNat (evalEndian k (regs[dst.toNat]!)), pc + 1, cu, frames, mem, fv, fl, fk, rd, rp⟩,
              T.setReg dst (T.reg dst))
      else none
    | .lddw dst imm64 =>
      if dst.toNat < 11 then
        some (⟨regs.set! dst.toNat imm64, pc + 2, cu, frames, mem, fv, fl, fk, rd, rp⟩, T.setReg dst false)
      else none
    | .ldx w dst src off =>
      if dst.toNat < 11 ∧ T.reg src = false then
        match locate P.cfg mem w.bytes (regs[src.toNat]! + sextInt64 off.toInt) with
        | none => none
        | some (rid, o) =>
          some (⟨regs.set! dst.toNat (readRegionBytes (getRegion mem rid) w o), pc + 1, cu, frames, mem, fv, fl, fk, rd, rp⟩,
                T.setReg dst (anyMarked (T.region rid) o w))
      else none
    | .stx w dst src off =>
      if T.reg dst = false then
        match locate P.cfg mem w.bytes (regs[dst.toNat]! + sextInt64 off.toInt) with
        | none => none
        | some (rid, o) =>
          match storeAt mem rid o w (regs[src.toNat]!) with
          | none => none
          | some m' => some (⟨regs, pc + 1, cu, frames, m', fv, fl, fk, rd, rp⟩, T.markRegion rid o w (T.reg src))
      else none
    | .stImm w dst off imm =>
      if T.reg dst = false then
        match locate P.cfg mem w.bytes (regs[dst.toNat]! + sextInt64 off.toInt) with
        | none => none
        | some (rid, o) =>
          match storeAt mem rid o w (sext32To64 imm) with
          | none => none
          | some m' => some (⟨regs, pc + 1, cu, frames, m', fv, fl, fk, rd, rp⟩, T.markRegion rid o w false)
      else none
    | .ja off => some (⟨regs, jumpTargetPc pc off, cu, frames, mem, fv, fl, fk, rd, rp⟩, T)
    | .jcc64Imm c dst off imm =>
      if T.reg dst = false then
        some (⟨regs, if evalJcc64 c (regs[dst.toNat]!) (sext32To64 imm) then jumpTargetPc pc off else pc + 1, cu, frames, mem, fv, fl, fk, rd, rp⟩, T)
      else none
    | .jcc64Reg c dst src off =>
      if T.reg dst = false ∧ T.reg src = false then
        some (⟨regs, if evalJcc64 c (regs[dst.toNat]!) (regs[src.toNat]!) then jumpTargetPc pc off else pc + 1, cu, frames, mem, fv, fl, fk, rd, rp⟩, T)
      else none
    | .jcc32Imm c dst off imm =>
      if T.reg dst = false then
        some (⟨regs, if evalJcc32 c (regs[dst.toNat]!) (sext32To64 imm) then jumpTargetPc pc off else pc + 1, cu, frames, mem, fv, fl, fk, rd, rp⟩, T)
      else none
    | .jcc32Reg c dst src off =>
      if T.reg dst = false ∧ T.reg src = false then
        some (⟨regs, if evalJcc32 c (regs[dst.toNat]!) (regs[src.toNat]!) then jumpTargetPc pc off else pc + 1, cu, frames, mem, fv, fl, fk, rd, rp⟩, T)
      else none
    | .callImm tgtU32 =>
      if tgtU32.toNat ≥ P.numSlots || P.getSlot tgtU32.toNat == .empty then none
      else if frames.size + 1 ≥ P.cfg.maxCallDepth then none
      else if T.reg 6 = false ∧ T.reg 7 = false ∧ T.reg 8 = false ∧ T.reg 9 = false ∧
              T.reg 10 = false then
        let frame : CallFrame := {
          savedR6 := regs[(6 : Reg).toNat]!, savedR7 := regs[(7 : Reg).toNat]!,
          savedR8 := regs[(8 : Reg).toNat]!, savedR9 := regs[(9 : Reg).toNat]!,
          savedR10 := regs[(10 : Reg).toNat]!, returnPc := pc + 1 }
        some (⟨regs.set! (10 : Reg).toNat (regs[(10 : Reg).toNat]! + callFrameBump P.version P.cfg),
                tgtU32.toNat, cu, frames.push frame, mem, fv, fl, fk, rd, rp⟩,
              T.setReg 10 false)
      else none
    | .callSyscall h => M h ⟨regs, pc + 1, cu, frames, mem, fv, fl, fk, rd, rp⟩ T
    | .exit =>
      if frames.size > 0 then
        let frame := frames.back!
        some (⟨((((regs.set! (6 : Reg).toNat frame.savedR6).set! (7 : Reg).toNat frame.savedR7).set!
                  (8 : Reg).toNat frame.savedR8).set! (9 : Reg).toNat frame.savedR9).set!
                  (10 : Reg).toNat frame.savedR10,
                frame.returnPc, cu, frames.pop, mem, fv, fl, fk, rd, rp⟩,
              ((((T.setReg 6 false).setReg 7 false).setReg 8 false).setReg 9 false).setReg 10 false)
      else none
    | _ => none

@[csimp] theorem cstepOp_eq_fast : @cstepOp = @cstepOpFast := by
  funext M P op t T
  obtain ⟨regs, pc, cu, frames, mem, fv, fl, fk, rd, rp⟩ := t
  cases op <;> rfl

/-! ## 5. Non-interference of one prefix step -/

theorem PrefixRel.getReg_eq {T : Marks} {s t : VmState} (h : PrefixRel T s t) (r : Reg)
    (hr : T.reg r = false) (c : Int64) : ({ s with cu := c } : VmState).getReg r = t.getReg r :=
  h.regs.vals r hr

/-- Result relation after writing one register and moving to `pc'`. -/
theorem PrefixRel.setReg_next {T : Marks} {s t : VmState} (h : PrefixRel T s t) (dst : Reg)
    (hd : dst.toNat < 11) (va vt : UInt64) (x : Bool) (hv : x = false → va = vt)
    (c : Int64) (pcS pcT : Nat) (hpc : pcS = pcT) :
    PrefixRel (T.setReg dst x)
      { ({ s with cu := c } : VmState).setReg dst va with pc := pcS }
      { t.setReg dst vt with pc := pcT } where
  pc := hpc
  frames := h.frames
  regs := h.regs.set dst hd va vt x hv
  mem := h.mem.setReg dst x

theorem PrefixRel.jump {T : Marks} {s t : VmState} (h : PrefixRel T s t)
    (c : Int64) (pcS pcT : Nat) (hpc : pcS = pcT) :
    PrefixRel T { ({ s with cu := c } : VmState) with pc := pcS } { t with pc := pcT } where
  pc := hpc
  frames := h.frames
  regs := h.regs
  mem := h.mem

theorem PrefixRel.store_next {T : Marks} {s t : VmState} (h : PrefixRel T s t)
    (T' : Marks) (hregs : T'.regs = T.regs) (ma mt : GuestMem) (hm : MemRel T' ma mt)
    (c : Int64) (pcS pcT : Nat) (hpc : pcS = pcT) :
    PrefixRel T' { ({ s with cu := c } : VmState) with mem := ma, pc := pcS }
      { t with mem := mt, pc := pcT } where
  pc := hpc
  frames := h.frames
  regs := ⟨h.regs.size, h.regs.wf, by rw [hregs]; exact h.regs.mkSize,
    fun r hr => h.regs.vals r (by simpa only [Marks.reg, hregs] using hr)⟩
  mem := hm

theorem Marks.markRegion_regs (T : Marks) (rid : MemRegionId) (off : Nat) (w : MemWidth)
    (x : Bool) : (T.markRegion rid off w x).regs = T.regs := by
  cases rid <;> rfl

/-- Relation after an internal call from related states with unmarked callee-saved registers. -/
theorem PrefixRel.call_next {T : Marks} {vm1 t : VmState} (h : PrefixRel T vm1 t)
    (h6 : T.reg 6 = false) (h7 : T.reg 7 = false) (h8 : T.reg 8 = false) (h9 : T.reg 9 = false)
    (h10 : T.reg 10 = false) (bump : UInt64) (tgt retS retT : Nat) (hret : retS = retT) :
    PrefixRel (T.setReg 10 false)
      { vm1.setReg 10 (vm1.getReg 10 + bump) with
          frames := vm1.frames.push
            { savedR6 := vm1.getReg 6, savedR7 := vm1.getReg 7, savedR8 := vm1.getReg 8,
              savedR9 := vm1.getReg 9, savedR10 := vm1.getReg 10, returnPc := retS },
          pc := tgt }
      { t.setReg 10 (t.getReg 10 + bump) with
          frames := t.frames.push
            { savedR6 := t.getReg 6, savedR7 := t.getReg 7, savedR8 := t.getReg 8,
              savedR9 := t.getReg 9, savedR10 := t.getReg 10, returnPc := retT },
          pc := tgt } := by
  have e6 : vm1.getReg 6 = t.getReg 6 := h.regs.vals 6 h6
  have e7 : vm1.getReg 7 = t.getReg 7 := h.regs.vals 7 h7
  have e8 : vm1.getReg 8 = t.getReg 8 := h.regs.vals 8 h8
  have e9 : vm1.getReg 9 = t.getReg 9 := h.regs.vals 9 h9
  have e10 : vm1.getReg 10 = t.getReg 10 := h.regs.vals 10 h10
  rw [e6, e7, e8, e9, e10, h.frames, hret]
  exact
    { pc := rfl
      frames := rfl
      regs := h.regs.set 10 (by decide) _ _ false (fun _ => rfl)
      mem := h.mem.setReg 10 false }

theorem PrefixRel.setReg_same {T : Marks} {s t : VmState} (h : PrefixRel T s t) (r : Reg)
    (hr : r.toNat < 11) (v : UInt64) :
    PrefixRel (T.setReg r false) (s.setReg r v) (t.setReg r v) :=
  ⟨h.pc, h.frames, h.regs.set r hr v v false (fun _ => rfl), h.mem.setReg r false⟩

/-- Relation after returning into a caller frame `f` shared by both states. -/
theorem PrefixRel.exit_next {T : Marks} {vm1 t : VmState} (h : PrefixRel T vm1 t)
    (f : CallFrame) (fr : Array CallFrame) :
    PrefixRel (((((T.setReg 6 false).setReg 7 false).setReg 8 false).setReg 9 false).setReg 10 false)
      { ((((vm1.setReg 6 f.savedR6).setReg 7 f.savedR7).setReg 8 f.savedR8).setReg 9
            f.savedR9).setReg 10 f.savedR10 with frames := fr, pc := f.returnPc }
      { ((((t.setReg 6 f.savedR6).setReg 7 f.savedR7).setReg 8 f.savedR8).setReg 9
            f.savedR9).setReg 10 f.savedR10 with frames := fr, pc := f.returnPc } := by
  have h6 := h.setReg_same 6 (by decide) f.savedR6
  have h7 := h6.setReg_same 7 (by decide) f.savedR7
  have h8 := h7.setReg_same 8 (by decide) f.savedR8
  have h9 := h8.setReg_same 9 (by decide) f.savedR9
  have h10 := h9.setReg_same 10 (by decide) f.savedR10
  exact ⟨rfl, rfl, h10.regs, h10.mem⟩

/-- **Non-interference of the prefix step.** If the template steps under `cstepOp`, every
    related warm actual state takes a continuing `stepOpView` step to a related warm state. -/
theorem cstepOp_plain (M : SysModel) (P : PackedIrProg) (sys : SyscallHandler) (op : IrOpView)
    (s : PackedIrState) (t : VmState) (T : Marks) (t' : VmState) (T' : Marks)
    (hrel : PrefixRel T s.vm t) (hns : ∀ hash, op ≠ .callSyscall hash)
    (h : cstepOp M P op t T = some (t', T')) :
    ∃ s', stepOpView P sys op s false = .cont s' ∧ PrefixRel T' s'.vm t' ∧
      s'.coldMidBlock = false := by
  have hpc := hrel.pc
  cases op with
  | alu64Imm aop dst imm =>
    simp only [cstepOp] at h
    split at h
    · rename_i hd
      split at h
      · cases h
      · rename_i v hT
        split at h
        · cases h
        · rename_i hok
          injection h with h; injection h with h1 h2; subst h1; subst h2
          obtain ⟨va, hva, hveq⟩ := alu_ni (evalAlu64 P.version aop true) (isMovOp aop)
            (aluTotal64 aop)
            (fun hm a a' b => by
              have : aop = .mov := isMovOp_eq hm
              subst this; exact evalAlu64_mov _ _ a a' b)
            (fun ht a b => evalAlu64_total _ _ _ a b ht)
            (s.vm.getReg dst) (t.getReg dst) (sext32To64 imm) (sext32To64 imm)
            (T.reg dst) false (fun hr => hrel.regs.vals dst hr) (fun _ => rfl) v hT
            (by simpa using hok)
          have hva' : evalAlu64 P.version aop true
              (({ s.vm with cu := s.vm.cu - 1 } : VmState).getReg dst) (sext32To64 imm) = some va := hva
          simp only [stepOpView, hva']
          exact ⟨_, rfl, hrel.setReg_next dst hd va v _ hveq _ _ _ (congrArg (· + 1) hpc), rfl⟩
    · cases h
  | alu64Reg aop dst src =>
    simp only [cstepOp] at h
    split at h
    · rename_i hd
      split at h
      · cases h
      · rename_i v hT
        split at h
        · cases h
        · rename_i hok
          injection h with h; injection h with h1 h2; subst h1; subst h2
          obtain ⟨va, hva, hveq⟩ := alu_ni (evalAlu64 P.version aop false) (isMovOp aop)
            (aluTotal64 aop)
            (fun hm a a' b => by
              have : aop = .mov := isMovOp_eq hm
              subst this; exact evalAlu64_mov _ _ a a' b)
            (fun ht a b => evalAlu64_total _ _ _ a b ht)
            (s.vm.getReg dst) (t.getReg dst) (s.vm.getReg src) (t.getReg src)
            (T.reg dst) (T.reg src) (fun hr => hrel.regs.vals dst hr)
            (fun hr => hrel.regs.vals src hr) v hT (by simpa using hok)
          have hva' : evalAlu64 P.version aop false
              (({ s.vm with cu := s.vm.cu - 1 } : VmState).getReg dst)
              (({ s.vm with cu := s.vm.cu - 1 } : VmState).getReg src) = some va := hva
          simp only [stepOpView, hva']
          exact ⟨_, rfl, hrel.setReg_next dst hd va v _ hveq _ _ _ (congrArg (· + 1) hpc), rfl⟩
    · cases h
  | alu32Imm aop dst imm =>
    simp only [cstepOp] at h
    split at h
    · rename_i hd
      split at h
      · cases h
      · rename_i v hT
        split at h
        · cases h
        · rename_i hok
          injection h with h; injection h with h1 h2; subst h1; subst h2
          obtain ⟨va, hva, hveq⟩ := alu_ni (evalAlu32 P.version aop true) (isMovOp aop)
            (aluTotal32 aop)
            (fun hm a a' b => by
              have : aop = .mov := isMovOp_eq hm
              subst this; exact evalAlu32_mov _ _ a a' b)
            (fun ht a b => evalAlu32_total _ _ _ a b ht)
            (s.vm.getReg dst) (t.getReg dst) (sext32To64 imm) (sext32To64 imm)
            (T.reg dst) false (fun hr => hrel.regs.vals dst hr) (fun _ => rfl) v hT
            (by simpa using hok)
          have hva' : evalAlu32 P.version aop true
              (({ s.vm with cu := s.vm.cu - 1 } : VmState).getReg dst) (sext32To64 imm) = some va := hva
          simp only [stepOpView, hva']
          exact ⟨_, rfl, hrel.setReg_next dst hd va v _ hveq _ _ _ (congrArg (· + 1) hpc), rfl⟩
    · cases h
  | alu32Reg aop dst src =>
    simp only [cstepOp] at h
    split at h
    · rename_i hd
      split at h
      · cases h
      · rename_i v hT
        split at h
        · cases h
        · rename_i hok
          injection h with h; injection h with h1 h2; subst h1; subst h2
          obtain ⟨va, hva, hveq⟩ := alu_ni (evalAlu32 P.version aop false) (isMovOp aop)
            (aluTotal32 aop)
            (fun hm a a' b => by
              have : aop = .mov := isMovOp_eq hm
              subst this; exact evalAlu32_mov _ _ a a' b)
            (fun ht a b => evalAlu32_total _ _ _ a b ht)
            (s.vm.getReg dst) (t.getReg dst) (s.vm.getReg src) (t.getReg src)
            (T.reg dst) (T.reg src) (fun hr => hrel.regs.vals dst hr)
            (fun hr => hrel.regs.vals src hr) v hT (by simpa using hok)
          have hva' : evalAlu32 P.version aop false
              (({ s.vm with cu := s.vm.cu - 1 } : VmState).getReg dst)
              (({ s.vm with cu := s.vm.cu - 1 } : VmState).getReg src) = some va := hva
          simp only [stepOpView, hva']
          exact ⟨_, rfl, hrel.setReg_next dst hd va v _ hveq _ _ _ (congrArg (· + 1) hpc), rfl⟩
    · cases h
  | endian k dst =>
    simp only [cstepOp] at h
    split at h
    · rename_i hd
      injection h with h; injection h with h1 h2; subst h1; subst h2
      simp only [stepOpView]
      refine ⟨_, rfl, hrel.setReg_next dst hd _ _ _ (fun hr => ?_) _ _ _ (congrArg (· + 1) hpc), rfl⟩
      show evalEndian k (s.vm.getReg dst) = evalEndian k (t.getReg dst)
      rw [show s.vm.getReg dst = t.getReg dst from hrel.regs.vals dst hr]
    · cases h
  | lddw dst imm64 =>
    simp only [cstepOp] at h
    split at h
    · rename_i hd
      injection h with h; injection h with h1 h2; subst h1; subst h2
      simp only [stepOpView]
      exact ⟨_, rfl, hrel.setReg_next dst hd _ _ _ (fun _ => rfl) _ _ _ (congrArg (· + 2) hpc), rfl⟩
    · cases h
  | ldx w dst src off =>
    simp only [cstepOp] at h
    split at h
    · rename_i hg
      obtain ⟨hd, hsrc⟩ := hg
      split at h
      · cases h
      · rename_i rid o hl
        injection h with h; injection h with h1 h2; subst h1; subst h2
        obtain ⟨va, hva, hveq⟩ := hrel.mem.load P.cfg w _ rid o hl
        have haddr : ({ s.vm with cu := s.vm.cu - 1 } : VmState).getReg src + sextInt64 off.toInt =
            t.getReg src + sextInt64 off.toInt := by
          rw [hrel.getReg_eq src hsrc]
        have hva' : ({ s.vm with cu := s.vm.cu - 1 } : VmState).mem.loadWithCfg P.cfg w
            (({ s.vm with cu := s.vm.cu - 1 } : VmState).getReg src + sextInt64 off.toInt) = some va := by
          rw [haddr]; exact hva
        simp only [stepOpView, hva']
        exact ⟨_, rfl, hrel.setReg_next dst hd va _ _ hveq _ _ _ (congrArg (· + 1) hpc), rfl⟩
    · cases h
  | stx w dst src off =>
    simp only [cstepOp] at h
    split at h
    · rename_i hdst
      split at h
      · cases h
      · rename_i rid o hl
        split at h
        · cases h
        · rename_i m' hs
          injection h with h; injection h with h1 h2; subst h1; subst h2
          obtain ⟨ma, hma, hmrel⟩ := hrel.mem.store P.cfg w _ (s.vm.getReg src) (t.getReg src)
            (T.reg src) (fun hr => hrel.regs.vals src hr) rid o m' hl hs
          have haddr : ({ s.vm with cu := s.vm.cu - 1 } : VmState).getReg dst + sextInt64 off.toInt =
              t.getReg dst + sextInt64 off.toInt := by
            rw [hrel.getReg_eq dst hdst]
          have hma' : ({ s.vm with cu := s.vm.cu - 1 } : VmState).mem.storeWithCfg P.cfg w
              (({ s.vm with cu := s.vm.cu - 1 } : VmState).getReg dst + sextInt64 off.toInt)
              (({ s.vm with cu := s.vm.cu - 1 } : VmState).getReg src) = some ma := by
            rw [haddr]; exact hma
          simp only [stepOpView, hma']
          exact ⟨_, rfl, hrel.store_next _ (Marks.markRegion_regs _ _ _ _ _) ma m' hmrel (s.vm.cu - 1) _ _
            (congrArg (· + 1) hpc), rfl⟩
    · cases h
  | stImm w dst off imm =>
    simp only [cstepOp] at h
    split at h
    · rename_i hdst
      split at h
      · cases h
      · rename_i rid o hl
        split at h
        · cases h
        · rename_i m' hs
          injection h with h; injection h with h1 h2; subst h1; subst h2
          obtain ⟨ma, hma, hmrel⟩ := hrel.mem.store P.cfg w _ (sext32To64 imm) (sext32To64 imm)
            false (fun _ => rfl) rid o m' hl hs
          have haddr : ({ s.vm with cu := s.vm.cu - 1 } : VmState).getReg dst + sextInt64 off.toInt =
              t.getReg dst + sextInt64 off.toInt := by
            rw [hrel.getReg_eq dst hdst]
          have hma' : ({ s.vm with cu := s.vm.cu - 1 } : VmState).mem.storeWithCfg P.cfg w
              (({ s.vm with cu := s.vm.cu - 1 } : VmState).getReg dst + sextInt64 off.toInt)
              (sext32To64 imm) = some ma := by
            rw [haddr]; exact hma
          simp only [stepOpView, hma']
          exact ⟨_, rfl, hrel.store_next _ (Marks.markRegion_regs _ _ _ _ _) ma m' hmrel (s.vm.cu - 1) _ _
            (congrArg (· + 1) hpc), rfl⟩
    · cases h
  | ja off =>
    simp only [cstepOp] at h
    injection h with h; injection h with h1 h2; subst h1; subst h2
    simp only [stepOpView]
    exact ⟨_, rfl, hrel.jump (s.vm.cu - 1) _ _ (congrArg (fun p => jumpTargetPc p off) hpc), rfl⟩
  | jcc64Imm c dst off imm =>
    simp only [cstepOp] at h
    split at h
    · rename_i hdst
      injection h with h; injection h with h1 h2; subst h1; subst h2
      simp only [stepOpView]
      refine ⟨_, rfl, hrel.jump (s.vm.cu - 1) _ _ ?_, rfl⟩
      rw [hrel.getReg_eq dst hdst, hpc]; rfl
    · cases h
  | jcc64Reg c dst src off =>
    simp only [cstepOp] at h
    split at h
    · rename_i hg
      injection h with h; injection h with h1 h2; subst h1; subst h2
      simp only [stepOpView]
      refine ⟨_, rfl, hrel.jump (s.vm.cu - 1) _ _ ?_, rfl⟩
      rw [hrel.getReg_eq dst hg.1, hrel.getReg_eq src hg.2, hpc]; rfl
    · cases h
  | jcc32Imm c dst off imm =>
    simp only [cstepOp] at h
    split at h
    · rename_i hdst
      injection h with h; injection h with h1 h2; subst h1; subst h2
      simp only [stepOpView]
      refine ⟨_, rfl, hrel.jump (s.vm.cu - 1) _ _ ?_, rfl⟩
      rw [hrel.getReg_eq dst hdst, hpc]; rfl
    · cases h
  | jcc32Reg c dst src off =>
    simp only [cstepOp] at h
    split at h
    · rename_i hg
      injection h with h; injection h with h1 h2; subst h1; subst h2
      simp only [stepOpView]
      refine ⟨_, rfl, hrel.jump (s.vm.cu - 1) _ _ ?_, rfl⟩
      rw [hrel.getReg_eq dst hg.1, hrel.getReg_eq src hg.2, hpc]; rfl
    · cases h
  | callImm tgtU32 =>
    simp only [cstepOp] at h
    split at h
    · cases h
    · rename_i hno
      split at h
      · cases h
      · rename_i hdepth
        split at h
        · rename_i hg
          obtain ⟨h6, h7, h8, h9, h10⟩ := hg
          injection h with h; injection h with h1 h2; subst h1; subst h2
          have hrel1 : PrefixRel T ({ s.vm with cu := s.vm.cu - 1 } : VmState) t :=
            ⟨hrel.pc, hrel.frames, hrel.regs, hrel.mem⟩
          have hdepth' : ¬ s.vm.frames.size + 1 ≥ P.cfg.maxCallDepth := by
            rw [hrel.frames]; exact hdepth
          simp only [stepOpView, hno, hdepth', Bool.false_eq_true, ↓reduceIte]
          exact ⟨_, rfl, hrel1.call_next h6 h7 h8 h9 h10 _ _ _ _ (congrArg (· + 1) hpc), rfl⟩
        · cases h
  | exit =>
    simp only [cstepOp] at h
    split at h
    · rename_i hsz
      injection h with h; injection h with h1 h2; subst h1; subst h2
      have hrel1 : PrefixRel T ({ s.vm with cu := s.vm.cu - 1 } : VmState) t :=
        ⟨hrel.pc, hrel.frames, hrel.regs, hrel.mem⟩
      have hsz' : s.vm.frames.size > 0 := by rw [hrel.frames]; exact hsz
      simp only [stepOpView, hsz', ↓reduceIte]
      refine ⟨_, rfl, ?_, rfl⟩
      have hfr : s.vm.frames = t.frames := hrel.frames
      rw [hfr]
      exact hrel1.exit_next t.frames.back! t.frames.pop
    · cases h
  | callSyscall hash => exact absurd rfl (hns hash)
  | _ => simp only [cstepOp] at h; cases h

/-- **Non-interference of the prefix step, syscalls included.** If the template steps under
    `cstepOp` and the syscall model is sound for the handler, every continuing `stepOpView`
    step of a related warm actual state lands on a related warm state. A plain operation
    always continues (`cstepOp_plain`); a syscall may halt in the actual run, in which case
    there is nothing to relate. -/
theorem cstepOp_sound (M : SysModel) (P : PackedIrProg) (sys : SyscallHandler) (hM : M.Sound sys)
    (op : IrOpView) (s : PackedIrState) (t : VmState) (T : Marks) (t' : VmState) (T' : Marks)
    (hrel : PrefixRel T s.vm t) (h : cstepOp M P op t T = some (t', T')) :
    ∀ s', stepOpView P sys op s false = .cont s' →
      PrefixRel T' s'.vm t' ∧ s'.coldMidBlock = false := by
  intro s' hs'
  by_cases hsc : ∃ hash, op = .callSyscall hash
  · obtain ⟨hash, rfl⟩ := hsc
    simp only [cstepOp] at h
    simp only [stepOpView] at hs'
    split at hs'
    · rename_i vm' hsys
      injection hs' with hs'
      subst hs'
      exact ⟨hM hash _ _ T t' T'
        (hrel.jump (s.vm.cu - 1) _ _ (congrArg (· + 1) hrel.pc)) h vm' hsys, rfl⟩
    · cases hs'
  · obtain ⟨s0, hs0, hrel', hcold⟩ := cstepOp_plain M P sys op s t T t' T' hrel
      (fun hash he => hsc ⟨hash, he⟩) h
    rw [hs0] at hs'
    injection hs' with hs'
    subst hs'
    exact ⟨hrel', hcold⟩

#trjitt_verify_axioms cstepOp_eq_fast
#trjitt_verify_axioms cstepOp_plain
#trjitt_verify_axioms cstepOp_sound

end Trjitt.Ir.SlotSpec
