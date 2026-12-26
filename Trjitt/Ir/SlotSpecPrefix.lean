import Trjitt.AxiomGate
import Trjitt.Ir.PackedSem
import Trjitt.Ir.SlotSpecMem

/-!
# Marker-tracking concrete prefix evaluation (`Trjitt.Ir.SlotSpec`)

`cstepOp` executes one canonical sBPF operation on the frozen *template* state while tracking
which registers and memory bytes may differ in an actual call (`Marks`). It refuses to step
(`none`) at a branch on a marked value, at a store through a marked address, at a syscall the model
does not answer, at an indirect call whose target is marked or no landing point of the program, and
at program exit. A division by a marked divisor and a load through a marked address give a marked
result: an actual call may fault there, and then it stops the same way in every program that keeps
the instruction (`mayStop`).

`cstepOp_sound` is the non-interference theorem: whenever an actual state related to the template
by `PrefixRel` continues in the real `stepOpView` semantics, it lands on the same pc with the same
call stack, and is again related to the stepped template. `cstepOp_plain` says that it does
continue, except at a syscall or where `mayStop` holds.
-/

namespace Trjitt.Ir.SlotSpec

open Trjitt.Sbpf

/-! ## 1. Marks and the relation between an actual and the template state -/

/-- Which callee-saved registers of one saved frame may differ from the template. -/
structure FMark where
  m6 : Bool
  m7 : Bool
  m8 : Bool
  m9 : Bool
  deriving Inhabited, BEq, DecidableEq, Repr

/-- One marker byte per register (at least 11 entries, normally padded to 16), per stack, heap and input byte, and per external
    subregion byte (`0` means the actual value is known to equal the template value), plus one
    marker set per saved call frame. -/
structure Marks where
  regs  : ByteArray
  stack : ByteArray
  heap  : ByteArray
  input : ByteArray
  fm    : Array FMark := #[]
  ext   : Array ByteArray := #[]
  deriving Inhabited

namespace Marks

@[inline] def reg (T : Marks) (r : Reg) : Bool := T.regs.get! r.toNat != 0

def setReg (T : Marks) (r : Reg) (x : Bool) : Marks :=
  { T with regs := T.regs.set! r.toNat (if x then 1 else 0) }

/-- In-place twin of `setReg`. -/
def setRegFast (T : Marks) (r : Reg) (x : Bool) : Marks :=
  match T with
  | ⟨regs, st, hp, inp, fm, ext⟩ => ⟨regs.set! r.toNat (if x then 1 else 0), st, hp, inp, fm, ext⟩

@[csimp] theorem setReg_eq_fast : @setReg = @setRegFast := by
  funext T r x; cases T; rfl

@[inline] def region (T : Marks) : MemRegionId → ByteArray
  | .stack  => T.stack
  | .input  => T.input
  | .heap   => T.heap
  | .rodata => ByteArray.empty

@[inline] def loc (T : Marks) : SlotLoc → ByteArray
  | .flat rid => T.region rid
  | .ext idx  => T.ext[idx]!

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
  | ⟨regs, st, hp, inp, fm, ext⟩ =>
    match rid with
    | .stack  => ⟨regs, markBytes st off w (if x then 1 else 0), hp, inp, fm, ext⟩
    | .input  => ⟨regs, st, hp, markBytes inp off w (if x then 1 else 0), fm, ext⟩
    | .heap   => ⟨regs, st, markBytes hp off w (if x then 1 else 0), inp, fm, ext⟩
    | .rodata => ⟨regs, st, hp, inp, fm, ext⟩

@[csimp] theorem markRegion_eq_fast : @markRegion = @markRegionFast := by
  funext T rid off w x; cases T; cases rid <;> rfl

def markLoc (T : Marks) (l : SlotLoc) (off : Nat) (w : MemWidth) (x : Bool) : Marks :=
  match l with
  | .flat rid => T.markRegion rid off w x
  | .ext idx  => { T with ext := T.ext.set! idx (markBytes (T.ext[idx]!) off w (if x then 1 else 0)) }

/-- In-place twin of `markLoc`. -/
def markLocFast (T : Marks) (l : SlotLoc) (off : Nat) (w : MemWidth) (x : Bool) : Marks :=
  match l with
  | .flat rid => T.markRegionFast rid off w x
  | .ext idx =>
    match T with
    | ⟨regs, st, hp, inp, fm, ext⟩ =>
      ⟨regs, st, hp, inp, fm, ext.modify idx fun mk => markBytes mk off w (if x then 1 else 0)⟩

@[csimp] theorem markLoc_eq_fast : @markLoc = @markLocFast := by
  funext T l off w x
  cases l with
  | flat rid =>
    exact congrFun (congrFun (congrFun (congrFun (congrFun markRegion_eq_fast T) rid) off) w) x
  | ext idx => cases T; simp only [markLoc, markLocFast, modify_eq_set_bang]

/-- Markers after an internal call: the callee-saved registers keep their markers in the pushed
    frame, and the new frame pointer is known. -/
def call (T : Marks) : Marks :=
  { T.setReg 10 false with fm := T.fm.push ⟨T.reg 6, T.reg 7, T.reg 8, T.reg 9⟩ }

/-- Markers after returning into the caller: `r6..r9` take the markers of the popped frame. -/
def ret (T : Marks) : Marks :=
  let m := T.fm.back!
  { ((((T.setReg 6 m.m6).setReg 7 m.m7).setReg 8 m.m8).setReg 9 m.m9).setReg 10 false with
    fm := T.fm.pop }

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
  mkSize : 11 ≤ T.regs.size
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
      rw [Marks.reg_setReg_self T r x (Nat.lt_of_lt_of_le hd h.mkSize)] at hr
      rw [getElem_bang_set_bang_self sr r.toNat va (by have := h.size; have := h.wf; omega),
          getElem_bang_set_bang_self tr r.toNat vt (by have := h.wf; omega)]
      exact hv hr
    · rw [Marks.reg_setReg_ne T dst r x hrd] at hr
      have hn : dst.toNat ≠ r.toNat := fun hh =>
        hrd (UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hh.symm))
      rw [getElem_bang_set_bang_ne sr dst.toNat r.toNat va hn,
          getElem_bang_set_bang_ne tr dst.toNat r.toNat vt hn]
      exact h.vals r hr

/-! ### Call stacks with per-frame markers -/

/-- Same return pc and frame pointer; saved `r6..r9` equal unless marked. -/
structure FrameRel (m : FMark) (a t : CallFrame) : Prop where
  ret : a.returnPc = t.returnPc
  r10 : a.savedR10 = t.savedR10
  r6  : m.m6 = false → a.savedR6 = t.savedR6
  r7  : m.m7 = false → a.savedR7 = t.savedR7
  r8  : m.m8 = false → a.savedR8 = t.savedR8
  r9  : m.m9 = false → a.savedR9 = t.savedR9

/-- Call stacks of equal depth, related frame by frame. -/
structure FramesRel (fm : Array FMark) (sf tf : Array CallFrame) : Prop where
  size  : sf.size = tf.size
  msize : fm.size = tf.size
  rel   : ∀ i, i < tf.size → FrameRel fm[i]! sf[i]! tf[i]!

theorem getElem!_push_lt {α : Type} [Inhabited α] (xs : Array α) (x : α) (i : Nat)
    (h : i < xs.size) : (xs.push x)[i]! = xs[i]! := by
  rw [getElem!_pos (xs.push x) i (by rw [Array.size_push]; omega), getElem!_pos xs i h]
  exact Array.getElem_push_lt h

theorem getElem!_push_eq {α : Type} [Inhabited α] (xs : Array α) (x : α) :
    (xs.push x)[xs.size]! = x := by
  rw [getElem!_pos (xs.push x) xs.size (by rw [Array.size_push]; omega)]
  exact Array.getElem_push_eq

theorem getElem!_pop {α : Type} [Inhabited α] (xs : Array α) (i : Nat) (h : i < xs.size - 1) :
    (xs.pop)[i]! = xs[i]! := by
  rw [getElem!_pos xs.pop i (by rw [Array.size_pop]; exact h), getElem!_pos xs i (by omega)]
  exact Array.getElem_pop _

theorem back!_eq {α : Type} [Inhabited α] (xs : Array α) : xs.back! = xs[xs.size - 1]! := rfl

theorem FramesRel.push {fm : Array FMark} {sf tf : Array CallFrame} (h : FramesRel fm sf tf)
    (m : FMark) (a t : CallFrame) (hf : FrameRel m a t) :
    FramesRel (fm.push m) (sf.push a) (tf.push t) where
  size := by rw [Array.size_push, Array.size_push, h.size]
  msize := by rw [Array.size_push, Array.size_push, h.msize]
  rel := by
    intro i hi
    rw [Array.size_push] at hi
    by_cases hlt : i < tf.size
    · rw [getElem!_push_lt fm m i (by rw [h.msize]; exact hlt),
          getElem!_push_lt sf a i (by rw [h.size]; exact hlt), getElem!_push_lt tf t i hlt]
      exact h.rel i hlt
    · have hi' : i = tf.size := by omega
      subst hi'
      have e1 : (fm.push m)[tf.size]! = m := by rw [← h.msize]; exact getElem!_push_eq fm m
      have e2 : (sf.push a)[tf.size]! = a := by rw [← h.size]; exact getElem!_push_eq sf a
      rw [e1, e2, getElem!_push_eq tf t]
      exact hf

theorem FramesRel.back {fm : Array FMark} {sf tf : Array CallFrame} (h : FramesRel fm sf tf)
    (hpos : 0 < tf.size) : FrameRel fm.back! sf.back! tf.back! := by
  rw [back!_eq, back!_eq, back!_eq, h.msize, h.size]
  exact h.rel (tf.size - 1) (by omega)

theorem FramesRel.pop {fm : Array FMark} {sf tf : Array CallFrame} (h : FramesRel fm sf tf) :
    FramesRel fm.pop sf.pop tf.pop where
  size := by rw [Array.size_pop, Array.size_pop, h.size]
  msize := by rw [Array.size_pop, Array.size_pop, h.msize]
  rel := by
    intro i hi
    rw [Array.size_pop] at hi
    rw [getElem!_pop fm i (by rw [h.msize]; exact hi), getElem!_pop sf i (by rw [h.size]; exact hi),
        getElem!_pop tf i hi]
    exact h.rel i (by omega)

/-- Memories of the same shape agreeing off the marked bytes (`rodata` is identical; external
    subregions match in count, shape and unmarked bytes). -/
structure MemRel (T : Marks) (a t : GuestMem) : Prop where
  stack   : RegionRel T.stack a.stack t.stack
  input   : RegionRel T.input a.input t.input
  heap    : RegionRel T.heap a.heap t.heap
  rodata  : a.rodata = t.rodata
  extSize : a.extRegions.size = t.extRegions.size
  mkExt   : T.ext.size = t.extRegions.size
  ext     : ∀ i, i < t.extRegions.size → RegionRel (T.ext[i]!) (a.extRegions[i]!) (t.extRegions[i]!)

theorem MemRel.mkFlat {T : Marks} {a t : GuestMem}
    (hstack : RegionRel T.stack a.stack t.stack)
    (hinput : RegionRel T.input a.input t.input)
    (hheap : RegionRel T.heap a.heap t.heap)
    (hrodata : a.rodata = t.rodata)
    (ha : a.extRegions = #[]) (ht : t.extRegions = #[]) (hmk : T.ext = #[]) :
    MemRel T a t where
  stack := hstack
  input := hinput
  heap := hheap
  rodata := hrodata
  extSize := by rw [ha, ht]
  mkExt := by rw [hmk, ht]; rfl
  ext := fun i hi => by rw [ht] at hi; exact absurd hi (Nat.not_lt_zero _)

theorem MemRel.extA_of_empty {T : Marks} {a t : GuestMem} (h : MemRel T a t)
    (ht : t.extRegions = #[]) : a.extRegions = #[] :=
  Array.eq_empty_of_size_eq_zero (by rw [h.extSize, ht]; rfl)

theorem MemRel.extLayout {T : Marks} {a t : GuestMem} (h : MemRel T a t) :
    ExtRegionsLayoutEq a.extRegions t.extRegions := by
  refine ⟨h.extSize, fun i hi1 hi2 => ?_⟩
  have hr := h.ext i hi2
  rw [getElem!_pos a.extRegions i hi1, getElem!_pos t.extRegions i hi2] at hr
  exact ⟨hr.vaddr, hr.size, hr.writable⟩

/-- The actual state `s` follows the template `t`: same pc, call stacks related frame by frame,
    registers and memory equal off the marks. Compute units are deliberately unconstrained. -/
structure PrefixRel (T : Marks) (s t : VmState) : Prop where
  pc     : s.pc = t.pc
  frames : FramesRel T.fm s.frames t.frames
  regs   : RegsRel T s.regs t.regs
  mem    : MemRel T s.mem t.mem

theorem RegsRel.setFm {T : Marks} {sr tr : Array UInt64} (h : RegsRel T sr tr)
    (fm : Array FMark) : RegsRel { T with fm := fm } sr tr :=
  ⟨h.size, h.wf, h.mkSize, h.vals⟩

theorem MemRel.setFm {T : Marks} {a t : GuestMem} (h : MemRel T a t) (fm : Array FMark) :
    MemRel { T with fm := fm } a t :=
  ⟨h.stack, h.input, h.heap, h.rodata, h.extSize, h.mkExt, h.ext⟩

/-- A template state with its marks: an abstract state of the evaluators built on `PrefixRel`. -/
structure PrefixState where
  t : VmState
  T : Marks
  deriving Inhabited

theorem MemRel.setReg {T : Marks} {a t : GuestMem} (h : MemRel T a t) (r : Reg) (x : Bool) :
    MemRel (T.setReg r x) a t :=
  ⟨h.stack, h.input, h.heap, h.rodata, h.extSize, h.mkExt, h.ext⟩

theorem MemRel.locate_eq {T : Marks} {a t : GuestMem} (h : MemRel T a t) (cfg : AgaveConfig)
    (len addr : UInt64) : locate cfg a len addr = locate cfg t len addr :=
  locate_congr cfg a t len addr ⟨h.stack.vaddr, h.stack.size⟩ ⟨h.input.vaddr, h.input.size⟩
    ⟨h.heap.vaddr, h.heap.size⟩ ⟨by rw [h.rodata], by rw [h.rodata]⟩

theorem MemRel.locateAll_eq {T : Marks} {a t : GuestMem} (h : MemRel T a t) (cfg : AgaveConfig)
    (len addr : UInt64) : locateAll cfg a len addr = locateAll cfg t len addr :=
  locateAll_congr cfg a t len addr ⟨h.stack.vaddr, h.stack.size⟩ ⟨h.input.vaddr, h.input.size⟩
    ⟨h.heap.vaddr, h.heap.size⟩ ⟨by rw [h.rodata], by rw [h.rodata]⟩ h.extLayout

/-- A located template load (flat or external) succeeds in the actual memory too, with the same
    value when no byte of the access is marked. -/
theorem MemRel.loadAll {T : Marks} {a t : GuestMem} (h : MemRel T a t) (cfg : AgaveConfig)
    (w : MemWidth) (addr : UInt64) (loc : SlotLoc) (o : Nat)
    (hl : locateAll cfg t w.bytes addr = some (loc, o)) :
    ∃ va, a.loadWithCfg cfg w addr = some va ∧
      (anyMarked (T.loc loc) o w = false → va = readRegionBytes (getLoc t loc) w o) := by
  refine ⟨readRegionBytes (getLoc a loc) w o, ?_, ?_⟩
  · rw [loadWithCfg_eq_locateAll cfg a w addr, h.locateAll_eq, hl]; rfl
  · intro hm
    obtain ⟨hb, hidx⟩ := locateAll_bound cfg t w.bytes addr loc o hl
    cases loc with
    | flat rid =>
      cases rid with
      | stack  => exact h.stack.read_eq w o hb hm
      | input  => exact h.input.read_eq w o hb hm
      | heap   => exact h.heap.read_eq w o hb hm
      | rodata => show readRegionBytes a.rodata w o = readRegionBytes t.rodata w o; rw [h.rodata]
    | ext idx =>
      exact (h.ext idx (hidx idx rfl)).read_eq w o hb hm

/-- Flat-only specialization of `MemRel.loadAll`. -/
theorem MemRel.load {T : Marks} {a t : GuestMem} (h : MemRel T a t) (cfg : AgaveConfig)
    (w : MemWidth) (addr : UInt64) (rid : MemRegionId) (o : Nat)
    (ht : t.extRegions = #[]) (hl : locate cfg t w.bytes addr = some (rid, o)) :
    ∃ va, a.loadWithCfg cfg w addr = some va ∧
      (anyMarked (T.region rid) o w = false → va = readRegionBytes (getRegion t rid) w o) := by
  refine ⟨readRegionBytes (getRegion a rid) w o, ?_, ?_⟩
  · rw [loadWithCfg_eq_locate cfg a w addr (h.extA_of_empty ht), h.locate_eq, hl]; rfl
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

/-- A located template store (flat or external) succeeds in the actual memory too; the written
    bytes are marked exactly when the stored values may differ. -/
theorem MemRel.storeAll {T : Marks} {a t : GuestMem} (h : MemRel T a t) (cfg : AgaveConfig)
    (w : MemWidth) (addr va vt : UInt64) (x : Bool) (hv : x = false → va = vt)
    (loc : SlotLoc) (o : Nat) (m' : GuestMem)
    (hl : locateAll cfg t w.bytes addr = some (loc, o)) (hs : storeAtAll t loc o w vt = some m') :
    ∃ ma', a.storeWithCfg cfg w addr va = some ma' ∧ MemRel (T.markLoc loc o w x) ma' m' := by
  rw [storeWithCfg_eq_locateAll cfg a w addr va, h.locateAll_eq, hl]
  cases loc with
  | flat rid =>
    cases rid with
    | stack =>
      simp only [storeAtAll, storeAt] at hs
      split at hs
      · rename_i hw
        injection hs with hs; subst hs
        have hwa : a.stack.writable = true := h.stack.writable.trans hw
        refine ⟨{ a with stack := { a.stack with data := writeBytesLE a.stack.data o w va } },
          by simp only [Option.bind, storeAtAll, storeAt, hwa, ↓reduceIte], ?_⟩
        exact ⟨h.stack.store o w va vt x hv, h.input, h.heap, h.rodata, h.extSize, h.mkExt, h.ext⟩
      · cases hs
    | input =>
      simp only [storeAtAll, storeAt] at hs
      split at hs
      · rename_i hw
        injection hs with hs; subst hs
        have hwa : a.input.writable = true := h.input.writable.trans hw
        refine ⟨{ a with input := { a.input with data := writeBytesLE a.input.data o w va } },
          by simp only [Option.bind, storeAtAll, storeAt, hwa, ↓reduceIte], ?_⟩
        exact ⟨h.stack, h.input.store o w va vt x hv, h.heap, h.rodata, h.extSize, h.mkExt, h.ext⟩
      · cases hs
    | heap =>
      simp only [storeAtAll, storeAt] at hs
      split at hs
      · rename_i hw
        injection hs with hs; subst hs
        have hwa : a.heap.writable = true := h.heap.writable.trans hw
        refine ⟨{ a with heap := { a.heap with data := writeBytesLE a.heap.data o w va } },
          by simp only [Option.bind, storeAtAll, storeAt, hwa, ↓reduceIte], ?_⟩
        exact ⟨h.stack, h.input, h.heap.store o w va vt x hv, h.rodata, h.extSize, h.mkExt, h.ext⟩
      · cases hs
    | rodata => simp only [storeAtAll, storeAt] at hs; cases hs
  | ext idx =>
    obtain ⟨_, hidx⟩ := locateAll_bound cfg t w.bytes addr (.ext idx) o hl
    have hilt : idx < t.extRegions.size := hidx idx rfl
    have hidxA : idx < a.extRegions.size := by rw [h.extSize]; exact hilt
    have hidxM : idx < T.ext.size := by rw [h.mkExt]; exact hilt
    have hreg := h.ext idx hilt
    simp only [storeAtAll] at hs
    split at hs
    · rename_i hw
      injection hs with hs; subst hs
      have hwa : (a.extRegions[idx]!).writable = true := hreg.writable.trans hw
      refine ⟨{ a with extRegions := a.extRegions.set! idx ({ a.extRegions[idx]! with data := writeBytesLE (a.extRegions[idx]!).data o w va }) },
        by simp only [Option.bind, storeAtAll, hwa, ↓reduceIte], ?_⟩
      refine ⟨h.stack, h.input, h.heap, h.rodata, ?_, ?_, ?_⟩
      · show (a.extRegions.set! idx _).size = (t.extRegions.set! idx _).size
        rw [array_set_bang_size, array_set_bang_size]; exact h.extSize
      · show (T.ext.set! idx _).size = (t.extRegions.set! idx _).size
        rw [array_set_bang_size, array_set_bang_size]; exact h.mkExt
      · intro i hi
        have hi' : i < t.extRegions.size := by
          simpa only [array_set_bang_size] using hi
        by_cases hieq : idx = i
        · subst hieq
          show RegionRel ((T.ext.set! idx _)[idx]!) ((a.extRegions.set! idx _)[idx]!)
            ((t.extRegions.set! idx _)[idx]!)
          rw [getElem_bang_set_bang_self _ _ _ hidxM,
              getElem_bang_set_bang_self _ _ _ hidxA,
              getElem_bang_set_bang_self _ _ _ hilt]
          exact hreg.store o w va vt x hv
        · show RegionRel ((T.ext.set! idx _)[i]!) ((a.extRegions.set! idx _)[i]!)
            ((t.extRegions.set! idx _)[i]!)
          rw [getElem_bang_set_bang_ne _ _ _ _ hieq,
              getElem_bang_set_bang_ne _ _ _ _ hieq,
              getElem_bang_set_bang_ne _ _ _ _ hieq]
          exact h.ext i hi'
    · cases hs

/-- Flat-only specialization of `MemRel.storeAll`. -/
theorem MemRel.store {T : Marks} {a t : GuestMem} (h : MemRel T a t) (cfg : AgaveConfig)
    (w : MemWidth) (addr va vt : UInt64) (x : Bool) (hv : x = false → va = vt)
    (rid : MemRegionId) (o : Nat) (m' : GuestMem)
    (ht : t.extRegions = #[])
    (hl : locate cfg t w.bytes addr = some (rid, o)) (hs : storeAt t rid o w vt = some m') :
    ∃ ma', a.storeWithCfg cfg w addr va = some ma' ∧ MemRel (T.markRegion rid o w x) ma' m' := by
  have hl' : locateAll cfg t w.bytes addr = some (.flat rid, o) := by
    rw [locateAll_eq_locate cfg t w.bytes addr ht, hl]; rfl
  exact h.storeAll cfg w addr va vt x hv (.flat rid) o m' hl' hs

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

/-- Unsigned division and remainder: whether they fault depends on the divisor alone. -/
def isDivOp : AluOp → Bool
  | .div | .mod => true
  | _ => false

theorem evalAlu64_div (ver : Version) (op : AluOp) (isImm : Bool) (h : isDivOp op = true)
    (a a' b v : UInt64) (hv : evalAlu64 ver op isImm a b = some v) :
    ∃ v', evalAlu64 ver op isImm a' b = some v' := by
  have key : ∀ (d : UInt64) (f : UInt64 → UInt64), (if d == 0 then none else some (f a)) = some v →
      ∃ v', (if d == 0 then none else some (f a')) = some v' := by
    intro d f hf
    split at hf
    · cases hf
    · exact ⟨_, by rename_i hd; simp only [hd]; rfl⟩
  cases op <;> first
    | (simp only [isDivOp, Bool.false_eq_true] at h; done)
    | exact key (if isImm && ver.enablePqr then zext32 b else b) (· / (if isImm && ver.enablePqr then zext32 b else b)) hv
    | exact key (if isImm && ver.enablePqr then zext32 b else b) (· % (if isImm && ver.enablePqr then zext32 b else b)) hv

theorem evalAlu32_div (ver : Version) (op : AluOp) (isImm : Bool) (h : isDivOp op = true)
    (a a' b v : UInt64) (hv : evalAlu32 ver op isImm a b = some v) :
    ∃ v', evalAlu32 ver op isImm a' b = some v' := by
  have key : ∀ (d : UInt32) (f : UInt64 → UInt64), (if d == 0 then none else some (f a)) = some v →
      ∃ v', (if d == 0 then none else some (f a')) = some v' := by
    intro d f hf
    split at hf
    · cases hf
    · exact ⟨_, by rename_i hd; simp only [hd]; rfl⟩
  cases op <;> first
    | (simp only [isDivOp, Bool.false_eq_true] at h; done)
    | exact key b.toUInt32 (fun x => (x.toUInt32 / b.toUInt32).toUInt64) hv
    | exact key b.toUInt32 (fun x => (x.toUInt32 % b.toUInt32).toUInt64) hv

/-- Shared ALU step: with `tin` the "result may differ" flag, the actual evaluation succeeds
    and agrees with the template whenever `tin` is clear. An operation whose operands may
    differ must be total, or fault on its divisor alone (`divOnly`) with that divisor known. -/
theorem alu_ni (eval : UInt64 → UInt64 → Option UInt64) (isMov total divOnly : Bool)
    (hmov : isMov = true → ∀ a a' b, eval a b = eval a' b)
    (htot : total = true → ∀ a b, ∃ v, eval a b = some v)
    (hdiv : divOnly = true → ∀ a a' b v, eval a b = some v → ∃ v', eval a' b = some v')
    (aS aT bS bT : UInt64) (tA tB : Bool)
    (ha : tA = false → aS = aT) (hb : tB = false → bS = bT)
    (v : UInt64) (hT : eval aT bT = some v)
    (hok : ((((!isMov) && tA) || tB) && !(total || (divOnly && !tB))) = false) :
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
    simp only [Bool.true_and, Bool.not_eq_false', Bool.or_eq_true, Bool.and_eq_true,
      Bool.not_eq_true'] at hok
    rcases hok with hok | ⟨hd, hB⟩
    · obtain ⟨va, hva⟩ := htot hok aS bS
      exact ⟨va, hva, fun h => by cases h⟩
    · obtain ⟨va, hva⟩ := hdiv hd aT aS bT v hT
      exact ⟨va, by rw [hb hB]; exact hva, fun h => by cases h⟩

/-! ## 3. Syscall models -/

/-- A model of the syscalls the prefix may step through: given the syscall hash, the template
    state the handler would receive and the marks, it returns the template state and marks
    after the call, or `none` to end the prefix there. A model may be optimistic about
    conditions under which the real handler halts (compute budget, alignment, overlap): it is
    only consulted for runs in which the handler continues. -/
structure SysModel where
  step  : UInt32 → VmState → Marks → Option (VmState × Marks)
  /-- Calls that never return to the program (`abort`, `sol_panic_`). -/
  stops : UInt32 → Bool := fun _ => false

instance : CoeFun SysModel (fun _ => UInt32 → VmState → Marks → Option (VmState × Marks)) := ⟨SysModel.step⟩

/-- `M` is sound for the handler `sys`: whenever the handler continues from a state related
    to the template, its result is related to the model's result; and the handler never continues
    from a call `M` says stops the program. -/
structure SysModel.Sound (M : SysModel) (sys : SyscallHandler) : Prop where
  step : ∀ (h : UInt32) (s t : VmState) (T : Marks) (t' : VmState) (T' : Marks),
    PrefixRel T s t → M h t T = some (t', T') → ∀ s', sys h s = .cont s' → PrefixRel T' s' t'
  halt : ∀ (h : UInt32) (s s' : VmState), M.stops h = true → sys h s ≠ .cont s'

/-- The model that steps through no syscall. It is sound for every handler. -/
def SysModel.stop : SysModel := { step := fun _ _ _ => none }

theorem SysModel.stop_sound (sys : SyscallHandler) : SysModel.stop.Sound sys where
  step := fun _ _ _ _ _ _ _ h => by cases h
  halt := fun _ _ _ h => by cases h

/-! ## 4. The concrete prefix step -/

/-- An actual call may fault at this operation although the template does not, or the other way
    round: a division whose divisor is marked, or a load through a marked address. -/
def mayStop (T : Marks) : IrOpView → Bool
  | .alu64Imm aop dst _ => (((!isMovOp aop) && T.reg dst) || false) && !(aluTotal64 aop || (isDivOp aop && !false))
  | .alu64Reg aop dst src =>
    (((!isMovOp aop) && T.reg dst) || T.reg src) && !(aluTotal64 aop || (isDivOp aop && !T.reg src))
  | .alu32Imm aop dst _ => (((!isMovOp aop) && T.reg dst) || false) && !(aluTotal32 aop || (isDivOp aop && !false))
  | .alu32Reg aop dst src =>
    (((!isMovOp aop) && T.reg dst) || T.reg src) && !(aluTotal32 aop || (isDivOp aop && !T.reg src))
  | .ldx _ _ src _ => T.reg src
  | _ => false

/-- Slot an indirect call through `v` enters. -/
@[inline] def callxTarget (P : PackedIrProg) (v : UInt64) : Nat := (v - P.cfg.textVaddr).toNat / 8

/-- One template step with marker propagation. `none` means "stop the prefix here". An indirect
    call through a known value is followed when it lands on a landing point of `P`: the call then
    stays in the packed slots. -/
def cstepOp (M : SysModel) (P : PackedIrProg) (op : IrOpView) (t : VmState) (T : Marks) :
    Option (VmState × Marks) :=
  match op with
  | .alu64Imm aop dst imm =>
    if dst.toNat < 11 then
      match evalAlu64 P.version aop true (t.getReg dst) (sext32To64 imm) with
      | none => if mayStop T (.alu64Imm aop dst imm) then some ({ t.setReg dst 0 with pc := t.pc + 1 }, T.setReg dst true) else none
      | some v =>
        some ({ t.setReg dst v with pc := t.pc + 1 },
                   T.setReg dst (((!(isMovOp aop)) && T.reg dst) || false))
    else none
  | .alu64Reg aop dst src =>
    if dst.toNat < 11 then
      match evalAlu64 P.version aop false (t.getReg dst) (t.getReg src) with
      | none => if mayStop T (.alu64Reg aop dst src) then some ({ t.setReg dst 0 with pc := t.pc + 1 }, T.setReg dst true) else none
      | some v =>
        some ({ t.setReg dst v with pc := t.pc + 1 },
                   T.setReg dst (((!(isMovOp aop)) && T.reg dst) || T.reg src))
    else none
  | .alu32Imm aop dst imm =>
    if dst.toNat < 11 then
      match evalAlu32 P.version aop true (t.getReg dst) (sext32To64 imm) with
      | none => if mayStop T (.alu32Imm aop dst imm) then some ({ t.setReg dst 0 with pc := t.pc + 1 }, T.setReg dst true) else none
      | some v =>
        some ({ t.setReg dst v with pc := t.pc + 1 },
                   T.setReg dst (((!(isMovOp aop)) && T.reg dst) || false))
    else none
  | .alu32Reg aop dst src =>
    if dst.toNat < 11 then
      match evalAlu32 P.version aop false (t.getReg dst) (t.getReg src) with
      | none => if mayStop T (.alu32Reg aop dst src) then some ({ t.setReg dst 0 with pc := t.pc + 1 }, T.setReg dst true) else none
      | some v =>
        some ({ t.setReg dst v with pc := t.pc + 1 },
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
      match locateAll P.cfg t.mem w.bytes (t.getReg src + sextInt64 off.toInt) with
      | none => none
      | some (loc, o) =>
        some ({ t.setReg dst (readRegionBytes (getLoc t.mem loc) w o) with pc := t.pc + 1 },
              T.setReg dst (anyMarked (T.loc loc) o w))
    else if dst.toNat < 11 ∧ mayStop T (.ldx w dst src off) = true then
      some ({ t.setReg dst 0 with pc := t.pc + 1 }, T.setReg dst true)
    else none
  | .stx w dst src off =>
    if T.reg dst = false then
      match locateAll P.cfg t.mem w.bytes (t.getReg dst + sextInt64 off.toInt) with
      | none => none
      | some (loc, o) =>
        match storeAtAll t.mem loc o w (t.getReg src) with
        | none => none
        | some m' => some ({ t with mem := m', pc := t.pc + 1 }, T.markLoc loc o w (T.reg src))
    else none
  | .stImm w dst off imm =>
    if T.reg dst = false then
      match locateAll P.cfg t.mem w.bytes (t.getReg dst + sextInt64 off.toInt) with
      | none => none
      | some (loc, o) =>
        match storeAtAll t.mem loc o w (sext32To64 imm) with
        | none => none
        | some m' => some ({ t with mem := m', pc := t.pc + 1 }, T.markLoc loc o w false)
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
    else if T.reg 10 = false then
      let frame : CallFrame := {
        savedR6 := t.getReg 6, savedR7 := t.getReg 7, savedR8 := t.getReg 8,
        savedR9 := t.getReg 9, savedR10 := t.getReg 10, returnPc := t.pc + 1 }
      some ({ t.setReg 10 (t.getReg 10 + callFrameBump P.version P.cfg) with
                frames := t.frames.push frame, pc := tgtU32.toNat },
            T.call)
    else none
  | .callReg r =>
    if t.frames.size + 1 ≥ P.cfg.maxCallDepth then none
    else if T.reg r = false ∧ T.reg 10 = false ∧ ¬ t.getReg r < P.cfg.textVaddr ∧
        ¬ callxTarget P (t.getReg r) ≥ P.numSlots ∧
        P.isLeader (callxTarget P (t.getReg r)) = true then
      let frame : CallFrame := {
        savedR6 := t.getReg 6, savedR7 := t.getReg 7, savedR8 := t.getReg 8,
        savedR9 := t.getReg 9, savedR10 := t.getReg 10, returnPc := t.pc + 1 }
      some ({ t.setReg 10 (t.getReg 10 + callFrameBump P.version P.cfg) with
                frames := t.frames.push frame, pc := callxTarget P (t.getReg r) },
            T.call)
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
            T.ret)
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
        | none => if mayStop T (.alu64Imm aop dst imm) then some (⟨regs.set! dst.toNat 0, pc + 1, cu, frames, mem, fv, fl, fk, rd, rp⟩, T.setReg dst true) else none
        | some v =>
          some (⟨regs.set! dst.toNat v, pc + 1, cu, frames, mem, fv, fl, fk, rd, rp⟩,
                     T.setReg dst (((!(isMovOp aop)) && T.reg dst) || false))
      else none
    | .alu64Reg aop dst src =>
      if dst.toNat < 11 then
        match evalAlu64 P.version aop false (regs[dst.toNat]!) (regs[src.toNat]!) with
        | none => if mayStop T (.alu64Reg aop dst src) then some (⟨regs.set! dst.toNat 0, pc + 1, cu, frames, mem, fv, fl, fk, rd, rp⟩, T.setReg dst true) else none
        | some v =>
          some (⟨regs.set! dst.toNat v, pc + 1, cu, frames, mem, fv, fl, fk, rd, rp⟩,
                     T.setReg dst (((!(isMovOp aop)) && T.reg dst) || T.reg src))
      else none
    | .alu32Imm aop dst imm =>
      if dst.toNat < 11 then
        match evalAlu32 P.version aop true (regs[dst.toNat]!) (sext32To64 imm) with
        | none => if mayStop T (.alu32Imm aop dst imm) then some (⟨regs.set! dst.toNat 0, pc + 1, cu, frames, mem, fv, fl, fk, rd, rp⟩, T.setReg dst true) else none
        | some v =>
          some (⟨regs.set! dst.toNat v, pc + 1, cu, frames, mem, fv, fl, fk, rd, rp⟩,
                     T.setReg dst (((!(isMovOp aop)) && T.reg dst) || false))
      else none
    | .alu32Reg aop dst src =>
      if dst.toNat < 11 then
        match evalAlu32 P.version aop false (regs[dst.toNat]!) (regs[src.toNat]!) with
        | none => if mayStop T (.alu32Reg aop dst src) then some (⟨regs.set! dst.toNat 0, pc + 1, cu, frames, mem, fv, fl, fk, rd, rp⟩, T.setReg dst true) else none
        | some v =>
          some (⟨regs.set! dst.toNat v, pc + 1, cu, frames, mem, fv, fl, fk, rd, rp⟩,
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
        match locateAll P.cfg mem w.bytes (regs[src.toNat]! + sextInt64 off.toInt) with
        | none => none
        | some (loc, o) =>
          some (⟨regs.set! dst.toNat (readRegionBytes (getLoc mem loc) w o), pc + 1, cu, frames, mem, fv, fl, fk, rd, rp⟩,
                T.setReg dst (anyMarked (T.loc loc) o w))
      else if dst.toNat < 11 ∧ mayStop T (.ldx w dst src off) = true then
      some (⟨regs.set! dst.toNat 0, pc + 1, cu, frames, mem, fv, fl, fk, rd, rp⟩, T.setReg dst true)
    else none
    | .stx w dst src off =>
      if T.reg dst = false then
        match locateAll P.cfg mem w.bytes (regs[dst.toNat]! + sextInt64 off.toInt) with
        | none => none
        | some (loc, o) =>
          match storeAtAll mem loc o w (regs[src.toNat]!) with
          | none => none
          | some m' => some (⟨regs, pc + 1, cu, frames, m', fv, fl, fk, rd, rp⟩, T.markLoc loc o w (T.reg src))
      else none
    | .stImm w dst off imm =>
      if T.reg dst = false then
        match locateAll P.cfg mem w.bytes (regs[dst.toNat]! + sextInt64 off.toInt) with
        | none => none
        | some (loc, o) =>
          match storeAtAll mem loc o w (sext32To64 imm) with
          | none => none
          | some m' => some (⟨regs, pc + 1, cu, frames, m', fv, fl, fk, rd, rp⟩, T.markLoc loc o w false)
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
      else if T.reg 10 = false then
        let frame : CallFrame := {
          savedR6 := regs[(6 : Reg).toNat]!, savedR7 := regs[(7 : Reg).toNat]!,
          savedR8 := regs[(8 : Reg).toNat]!, savedR9 := regs[(9 : Reg).toNat]!,
          savedR10 := regs[(10 : Reg).toNat]!, returnPc := pc + 1 }
        some (⟨regs.set! (10 : Reg).toNat (regs[(10 : Reg).toNat]! + callFrameBump P.version P.cfg),
                tgtU32.toNat, cu, frames.push frame, mem, fv, fl, fk, rd, rp⟩,
              T.call)
      else none
    | .callReg r =>
      if frames.size + 1 ≥ P.cfg.maxCallDepth then none
      else if T.reg r = false ∧ T.reg 10 = false ∧ ¬ regs[r.toNat]! < P.cfg.textVaddr ∧
          ¬ callxTarget P regs[r.toNat]! ≥ P.numSlots ∧
          P.isLeader (callxTarget P regs[r.toNat]!) = true then
        let tgt := callxTarget P regs[r.toNat]!
        let frame : CallFrame := {
          savedR6 := regs[(6 : Reg).toNat]!, savedR7 := regs[(7 : Reg).toNat]!,
          savedR8 := regs[(8 : Reg).toNat]!, savedR9 := regs[(9 : Reg).toNat]!,
          savedR10 := regs[(10 : Reg).toNat]!, returnPc := pc + 1 }
        some (⟨regs.set! (10 : Reg).toNat (regs[(10 : Reg).toNat]! + callFrameBump P.version P.cfg),
                tgt, cu, frames.push frame, mem, fv, fl, fk, rd, rp⟩,
              T.call)
      else none
    | .callSyscall h => M h ⟨regs, pc + 1, cu, frames, mem, fv, fl, fk, rd, rp⟩ T
    | .exit =>
      if frames.size > 0 then
        let frame := frames.back!
        some (⟨((((regs.set! (6 : Reg).toNat frame.savedR6).set! (7 : Reg).toNat frame.savedR7).set!
                  (8 : Reg).toNat frame.savedR8).set! (9 : Reg).toNat frame.savedR9).set!
                  (10 : Reg).toNat frame.savedR10,
                frame.returnPc, cu, frames.pop, mem, fv, fl, fk, rd, rp⟩,
              T.ret)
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
    (T' : Marks) (hregs : T'.regs = T.regs) (hfm : T'.fm = T.fm) (ma mt : GuestMem)
    (hm : MemRel T' ma mt) (c : Int64) (pcS pcT : Nat) (hpc : pcS = pcT) :
    PrefixRel T' { ({ s with cu := c } : VmState) with mem := ma, pc := pcS }
      { t with mem := mt, pc := pcT } where
  pc := hpc
  frames := by rw [hfm]; exact h.frames
  regs := ⟨h.regs.size, h.regs.wf, by rw [hregs]; exact h.regs.mkSize,
    fun r hr => h.regs.vals r (by simpa only [Marks.reg, hregs] using hr)⟩
  mem := hm

theorem Marks.markRegion_regs (T : Marks) (rid : MemRegionId) (off : Nat) (w : MemWidth)
    (x : Bool) : (T.markRegion rid off w x).regs = T.regs := by
  cases rid <;> rfl

theorem Marks.markRegion_fm (T : Marks) (rid : MemRegionId) (off : Nat) (w : MemWidth)
    (x : Bool) : (T.markRegion rid off w x).fm = T.fm := by
  cases rid <;> rfl

theorem Marks.markLoc_regs (T : Marks) (l : SlotLoc) (off : Nat) (w : MemWidth)
    (x : Bool) : (T.markLoc l off w x).regs = T.regs := by
  cases l with
  | flat rid => exact T.markRegion_regs rid off w x
  | ext _ => rfl

theorem Marks.markLoc_fm (T : Marks) (l : SlotLoc) (off : Nat) (w : MemWidth)
    (x : Bool) : (T.markLoc l off w x).fm = T.fm := by
  cases l with
  | flat rid => exact T.markRegion_fm rid off w x
  | ext _ => rfl

/-- Relation after an internal call from related states. -/
theorem PrefixRel.call_next {T : Marks} {vm1 t : VmState} (h : PrefixRel T vm1 t)
    (h10 : T.reg 10 = false) (bump : UInt64) (tgtS tgtT retS retT : Nat) (htgt : tgtS = tgtT)
    (hret : retS = retT) :
    PrefixRel T.call
      { vm1.setReg 10 (vm1.getReg 10 + bump) with
          frames := vm1.frames.push
            { savedR6 := vm1.getReg 6, savedR7 := vm1.getReg 7, savedR8 := vm1.getReg 8,
              savedR9 := vm1.getReg 9, savedR10 := vm1.getReg 10, returnPc := retS },
          pc := tgtS }
      { t.setReg 10 (t.getReg 10 + bump) with
          frames := t.frames.push
            { savedR6 := t.getReg 6, savedR7 := t.getReg 7, savedR8 := t.getReg 8,
              savedR9 := t.getReg 9, savedR10 := t.getReg 10, returnPc := retT },
          pc := tgtT } := by
  have e10 : vm1.getReg 10 = t.getReg 10 := h.regs.vals 10 h10
  have hr := h.regs.set 10 (by decide) (vm1.getReg 10 + bump) (t.getReg 10 + bump) false
    (fun _ => by rw [e10])
  exact
    { pc := htgt
      frames := h.frames.push _ _ _ ⟨hret, e10, h.regs.vals 6, h.regs.vals 7, h.regs.vals 8,
        h.regs.vals 9⟩
      regs := ⟨hr.size, hr.wf, hr.mkSize, hr.vals⟩
      mem := ⟨h.mem.stack, h.mem.input, h.mem.heap, h.mem.rodata, h.mem.extSize, h.mem.mkExt, h.mem.ext⟩ }

theorem PrefixRel.setReg_rel {T : Marks} {s t : VmState} (h : PrefixRel T s t) (r : Reg)
    (hr : r.toNat < 11) (va vt : UInt64) (x : Bool) (hv : x = false → va = vt) :
    PrefixRel (T.setReg r x) (s.setReg r va) (t.setReg r vt) :=
  ⟨h.pc, h.frames, h.regs.set r hr va vt x hv, h.mem.setReg r x⟩

theorem PrefixRel.setReg_same {T : Marks} {s t : VmState} (h : PrefixRel T s t) (r : Reg)
    (hr : r.toNat < 11) (v : UInt64) :
    PrefixRel (T.setReg r false) (s.setReg r v) (t.setReg r v) :=
  ⟨h.pc, h.frames, h.regs.set r hr v v false (fun _ => rfl), h.mem.setReg r false⟩

/-- Relation after returning into the caller. -/
theorem PrefixRel.exit_next {T : Marks} {vm1 t : VmState} (h : PrefixRel T vm1 t)
    (hpos : 0 < t.frames.size) :
    PrefixRel T.ret
      { ((((vm1.setReg 6 vm1.frames.back!.savedR6).setReg 7 vm1.frames.back!.savedR7).setReg 8
            vm1.frames.back!.savedR8).setReg 9 vm1.frames.back!.savedR9).setReg 10
            vm1.frames.back!.savedR10 with
          frames := vm1.frames.pop, pc := vm1.frames.back!.returnPc }
      { ((((t.setReg 6 t.frames.back!.savedR6).setReg 7 t.frames.back!.savedR7).setReg 8
            t.frames.back!.savedR8).setReg 9 t.frames.back!.savedR9).setReg 10
            t.frames.back!.savedR10 with
          frames := t.frames.pop, pc := t.frames.back!.returnPc } := by
  have hb := h.frames.back hpos
  have h6 := h.setReg_rel 6 (by decide) vm1.frames.back!.savedR6 t.frames.back!.savedR6 _ hb.r6
  have h7 := h6.setReg_rel 7 (by decide) vm1.frames.back!.savedR7 t.frames.back!.savedR7 _ hb.r7
  have h8 := h7.setReg_rel 8 (by decide) vm1.frames.back!.savedR8 t.frames.back!.savedR8 _ hb.r8
  have h9 := h8.setReg_rel 9 (by decide) vm1.frames.back!.savedR9 t.frames.back!.savedR9 _ hb.r9
  have h10 := h9.setReg_rel 10 (by decide) vm1.frames.back!.savedR10 t.frames.back!.savedR10 false
    (fun _ => hb.r10)
  exact ⟨hb.ret, h.frames.pop, h10.regs.setFm _, h10.mem.setFm _⟩

/-- **Non-interference of the prefix step.** If the template steps under `cstepOp` at an operation
    that cannot stop an actual call alone, every related warm actual state takes a continuing
    `stepOpView` step to a related warm state. -/
theorem cstepOp_plain (M : SysModel) (P : PackedIrProg) (sys : SyscallHandler) (op : IrOpView)
    (s : PackedIrState) (t : VmState) (T : Marks) (t' : VmState) (T' : Marks)
    (hrel : PrefixRel T s.vm t) (hns : ∀ hash, op ≠ .callSyscall hash) (hms : mayStop T op = false)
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
      · rw [hms] at h; cases h
      · rename_i v hT
        · have hok := hms
          simp only [mayStop] at hok
          injection h with h; injection h with h1 h2; subst h1; subst h2
          obtain ⟨va, hva, hveq⟩ := alu_ni (evalAlu64 P.version aop true) (isMovOp aop)
            (aluTotal64 aop) (isDivOp aop)
            (fun hm a a' b => by
              have : aop = .mov := isMovOp_eq hm
              subst this; exact evalAlu64_mov _ _ a a' b)
            (fun ht a b => evalAlu64_total _ _ _ a b ht) (evalAlu64_div P.version aop _)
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
      · rw [hms] at h; cases h
      · rename_i v hT
        · have hok := hms
          simp only [mayStop] at hok
          injection h with h; injection h with h1 h2; subst h1; subst h2
          obtain ⟨va, hva, hveq⟩ := alu_ni (evalAlu64 P.version aop false) (isMovOp aop)
            (aluTotal64 aop) (isDivOp aop)
            (fun hm a a' b => by
              have : aop = .mov := isMovOp_eq hm
              subst this; exact evalAlu64_mov _ _ a a' b)
            (fun ht a b => evalAlu64_total _ _ _ a b ht) (evalAlu64_div P.version aop _)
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
      · rw [hms] at h; cases h
      · rename_i v hT
        · have hok := hms
          simp only [mayStop] at hok
          injection h with h; injection h with h1 h2; subst h1; subst h2
          obtain ⟨va, hva, hveq⟩ := alu_ni (evalAlu32 P.version aop true) (isMovOp aop)
            (aluTotal32 aop) (isDivOp aop)
            (fun hm a a' b => by
              have : aop = .mov := isMovOp_eq hm
              subst this; exact evalAlu32_mov _ _ a a' b)
            (fun ht a b => evalAlu32_total _ _ _ a b ht) (evalAlu32_div P.version aop _)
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
      · rw [hms] at h; cases h
      · rename_i v hT
        · have hok := hms
          simp only [mayStop] at hok
          injection h with h; injection h with h1 h2; subst h1; subst h2
          obtain ⟨va, hva, hveq⟩ := alu_ni (evalAlu32 P.version aop false) (isMovOp aop)
            (aluTotal32 aop) (isDivOp aop)
            (fun hm a a' b => by
              have : aop = .mov := isMovOp_eq hm
              subst this; exact evalAlu32_mov _ _ a a' b)
            (fun ht a b => evalAlu32_total _ _ _ a b ht) (evalAlu32_div P.version aop _)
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
      · rename_i loc o hl
        injection h with h; injection h with h1 h2; subst h1; subst h2
        obtain ⟨va, hva, hveq⟩ := hrel.mem.loadAll P.cfg w _ loc o hl
        have haddr : ({ s.vm with cu := s.vm.cu - 1 } : VmState).getReg src + sextInt64 off.toInt =
            t.getReg src + sextInt64 off.toInt := by
          rw [hrel.getReg_eq src hsrc]
        have hva' : ({ s.vm with cu := s.vm.cu - 1 } : VmState).mem.loadWithCfg P.cfg w
            (({ s.vm with cu := s.vm.cu - 1 } : VmState).getReg src + sextInt64 off.toInt) = some va := by
          rw [haddr]; exact hva
        simp only [stepOpView, hva']
        exact ⟨_, rfl, hrel.setReg_next dst hd va _ _ hveq _ _ _ (congrArg (· + 1) hpc), rfl⟩
    · rw [hms] at h; simp only [Bool.false_eq_true, and_false, ↓reduceIte] at h; cases h
  | stx w dst src off =>
    simp only [cstepOp] at h
    split at h
    · rename_i hdst
      split at h
      · cases h
      · rename_i loc o hl
        split at h
        · cases h
        · rename_i m' hs
          injection h with h; injection h with h1 h2; subst h1; subst h2
          obtain ⟨ma, hma, hmrel⟩ := hrel.mem.storeAll P.cfg w _ (s.vm.getReg src) (t.getReg src)
            (T.reg src) (fun hr => hrel.regs.vals src hr) loc o m' hl hs
          have haddr : ({ s.vm with cu := s.vm.cu - 1 } : VmState).getReg dst + sextInt64 off.toInt =
              t.getReg dst + sextInt64 off.toInt := by
            rw [hrel.getReg_eq dst hdst]
          have hma' : ({ s.vm with cu := s.vm.cu - 1 } : VmState).mem.storeWithCfg P.cfg w
              (({ s.vm with cu := s.vm.cu - 1 } : VmState).getReg dst + sextInt64 off.toInt)
              (({ s.vm with cu := s.vm.cu - 1 } : VmState).getReg src) = some ma := by
            rw [haddr]; exact hma
          simp only [stepOpView, hma']
          exact ⟨_, rfl, hrel.store_next _ (Marks.markLoc_regs _ _ _ _ _)
            (Marks.markLoc_fm _ _ _ _ _) ma m' hmrel (s.vm.cu - 1) _ _
            (congrArg (· + 1) hpc), rfl⟩
    · cases h
  | stImm w dst off imm =>
    simp only [cstepOp] at h
    split at h
    · rename_i hdst
      split at h
      · cases h
      · rename_i loc o hl
        split at h
        · cases h
        · rename_i m' hs
          injection h with h; injection h with h1 h2; subst h1; subst h2
          obtain ⟨ma, hma, hmrel⟩ := hrel.mem.storeAll P.cfg w _ (sext32To64 imm) (sext32To64 imm)
            false (fun _ => rfl) loc o m' hl hs
          have haddr : ({ s.vm with cu := s.vm.cu - 1 } : VmState).getReg dst + sextInt64 off.toInt =
              t.getReg dst + sextInt64 off.toInt := by
            rw [hrel.getReg_eq dst hdst]
          have hma' : ({ s.vm with cu := s.vm.cu - 1 } : VmState).mem.storeWithCfg P.cfg w
              (({ s.vm with cu := s.vm.cu - 1 } : VmState).getReg dst + sextInt64 off.toInt)
              (sext32To64 imm) = some ma := by
            rw [haddr]; exact hma
          simp only [stepOpView, hma']
          exact ⟨_, rfl, hrel.store_next _ (Marks.markLoc_regs _ _ _ _ _)
            (Marks.markLoc_fm _ _ _ _ _) ma m' hmrel (s.vm.cu - 1) _ _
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
          injection h with h; injection h with h1 h2; subst h1; subst h2
          have hrel1 : PrefixRel T ({ s.vm with cu := s.vm.cu - 1 } : VmState) t :=
            ⟨hrel.pc, hrel.frames, hrel.regs, hrel.mem⟩
          have hdepth' : ¬ s.vm.frames.size + 1 ≥ P.cfg.maxCallDepth := by
            rw [hrel.frames.size]; exact hdepth
          simp only [stepOpView, hno, hdepth', Bool.false_eq_true, ↓reduceIte]
          exact ⟨_, rfl, hrel1.call_next hg _ _ _ _ _ rfl (congrArg (· + 1) hpc), rfl⟩
        · cases h
  | callReg r =>
    simp only [cstepOp] at h
    split at h
    · cases h
    · rename_i hdepth
      split at h
      · rename_i hg
        obtain ⟨hr, hg10, hlo, hhi, hlead⟩ := hg
        injection h with h; injection h with h1 h2; subst h1; subst h2
        have hrel1 : PrefixRel T ({ s.vm with cu := s.vm.cu - 1 } : VmState) t :=
          ⟨hrel.pc, hrel.frames, hrel.regs, hrel.mem⟩
        have hdepth' : ¬ s.vm.frames.size + 1 ≥ P.cfg.maxCallDepth := by
          rw [hrel.frames.size]; exact hdepth
        have hv := hrel.getReg_eq r hr (s.vm.cu - 1)
        simp only [callxTarget] at hhi hlead
        simp only [stepOpView, hdepth', hv, hlo, hhi, hlead, ↓reduceIte, Bool.not_true]
        exact ⟨_, rfl, hrel1.call_next hg10 _ _ _ _ _ rfl (congrArg (· + 1) hpc), rfl⟩
      · cases h
  | exit =>
    simp only [cstepOp] at h
    split at h
    · rename_i hsz
      injection h with h; injection h with h1 h2; subst h1; subst h2
      have hrel1 : PrefixRel T ({ s.vm with cu := s.vm.cu - 1 } : VmState) t :=
        ⟨hrel.pc, hrel.frames, hrel.regs, hrel.mem⟩
      have hsz' : s.vm.frames.size > 0 := by rw [hrel.frames.size]; exact hsz
      simp only [stepOpView, hsz', ↓reduceIte]
      refine ⟨_, rfl, ?_, rfl⟩
      exact hrel1.exit_next hsz
    · cases h
  | callSyscall hash => exact absurd rfl (hns hash)
  | _ => simp only [cstepOp] at h; cases h

/-- A step that may stop the actual call: when it does not, the written register is marked and the
    states stay related. -/
theorem cstepOp_mayStop (M : SysModel) (P : PackedIrProg) (sys : SyscallHandler) (op : IrOpView)
    (s : PackedIrState) (t : VmState) (T : Marks) (t' : VmState) (T' : Marks)
    (hrel : PrefixRel T s.vm t) (hms : mayStop T op = true)
    (h : cstepOp M P op t T = some (t', T')) (s' : PackedIrState)
    (hs' : stepOpView P sys op s false = .cont s') :
    PrefixRel T' s'.vm t' ∧ s'.coldMidBlock = false := by
  have hpc := hrel.pc
  have fin : ∀ (dst : Reg) (hd : dst.toNat < 11) (va vt : UInt64) (x : Bool), x = true →
      PrefixRel (T.setReg dst x)
        { ({ s.vm with cu := s.vm.cu - 1 } : VmState).setReg dst va with pc := s.vm.pc + 1 }
        { t.setReg dst vt with pc := t.pc + 1 } := fun dst hd va vt x hx =>
    hrel.setReg_next dst hd va vt x (fun h0 => by rw [hx] at h0; cases h0) _ _ _ (congrArg (· + 1) hpc)
  cases op with
  | alu64Imm aop dst imm | alu32Imm aop dst imm =>
    simp only [cstepOp] at h
    simp only [stepOpView] at hs'
    split at hs'
    · cases hs'
    injection hs' with hs'; subst hs'
    have hx := (Bool.and_eq_true_iff.mp hms).1
    split at h
    rotate_left
    · cases h
    rename_i hd
    split at h
    · injection h with h; injection h with h1 h2; subst h1; subst h2
      exact ⟨fin dst hd _ _ true rfl, rfl⟩
    · injection h with h; injection h with h1 h2; subst h1; subst h2
      exact ⟨fin dst hd _ _ _ hx, rfl⟩
  | alu64Reg aop dst src | alu32Reg aop dst src =>
    simp only [cstepOp] at h
    simp only [stepOpView] at hs'
    split at hs'
    · cases hs'
    injection hs' with hs'; subst hs'
    have hx := (Bool.and_eq_true_iff.mp hms).1
    split at h
    rotate_left
    · cases h
    rename_i hd
    split at h
    · injection h with h; injection h with h1 h2; subst h1; subst h2
      exact ⟨fin dst hd _ _ true rfl, rfl⟩
    · injection h with h; injection h with h1 h2; subst h1; subst h2
      exact ⟨fin dst hd _ _ _ hx, rfl⟩
  | ldx w dst src off =>
    simp only [cstepOp] at h
    simp only [stepOpView] at hs'
    split at hs'
    · cases hs'
    injection hs' with hs'; subst hs'
    have hx : T.reg src = true := hms
    split at h
    · rename_i hg; rw [hx] at hg; cases hg.2
    split at h
    · rename_i hg
      injection h with h; injection h with h1 h2; subst h1; subst h2
      exact ⟨fin dst hg.1 _ _ true rfl, rfl⟩
    · cases h
  | _ => cases hms

/-- **Non-interference of the prefix step.** If the template steps under `cstepOp` and the syscall
    model is sound for the handler, every continuing `stepOpView` step of a related warm actual state
    lands on a related warm state. The actual call may instead stop at a syscall or where `mayStop`
    holds; then there is nothing to relate. -/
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
      exact ⟨hM.step hash _ _ T t' T'
        (hrel.jump (s.vm.cu - 1) _ _ (congrArg (· + 1) hrel.pc)) h vm' hsys, rfl⟩
    · cases hs'
  cases hms : mayStop T op with
  | true => exact cstepOp_mayStop M P sys op s t T t' T' hrel hms h s' hs'
  | false =>
    obtain ⟨s0, hs0, hrel', hcold⟩ := cstepOp_plain M P sys op s t T t' T' hrel
      (fun hash he => hsc ⟨hash, he⟩) hms h
    rw [hs0] at hs'
    injection hs' with hs'
    subst hs'
    exact ⟨hrel', hcold⟩

#trjitt_verify_axioms cstepOp_eq_fast
#trjitt_verify_axioms cstepOp_plain
#trjitt_verify_axioms cstepOp_sound

end Trjitt.Ir.SlotSpec
