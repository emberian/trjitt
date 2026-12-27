import Trjitt.Backend.WindowEdges
import Trjitt.Backend.HostSim
import Trjitt.Backend.MachPlanBounds

/-! # What the x86-64 emitter keeps in vector registers

A window check leaves a host pointer, and a store to the frame leaves the bytes it wrote. `plan` finds the later checks and loads that can take
theirs from an XMM register instead. It works in two passes over the slices in layout order.

* Forward (`Live`): which registers would hold what, if every check and every store kept a copy. An operation the simulation does not carry a copy
  across ends all copies (`carries`), and one that writes what a copy depends on ends that copy.
* Backward (`need`): which of the copies are read further on. Only their producers keep one, and every place where the host can arrive without
  them, a block label or the end of a replayed slice, clears or restores exactly these.

The list the backward pass carries is what the simulation needs to know in front of each slot (`certs`). No state is assumed at a public pc.
-/

namespace Trjitt.Backend.X64BlockRun

open Trjitt.Ir Trjitt.Sbpf

/-- What the vector plan keeps in register `x`: the pointer of the window of `span` bytes at `r[base] + minOff`, or the eight bytes
    of the frame slot `r10 + off`. -/
inductive Cert
  | win (x : UInt8) (base : Sbpf.Reg) (minOff : Int32) (span : UInt32) (wr : Bool)
  | slot (x : UInt8) (off : Int16)
  deriving DecidableEq, Inhabited, Repr

/-- The vector register. -/
def Cert.reg : Cert → UInt8
  | .win x .. | .slot x _ => x

end Trjitt.Backend.X64BlockRun

namespace Trjitt.Backend.X64Xmm

open Trjitt.Ir Trjitt.Sbpf Trjitt.Backend.X64BlockRun

structure Use where
  xmm : UInt8 := 0
  delta : Int32 := 0
  deriving Inhabited

/-- A frame slot `r10 + off` and the register that holds its bytes. -/
structure Frame where
  off : Int16
  xmm : UInt8
  deriving Inhabited

structure Hint where
  /-- Where the first and the second check of the slice take their pointer from, if not from a probe. -/
  first : Use := {}
  second : Use := {}
  /-- Where the pointers of window 0 and window 1 are copied to. -/
  save0 : UInt8 := 0
  save1 : UInt8 := 0
  /-- The registers a block clears behind its label. -/
  incoming : UInt16 := 0
  /-- The registers a replay of the slice clears, and those it loads again. -/
  invalidate : UInt16 := 0
  repair : List Frame := []
  /-- The register of a frame access. -/
  frame : UInt8 := 0
  deriving Inhabited

abbrev Plan := Array Hint

@[inline] def hint (p : Plan) (pc : Nat) : Hint :=
  if h : pc < p.size then p[pc] else {}

/-! ## What ends a copy -/

/-- Read and write tables may have different host bases. A subrange with
    a different minimum needs an adjustment *after* checking for a miss. -/
def covers (a b : WindowGuardPlan) : Bool :=
  a.baseReg == b.baseReg && a.writable == b.writable && b.span > 0 &&
  b.span ≤ a.span && a.span < 0x80000000 && a.minOff ≤ b.minOff &&
  (b.minOff.toUInt32 - a.minOff.toUInt32) ≤ a.span - b.span

/-- The frame access of `width` bytes at `r10 + off` misses the eight bytes at `r10 + off'`. -/
def disjoint (off : Int16) (width : MemWidth) (off' : Int16) : Bool :=
  let a := Int32.ofInt off.toInt
  let b := Int32.ofInt off'.toInt
  a + Int32.ofUInt32 width.bytes.toUInt32 ≤ b || b + 8 ≤ a

/-- The operations a copy of the 8-byte slot `r10 + off` survives. -/
def keptOp (off : Int16) (op : IrOpView) : Bool :=
  op.defRegMask &&& IrOpView.regBit 10 == 0 &&
  match op with
  | .stx .. | .stImm .. | .callImm .. | .callReg .. | .callSyscall .. | .exit | .ja .. => false
  | .fastWinStoreReg .. | .fastWinStoreImm .. | .macroOp .winStorePair64 .. => false
  | .fastFrameStoreImm w off' _ => disjoint off' w off
  | .fastFrameStoreReg w _ off' => disjoint off' w off
  | _ => true

end Trjitt.Backend.X64Xmm

namespace Trjitt.Backend.X64BlockRun

open Trjitt.Ir Trjitt.Sbpf

/-- An operation that leaves the certificate good. -/
def Cert.keptBy (op : IrOpView) : Cert → Bool
  | .win _ base .. => op.defRegMask &&& IrOpView.regBit base == 0
  | .slot _ off => X64Xmm.keptOp off op

end Trjitt.Backend.X64BlockRun

namespace Trjitt.Backend.X64Xmm

open Trjitt.Ir Trjitt.Sbpf Trjitt.Backend.X64BlockRun

/-- This exact single access either faults or returns a translated pointer,
    even on the slow path. Other guards may rejoin without a pointer. -/
def singletonHeadFits (ir : PackedIrProg) (blk : MachBlock) (sl : MachSlice) (g : WindowGuardPlan) : Bool :=
  sl.startPc < 0x400000 &&
  blk.blockMaxCu.toNat - (sl.cuConsumedBefore.toNat + 1) < 1024 &&
  match ir.getSlot sl.startPc.toNat with
  | .fastWinLoad ws w _ base off d | .fastWinStoreReg ws w base _ off d
  | .fastWinStoreImm ws w base off d _ =>
    ws == 0 && g.winSlot == 0 && d == 0 && w.bytes.toUInt32 == g.span &&
    g.baseReg == base && g.minOff == Int32.ofInt off.toInt
  | _ => false

/-- A single window operation at the head needs no spill or replay
    of independent trailing instructions. Fail closed for macros, whose
    operands can describe more than one access. -/
def plainSuffix (ir : PackedIrProg) : Nat → Nat → Bool
  | _, 0 => true
  | pc, n+1 =>
    match ir.getSlot pc with
    | .nop .. | .alu64Reg .. | .alu64Imm .. | .alu32Reg .. | .alu32Imm ..
    | .endian .. | .fastFrameLoad .. | .fastFrameStoreReg .. | .fastFrameStoreImm .. =>
      plainSuffix ir (pc+1) n
    | _ => false

def singletonHead (ir : PackedIrProg) (start stop : Nat) : Bool :=
  start+1 < stop && match ir.getSlot start with
    | .fastWinLoad .. | .fastWinStoreReg .. | .fastWinStoreImm .. =>
      plainSuffix ir (start+1) (stop-start-1)
    | _ => false

/-! ## Forward -/

/-- A window pointer in register `x`, copied when `made` replays had been passed. -/
structure Window where
  x    : UInt8
  g    : WindowGuardPlan
  made : Nat
  deriving Inhabited

/-- The eight bytes of a frame slot in register `x`, copied in slice `slice` of the block. -/
structure Copy where
  x     : UInt8
  off   : Int16
  slice : Nat
  deriving Inhabited

def Window.cert (w : Window) : Cert := .win w.x w.g.baseReg w.g.minOff w.g.span w.g.writable
def Copy.cert (c : Copy) : Cert := .slot c.x c.off

/-- The copies there would be at some point if every producer kept one. -/
structure Live where
  wins   : List Window := []
  copies : List Copy := []
  /-- The next register for a window (7 to 12) and for a frame slot (13 to 15). -/
  cursor : UInt8 := 7
  fx     : UInt8 := 13
  /-- Replays and block labels passed, and slices of this block. A copy older than 32 of either is not used. -/
  count  : Nat := 0
  slice  : Nat := 0
  deriving Inhabited

/-- What the emitter would have to be told. A producer names the register it would copy to. -/
inductive Mark
  | door (pc : Nat)
  | head (pc : Nat) (first second : Option (Use × Cert)) (save0 save1 : UInt8)
  | done (pc : Nat)
  | store (pc : Nat) (x : UInt8)
  | load (pc : Nat) (c : Cert)
  deriving Inhabited

/-- A copy that covers guard `g`, out of `ws`. -/
def Live.find (L : Live) (ws : List Window) (g : WindowGuardPlan) : Option Window :=
  ws.find? fun w => L.count - w.made ≤ 32 && covers w.g g

def Window.use (w : Window) (g : WindowGuardPlan) : Use × Cert := (⟨w.x, g.minOff - w.g.minOff⟩, w.cert)

/-- The pointer of guard `g` goes to the next register. -/
@[inline] def Live.keep (L : Live) (g : WindowGuardPlan) : Live :=
  { L with wins := ⟨L.cursor, g, L.count⟩ :: L.wins.filter (·.x != L.cursor), cursor := if L.cursor == 12 then 7 else L.cursor + 1 }

/-- The register a check that probes copies its pointer to, if that is window `ws`. -/
def Live.saves (L : Live) (g : WindowGuardPlan) (ws : UInt8) : UInt8 := if g.winSlot == ws then L.cursor else 0

/-- One guard. `lone`: the check is the slice's only access, one that always leaves a pointer. A store that probes can call the host, which may
    move a region, so no older pointer outlives it. The slices it is told apart from are replayed when a check fails. A check that serves
    one access in front of a plain rest replays that access alone, and no copy of a frame slot is carried past that. -/
@[inline] def Live.head1 (L : Live) (g : WindowGuardPlan) (pc : Nat) (single one fits : Bool) : Live × Mark :=
  match L.find L.wins g with
  | some w =>
    ({ L with copies := if single then [] else L.copies, count := L.count + 1 }, .head pc (some (w.use g)) none 0 0)
  | none =>
    let L' := L.keep g
    ({ L' with
        wins := if g.writable then L'.wins.take 1 else L'.wins
        copies := if single && !fits then [] else L.copies
        count := if one && fits then L.count else L.count + 1 }, .head pc none none (L.saves g 0) (L.saves g 1))

/-- Two guards. -/
def Live.head2 (L : Live) (a b : WindowGuardPlan) (pc : Nat) : Live × Mark :=
  match L.find L.wins a with
  | some w => match L.find L.wins b with
    | some v => ({ L with count := L.count + 1 }, .head pc (some (w.use a)) (some (v.use b)) 0 0)
    | none => ({ L.keep b with count := L.count + 1 }, .head pc (some (w.use a)) none (L.saves b 0) (L.saves b 1))
  | none =>
    let M := L.keep a
    match L.find (L.wins.filter (·.x != L.cursor)) b with
    | some v => ({ M with count := L.count + 1 }, .head pc none (some (v.use b)) (L.saves a 0) (L.saves a 1))
    | none => ({ M.keep b with count := L.count + 1 }, .head pc none none (L.saves a 0 ||| M.saves b 0) (L.saves a 1 ||| M.saves b 1))

/-- Over the guards of slice `sl`. -/
@[inline] def Live.head (ir : PackedIrProg) (blk : MachBlock) (sl : MachSlice) (L : Live) : Live × Option Mark :=
  let s := sl.startPc.toNat
  match sl.kind with
  | .plain => (L, none)
  | .guarded1 g =>
    let r := L.head1 g s (singletonHead ir s sl.endPc.toNat) (s + 1 == sl.endPc.toNat) (singletonHeadFits ir blk sl g)
    (r.1, some r.2)
  | .guarded2 a b => let r := L.head2 a b s; (r.1, some r.2)

/-- Whether an operation that writes the registers `d` leaves every pointer good. -/
def winsKept (d : UInt16) : List Window → Bool
  | [] => true
  | w :: ws => d &&& IrOpView.regBit w.g.baseReg == 0 && winsKept d ws

/-- Whether `op` leaves every copy of a frame slot good. -/
def copiesKept (op : IrOpView) : List Copy → Bool
  | [] => true
  | c :: cs => keptOp c.off op && copiesKept op cs

/-- What is left of the copies behind `op`. Mostly all of them. -/
@[inline] def Live.drop (op : IrOpView) (L : Live) : Live :=
  if winsKept op.defRegMask L.wins && copiesKept op L.copies then L else
    { L with wins := L.wins.filter (·.cert.keptBy op), copies := L.copies.filter (·.cert.keptBy op) }

/-- Over operation `op` at slot `pc`. -/
@[inline] def Live.slot (pc : Nat) (op : IrOpView) (L : Live) : Live × Option Mark :=
  if L.wins.isEmpty && L.copies.isEmpty then match op with
    | .fastFrameStoreReg .b8 src off =>
      if src < 10 then ({ L with copies := [⟨L.fx, off, L.slice⟩], fx := if L.fx == 15 then 13 else L.fx + 1 }, some (.store pc L.fx)) else (L, none)
    | _ => (L, none)
  else if !carries op then ({ L with wins := [], copies := [] }, none) else
    let L := L.drop op
    match op with
    | .fastFrameStoreReg .b8 src off =>
      if src < 10 then
        ({ L with copies := ⟨L.fx, off, L.slice⟩ :: L.copies.filter (·.x != L.fx), fx := if L.fx == 15 then 13 else L.fx + 1 }, some (.store pc L.fx))
      else (L, none)
    | .fastFrameLoad .b8 dst off =>
      if dst < 10 then match L.copies.find? fun c => c.off == off && L.slice - c.slice ≤ 32 with
        | some c => (L, some (.load pc c.cert))
        | none => (L, none)
      else (L, none)
    | _ => (L, none)

/-- One step of the forward pass, which collects the marks in reverse. -/
@[inline] def emit (r : Live × Option Mark) (ms : List Mark) : Live × List Mark :=
  match r with
  | (L, some m) => (L, m :: ms)
  | (L, none) => (L, ms)

/-- Over the slots from `pc` to `stop`. The parts are arguments of their own, so a slot where nothing happens allocates nothing. -/
def walkSlots (ir : PackedIrProg) (stop : Nat) : Nat → Nat → Live → List Mark → Live × List Mark
  | 0, _, L, ms => (L, ms)
  | k + 1, pc, L, ms => if stop ≤ pc then (L, ms) else
    let op := ir.getSlot pc
    let r := L.slot pc op
    match r.2 with
    | some m => walkSlots ir stop k (pc + op.slotStride) r.1 (m :: ms)
    | none => walkSlots ir stop k (pc + op.slotStride) r.1 ms

/-- Unboxed raw-word filter identifying slots where `L.slot pc (ir.getSlot pc) = (L, none)`
    without decoding or boxing an `IrOpView`. -/
@[inline] private def rawIdleSlot (lo : UInt64) (L : Live) : Bool :=
  if L.wins.isEmpty && L.copies.isEmpty then
    IrOpView.byte0 lo != 22
  else
    let dst := IrOpView.byte2 lo
    match IrOpView.byte0 lo with
    | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 25 => dst < 10 && winsKept (IrOpView.regBit dst) L.wins
    | 21 => L.copies.isEmpty && dst < 10 && winsKept (IrOpView.regBit dst) L.wins
    | 11 | 12 | 13 | 14 | 19 => true
    | _ => false

private theorem winsKept_zero : ∀ ws : List Window, winsKept 0 ws = true
  | [] => rfl
  | _ :: ws => by simp [winsKept, winsKept_zero ws]

private theorem copiesKept_eq_true (op : IrOpView) (cs : List Copy)
    (h10 : (op.defRegMask &&& IrOpView.regBit 10 == 0) = true)
    (hm : (match op with
      | .stx .. | .stImm .. | .callImm .. | .callReg .. | .callSyscall .. | .exit | .ja .. => false
      | .fastWinStoreReg .. | .fastWinStoreImm .. | .macroOp .winStorePair64 .. => false
      | .fastFrameStoreImm .. | .fastFrameStoreReg .. => false
      | _ => true) = true) :
    copiesKept op cs = true := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    have hk : keptOp c.off op = true := by
      cases op with
      | macroOp k =>
        cases k <;> first | (cases hm; done) | simp [keptOp, h10]
      | _ => first | (cases hm; done) | simp [keptOp, h10]
    simp [copiesKept, hk, ih]

private theorem regBit_lt10_facts {dst : UInt8} (h : dst < 10) :
    (IrOpView.regBit dst &&& IrOpView.regBit 10 == 0) = true ∧ (dst != 10) = true := by
  have hfin : ∀ i : Fin 10,
      (IrOpView.regBit (UInt8.ofNat i.val) &&& IrOpView.regBit 10 == 0) = true ∧
      (UInt8.ofNat i.val != 10) = true := by decide
  have hlt : dst.toNat < 10 := UInt8.lt_iff_toNat_lt.mp h
  simpa [UInt8.ofNat_toNat] using hfin ⟨dst.toNat, hlt⟩

private theorem rawIdleSlot_spec {lo hi : UInt64} (pc : Nat) (L : Live)
    (h : rawIdleSlot lo L = true) :
    L.slot pc (IrOpView.decodeSlot lo hi) = (L, none) := by
  unfold rawIdleSlot at h
  by_cases he : (L.wins.isEmpty && L.copies.isEmpty) = true
  · rw [ite_eq_left he] at h
    have hne : IrOpView.byte0 lo ≠ 22 := bne_iff_ne.mp h
    have hnot22 : ∀ w src off, IrOpView.decodeSlot lo hi ≠ .fastFrameStoreReg w src off := by
      unfold IrOpView.decodeSlot
      generalize IrOpView.byte0 lo = t at hne
      split <;> intro w src off heq <;> first | exact False.elim (hne rfl) | cases heq
    unfold Live.slot
    rw [ite_eq_left he]
    split
    · rename_i src off heq
      exact False.elim (hnot22 .b8 src off heq)
    · rfl
  · rw [ite_eq_right he] at h
    have hef : (L.wins.isEmpty && L.copies.isEmpty) = false := Bool.eq_false_iff.mpr he
    unfold IrOpView.decodeSlot
    split at h
    case h_15 => cases h
    case h_9 =>
      rename_i htag
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨hce, hdst⟩, hwk⟩ := h
      obtain ⟨hno10, _⟩ := regBit_lt10_facts hdst
      have hnil : L.copies = [] := List.isEmpty_iff.mp hce
      rw [htag]; dsimp only
      simp only [Live.slot, hef, Bool.false_eq_true, ↓reduceIte, carries, Bool.not_true,
        Live.drop, IrOpView.defRegMask, hwk]
      rw [copiesKept_eq_true _ L.copies (by simp [IrOpView.defRegMask, hno10]) rfl]
      cases memWidthOfU8 (IrOpView.byte1 lo) <;> simp [hnil]
    case h_10 | h_11 | h_12 | h_13 | h_14 =>
      rename_i htag
      rw [htag]; dsimp only
      simp only [Live.slot, hef, Bool.false_eq_true, ↓reduceIte, carries, Bool.not_true,
        Live.drop, IrOpView.defRegMask, winsKept_zero]
      rw [copiesKept_eq_true _ L.copies (by dsimp only [IrOpView.defRegMask]; decide) rfl]
      rfl
    all_goals
      rename_i htag
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨hdst, hwk⟩ := h
      obtain ⟨hno10, hne10⟩ := regBit_lt10_facts hdst
      rw [htag]; dsimp only
      simp only [Live.slot, hef, Bool.false_eq_true, ↓reduceIte, carries, hne10, Bool.not_true,
        Live.drop, IrOpView.defRegMask, hwk]
      rw [copiesKept_eq_true _ L.copies (by simp [IrOpView.defRegMask, hno10]) rfl]
      rfl

/-- Transfers that end every copy regardless of the register operands. -/
@[inline] private def clearsCopies (lo : UInt64) : Bool :=
  match IrOpView.byte0 lo with
  | 0 | 8 | 9 | 10 | 15 | 16 | 17 | 18 | 20 | 24 => true
  | _ => false

private theorem clearsCopies_spec (lo hi : UInt64) (pc : Nat) (L : Live)
    (hc : clearsCopies lo = true) :
    L.slot pc (IrOpView.decodeSlot lo hi) = ({ L with wins := [], copies := [] }, none) := by
  unfold clearsCopies at hc
  unfold IrOpView.decodeSlot
  split at hc <;> first | cases hc; done | skip
  all_goals
    rename_i ht
    rw [ht]
    unfold Live.slot
    split
    · rename_i he
      obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp he
      rw [← List.isEmpty_iff.mp h₁, ← List.isEmpty_iff.mp h₂]
      rfl
    · rfl

/-- A window store invalidates frame copies but cannot change a window base. -/
private theorem store_slot (op : IrOpView) (pc : Nat) (L : Live)
    (h : (match op with | .fastWinStoreReg .. | .fastWinStoreImm .. => true | _ => false) = true) :
    L.slot pc op = ({ L with copies := [] }, none) := by
  have drop : L.drop op = { L with copies := [] } := by
    have hw : op.defRegMask = 0 := by cases op <;> first | rfl | cases h
    have hk : ∀ c : Copy, c.cert.keptBy op = false := by
      intro c
      cases op <;> first | (cases h; done) | simp [Copy.cert, Cert.keptBy, keptOp]
    have hws : ∀ w : Window, w.cert.keptBy op = true := by
      intro w
      simp [Window.cert, Cert.keptBy, hw]
    unfold Live.drop
    simp [hw, winsKept_zero, hws, hk]
    cases hc : L.copies with
    | nil => simp only [copiesKept, ↓reduceIte]; rw [← hc]
    | cons c cs =>
      have he : keptOp c.off op = false := hk c
      simp [copiesKept, he]
  cases op <;> first | cases h; done | skip
  all_goals
    unfold Live.slot
    split
    · rename_i he
      rw [← List.isEmpty_iff.mp (Bool.and_eq_true_iff.mp he).2]
    · simp only [carries, Bool.not_true, Bool.false_eq_true, ↓reduceIte, drop]

/-- Only slots that need the general liveness rule reach this decoder. -/
@[noinline] private def activeSlot (ir : PackedIrProg) (pc : Nat) : IrOpView := ir.getSlot pc

private def walkSlotsFast (ir : PackedIrProg) (stop : Nat) :
    Nat → Nat → Live → List Mark → Live × List Mark
  | 0, _, L, ms => (L, ms)
  | k + 1, pc, L, ms => if stop ≤ pc then (L, ms) else
    let lo := rawLoAt ir pc
    if rawIdleSlot lo L then
      walkSlotsFast ir stop k (pc + rawStrideOf lo) L ms
    else if clearsCopies lo then
      walkSlotsFast ir stop k (pc + rawStrideOf lo) { L with wins := [], copies := [] } ms
    else if IrOpView.byte0 lo == 26 || IrOpView.byte0 lo == 27 then
      walkSlotsFast ir stop k (pc + rawStrideOf lo) { L with copies := [] } ms
    else
      let op := activeSlot ir pc
      let r := L.slot pc op
      match r.2 with
      | some m => walkSlotsFast ir stop k (pc + op.slotStride) r.1 (m :: ms)
      | none => walkSlotsFast ir stop k (pc + op.slotStride) r.1 ms

@[csimp] theorem walkSlots_eq_fast : @walkSlots = @walkSlotsFast := by
  funext ir stop k pc L ms
  induction k generalizing pc L ms with
  | zero => rfl
  | succ k ih =>
    unfold walkSlots walkSlotsFast activeSlot
    by_cases hstop : stop ≤ pc
    · simp [hstop]
    · simp only [hstop, ↓reduceIte]
      by_cases hidle : rawIdleSlot (rawLoAt ir pc) L = true
      · rw [ite_eq_left hidle, rawStrideOf_rawLoAt]
        have hsl : L.slot pc (ir.getSlot pc) = (L, none) := by
          rw [rawLoAt_eq_getSlotRaw] at hidle
          unfold PackedIrProg.getSlot
          cases hr : ir.getSlotRaw pc with
          | mk lo hi =>
            rw [hr] at hidle
            exact rawIdleSlot_spec pc L hidle
        rw [hsl]
        dsimp only
        exact ih _ _ _
      · rw [ite_eq_right hidle, rawStrideOf_rawLoAt]
        rw [rawLoAt_eq_getSlotRaw]
        unfold PackedIrProg.getSlot
        cases ir.getSlotRaw pc with
        | mk lo hi =>
          dsimp only
          symm
          split
          · rename_i hc
            rw [clearsCopies_spec lo hi pc L hc]
            exact (ih _ _ _).symm
          · split
            · rename_i hw
              rw [store_slot _ pc L (by
                unfold IrOpView.decodeSlot
                rcases Bool.or_eq_true_iff.mp hw with h | h <;> rw [beq_iff_eq.mp h] <;> rfl)]
              exact (ih _ _ _).symm
            · split <;> exact (ih _ _ _).symm

#trjitt_verify_axioms walkSlots_eq_fast

/-- Over slice `sl`. -/
def walkSlice (ir : PackedIrProg) (blk : MachBlock) (r : Live × List Mark) (sl : MachSlice) : Live × List Mark :=
  let r := emit (r.1.head ir blk sl) r.2
  let r := walkSlots ir sl.endPc.toNat (sl.endPc.toNat - sl.startPc.toNat) sl.startPc.toNat r.1 r.2
  ({ r.1 with slice := r.1.slice + 1 }, if sl.kind == .plain then r.2 else .done sl.startPc.toNat :: r.2)

/-- The slices of a block. None at all stands for a plain one. -/
def slicesOf (blk : MachBlock) : List MachSlice :=
  if blk.slices.isEmpty then [⟨blk.startPc, blk.endPc, 0, blk.blockMaxCu, .plain⟩] else blk.slices.toList

/-- At the label of a block. `falls`: the block in front of it in the image is the one that runs into it. -/
@[inline] def Live.door (L : Live) (falls : Bool) : Live :=
  let wins := if falls then L.wins else []
  { L with wins, copies := [], fx := 13, slice := 0, count := if wins.isEmpty then L.count else L.count + 1 }

/-- A callee may return to slot `pc`: a call stands in front of it, among the slots or in the program's text, which is what runs behind an indirect call into the
    middle of a block. -/
def returnsTo (ir : PackedIrProg) (pc : Nat) : Bool :=
  (match ir.getSlot (pc - 1) with
    | .callImm _ | .callReg _ => true
    | _ => false) ||
  match decodeAtWithMode ir.version ir.rawText (pc - 1) ir.version.staticSyscalls with
    | .ok (.callImm _) | .ok (.callReg _) => true
    | _ => false

/-- Avoid taking apart a raw instruction at a fallthrough unless the opcode
    could denote a call. The decoder still decides all version-specific cases. -/
private def callByte (raw : ByteArray) (pc : Nat) : Bool :=
  8 * pc < raw.size && (raw.get! (8 * pc) == 0x85 || raw.get! (8 * pc) == 0x8d)

private def rawReturn (ir : PackedIrProg) (q : Nat) : Bool :=
  match decodeAtWithMode ir.version ir.rawText q ir.version.staticSyscalls with
  | .ok (.callImm _) | .ok (.callReg _) => true
  | _ => false

private theorem call_opcode (ver : Version) (raw : ByteArray) (pc : Nat)
    (perm : Bool) (insn : Insn)
    (hdec : decodeAtWithMode ver raw pc perm = .ok insn)
    (hcall : (∃ tgt, insn = .callImm tgt) ∨ (∃ r, insn = .callReg r)) :
    let off := 8 * pc
    off < raw.size ∧ (raw.get! off = 0x85 ∨ raw.get! off = 0x8d) := by
  unfold decodeAtWithMode at hdec
  dsimp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at hdec
  cases hr : readRawWord raw pc with
  | none => rw [hr] at hdec; cases hdec
  | some w =>
    rw [hr] at hdec; unfold readRawWord at hr; dsimp only at hr
    split at hr
    · rename_i hle
      injection hr with hw
      have hoff : 8 * pc < raw.size := by omega
      have hopc : raw.get! (8 * pc) = w.opc := by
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

@[inline] private def packedCall (lo : UInt64) : Bool :=
  match IrOpView.byte0 lo with
  | 15 | 17 => true
  | _ => false

private theorem packedCall_eq (ir : PackedIrProg) (pc : Nat) :
    packedCall (rawLoAt ir pc) = (match ir.getSlot pc with
      | .callImm _ | .callReg _ => true
      | _ => false) := by
  rw [rawLoAt_eq_getSlotRaw]
  unfold PackedIrProg.getSlot
  cases ir.getSlotRaw pc with
  | mk lo hi =>
    dsimp only
    generalize hop : IrOpView.decodeSlot lo hi = op
    unfold IrOpView.decodeSlot at hop
    unfold packedCall
    generalize IrOpView.byte0 lo = t at *
    split at hop <;> subst op <;> first | rfl | (split <;> first | rfl | contradiction)

private def returnsToFast (ir : PackedIrProg) (pc : Nat) : Bool :=
  let q := pc - 1
  packedCall (rawLoAt ir q) || (callByte ir.rawText q && rawReturn ir q)

@[csimp] theorem returnsTo_eq_fast : returnsTo = returnsToFast := by
  funext ir pc
  unfold returnsTo returnsToFast
  dsimp only
  rw [packedCall_eq]
  congr 1
  generalize pc - 1 = q
  change rawReturn ir q = _
  cases h : rawReturn ir q with
  | false => simp
  | true =>
    have hc : callByte ir.rawText q = true := by
      unfold rawReturn at h
      split at h
      · rename_i hd
        obtain ⟨hs, ho⟩ := call_opcode _ _ _ _ _ hd (.inl ⟨_, rfl⟩)
        simp [callByte, hs, ho]
      · rename_i hd
        obtain ⟨hs, ho⟩ := call_opcode _ _ _ _ _ hd (.inr ⟨_, rfl⟩)
        simp [callByte, hs, ho]
      · cases h
    simp [hc]

#trjitt_verify_axioms returnsTo_eq_fast

/-- Whether the pointers of `L` live on in the block at `pc`. `e` is where the block in front of it ends. -/
def Live.falls (ir : PackedIrProg) (L : Live) (e pc : UInt32) (hasPro : Nat → Bool := fun _ => false) : Bool :=
  !L.wins.isEmpty && (e == pc && (!returnsTo ir pc.toNat && !hasPro pc.toNat))

/-- A block that shares a window check with a neighbour. It has an entry contract of its own and takes no part. -/
def apart (edges : Array WindowEdges.Entry) (i : Nat) : Bool :=
  edges[i]!.reuseNext || (0 < i && edges[i - 1]!.reuseNext)

/-- Over block `i`. `e` is where the block in front of it ends. -/
def walkBlock (ir : PackedIrProg) (edges : Array WindowEdges.Entry) (i : Nat) (blk : MachBlock) (e : UInt32) (r : Live × List Mark)
    (hasPro : Nat → Bool := fun _ => false) :
    Live × List Mark :=
  if apart edges i then ({ r.1 with wins := [], copies := [] }, r.2) else
    (slicesOf blk).foldl (walkSlice ir blk) (r.1.door (r.1.falls ir e blk.startPc hasPro), .door blk.startPc.toNat :: r.2)

/-- `walkBlock`, which makes no list of slices for a plain block. -/
@[inline] def walkBlockFast (ir : PackedIrProg) (edges : Array WindowEdges.Entry) (i : Nat) (blk : MachBlock) (e : UInt32) (r : Live × List Mark)
    (hasPro : Nat → Bool := fun _ => false) : Live × List Mark :=
  if apart edges i then ({ r.1 with wins := [], copies := [] }, r.2) else
  let L := r.1.door (r.1.falls ir e blk.startPc hasPro)
  let ms := .door blk.startPc.toNat :: r.2
  if blk.slices.isEmpty then
    let r := walkSlots ir blk.endPc.toNat (blk.endPc.toNat - blk.startPc.toNat) blk.startPc.toNat L ms
    ({ r.1 with slice := r.1.slice + 1 }, r.2)
  else blk.slices.foldl (walkSlice ir blk) (L, ms)

@[csimp] theorem walkBlock_eq_fast : @walkBlock = @walkBlockFast := by
  funext ir edges i blk e r hasPro
  unfold walkBlock walkBlockFast
  split
  · rfl
  · dsimp only
    unfold slicesOf
    split
    · rfl
    · exact Array.foldl_toList _

#trjitt_verify_axioms walkBlock_eq_fast

def walk (ir : PackedIrProg) (getBlock : Nat → MachBlock) (edges : Array WindowEdges.Entry)
    (hasPro : Nat → Bool := fun _ => false) : Nat → Nat → UInt32 → Live × List Mark → Live × List Mark
  | 0, _, _, r => r
  | k + 1, i, e, r =>
    let blk := getBlock i
    walk ir getBlock edges hasPro k (i + 1) blk.endPc (walkBlock ir edges i blk e r hasPro)

/-! ## Backward -/

/-- The registers of the pointers in `cs`, as a mask. -/
def maskOf : List Cert → UInt16
  | [] => 0
  | .win x .. :: cs => (1 <<< x.toUInt16) ||| maskOf cs
  | .slot .. :: cs => maskOf cs

/-- The frame slots in `cs`. -/
def framesOf (cs : List Cert) : List Frame := cs.filterMap fun
  | .slot x off => some ⟨off, x⟩
  | .win .. => none

/-- `x`, if something behind the producer reads it. -/
def wanted (x : UInt8) (cs : List Cert) : UInt8 := if cs.any (·.reg == x) then x else 0

def useOf : Option (Use × Cert) → Use
  | some u => u.1
  | none => {}

def reads (cs : List Cert) : Option (Use × Cert) → List Cert
  | some u => if cs.contains u.2 then cs else u.2 :: cs
  | none => cs

/-- What is needed in front of a mark, if `cs` is needed behind it. -/
def Mark.need (cs : List Cert) : Mark → List Cert
  | .door _ | .done _ => cs
  | .head _ first second save0 save1 => reads (reads (cs.filter fun c => c.reg != save0 && c.reg != save1) first) second
  | .store _ x => cs.filter (·.reg != x)
  | .load _ c => if cs.contains c then cs else c :: cs

/-- What the mark tells the emitter. -/
def Mark.tell (cs : List Cert) (h : Hint) : Mark → Hint
  | .door _ => { h with incoming := maskOf cs }
  | .head _ first second save0 save1 => { h with first := useOf first, second := useOf second, save0 := wanted save0 cs, save1 := wanted save1 cs }
  | .done _ => { h with invalidate := maskOf cs, repair := framesOf cs }
  | .store _ x => { h with frame := wanted x cs }
  | .load _ c => { h with frame := c.reg }

def Mark.pc : Mark → Nat
  | .door pc | .head pc .. | .done pc | .store pc _ | .load pc _ => pc

/-- Whether the mark says nothing where nothing is needed behind it. -/
def Mark.idle : Mark → Bool
  | .door _ | .done _ | .store .. => true
  | .head _ first second .. => first.isNone && second.isNone
  | .load .. => false

def back (r : List Cert × Plan) (m : Mark) : List Cert × Plan :=
  if r.1.isEmpty && m.idle then r else (m.need r.1, r.2.modify m.pc fun h => m.tell r.1 h)

/-- **The vector plan.** -/
def plan (ir : PackedIrProg) (n : Nat) (getBlock : Nat → MachBlock) (edges : Array WindowEdges.Entry)
    (hasPro : Nat → Bool := fun _ => false) : Plan :=
  ((walk ir getBlock edges hasPro n 0 0xffffffff ({}, [])).2.foldl back ([], Array.replicate ir.numSlots {})).2

end Trjitt.Backend.X64Xmm
