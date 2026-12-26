-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Ir.SlotSpecWorld
import Trjitt.Decompile.Udiv128Host
import Trjitt.Ir.DeadStoreAndCopyDce

/-!
# 128-bit helpers in one step

The compiler's 128-bit division branches on every bit of its operands, and a slot's specialization would follow both sides where they are per-call data. What such a
function does is known from its certificate (`Udiv128Cert.lean`): it writes its results and its own stack frames, and comes back. `sumUp` is the template behind the call: results that
depend on per-call data are marked, and so are the function's frames. The function itself stays in the kept set, and runs as before.

`callTable`: the certificate's table of such calls (`CallTable`), with its proof.
The functions around the division that only pick the quotient or the remainder are followed as any other: they have no loop.
-/

namespace Trjitt.Ir.SlotSpec
open Trjitt.Sbpf Trjitt.Backend Trjitt.Decompile Trjitt.Decompile.MemFrame Trjitt.Decompile.Summary Trjitt.Decompile.Udiv128

/-! ## Bytes -/

/-- `n` markers from `o` on. -/
def markRun (b : ByteArray) (o : Nat) (x : UInt8) : Nat → ByteArray
  | 0 => b
  | n + 1 => markRun (b.set! o x) (o + 1) x n

theorem markRun_size (x : UInt8) : ∀ (n : Nat) (b : ByteArray) (o : Nat), (markRun b o x n).size = b.size
  | 0, _, _ => rfl
  | n + 1, b, o => by rw [markRun, markRun_size x n]; exact ByteArray.size_set! ..

theorem markRun_out (x : UInt8) : ∀ (n : Nat) (b : ByteArray) (o i : Nat), i < o ∨ o + n ≤ i → (markRun b o x n).get! i = b.get! i
  | 0, _, _, _, _ => rfl
  | n + 1, b, o, i, h => by rw [markRun, markRun_out x n _ _ _ (by omega), get!_set!, ite_of_not (by omega)]

theorem markRun_in (x : UInt8) : ∀ (n : Nat) (b : ByteArray) (o i : Nat), o ≤ i → i < o + n → i < b.size → (markRun b o x n).get! i = x
  | 0, _, _, _, h1, h2, _ => by omega
  | n + 1, b, o, i, h1, h2, h3 => by
    rw [markRun]
    by_cases h : i = o
    · subst h; rw [markRun_out x n _ _ _ (by omega), get!_set!]; simp [h3]
    · exact markRun_in x n _ _ _ (by omega) (by omega) (by rw [ByteArray.size_set!]; exact h3)

/-- Words of eight bytes, one behind the other. -/
def writeWords (b : ByteArray) (o : Nat) : List UInt64 → ByteArray
  | [] => b
  | w :: l => writeWords (writeBytesLE b o .b8 w) (o + 8) l

theorem writeWords_size : ∀ (l : List UInt64) (b : ByteArray) (o : Nat), (writeWords b o l).size = b.size
  | [], _, _ => rfl
  | w :: l, b, o => by rw [writeWords, writeWords_size l, writeBytesLE_size]

theorem writeWords_out : ∀ (l : List UInt64) (b : ByteArray) (o i : Nat), i < o ∨ o + 8 * l.length ≤ i → (writeWords b o l).get! i = b.get! i
  | [], _, _, _, _ => rfl
  | w :: l, b, o, i, h => by
    simp only [List.length_cons] at h
    rw [writeWords, writeWords_out l _ _ _ (by omega), writeBytesLE_get!_out _ _ _ _ _ (by simp only [bytes_toNat_b8]; omega)]

/-- Who has the words there has the bytes. -/
theorem writeWords_in : ∀ (l : List UInt64) (a b : ByteArray) (o i : Nat), a.size = b.size → o + 8 * l.length ≤ a.size →
    (∀ j x, l[j]? = some x → readU64LE a (o + 8 * j) = x) → o ≤ i → i < o + 8 * l.length → a.get! i = (writeWords b o l).get! i
  | [], _, _, _, _, _, _, _, h1, h2 => by simp at h2; omega
  | w :: l, a, b, o, i, hsz, hb, hr, h1, h2 => by
    simp only [List.length_cons] at h2 hb
    rw [writeWords]
    by_cases h : i < o + 8
    · rw [writeWords_out l _ _ _ (.inl h)]
      have h0 : readU64LE a o = w := hr 0 w rfl
      have := Trjitt.Ir.DeadStoreAndCopyDce.writeBytesLE_b8_readU64LE_self a o (by omega)
      rw [h0] at this
      conv => lhs; rw [← this]
      exact writeBytesLE_get!_same a b hsz o .b8 w i (.inr ⟨h1, by simp only [bytes_toNat_b8]; exact h⟩)
    · refine writeWords_in l a _ (o + 8) i (by rw [writeBytesLE_size]; exact hsz) (by omega) (fun j x hj => ?_) (by omega) (by omega)
      have := hr (j + 1) x hj
      rw [← this]; congr 1; omega

-- they run over thousands of bytes: nothing may unfold them
attribute [irreducible] markRun writeWords

/-! ## Where things are -/

/-- The memory of a program as the runtime lays it out. -/
structure Plain (cfg : AgaveConfig) (m : GuestMem) : Prop where
  stack : m.stack.vaddr = 0x200000000 ∧ m.stack.data.size ≤ 2 ^ 30 ∧ m.stack.writable = true
  heap : m.heap.vaddr = 0x300000000 ∧ m.heap.data.size ≤ 2 ^ 30
  input : m.input.vaddr = 0x400000000 ∧ m.input.data.size ≤ 2 ^ 30
  frame : cfg.enableStackFrameGaps = true → cfg.stackFrameSize = 4096

instance (cfg : AgaveConfig) (m : GuestMem) : Decidable (Plain cfg m) :=
  decidable_of_iff ((m.stack.vaddr = 0x200000000 ∧ m.stack.data.size ≤ 2 ^ 30 ∧ m.stack.writable = true) ∧ (m.heap.vaddr = 0x300000000 ∧ m.heap.data.size ≤ 2 ^ 30) ∧
    (m.input.vaddr = 0x400000000 ∧ m.input.data.size ≤ 2 ^ 30) ∧ (cfg.enableStackFrameGaps = true → cfg.stackFrameSize = 4096))
    ⟨fun ⟨a, b, c, d⟩ => ⟨a, b, c, d⟩, fun ⟨a, b, c, d⟩ => ⟨a, b, c, d⟩⟩

/-- How far byte `o` of the stack is from its first address. -/
def spread (gaps : Bool) (o : Nat) : Nat := if gaps then o / 4096 * 8192 + o % 4096 else o

/-- Where in the stack `n` bytes at the address `a` are, inside one frame. -/
def slotOf (gaps : Bool) (a : UInt64) (n : Nat) : Option Nat :=
  let x := a.toNat - 0x200000000
  if a.toNat < 0x200000000 then none else if gaps then (if x % 8192 + n ≤ 4096 then some (x / 8192 * 4096 + x % 8192) else none) else some x

theorem slotOf_eq {gaps : Bool} {a : UInt64} {n o : Nat} (h : slotOf gaps a n = some o) (hn : 0 < n) :
    a.toNat = 0x200000000 + spread gaps o ∧ (gaps = true → o % 4096 + n ≤ 4096) := by
  unfold slotOf at h
  dsimp only at h
  split at h
  · cases h
  · cases gaps
    · simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
      simp only [spread, Bool.false_eq_true, ↓reduceIte]
      exact ⟨by omega, fun h => by cases h⟩
    · simp only [↓reduceIte] at h
      split at h
      · simp only [Option.some.injEq] at h
        simp only [spread, ↓reduceIte]
        exact ⟨by omega, fun _ => by omega⟩
      · cases h

/-- An access to the stack. -/
theorem at_stack {cfg : AgaveConfig} {m : GuestMem} (hm : Plain cfg m) {a : UInt64} {w : MemWidth} {o : Nat} (ha : a.toNat = 0x200000000 + spread cfg.enableStackFrameGaps o)
    (hf : cfg.enableStackFrameGaps = true → o % 4096 + w.bytes.toNat ≤ 4096) (hb : o + w.bytes.toNat ≤ m.stack.data.size) : locate cfg m w.bytes a = some (.stack, o) := by
  obtain ⟨⟨h1, h2, -⟩, -, -, h4⟩ := hm
  have hv : m.stack.vaddr.toNat = 0x200000000 := by rw [h1]; rfl
  have hge : a ≥ m.stack.vaddr := UInt64.le_iff_toNat_le.mpr (by omega)
  have hw := bytes_toNat_pos w
  unfold locate
  cases hg : cfg.enableStackFrameGaps
  · rw [hg] at ha
    simp only [spread, Bool.false_eq_true, ↓reduceIte] at ha
    have e : (a - m.stack.vaddr).toNat = o := by rw [UInt64.toNat_sub_of_le _ _ hge]; omega
    simp only [Bool.not_false, ↓reduceIte, MemRegion.offsetOf, hge, e, hb]
  · rw [hg] at ha
    have hf := hf hg
    simp only [spread, ↓reduceIte] at ha
    have e : (a - m.stack.vaddr).toNat = o / 4096 * 8192 + o % 4096 := by rw [UInt64.toNat_sub_of_le _ _ hge]; omega
    have e1 : (o / 4096 * 8192 + o % 4096) / 4096 = 2 * (o / 4096) := by omega
    have e2 : (o / 4096 * 8192 + o % 4096) % 4096 = o % 4096 := by omega
    have e3 : 2 * (o / 4096) % 2 = 0 := by omega
    have e4 : 2 * (o / 4096) / 2 * 4096 + o % 4096 = o := by omega
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, MemRegion.offsetOfGapped, h4 hg, Nat.reduceBEq, hge, e, e1, e2, e3, e4]
    rw [ite_of_not (by simp; omega)]
    simp only [hb, ↓reduceIte]

/-- A byte of the input or the heap. -/
theorem at_other {cfg : AgaveConfig} {m : GuestMem} (hm : Plain cfg m) {rid : MemRegionId} (hr : rid = .input ∨ rid = .heap) {i : Nat} (hi : i < (getRegion m rid).data.size) :
    ∃ a : UInt64, a.toNat = (getRegion m rid).vaddr.toNat + i ∧ 0x300000000 ≤ a.toNat ∧ locate cfg m 1 a = some (rid, i) := by
  obtain ⟨⟨s1, s2, -⟩, ⟨h1, h2⟩, ⟨i1, i2⟩, h4⟩ := hm
  have hs : m.stack.vaddr.toNat = 0x200000000 := by rw [s1]; rfl
  have hh : m.heap.vaddr.toNat = 0x300000000 := by rw [h1]; rfl
  have hv : m.input.vaddr.toNat = 0x400000000 := by rw [i1]; rfl
  have base : 0x300000000 ≤ (getRegion m rid).vaddr.toNat ∧ (getRegion m rid).vaddr.toNat ≤ 0x400000000 ∧ (getRegion m rid).data.size ≤ 2 ^ 30 := by
    rcases hr with rfl | rfl <;> simp only [getRegion] <;> omega
  have ea : (UInt64.ofNat ((getRegion m rid).vaddr.toNat + i)).toNat = (getRegion m rid).vaddr.toNat + i := UInt64.toNat_ofNat_of_lt' (show _ < 2 ^ 64 by omega)
  refine ⟨UInt64.ofNat ((getRegion m rid).vaddr.toNat + i), ea, by omega, ?_⟩
  generalize UInt64.ofNat ((getRegion m rid).vaddr.toNat + i) = a at ea
  have o1 : (1 : UInt64).toNat = 1 := rfl
  have hin : ∀ r : MemRegion, a.toNat < r.vaddr.toNat ∨ r.vaddr.toNat + r.data.size ≤ a.toNat → r.offsetOf a 1 = none := by
    intro r h
    unfold MemRegion.offsetOf
    split
    · rename_i hge
      have := UInt64.le_iff_toNat_le.mp hge
      dsimp only
      rw [UInt64.toNat_sub_of_le _ _ hge, o1, ite_of_not (by omega)]
    · rfl
  have hit : ∀ r : MemRegion, a.toNat = r.vaddr.toNat + i → i < r.data.size → r.offsetOf a 1 = some i := by
    intro r h hl
    have hge : a ≥ r.vaddr := UInt64.le_iff_toNat_le.mpr (by omega)
    have e : (a - r.vaddr).toNat = i := by rw [UInt64.toNat_sub_of_le _ _ hge]; omega
    simp only [MemRegion.offsetOf, hge, ↓reduceIte, e, o1, show i + 1 ≤ r.data.size from hl]
  have hge : a ≥ m.stack.vaddr := UInt64.le_iff_toNat_le.mpr (by omega)
  have eo : (a - m.stack.vaddr).toNat = a.toNat - 0x200000000 := by rw [UInt64.toNat_sub_of_le _ _ hge]; omega
  have hst : m.stack.offsetOf a 1 = none := hin _ (.inr (by omega))
  have hgap : cfg.enableStackFrameGaps = true → m.stack.offsetOfGapped cfg.stackFrameSize a 1 = none ∧ m.stack.isStackGapFault cfg a 1 = false := by
    intro hg
    constructor
    · simp only [MemRegion.offsetOfGapped, h4 hg, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hge, eo, o1]
      split
      · rfl
      · rw [ite_of_not (by omega)]
    · simp only [MemRegion.isStackGapFault, hg, h4 hg, Nat.reduceBEq, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte, hge, eo]
      rw [ite_of_not (by omega)]
  have hrest : ∀ x, (match m.input.offsetOf a 1 with
      | some o => some (MemRegionId.input, o)
      | none => match m.heap.offsetOf a 1 with
        | some o => some (.heap, o)
        | none => x) = some (rid, i) := by
    intro x
    rcases hr with rfl | rfl
    · simp only [getRegion] at ea hi; rw [hit m.input ea hi]
    · simp only [getRegion] at ea hi; rw [hin m.input (.inl (by omega)), hit m.heap ea hi]
  unfold locate
  cases hg : cfg.enableStackFrameGaps
  · simp only [Bool.not_false, ↓reduceIte, hst]; exact hrest _
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, (hgap hg).1, (hgap hg).2]; exact hrest _

/-! ## Into the call and back -/

variable {B : PackedIrProg} {sys : SyscallHandler} {S : BitSet} {stops : UInt32 → Bool}

theorem at_self {s : PackedIrState} (h : s.vm.regs.size = 11) (hc : s.coldMidBlock = false) : At s.vm s.vm.pc (Regs.ofArray s.vm.regs) s.vm.mem s :=
  ⟨by rw [Regs.ofArray_arr h], hc⟩

theorem enter_call {s s' : PackedIrState} {g : UInt32} (hr : s.vm.regs.size = 11) (h : stepOpView B sys (.callImm g) s false = .cont s') :
    At (pushed s.vm (Regs.ofArray s.vm.regs) s.vm.pc) g.toNat ((Regs.ofArray s.vm.regs).set 10 ((Regs.ofArray s.vm.regs).get 10 + bump (asProg B))) s.vm.mem s' := by
  have e := Regs.ofArray_arr hr
  generalize Regs.ofArray s.vm.regs = R at e
  simp only [stepOpView, IrOpView.slotSpan] at h
  split at h
  · cases h
  split at h
  · cases h
  simp only [PackedStepOutcome.cont.injEq] at h
  subst h
  refine ⟨?_, rfl⟩
  simp only [PackedIrState.clearWins, VmState.setReg, VmState.getReg, ← e, Regs.arr_get, Regs.arr_set]
  rfl

theorem through_exit {σ : VmState} {pc pc1 : Nat} {R R1 : Regs} {m : GuestMem} {Q : PackedIrState → Prop} (hx : Fetch (asProg B) pc1 .exit) (hin : inS S B.numSlots pc1 = true)
    (hq : ∀ u, At σ (pc + 1) (back R1 R) m u → Through B sys S Q u) {u : PackedIrState} (hu : At (pushed σ R pc) pc1 R1 m u) : Through B sys S Q u := by
  refine through_one hx hin hu fun u' h' => hq u' ?_
  have hfu : u.vm.frames = σ.frames.push ⟨R.r6, R.r7, R.r8, R.r9, R.r10, pc + 1⟩ := by rw [hu.1]; rfl
  simp only [IrOpView.ofInsn, stepOpView, hfu, Array.size_push, Nat.zero_lt_succ, ↓reduceIte, Array.back!_push, Array.pop_push, gt_iff_lt, PackedStepOutcome.cont.injEq] at h'
  subst h'
  refine ⟨?_, rfl⟩
  simp only [PackedIrState.clearWins]
  rw [hu.1]
  rfl

/-! ## The template behind the call -/

/-- How far the frame pointer moves in a call: `bump` of the program, without making the program. -/
def frameBump (B : PackedIrProg) : UInt64 := callFrameBump B.version B.cfg

theorem frameBump_eq : frameBump B = bump (asProg B) := rfl

/-- Arguments that the results depend on. -/
def nargs : Kind → Nat
  | .shl | .shr => 3
  | _ => 4

/-- Some of them are per-call data. -/
def unsure (s : Spec) (T : Marks) : Bool := (List.range (nargs s.kind)).any fun i => T.regs.get! ((if s.regs then 1 else 2) + i) != 0

/-- The divisor is not per-call data. -/
def sureDivisor (s : Spec) (T : Marks) : Bool := T.regs.get! ((if s.regs then 1 else 2) + 2) == 0 && T.regs.get! ((if s.regs then 1 else 2) + 3) == 0

/-- What has to hold at the call. A divisor of zero is out, where it is known. `o`: where the function's frames begin in the stack. -/
def Ready (B : PackedIrProg) (s : Spec) (t : VmState) (T : Marks) (o : Nat) : Prop :=
  Plain B.cfg t.mem ∧ (frameBump B).toNat = (if B.cfg.enableStackFrameGaps then 8192 else 4096) ∧ t.regs.size = 11 ∧ t.frames.size + 1 + s.depth < B.cfg.maxCallDepth ∧
    T.reg 10 = false ∧ o + 4096 * (s.depth + 1) ≤ t.mem.stack.data.size ∧ (s.kind.divides = true → sureDivisor s T = true → bot2 s (Regs.ofArray t.regs) ≠ 0) ∧
    t.mem.extRegions.size = 0

instance (B : PackedIrProg) (s : Spec) (t : VmState) (T : Marks) (o : Nat) : Decidable (Ready B s t T o) := by unfold Ready; infer_instance

/-- Marks behind the call, but for the results. -/
def clobber (s : Spec) (T : Marks) (o : Nat) : Marks := { T with regs := markRun T.regs 0 1 6, stack := markRun T.stack o 1 (4096 * (s.depth + 1)) }

/-- **The template behind a call of a function that does what `s` says.** -/
def sumUp (B : PackedIrProg) (s : Spec) (t : VmState) (T : Marks) : Option (VmState × Marks) :=
  let R := Regs.ofArray t.regs
  let gaps := B.cfg.enableStackFrameGaps
  match slotOf gaps (R.get 10 + frameBump B - 4096) 4096 with
  | none => none
  | some o =>
    if Ready B s t T o then
      let T1 := clobber s T o
      if s.regs then
        if unsure s T then some ({ t with pc := t.pc + 1 }, T1) else
        match s.words R with
        | [a, b] => some ({ t with pc := t.pc + 1, regs := (t.regs.set! 0 a).set! 1 b }, { T1 with regs := markRun T1.regs 0 0 2 })
        | _ => none
      else if T.reg 1 then none else
      match slotOf gaps (R.get 1) s.kind.outLen with
      | none => none
      | some r =>
        if r + s.kind.outLen ≤ o ∧ 8 * (s.words R).length = s.kind.outLen then
          let d := if unsure s T then t.mem.stack.data else writeWords t.mem.stack.data r (s.words R)
          some ({ t with pc := t.pc + 1, mem := { t.mem with stack := { t.mem.stack with data := d } } },
            { T1 with stack := markRun T1.stack r (if unsure s T then 1 else 0) s.kind.outLen })
        else none
    else none

/-! ## What the certificate gives -/

theorem Plain.of_layout {cfg : AgaveConfig} {a t : GuestMem} (hl : MemLayoutEq a t) (h : Plain cfg t) : Plain cfg a := by
  obtain ⟨l1, l2, l3, l4, l5, -, l7, l8, -⟩ := hl
  obtain ⟨⟨s1, s2, s3⟩, ⟨h1, h2⟩, ⟨i1, i2⟩, h4⟩ := h
  exact ⟨⟨l1.trans s1, by omega, l3.trans s3⟩, ⟨l7.trans h1, by omega⟩, ⟨l4.trans i1, by omega⟩, h4⟩

/-- A byte whose address is loaded alike in two memories is the same in both. -/
theorem byte_eq {cfg : AgaveConfig} {a b : GuestMem} (ha : a.extRegions = #[]) (hb : b.extRegions = #[]) {x : UInt64} {rid : MemRegionId} {i : Nat}
    (la : locate cfg a 1 x = some (rid, i)) (lb : locate cfg b 1 x = some (rid, i)) (h : a.loadWithCfg cfg .b1 x = b.loadWithCfg cfg .b1 x) :
    (getRegion a rid).data.get! i = (getRegion b rid).data.get! i := by
  rw [loadWithCfg_eq_locate cfg a .b1 x ha, loadWithCfg_eq_locate cfg b .b1 x hb] at h
  rw [show locate cfg a (MemWidth.b1).bytes x = _ from la, show locate cfg b (MemWidth.b1).bytes x = _ from lb] at h
  simp only [Option.map_some, Option.some.injEq, readRegionBytes] at h
  have := congrArg UInt64.toNat h
  simp only [UInt8.toNat_toUInt64] at this
  exact UInt8.toNat_inj.mp this

theorem spread_lt {g : Bool} {i n : Nat} (h : i < n) : spread g i < 2 * n := by unfold spread; split <;> omega

variable {s : Spec} {m0 m' : GuestMem} {R1 R' : Regs} {w : List UInt64} {o : Nat}

/-- The function's frame begins at the start of a frame of the stack. -/
structure Frames (B : PackedIrProg) (s : Spec) (m0 : GuestMem) (R1 : Regs) (o : Nat) : Prop where
  plain : Plain B.cfg m0
  ext : m0.extRegions = #[]
  bump : (bump (asProg B)).toNat = (if B.cfg.enableStackFrameGaps then 8192 else 4096)
  sp : (R1.get 10).toNat = 0x200000000 + spread B.cfg.enableStackFrameGaps o + 4096
  start : B.cfg.enableStackFrameGaps = true → o % 4096 = 0
  fit : o + 4096 * (s.depth + 1) ≤ m0.stack.data.size

/-- Its output, in the stack below. -/
structure Output (B : PackedIrProg) (s : Spec) (R1 : Regs) (o r : Nat) : Prop where
  mem : s.regs = false
  ret : (R1.get 1).toNat = 0x200000000 + spread B.cfg.enableStackFrameGaps r
  one : B.cfg.enableStackFrameGaps = true → r % 4096 + s.kind.outLen ≤ 4096
  below : r + s.kind.outLen ≤ o

theorem byte_kept (hS : Closed stops B S) (hF : Frames B s m0 R1 o) (hP : Post (packed B sys S hS) s w R1 m0 R' m') (hs : Shape m0 m') {i : Nat} (hi : i < m0.stack.data.size)
    (hf : i < o ∨ o + 4096 * (s.depth + 1) ≤ i) (ho : s.regs = true ∨ ∃ r, Output B s R1 o r ∧ (i < r ∨ r + s.kind.outLen ≤ i)) :
    m'.stack.data.get! i = m0.stack.data.get! i := by
  obtain ⟨hl, -, hx⟩ := hs hF.ext
  have hp' : Plain B.cfg m' := .of_layout (by
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩ := hl
    exact ⟨a1.symm, a2.symm, a3.symm, a4.symm, a5.symm, a6.symm, a7.symm, a8.symm, a9.symm, a10.symm, a11.symm, a12.symm⟩) hF.plain
  have hsz : m'.stack.data.size = m0.stack.data.size := hl.2.1.symm
  have hsmall := hF.plain.stack.2.1
  have hsp := spread_lt (g := B.cfg.enableStackFrameGaps) hi
  have ea : (UInt64.ofNat (0x200000000 + spread B.cfg.enableStackFrameGaps i)).toNat = 0x200000000 + spread B.cfg.enableStackFrameGaps i :=
    UInt64.toNat_ofNat_of_lt' (show _ < 2 ^ 64 by omega)
  generalize UInt64.ofNat (0x200000000 + spread B.cfg.enableStackFrameGaps i) = a at ea
  have l0 := at_stack (w := .b1) hF.plain ea (fun _ => by simp only [bytes_toNat_b1]; omega) (by simp only [bytes_toNat_b1]; omega)
  have l1 := at_stack (w := .b1) hp' ea (fun _ => by simp only [bytes_toNat_b1]; omega) (by simp only [bytes_toNat_b1]; omega)
  refine byte_eq (rid := .stack) hx hF.ext l1 l0 (hP.frame.loads .b1 a ⟨?_, ?_⟩)
  · rcases ho with h | ⟨r, hO, h⟩
    · left; simp [Spec.len, h]
    · right
      have := hO.ret; have := hO.one
      simp only [bytes_toNat_b1, MemFrame.Apart, Spec.len, hO.mem, Bool.false_eq_true, ↓reduceIte]
      cases hg : B.cfg.enableStackFrameGaps <;> simp only [hg, spread, Bool.false_eq_true, ↓reduceIte, true_implies] at * <;> omega
  · have := hF.sp; have := hF.bump; have := hF.start
    unfold OffFrames
    simp only [bytes_toNat_b1]
    cases hg : B.cfg.enableStackFrameGaps <;> simp only [hg, spread, Bool.false_eq_true, ↓reduceIte, true_implies] at * <;> rw [‹(Udiv128.bump (asProg B)).toNat = _›] <;> omega

theorem byte_other (hS : Closed stops B S) (hF : Frames B s m0 R1 o) (hP : Post (packed B sys S hS) s w R1 m0 R' m') (hs : Shape m0 m') {rid : MemRegionId} (hr : rid = .input ∨ rid = .heap)
    {i : Nat} (hi : i < (getRegion m0 rid).data.size) (ho : s.regs = true ∨ ∃ r, Output B s R1 o r) : (getRegion m' rid).data.get! i = (getRegion m0 rid).data.get! i := by
  obtain ⟨hl, hro, hx⟩ := hs hF.ext
  obtain ⟨a, ea, hge, l0⟩ := at_other (cfg := B.cfg) hF.plain hr hi
  have l1 : locate B.cfg m' 1 a = some (rid, i) := by
    rw [locate_congr B.cfg m' m0 1 a ⟨hl.1.symm, hl.2.1.symm⟩ ⟨hl.2.2.2.1.symm, hl.2.2.2.2.1.symm⟩ ⟨hl.2.2.2.2.2.2.1.symm, hl.2.2.2.2.2.2.2.1.symm⟩ ⟨by rw [hro], by rw [hro]⟩]
    exact l0
  have hsmall := hF.plain.stack.2.1
  have hfit := hF.fit
  have hso := spread_lt (g := B.cfg.enableStackFrameGaps) (show o < m0.stack.data.size by omega)
  refine byte_eq hx hF.ext l1 l0 (hP.frame.loads .b1 a ⟨?_, ?_⟩)
  · rcases ho with h | ⟨r, hO⟩
    · left; simp [Spec.len, h]
    · right; right
      have h1 := hO.ret; have h2 := hO.below
      have hk : 0 < s.kind.outLen ∧ s.kind.outLen ≤ 32 := by cases s.kind <;> simp [Kind.outLen]
      have := spread_lt (g := B.cfg.enableStackFrameGaps) (show r < m0.stack.data.size by omega)
      simp only [Spec.len, hO.mem, Bool.false_eq_true, ↓reduceIte]; omega
  · have h1 := hF.sp; have h2 := hF.bump; have h3 := hF.start
    right
    cases hg : B.cfg.enableStackFrameGaps <;> simp only [hg, spread, Bool.false_eq_true, ↓reduceIte, true_implies] at * <;> rw [h2, h1] <;> omega

/-- The output has the words. -/
theorem out_word (hS : Closed stops B S) (hF : Frames B s m0 R1 o) (hP : Post (packed B sys S hS) s w R1 m0 R' m') (hs : Shape m0 m') {r : Nat} (hO : Output B s R1 o r) {j : Nat} {x : UInt64}
    (hj : 8 * j + 8 ≤ s.kind.outLen) (hw : w[j]? = some x) : readU64LE m'.stack.data (r + 8 * j) = x := by
  obtain ⟨hl, -, hx⟩ := hs hF.ext
  have hp' : Plain B.cfg m' := .of_layout (by
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩ := hl
    exact ⟨a1.symm, a2.symm, a3.symm, a4.symm, a5.symm, a6.symm, a7.symm, a8.symm, a9.symm, a10.symm, a11.symm, a12.symm⟩) hF.plain
  have hsz : m'.stack.data.size = m0.stack.data.size := hl.2.1.symm
  have hsmall := hF.plain.stack.2.1; have hfit := hF.fit; have h1 := hO.ret; have h2 := hO.below; have h3 := hO.one
  have hsp := spread_lt (g := B.cfg.enableStackFrameGaps) (show r < m0.stack.data.size by omega)
  have ej : (UInt64.ofNat (8 * j)).toNat = 8 * j := UInt64.toNat_ofNat_of_lt' (show _ < 2 ^ 64 by omega)
  have ea : (R1.get 1 + UInt64.ofNat (8 * j)).toNat = 0x200000000 + spread B.cfg.enableStackFrameGaps (r + 8 * j) := by
    rw [UInt64.toNat_add, ej, h1]
    cases hg : B.cfg.enableStackFrameGaps <;> simp only [hg, spread, Bool.false_eq_true, ↓reduceIte, true_implies] at * <;> omega
  have l := at_stack (w := .b8) hp' ea (fun hg => by have := h3 hg; simp only [bytes_toNat_b8]; omega) (by simp only [bytes_toNat_b8]; omega)
  have h := hP.inMem hO.mem j x hw
  have h : m'.loadWithCfg B.cfg .b8 (R1.get 1 + UInt64.ofNat (8 * j)) = some x := h
  rw [loadWithCfg_eq_locate B.cfg m' .b8 _ hx, l] at h
  simpa [readRegionBytes, getRegion] using h

/-! ## Behind the call -/

theorem MemRel.layout {T : Marks} {a t : GuestMem} (h : MemRel T a t) : MemLayoutEq a t :=
  ⟨h.stack.vaddr, h.stack.size, h.stack.writable, h.input.vaddr, h.input.size, h.input.writable, h.heap.vaddr, h.heap.size, h.heap.writable,
    by rw [h.rodata], by rw [h.rodata], by rw [h.rodata]⟩

theorem run_reg {T : Marks} {r : Reg} (hm : 11 ≤ T.regs.size) (h : (markRun T.regs 0 1 6).get! r.toNat = 0) : 6 ≤ r.toNat ∧ T.reg r = false := by
  by_cases h6 : r.toNat < 6
  · rw [markRun_in 1 6 _ _ _ (by omega) (by omega) (by omega)] at h; cases h
  · rw [markRun_out 1 6 _ _ _ (by omega)] at h
    exact ⟨by omega, by simp [Marks.reg, h]⟩

theorem get_high (R : Regs) {i : Nat} (h : 11 ≤ i) : R.get i = 0 := by
  match i, h with
  | n + 11, _ => rfl

/-- **The state behind the call follows the template that `sumUp` gives.** `w`: the words that the function left, which are those of its kind where the template claims them. -/
theorem sumUp_behind (hS : Closed stops B S) {t t' : VmState} {T T' : Marks} {σ : VmState} {u : PackedIrState} (hrel : PrefixRel T σ t) (h : sumUp B s t T = some (t', T'))
    (hR1 : R1 = (Regs.ofArray σ.regs).set 10 ((Regs.ofArray σ.regs).get 10 + bump (asProg B)))
    (hP : Post (packed B sys S hS) s w R1 σ.mem R' m') (hs : Shape σ.mem m') (hw : unsure s T = false → w = s.words (Regs.ofArray t.regs))
    (hu : At σ (σ.pc + 1) (back R' (Regs.ofArray σ.regs)) m' u) : Tracks t' T' u := by
  have hregs := hrel.regs
  unfold sumUp at h
  dsimp only at h
  split at h
  · cases h
  rename_i o ho
  split at h
  rotate_left
  · cases h
  rename_i hready
  obtain ⟨hplain, hbump, hsize, -, h10, hfit, -, hext0⟩ := hready
  have hextT : t.mem.extRegions = #[] := Array.eq_empty_of_size_eq_zero hext0
  have hextA : σ.mem.extRegions = #[] := hrel.mem.extA_of_empty hextT
  have hextM : T.ext = #[] := Array.eq_empty_of_size_eq_zero (by rw [hrel.mem.mkExt]; exact hext0)
  rw [frameBump_eq] at ho hbump
  have hsz : σ.regs.size = 11 := hregs.size.trans hsize
  have ga : ∀ {a : Array UInt64}, a.size = 11 → ∀ i, (Regs.ofArray a).get i = a[i]! := fun ha i => by rw [← Regs.arr_get, Regs.ofArray_arr ha]
  have rv : ∀ r : Reg, T.reg r = false → (Regs.ofArray σ.regs).get r.toNat = (Regs.ofArray t.regs).get r.toNat := fun r hr => by
    rw [ga hsz, ga hsize]; exact hregs.vals r hr
  have hl := hrel.mem.layout
  have hsta : σ.mem.stack.data.size = t.mem.stack.data.size := hl.2.1
  obtain ⟨e1, e2⟩ := slotOf_eq ho (by decide)
  have hsmall := hplain.stack.2.1
  have hso := spread_lt (g := B.cfg.enableStackFrameGaps) (show o < t.mem.stack.data.size by omega)
  have r10 : R1.get 10 = (Regs.ofArray t.regs).get 10 + bump (asProg B) := by rw [hR1]; exact congrArg (· + bump (asProg B)) (rv 10 h10)
  have r1 : R1.get 1 = (Regs.ofArray σ.regs).get 1 := by rw [hR1]; rfl
  have hF : Frames B s σ.mem R1 o := by
    refine ⟨.of_layout hl hplain, hextA, hbump, ?_, fun hg => by have := e2 hg; omega, by omega⟩
    rw [r10]
    generalize (Regs.ofArray t.regs).get 10 + bump (asProg B) = x at e1
    have hx : x = (x - 4096) + 4096 := by simp
    rw [hx, UInt64.toNat_add, e1, show (4096 : UInt64).toNat = 4096 from rfl]; omega
  obtain ⟨hl', hro', hx'⟩ := hs hextA
  -- what is left to show: the registers and the stack
  have fin : ∀ (rg st d : ByteArray) (tr : Array UInt64), (s.regs = true ∨ ∃ r, Output B s R1 o r) → RegsRel { T with regs := rg, stack := st } (back R' (Regs.ofArray σ.regs)).arr tr →
      d.size = t.mem.stack.data.size → st.size = d.size → (∀ i, i < d.size → st.get! i = 0 → m'.stack.data.get! i = d.get! i) →
      Tracks { t with pc := t.pc + 1, regs := tr, mem := { t.mem with stack := { t.mem.stack with data := d } } } { T with regs := rg, stack := st } u := by
    intro rg st d tr hO hr hd hst hb
    refine ⟨?_, hu.2⟩
    rw [hu.1]
    refine ⟨congrArg (· + 1) hrel.pc, hrel.frames, hr, ?_⟩
    have other : ∀ rid : MemRegionId, rid = .input ∨ rid = .heap → ∀ i, i < (getRegion σ.mem rid).data.size → (getRegion m' rid).data.get! i = (getRegion σ.mem rid).data.get! i :=
      fun rid h i hi => byte_other hS hF hP hs h hi hO
    refine MemRel.mkFlat ⟨hl'.1.symm.trans hrel.mem.stack.vaddr, hl'.2.2.1.symm.trans hrel.mem.stack.writable, by rw [hd]; exact hl'.2.1.symm.trans hsta, hst, hb⟩ ?_ ?_
      (hro'.trans hrel.mem.rodata) hx' hextT hextM
    · have hi := hrel.mem.input
      exact ⟨hl'.2.2.2.1.symm.trans hi.vaddr, hl'.2.2.2.2.2.1.symm.trans hi.writable, hl'.2.2.2.2.1.symm.trans hi.size, hi.mkSize,
        fun i h1 h2 => (other .input (.inl rfl) i (by have := hi.size; have h1 : i < t.mem.input.data.size := h1; simp only [getRegion]; omega)).trans (hi.bytes i h1 h2)⟩
    · have hi := hrel.mem.heap
      exact ⟨hl'.2.2.2.2.2.2.1.symm.trans hi.vaddr, hl'.2.2.2.2.2.2.2.2.1.symm.trans hi.writable, hl'.2.2.2.2.2.2.2.1.symm.trans hi.size, hi.mkSize,
        fun i h1 h2 => (other .heap (.inr rfl) i (by have := hi.size; have h1 : i < t.mem.heap.data.size := h1; simp only [getRegion]; omega)).trans (hi.bytes i h1 h2)⟩
  have hmk := hregs.mkSize
  have harr : ∀ R : Regs, R.arr.size = 11 := fun _ => rfl
  have high : ∀ r : Reg, 6 ≤ r.toNat → T.reg r = false → (back R' (Regs.ofArray σ.regs)).arr[r.toNat]! = t.regs[r.toNat]! := by
    intro r h6 hr
    rw [Regs.arr_get, ← ga hsize, ← rv r hr]
    by_cases h : r.toNat ≤ 10
    · exact back_get _ _ _ h6 h
    · rw [get_high _ (by omega), get_high _ (by omega)]
  -- the registers, none of the results claimed
  have regs1 : ∀ st, RegsRel { T with regs := markRun T.regs 0 1 6, stack := st } (back R' (Regs.ofArray σ.regs)).arr t.regs := fun st =>
    ⟨by rw [harr, hsize], by omega, by rw [markRun_size]; exact hmk, fun r hr => by
      obtain ⟨h6, hr⟩ := run_reg hmk (by simpa [Marks.reg] using hr)
      exact high r h6 hr⟩
  -- the stack outside of the function's frames
  have hms := hrel.mem.stack.mkSize
  have stk1 : ∀ i, i < t.mem.stack.data.size → (markRun T.stack o 1 (4096 * (s.depth + 1))).get! i = 0 → (s.regs = true ∨ ∃ r, Output B s R1 o r ∧ (i < r ∨ r + s.kind.outLen ≤ i)) →
      m'.stack.data.get! i = t.mem.stack.data.get! i := by
    intro i hi h0 hO
    by_cases hin : o ≤ i ∧ i < o + 4096 * (s.depth + 1)
    · rw [markRun_in 1 _ _ _ _ hin.1 hin.2 (by omega)] at h0; cases h0
    · rw [markRun_out 1 _ _ _ _ (by omega)] at h0
      exact (byte_kept hS hF hP hs (by omega) (by omega) hO).trans (hrel.mem.stack.bytes i hi h0)
  split at h
  · rename_i hsr
    split at h
    · cases h
      exact fin _ _ t.mem.stack.data _ (.inl hsr) (regs1 _) rfl (by simp only [markRun_size]; exact hms) fun i hi h0 => stk1 i hi h0 (.inl hsr)
    · rename_i hun
      split at h
      · rename_i a b hab
        cases h
        have hw2 := (hw (by simpa using hun)).symm.trans (hP.inRegs hsr)
        rw [hab] at hw2
        simp only [List.cons.injEq, and_true] at hw2
        refine fin _ _ t.mem.stack.data _ (.inl hsr) ⟨by rw [harr, array_set_bang_size, array_set_bang_size, hsize], by rw [array_set_bang_size, array_set_bang_size, hsize]; exact Nat.le_refl _,
          by simp only [clobber, markRun_size]; exact hmk, fun r hr => ?_⟩ rfl
          (by simp only [clobber]; rw [markRun_size]; exact hms) fun i hi h0 => stk1 i hi h0 (.inl hsr)
        by_cases h2 : r.toNat < 2
        · rw [Regs.arr_get]
          have : r.toNat = 0 ∨ r.toNat = 1 := by omega
          rcases this with h | h <;> rw [h]
          · simp [hsize, hw2.1]; rfl
          · simp [hsize, hw2.2]; rfl
        · have hr : (markRun (markRun T.regs 0 1 6) 0 0 2).get! r.toNat = 0 := by simpa [Marks.reg, clobber] using hr
          rw [markRun_out 0 2 _ _ _ (by omega)] at hr
          obtain ⟨h6, hr⟩ := run_reg hmk hr
          rw [high r h6 hr]
          exact ((getElem_bang_set_bang_ne _ 1 r.toNat b (by omega)).trans (getElem_bang_set_bang_ne _ 0 r.toNat a (by omega))).symm
      · cases h
  · rename_i hsr
    have hsr : s.regs = false := by simpa using hsr
    split at h
    · cases h
    rename_i hm1
    split at h
    · cases h
    rename_i r hr
    split at h
    rotate_left
    · cases h
    rename_i hlen
    have hk : 0 < s.kind.outLen := by cases s.kind <;> simp [Kind.outLen]
    obtain ⟨g1, g2⟩ := slotOf_eq hr hk
    have hO : Output B s R1 o r := ⟨hsr, by rw [r1, show (Regs.ofArray σ.regs).get 1 = (Regs.ofArray t.regs).get 1 from rv 1 (by simpa using hm1)]; exact g1, g2, hlen.1⟩
    cases hun : unsure s T
    · simp only [hun, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have hlw := hlen.2
      refine fin _ _ (writeWords t.mem.stack.data r (s.words (Regs.ofArray t.regs))) _ (.inr ⟨r, hO⟩) (regs1 _) (writeWords_size ..)
        (by simp only [clobber]; rw [markRun_size, markRun_size, writeWords_size]; exact hms) fun i hi h0 => ?_
      rw [writeWords_size] at hi
      by_cases hin : r ≤ i ∧ i < r + s.kind.outLen
      · refine writeWords_in _ _ _ _ _ (hl'.2.1.symm.trans hsta) (by rw [← hl'.2.1]; omega) (fun j x hj => ?_) hin.1 (by omega)
        have := List.getElem?_eq_some_iff.mp hj
        exact out_word hS hF hP hs hO (by have := this.1; omega) (by rw [hw hun]; exact hj)
      · simp only [clobber] at h0
        rw [markRun_out 0 _ _ _ _ (by omega)] at h0
        rw [writeWords_out _ _ _ _ (by omega)]
        exact stk1 i hi h0 (.inr ⟨r, hO, by omega⟩)
    · simp only [hun, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine fin _ _ t.mem.stack.data _ (.inr ⟨r, hO⟩) (regs1 _) rfl (by simp only [clobber]; rw [markRun_size, markRun_size]; exact hms) fun i hi h0 => ?_
      by_cases hin : r ≤ i ∧ i < r + s.kind.outLen
      · rw [markRun_in 1 _ _ _ _ hin.1 hin.2 (by simp only [clobber]; rw [markRun_size]; omega)] at h0; cases h0
      · simp only [clobber] at h0
        rw [markRun_out 1 _ _ _ _ (by omega)] at h0
        exact stk1 i hi h0 (.inr ⟨r, hO, by omega⟩)

/-! ## What is known of a function -/

/-- A function with its certificate, for every machine that runs the program. -/
structure Known (p : VerifiedProgram) (f : Nat) where
  spec : Spec
  cert : ∀ W : World p, CertIn W f spec


/-- An instruction that the certifier follows. -/
def follows : Insn → Bool
  | .alu64Imm .. | .alu64Reg .. | .lddw .. | .ldx .. | .stx .b8 .. | .ja _ | .jcc64Imm .. | .jcc64Reg .. | .callImm _ | .exit => true
  | _ => false

/-- A quick look at the function: 900 slots at most (the division has about 650), and nothing in them that the certifier would refuse. -/
def plausible (p : VerifiedProgram) : Nat → List Nat → Std.HashSet Nat → Bool
  | _, [], _ => true
  | 0, _, _ => false
  | n + 1, pc :: l, seen =>
    if seen.contains pc then plausible p n l seen else
    match (p.insns[pc]?).join with
    | some i => if follows i && seen.size < 900 then plausible p n (nexts p pc ++ l) (seen.insert pc) else false
    | none => false

/-- Whether the function at `f` is one of the compiler's 128-bit helpers. -/
def known (p : VerifiedProgram) (f : Nat) : Option (Known p f) :=
  if !plausible p 4000 [f] {} then none else
  let l := scanOf p (needs p f)
  match h : l.lookup f with
  | none => none
  | some s =>
    some ⟨s, fun W => scanOf_sound W _ f s (lookup_mem h)⟩

/-- What is known of the functions a program calls. Each is looked at when it is asked for, and once. -/
structure Finder (p : VerifiedProgram) where
  index : Std.HashMap Nat Nat
  funs  : Array (Thunk (Option ((f : Nat) × Known p f)))

def Finder.make (p : VerifiedProgram) : Finder p :=
  let ts := (targets p).toArray
  { index := (ts.foldl (fun q f => (q.1.insert f q.2, q.2 + 1)) (({} : Std.HashMap Nat Nat), 0)).1
    funs := ts.map fun f => Thunk.mk fun _ => (known p f).map fun k => ⟨f, k⟩ }

def Finder.find {p : VerifiedProgram} (F : Finder p) (f : Nat) : Option (Known p f) :=
  match F.index[f]? with
  | none => none
  | some i => match F.funs[i]? with
    | none => none
    | some t => match t.get with
      | none => none
      | some ⟨g, k⟩ => if h : g = f then some (h ▸ k) else none

theorem sumUp_ready {s : Spec} {t : VmState} {T : Marks} {r : VmState × Marks} (h : sumUp B s t T = some r) :
    ∃ o, slotOf B.cfg.enableStackFrameGaps ((Regs.ofArray t.regs).get 10 + bump (asProg B) - 4096) 4096 = some o ∧ Ready B s t T o ∧
      (s.regs = true ∨ T.reg 1 = false ∧ ∃ q, slotOf B.cfg.enableStackFrameGaps ((Regs.ofArray t.regs).get 1) s.kind.outLen = some q ∧ q + s.kind.outLen ≤ o) := by
  unfold sumUp at h
  dsimp only at h
  split at h
  · cases h
  rename_i o ho
  split at h
  rotate_left
  · cases h
  rename_i hready
  refine ⟨o, ho, hready, ?_⟩
  split at h
  · rename_i hsr; exact .inl hsr
  · right
    split at h
    · cases h
    rename_i hm
    split at h
    · cases h
    rename_i q hq
    split at h
    · rename_i hl; exact ⟨by simpa using hm, q, hq, hl.1⟩
    · cases h

theorem pre_of {d len o : Nat} {st : VmState} {sp ret : UInt64} (hp : Plain B.cfg st.mem) (hv : st.mem.stack.vaddr.toNat = 0x200000000)
    (hbump : (bump (asProg B)).toNat = (if B.cfg.enableStackFrameGaps then 8192 else 4096)) (hsp : sp.toNat = 0x200000000 + spread B.cfg.enableStackFrameGaps o + 4096)
    (hstart : B.cfg.enableStackFrameGaps = true → o % 4096 + 4096 ≤ 4096) (hfit : o + 4096 * (d + 1) ≤ st.mem.stack.data.size) (hroom : st.frames.size + d < (asProg B).cfg.maxCallDepth)
    (hret : len = 0 ∨ ∃ q, ret.toNat = 0x200000000 + spread B.cfg.enableStackFrameGaps q ∧ (B.cfg.enableStackFrameGaps = true → q % 4096 + len ≤ 4096) ∧ q + len ≤ o ∧ 0 < len) :
    Udiv128.Pre (vm (asProg B) sys) d len st sp ret st.mem := by
  have hsmall := hp.stack.2.1
  cases hg : B.cfg.enableStackFrameGaps
  · simp only [hg, spread, Bool.false_eq_true, ↓reduceIte] at hsp hret hbump
    generalize hx : sp.toNat = x at hsp
    have lo : st.mem.stack.vaddr.toNat + 4096 ≤ sp.toNat := by rw [hx, hv, hsp]; exact Nat.add_le_add_right (Nat.le_add_right _ _) _
    have hi : sp.toNat + d * (bump (asProg B)).toNat ≤ st.mem.stack.vaddr.toNat + st.mem.stack.data.size := by rw [hx, hv, hsp, hbump]; clear hbump lo; omega
    subst hx
    refine Pre.contiguous hg hp.stack.2.2 (by omega) lo hi hroom ?_
    rcases hret with h | ⟨q, h2, -, h4, -⟩
    · exact .inl h
    · right; omega
  · simp only [hg, spread, ↓reduceIte, true_implies] at hsp hret hbump hstart
    have fit : 4096 * (o / 4096 + d + 1) ≤ st.mem.stack.data.size := by
      have e : 4096 * (o / 4096 + d + 1) = o + 4096 * (d + 1) := by clear hsp hbump hfit hret hv; omega
      rw [e]; exact hfit
    have top : sp.toNat = st.mem.stack.vaddr.toNat + 8192 * (o / 4096) + 4096 := by rw [hsp, hv]; clear hsp hbump; omega
    refine Pre.gapped (k := o / 4096) hg (hp.frame hg) hbump hp.stack.2.2 (by clear hsp top; omega) top fit hroom ?_
    rcases hret with h | ⟨q, h2, h3, h4, h5⟩
    · exact .inl h
    · exact .inr ⟨q / 4096, q % 4096, by omega, h3, by omega⟩

/-- What a certificate asks at the entry of the function. -/
theorem entry_pre (hS : Closed stops B S) {s : Spec} {t : VmState} {T : Marks} {r : VmState × Marks} {σ : VmState} (hrel : PrefixRel T σ t) (h : sumUp B s t T = some r)
    {R1 : Regs} (hR1 : R1 = (Regs.ofArray σ.regs).set 10 ((Regs.ofArray σ.regs).get 10 + bump (asProg B))) :
    Udiv128.Pre (packed B sys S hS) s.depth s.len (pushed σ (Regs.ofArray σ.regs) σ.pc) (R1.get 10) (R1.get 1) σ.mem := by
  obtain ⟨o, ho, ⟨hplain, hbump, hsize, hroom, h10, hfit, -⟩, hout⟩ := sumUp_ready h
  rw [frameBump_eq] at hbump
  have hsz : σ.regs.size = 11 := hrel.regs.size.trans hsize
  have ga : ∀ {a : Array UInt64}, a.size = 11 → ∀ i, (Regs.ofArray a).get i = a[i]! := fun ha i => by rw [← Regs.arr_get, Regs.ofArray_arr ha]
  have rv : ∀ r : Reg, T.reg r = false → (Regs.ofArray σ.regs).get r.toNat = (Regs.ofArray t.regs).get r.toNat := fun r hr => by
    rw [ga hsz, ga hsize]; exact hrel.regs.vals r hr
  have hl := hrel.mem.layout
  have hp0 : Plain B.cfg σ.mem := .of_layout hl hplain
  have hsta : σ.mem.stack.data.size = t.mem.stack.data.size := hl.2.1
  have hv : σ.mem.stack.vaddr.toNat = 0x200000000 := by rw [hp0.stack.1]; rfl
  have hsmall := hplain.stack.2.1
  obtain ⟨e1, e2⟩ := slotOf_eq ho (by decide)
  have hso := spread_lt (g := B.cfg.enableStackFrameGaps) (show o < t.mem.stack.data.size by omega)
  have r10 : R1.get 10 = (Regs.ofArray t.regs).get 10 + bump (asProg B) := by rw [hR1]; exact congrArg (· + bump (asProg B)) (rv 10 h10)
  have r1 : R1.get 1 = (Regs.ofArray σ.regs).get 1 := by rw [hR1]; rfl
  have hsp : (R1.get 10).toNat = 0x200000000 + spread B.cfg.enableStackFrameGaps o + 4096 := by
    rw [r10]
    generalize (Regs.ofArray t.regs).get 10 + bump (asProg B) = x at e1
    have hx : x = (x - 4096) + 4096 := by simp
    rw [hx, UInt64.toNat_add, e1, show (4096 : UInt64).toNat = 4096 from rfl]; omega
  have hfr : σ.frames.size = t.frames.size := hrel.frames.size
  have hroom' : (pushed σ (Regs.ofArray σ.regs) σ.pc).frames.size + s.depth < (asProg B).cfg.maxCallDepth := by
    show (σ.frames.push _).size + s.depth < B.cfg.maxCallDepth
    rw [Array.size_push]; omega
  have hret : s.regs = true ∨ ∃ q, s.regs = false ∧ (R1.get 1).toNat = 0x200000000 + spread B.cfg.enableStackFrameGaps q ∧
      (B.cfg.enableStackFrameGaps = true → q % 4096 + s.kind.outLen ≤ 4096) ∧ q + s.kind.outLen ≤ o := by
    cases hr : s.regs
    · right
      rcases hout with h | ⟨hm, q, hq, hle⟩
      · rw [hr] at h; cases h
      · obtain ⟨g1, g2⟩ := slotOf_eq hq (by cases s.kind <;> simp [Kind.outLen])
        exact ⟨q, rfl, by rw [r1, show (Regs.ofArray σ.regs).get 1 = (Regs.ofArray t.regs).get 1 from rv 1 hm]; exact g1, g2, hle⟩
    · exact .inl rfl
  have hlen : s.regs = true → s.len = 0 := fun h => by simp [Spec.len, h]
  have hlen' : s.regs = false → s.len = s.kind.outLen := fun h => by simp [Spec.len, h]
  have key := pre_of (sys := sys) (st := pushed σ (Regs.ofArray σ.regs) σ.pc) (sp := R1.get 10) (ret := R1.get 1) hp0 hv hbump hsp e2 (by show _ ≤ σ.mem.stack.data.size; omega) hroom'
    (hret.elim (fun h => .inl (hlen h)) fun ⟨q, h1, h2, h3, h4⟩ => .inr ⟨q, h2, by rw [hlen' h1]; exact h3, by rw [hlen' h1]; exact h4, by rw [hlen' h1]; cases s.kind <;> simp [Kind.outLen]⟩)
  exact ⟨key.low, key.high, key.frames, key.room, key.fits, key.out, key.apart⟩

theorem arg_eq {s : Spec} {t σ : VmState} {T : Marks} (hrel : PrefixRel T σ t) (hsize : t.regs.size = 11) {i : Nat} (hi : i < 4) (h0 : T.regs.get! ((if s.regs then 1 else 2) + i) = 0) :
    s.arg (Regs.ofArray σ.regs) i = s.arg (Regs.ofArray t.regs) i := by
  have hsz : σ.regs.size = 11 := hrel.regs.size.trans hsize
  have ga : ∀ {a : Array UInt64}, a.size = 11 → ∀ i, (Regs.ofArray a).get i = a[i]! := fun ha i => by rw [← Regs.arr_get, Regs.ofArray_arr ha]
  have hlt : (if s.regs then 1 else 2) + i < 11 := by split <;> omega
  unfold Spec.arg
  rw [ga hsz, ga hsize]
  generalize (if s.regs then 1 else 2) + i = j at h0 hlt
  have hj : (UInt8.ofNat j).toNat = j := UInt8.toNat_ofNat_of_lt' (show j < 256 by omega)
  have := hrel.regs.vals (UInt8.ofNat j) (by simp [Marks.reg, hj, h0])
  rwa [hj] at this

theorem words_eq' {s : Spec} {t σ : VmState} {T : Marks} (hrel : PrefixRel T σ t) (hsize : t.regs.size = 11) (hun : unsure s T = false) :
    s.words (Regs.ofArray σ.regs) = s.words (Regs.ofArray t.regs) := by
  have ha : ∀ i, i < nargs s.kind → s.arg (Regs.ofArray σ.regs) i = s.arg (Regs.ofArray t.regs) i := fun i hi =>
    arg_eq hrel hsize (by have : nargs s.kind ≤ 4 := by { cases s.kind <;> simp [nargs] }; omega) (by simpa using List.any_eq_false.mp hun i (List.mem_range.mpr hi))
  unfold Spec.words
  cases hk : s.kind <;> rw [hk] at ha <;> simp only [nargs] at ha <;> rw [ha 0 (by omega), ha 1 (by omega), ha 2 (by omega)] <;>
    first | (rw [ha 3 (by omega)]; done) | rfl

theorem divisor_eq {s : Spec} {t σ : VmState} {T : Marks} (hrel : PrefixRel T σ t) (hsize : t.regs.size = 11) (h : sureDivisor s T = true) :
    bot2 s (Regs.ofArray σ.regs) = bot2 s (Regs.ofArray t.regs) := by
  simp only [sureDivisor, Bool.and_eq_true, beq_iff_eq] at h
  unfold bot2
  rw [arg_eq hrel hsize (by omega) h.1, arg_eq hrel hsize (by omega) h.2]

/-- **A call of a known function, in one step.** -/
theorem sumUp_sound (hS : Closed stops B S) {f : Nat} (k : Known (asProg B) f) {t t' : VmState} {T T' : Marks} {g : UInt32} (hg : g.toNat = f) (h : sumUp B k.spec t T = some (t', T'))
    (hf : inS S B.numSlots f = true) (s s' : PackedIrState) (hs : Tracks t T s) (hs' : stepOpView B sys (.callImm g) s false = .cont s') :
    Through B sys S (Tracks t' T') s' ∨ (k.spec.kind.divides = true ∧ sureDivisor k.spec T = false ∧ bot2 k.spec (Regs.ofArray s.vm.regs) = 0) := by
  obtain ⟨hrel, hcold⟩ := hs
  obtain ⟨o, ho, hready, hout⟩ := sumUp_ready h
  have hsize := hready.2.2.1
  have hsz : s.vm.regs.size = 11 := hrel.regs.size.trans hsize
  have hin := enter_call hsz hs'
  rw [hg] at hin
  have hpre := entry_pre (sys := sys) hS hrel h rfl
  generalize hR1 : (Regs.ofArray s.vm.regs).set 10 ((Regs.ofArray s.vm.regs).get 10 + bump (asProg B)) = R1 at hin hpre
  -- from a return with the right words
  have back : ∀ {n pc' R' m'} {w : List UInt64}, (packed B sys S hS).Go (pushed s.vm (Regs.ofArray s.vm.regs) s.vm.pc) f R1 s.vm.mem n pc' R' m' → Fetch (asProg B) pc' .exit →
      Post (packed B sys S hS) k.spec w R1 s.vm.mem R' m' → (unsure k.spec T = false → w = k.spec.words (Regs.ofArray t.regs)) → Through B sys S (Tracks t' T') s' := by
    intro n pc' R' m' w hgo hx hP hw
    obtain ⟨hshape, hgo⟩ := hgo
    refine (hgo hf).2 _ (fun u hu => through_exit hx (hgo hf).1 (fun v hv => .here v ?_) hu) s' hin
    exact sumUp_behind hS hrel h hR1.symm hP hshape hw hv
  -- the arguments do not include the stack pointer
  have harg : ∀ i, i < 4 → k.spec.arg R1 i = k.spec.arg (Regs.ofArray s.vm.regs) i := by
    intro i hi
    rw [← hR1]; unfold Spec.arg; rw [Regs.get_set]; exact ite_of_not (by split <;> omega) _ _
  have hwords : k.spec.words R1 = k.spec.words (Regs.ofArray s.vm.regs) := by
    unfold Spec.words; rw [harg 0 (by omega), harg 1 (by omega), harg 2 (by omega), harg 3 (by omega)]
  have hbot : bot2 k.spec R1 = bot2 k.spec (Regs.ofArray s.vm.regs) := by unfold bot2; rw [harg 2 (by omega), harg 3 (by omega)]
  by_cases hok : k.spec.ok R1
  · obtain ⟨n, pc', R', m', -, -, h3, h4, h5⟩ := k.cert (packed B sys S hS) _ R1 _ hpre hok
    exact .inl <| back h3 h4 h5 fun hun => hwords.trans (words_eq' hrel hsize hun)
  · right
    have hd : k.spec.kind.divides = true ∧ bot2 k.spec R1 = 0 := by
      unfold Spec.ok at hok
      refine ⟨Classical.byContradiction fun h => hok fun h' => absurd h' h, Classical.byContradiction fun h => hok fun _ => h⟩
    refine ⟨hd.1, ?_, hbot.symm.trans hd.2⟩
    cases hsure : sureDivisor k.spec T
    · rfl
    · exact absurd ((divisor_eq hrel hsize hsure).symm.trans (hbot.symm.trans hd.2)) (hready.2.2.2.2.2.2.1 hd.1 hsure)

/-! ## A divisor of zero -/

/-- The calls among those of the template whose divisor is zero. -/
def zeroDivisor (s : Spec) (t : VmState) (T : Marks) : PrefixState :=
  let b := if s.regs then 1 else 2
  ⟨{ t with regs := (t.regs.set! (b + 2) 0).set! (b + 3) 0 }, { T with regs := (T.regs.set! (b + 2) 0).set! (b + 3) 0 }⟩

theorem zeroDivisor_rel {s : Spec} {t σ : VmState} {T : Marks} (hrel : PrefixRel T σ t) (hsize : t.regs.size = 11) (h : bot2 s (Regs.ofArray σ.regs) = 0) :
    PrefixRel (zeroDivisor s t T).T σ (zeroDivisor s t T).t := by
  have hsz : σ.regs.size = 11 := hrel.regs.size.trans hsize
  have ga : ∀ i, (Regs.ofArray σ.regs).get i = σ.regs[i]! := fun i => by rw [← Regs.arr_get, Regs.ofArray_arr hsz]
  obtain ⟨z2, z3⟩ := nat2_zero.mp h
  unfold Spec.arg at z2 z3
  rw [ga] at z2 z3
  have hb : (if s.regs then 1 else 2) + 3 < 11 := by split <;> omega
  unfold zeroDivisor
  dsimp only
  generalize (if s.regs then 1 else 2) = b at z2 z3 hb
  refine ⟨hrel.pc, hrel.frames, ⟨by rw [array_set_bang_size, array_set_bang_size]; exact hrel.regs.size, by rw [array_set_bang_size, array_set_bang_size]; exact hrel.regs.wf,
    by simp only [ByteArray.size_set!]; exact hrel.regs.mkSize, fun r hr => ?_⟩, ⟨hrel.mem.stack, hrel.mem.input, hrel.mem.heap, hrel.mem.rodata, hrel.mem.extSize, hrel.mem.mkExt, hrel.mem.ext⟩⟩
  by_cases h3 : b + 3 = r.toNat
  · rw [← h3, z3]; exact (getElem_bang_set_bang_self _ _ _ (by rw [array_set_bang_size]; omega)).symm
  · rw [getElem_bang_set_bang_ne _ _ _ _ h3]
    by_cases h2 : b + 2 = r.toNat
    · rw [← h2, z2]; exact (getElem_bang_set_bang_self _ _ _ (by omega)).symm
    · rw [getElem_bang_set_bang_ne _ _ _ _ h2]
      refine hrel.regs.vals r ?_
      simp only [Marks.reg, get!_set!] at hr ⊢
      rwa [ite_of_not (by omega), ite_of_not (by omega)] at hr

/-- The calls of functions that are known. -/
def callTable (B : PackedIrProg) (stops : UInt32 → Bool) (F : Finder (asProg B)) : CallTable stops B where
  step t T := match B.getSlot t.pc with
    -- with r4 and r5 zero this is a division by zero, or nothing worth a certificate
    | .callImm g => if T.reg 10 || (!T.reg 4 && !T.reg 5 && t.getReg 4 == 0 && t.getReg 5 == 0) then none else (F.find g.toNat).bind fun k => (sumUp B k.spec t T).bind fun r =>
      if k.spec.kind.divides && !sureDivisor k.spec T then
        -- the function is followed for a divisor of zero, which its certificate does not speak of
        let q := zeroDivisor k.spec t T
        (cstepOp .stop B (.callImm g) q.t q.T).map fun x => (g.toNat, ⟨r.1, r.2⟩, some ⟨x.1, x.2⟩)
      else some (g.toNat, ⟨r.1, r.2⟩, none)
    | _ => none
  call {t T r} h := by
    split at h
    · rename_i g hg; exact ⟨g, hg⟩
    · cases h
  sound {S} hS {t T f y z} h hf sys s hs s' hs' := by
    split at h
    · rename_i g hg
      split at h
      · cases h
      simp only [Option.bind_eq_some_iff] at h
      obtain ⟨k, -, r, hr, h⟩ := h
      rw [hg] at hs'
      obtain ⟨_, -, hready, -⟩ := sumUp_ready hr
      split at h
      · simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
        obtain ⟨x, hx, rfl, rfl, rfl⟩ := h
        rcases sumUp_sound hS k rfl hr hf s s' hs hs' with h | ⟨-, -, h0⟩
        · exact .inl h
        · exact .inr ⟨_, rfl, cstepOp_sound .stop B sys (SysModel.stop_sound sys) (.callImm g) s _ _ _ _ (zeroDivisor_rel hs.1 hready.2.2.1 h0) hx s' hs'⟩
      · rename_i hc
        cases h
        rcases sumUp_sound hS k rfl hr hf s s' hs hs' with h | ⟨h1, h2, -⟩
        · exact .inl h
        · exact absurd (by simp [h1, h2]) hc
    · cases h

#trjitt_verify_axioms sumUp_sound
#trjitt_verify_axioms callTable

end Trjitt.Ir.SlotSpec
