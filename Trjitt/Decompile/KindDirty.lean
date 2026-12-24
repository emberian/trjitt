-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Decompile.KindCodeCall

/-!
# What a kind's code can have written of the stack and the heap

After anything but a hit the host clears the stack and the heap again, and it clears only what can have been written. `dirtyOf` says from the code what its stores
through `r10` can reach, as lines of 64 bytes; no other instruction may use `r10`. Every other store is checked against a length, and the host lowers these lengths
for the code (`Limit`): `runUnder` is the code's run that ends at the first such store which goes past them.

`dirty_sound`: after any number of steps, however the run ends, a byte of the stack or the heap is as before unless it lies below its `Limit`, or in a line of
`dirtyOf`, or a system call that the run made writes there (`callWrites`).
-/

namespace Trjitt.Decompile.Kind
open Sbpf

/-- Where the stack begins, and how long it is for a kind. -/
abbrev stackAt : Nat := 0x200000000
abbrev stackLen : Nat := 262144

/-! ## Lines -/

/-- The lines that `n` bytes from the offset `a` touch, as bits. -/
def lineMask (a n : Nat) : Nat := if n = 0 then 0 else (2 ^ ((a + n - 1) / 64 + 1 - a / 64) - 1) <<< (a / 64)

theorem lineMask_has {a n i : Nat} (h1 : a ≤ i) (h2 : i < a + n) : (lineMask a n).testBit (i / 64) = true := by
  unfold lineMask
  rw [ite_eq_right (by omega), Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
  omega

/-- What an instruction does with `r10`. -/
inductive FrameUse where
  | no
  /-- It stores through it. -/
  | store (off : Int16) (w : MemWidth)
  /-- Something else than an address of a load or a store, or a frame of another call. -/
  | other

def frameUse : Insn → FrameUse
  | .stx w d s off => if s = 10 then .other else if d = 10 then .store off w else .no
  | .stImm w d off _ => if d = 10 then .store off w else .no
  | .alu64Imm _ d _ | .alu32Imm _ d _ | .endian _ d | .lddw d _ | .ldx _ d _ _ | .jcc64Imm _ d _ _ | .jcc32Imm _ d _ _ => if d = 10 then .other else .no
  | .alu64Reg _ d s | .alu32Reg _ d s | .jcc64Reg _ d s _ | .jcc32Reg _ d s _ => if d = 10 ∨ s = 10 then .other else .no
  | .callImm _ | .callReg _ => .other
  | .ja _ | .callSyscall _ | .exit => .no

/-- The lines so far and those of one more instruction; `none`: `r10` is used for something else, or a store is not on the stack. -/
def addLines (fp : UInt64) (m : Nat) : Option Insn → Option Nat
  | none => some m
  | some i => match frameUse i with
    | .no => some m
    | .other => none
    | .store off w =>
      let a := (fp + offV off).toNat
      if stackAt ≤ a ∧ a + w.bytes.toNat ≤ stackAt + stackLen then some (m ||| lineMask (a - stackAt) w.bytes.toNat) else none

/-- An instruction whose stores through `r10` are in these lines. -/
def FrameFits (fp : UInt64) (m : Nat) (i : Insn) : Prop :=
  match frameUse i with
  | .no => True
  | .other => False
  | .store off w => ∀ j, j < w.bytes.toNat → stackAt ≤ (fp + offV off).toNat + j ∧ (fp + offV off).toNat + j < stackAt + stackLen ∧ m.testBit (((fp + offV off).toNat + j - stackAt) / 64) = true

theorem FrameFits.mono {fp : UInt64} {m m' : Nat} {i : Insn} (h : FrameFits fp m i) (hm : ∀ b, m.testBit b = true → m'.testBit b = true) : FrameFits fp m' i := by
  unfold FrameFits at h ⊢
  split at h
  · trivial
  · exact h
  · exact fun j hj => ⟨(h j hj).1, (h j hj).2.1, hm _ (h j hj).2.2⟩

theorem addLines_sound {fp : UInt64} {m m' : Nat} {i : Option Insn} (h : addLines fp m i = some m') :
    (∀ b, m.testBit b = true → m'.testBit b = true) ∧ ∀ j, i = some j → FrameFits fp m' j := by
  cases i with
  | none => cases h; exact ⟨fun _ => id, fun _ e => (nomatch e)⟩
  | some i =>
    unfold addLines at h
    dsimp only at h
    split at h
    · rename_i e; cases h
      exact ⟨fun _ => id, fun j ej => by cases ej; unfold FrameFits; rw [e]; trivial⟩
    · cases h
    · rename_i off w e
      split at h
      · rename_i hr
        cases h
        refine ⟨fun b hb => by rw [Nat.testBit_or, hb, Bool.true_or], fun j ej => ?_⟩
        cases ej
        unfold FrameFits
        rw [e]
        intro j hj
        refine ⟨by omega, by omega, ?_⟩
        rw [Nat.testBit_or, lineMask_has (by omega) (by omega), Bool.or_true]
      · cases h

theorem lines_sound {fp : UInt64} : ∀ {l : List (Option Insn)} {m m' : Nat}, l.foldlM (addLines fp) m = some m' →
    (∀ b, m.testBit b = true → m'.testBit b = true) ∧ ∀ i, some i ∈ l → FrameFits fp m' i
  | [], m, m', h => by cases h; exact ⟨fun _ => id, fun _ h => (nomatch h)⟩
  | i :: l, m, m', h => by
    rw [List.foldlM_cons] at h
    cases h1 : addLines fp m i with
    | none => rw [h1] at h; cases h
    | some k =>
      rw [h1] at h
      obtain ⟨a1, a2⟩ := addLines_sound h1
      obtain ⟨b1, b2⟩ := lines_sound (show l.foldlM (addLines fp) k = some m' from h)
      refine ⟨fun b hb => b1 b (a1 b hb), fun j hj => ?_⟩
      rcases List.mem_cons.mp hj with e | hj
      · exact (a2 j e.symm).mono b1
      · exact b2 j hj

/-- The bits as 64 words. -/
def lineWords (m : Nat) : Array UInt64 := Array.ofFn (n := 64) fun i => (m >>> (64 * i.1)).toUInt64

theorem lineWords_has {m l : Nat} (hl : l < 4096) (h : m.testBit l = true) : ((lineWords m)[l / 64]!).toNat.testBit (l % 64) = true := by
  unfold lineWords
  rw [getElem!_pos _ _ (by simp; omega), Array.getElem_ofFn]
  show (UInt64.ofNat _).toNat.testBit _ = true
  rw [UInt64.toNat_ofNat', Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨by omega, by rw [show 64 * (l / 64) + l % 64 = l by omega]; exact h⟩

/-! ## The summary -/

/-- What the host needs to know. -/
structure Dirty where
  /-- The lines of the stack that stores through `r10` may write, and the code's own words: 64 words. -/
  lines : Array UInt64
  /-- So far up the stack and the heap checked stores may go from the start. -/
  stack : UInt64
  heap : UInt64

/-- An address of the heap is named, and there are stores through other registers than `r10`. Such code nearly always writes the first word of the heap, which has the
allocator's position: a limit there would only end its first run. -/
def heapNamed (l : List (Option Insn)) : Bool :=
  (l.any fun | some (.lddw _ v) => v >>> 32 == 3 | some (.alu64Imm .hor64 _ v) => v == 3 | _ => false) &&
    l.any fun | some (.stx _ d _ _) | some (.stImm _ d _ _) => d != 10 | _ => false

/-- The code's own words: addresses and lengths. -/
def Lay.spans (Y : Lay) : List (Nat × Nat) := (Y.units.toNat, 8) :: (Y.ret.toNat, 8) :: (Y.jnl.toNat, 16 * Y.pairs) :: Y.own.map fun r => (r.1, r.2 - r.1)

def Lay.mask (Y : Lay) : Nat := Y.spans.foldl (fun m r => m ||| lineMask (r.1 - stackAt) r.2) 0

/-- **What the code can have written.** Where `r10` is used in a way that is not known here, all counts as written: then nothing is limited. -/
def dirtyOf (Q : VerifiedProgram) (Y : Lay) : Dirty :=
  let l := Q.insns.toList
  match l.foldlM (addLines Y.fp) Y.mask with
  | some m =>
    if stackAt ≤ Y.units.toNat ∧ Y.units.toNat + 8 ≤ stackAt + stackLen then { lines := lineWords m, stack := 0, heap := if heapNamed l then 0 - 1 else 0 }
    else ⟨lineWords 0, 0 - 1, 0 - 1⟩
  | none => ⟨lineWords 0, 0 - 1, 0 - 1⟩

/-- The address is in one of the lines. -/
def Dirty.has (d : Dirty) (x : Nat) : Prop :=
  stackAt ≤ x ∧ x < stackAt + stackLen ∧ ((d.lines[(x - stackAt) / 64 / 64]!).toNat.testBit ((x - stackAt) / 64 % 64)) = true

theorem units_mask (Y : Lay) {x : Nat} (h0 : stackAt ≤ Y.units.toNat) (h1 : Y.units.toNat ≤ x) (h2 : x < Y.units.toNat + 8) : Y.mask.testBit ((x - stackAt) / 64) = true := by
  have go : ∀ (l : List (Nat × Nat)) (m b : Nat), m.testBit b = true → (l.foldl (fun m r => m ||| lineMask (r.1 - stackAt) r.2) m).testBit b = true := by
    intro l
    induction l with
    | nil => exact fun _ _ => id
    | cons r l ih => exact fun m b h => ih _ b (by rw [Nat.testBit_or, h, Bool.true_or])
  unfold Lay.mask Lay.spans
  rw [List.foldl_cons]
  exact go _ _ _ (by rw [Nat.testBit_or, lineMask_has (by omega) (by omega), Bool.or_true])

/-- What `dirtyOf` has found: nothing is limited, or every instruction keeps to the lines, and so does the word of the units. -/
theorem dirtyOf_sound (Q : VerifiedProgram) (Y : Lay) : ((dirtyOf Q Y).stack = 0 - 1 ∧ (dirtyOf Q Y).heap = 0 - 1) ∨
    ((∀ i, some i ∈ Q.insns.toList → match frameUse i with
        | .no => True | .other => False
        | .store off w => ∀ j, j < w.bytes.toNat → (dirtyOf Q Y).has ((Y.fp + offV off).toNat + j)) ∧
      ∀ x, Y.units.toNat ≤ x → x < Y.units.toNat + 8 → (dirtyOf Q Y).has x) := by
  unfold dirtyOf
  dsimp only
  split
  · rename_i m hm
    split
    · rename_i hu
      obtain ⟨h1, h2⟩ := lines_sound hm
      refine .inr ⟨fun i hi => ?_, fun x a b => ⟨by omega, by unfold stackAt stackLen at *; omega, lineWords_has (by unfold stackAt stackLen at *; omega) (h1 _ (units_mask Y hu.1 a b))⟩⟩
      have := h2 i hi
      unfold FrameFits at this
      split at this
      · trivial
      · exact this.elim
      · exact fun j hj => ⟨(this j hj).1, (this j hj).2.1, lineWords_has (by have := this j hj; unfold stackAt stackLen at *; omega) (this j hj).2.2⟩
    · exact .inl ⟨rfl, rfl⟩
  · exact .inl ⟨rfl, rfl⟩

/-! ## A run under a limit -/

/-- So far up the stack and the heap checked stores may go. -/
structure Limit where
  stack : Nat
  heap : Nat

/-- The address may be written by a checked store: outside of the stack and the heap all may. -/
def Limit.under (R : Limit) (x : Nat) : Prop :=
  (stackAt ≤ x → x < 0x300000000 → x < stackAt + R.stack) ∧ (0x300000000 ≤ x → x < 0x400000000 → x < 0x300000000 + R.heap)

instance (R : Limit) (x : Nat) : Decidable (R.under x) := by unfold Limit.under; infer_instance

/-- Where a store that is checked goes. A store through `r10` is not checked. -/
def checkedStore (s : VmState) : Insn → Option (UInt64 × MemWidth)
  | .stx w d _ off => if d = 10 then none else some (s.getReg d + offV off, w)
  | .stImm w d off _ => if d = 10 then none else some (s.getReg d + offV off, w)
  | _ => none

/-- The run would store past a limit here. -/
def stopsAt (Q : VerifiedProgram) (R : Limit) (s : VmState) : Bool :=
  match (Q.insns[s.pc]!).bind (checkedStore s) with
  | some (a, w) => !decide (∀ i, i < w.bytes.toNat → R.under (a.toNat + i))
  | none => false

def stepUnder (Q : VerifiedProgram) (sys : SyscallHandler) (R : Limit) (s : VmState) : StepOutcome := if stopsAt Q R s then .halt .accessViolation s else stepInsn Q sys s

/-- `runFuel`, but a checked store that goes past a limit ends the run before it is done. -/
def runUnder (Q : VerifiedProgram) (sys : SyscallHandler) (R : Limit) : Nat → VmState → StepOutcome
  | 0, s => .halt .outOfCompute s
  | n + 1, s => match stepUnder Q sys R s with
    | .halt c z => .halt c z
    | .cont s' => runUnder Q sys R n s'

/-- A run under a limit is a run without one, perhaps a shorter one; where it ends well it is the same. -/
theorem runUnder_run {Q : VerifiedProgram} {sys : SyscallHandler} {R : Limit} : ∀ {n : Nat} {q z : VmState} {e : ExitCode}, runUnder Q sys R n q = .halt e z →
    ∃ k e', k ≤ n ∧ runFuel Q sys k q = .halt e' z ∧ (e = .ok → e' = .ok)
  | 0, q, z, e, h => ⟨0, e, Nat.le_refl _, h, id⟩
  | n + 1, q, z, e, h => by
    unfold runUnder stepUnder at h
    by_cases hs : stopsAt Q R q = true
    · rw [ite_eq_left hs] at h; cases h; exact ⟨0, .outOfCompute, Nat.zero_le _, rfl, fun e => nomatch e⟩
    · rw [ite_eq_right hs] at h
      cases h1 : stepInsn Q sys q with
      | halt c y => rw [h1] at h; cases h; exact ⟨n + 1, e, Nat.le_refl _, by unfold runFuel; rw [h1], id⟩
      | cont s' =>
        rw [h1] at h
        obtain ⟨k, e', h2, h3, h4⟩ := runUnder_run (n := n) h
        exact ⟨k + 1, e', by omega, by unfold runFuel; rw [h1]; exact h3, h4⟩

/-- The addresses that the system calls of a run write, by what is said of them. -/
def callWrites (Q : VerifiedProgram) (sys : SyscallHandler) (R : Limit) (C : CallSpec) : Nat → VmState → Nat → Prop
  | 0, _, _ => False
  | n + 1, s, x => (∃ h, Q.insns[s.pc]! = some (.callSyscall h) ∧ InParts s.regs s.mem (C.writes h) x) ∨ match stepUnder Q sys R s with
    | .cont s' => callWrites Q sys R C n s' x
    | .halt .. => False

/-! ## System calls -/

/-- What a call writes does not depend on the memory. -/
def CallSpec.plain (C : CallSpec) : Prop := ∀ h ps, C.writes h = some ps → ps.all Part.plain = true

theorem plain_parts {C : CallSpec} (hC : C.plain) {h : UInt32} {r : Array UInt64} {m m' : GuestMem} {x : Nat} (hx : InParts r m (C.writes h) x) : InParts r m' (C.writes h) x := by
  cases hw : C.writes h with
  | none => trivial
  | some ps =>
    rw [hw] at hx
    obtain ⟨q, hq, hx⟩ := hx
    refine ⟨q, hq, ?_⟩
    have := List.all_eq_true.mp (hC h ps hw) q hq
    cases q with
    | slices r l | invoke r => cases this
    | place lo n => rw [has_place] at hx ⊢; exact hx
    | _ => exact hx

/-- The code's own words stay, and nothing else is hidden. -/
theorem cover_back {own : List (Nat × Nat)} {W : Nat → Prop} {q g : GuestMem} (h : MemRel W g (blankMem own q)) : MemRel W (coverMem own q g) q := by
  have lg : SameLay g q := h.lay.trans blank_lay
  refine ⟨cover_lay.trans lg, fun ix i hi hs => ?_⟩
  have ec := (cover_lay (own := own) (old := q) (new := g)).reg ix
  have eg := lg.reg ix
  have ig : i < (regionAt g ix).data.size := by rw [← ec.2.1]; exact hi
  have iq : i < (regionAt q ix).data.size := by rw [← eg.2.1]; exact ig
  rw [ec.1] at hs
  have fromb : (regionAt g ix).data.get! i = (regionAt (blankMem own q) ix).data.get! i := h.byte ix i ig hs
  by_cases hx : ix = .flat .stack
  · subst hx
    show (coverMem own q g).stack.data.get! i = q.stack.data.get! i
    rw [cover_byte ig]
    split
    · rfl
    · rename_i hn
      have e2 : g.stack.data.get! i = (blankMem own q).stack.data.get! i := fromb
      rw [e2, blank_byte iq, ite_eq_right hn]
  · rw [cover_other hx, fromb, blank_other hx]

section
variable {sys : SyscallHandler} {C : CallSpec} {Y : Lay}

/-- One call by itself: what it leaves of registers, frames and memory. -/
theorem call_alone (hS : Obeys sys C) {h : UInt32} {s : VmState} (hz : s.regs.size = 11) (hu : 0 ≤ s.cu.toInt) (hA : Apart s.mem) (hF : Fits s.mem) :
    (∀ g, sys h s = .cont g → g.regs.size = 11 ∧ g.regs[10]! = s.regs[10]! ∧ g.frames = s.frames ∧ MemRel (InParts s.regs s.mem (C.writes h)) g.mem s.mem) ∧
      ∀ c g, sys h s = .halt c g → MemRel (InParts s.regs s.mem (C.writes h)) g.mem s.mem := by
  refine ⟨fun g e => ?_, fun c g e => (hS.halts h s g c hz e).2⟩
  obtain ⟨p', e', h1, -, h3, -, -, h6, -, -, -, h10⟩ := hS.same h s s g (fun _ => False) hz hz (fun _ _ _ _ => rfl) rfl hu rfl rfl hA hF (.refl _ _) (fun _ hf => hf.elim) e
  rw [e] at e'; cases e'
  exact ⟨h1, h3 10 (by decide) (by decide), h6, h10⟩

theorem veiled_alone (hS : Obeys sys C) (hC : C.plain) {h : UInt32} {s : VmState} (hz : s.regs.size = 11) (hu : 0 ≤ s.cu.toInt) (hA : Apart s.mem) (hF : Fits s.mem) :
    (∀ g, veiled sys C Y h s = .cont g → g.regs.size = 11 ∧ g.regs[10]! = s.regs[10]! ∧ g.frames = s.frames ∧ MemRel (InParts s.regs s.mem (C.writes h)) g.mem s.mem) ∧
      ∀ c g, veiled sys C Y h s = .halt c g → MemRel (InParts s.regs s.mem (C.writes h)) g.mem s.mem := by
  unfold veiled
  split
  · obtain ⟨k1, k2⟩ := call_alone hS (h := h) (s := { s with mem := blankMem Y.own s.mem }) hz hu (hA.same blank_lay.symm) (hF.same blank_lay.symm)
    cases e : sys h { s with mem := blankMem Y.own s.mem } with
    | cont q =>
      obtain ⟨a1, a2, a3, a4⟩ := k1 q e
      refine ⟨fun g eg => ?_, fun _ _ eg => (nomatch eg)⟩
      cases eg
      exact ⟨a1, a2, a3, cover_back (a4.mono fun _ => plain_parts hC)⟩
    | halt c q =>
      refine ⟨fun _ eg => (nomatch eg), fun _ g eg => ?_⟩
      cases eg
      exact cover_back ((k2 c q e).mono fun _ => plain_parts hC)
  · exact call_alone hS hz hu hA hF

theorem metered_alone (hS : Obeys sys C) (hC : C.plain) {h : UInt32} {s : VmState} (hz : s.regs.size = 11) (hA : Apart s.mem) (hF : Fits s.mem) :
    (∀ g, metered (veiled sys C Y) Y.units h s = .cont g → g.regs.size = 11 ∧ g.regs[10]! = s.regs[10]! ∧ g.frames = s.frames ∧
      MemRel (fun x => InParts s.regs s.mem (C.writes h) x ∨ (Y.units.toNat ≤ x ∧ x < Y.units.toNat + 8)) g.mem s.mem) ∧
    ∀ c g, metered (veiled sys C Y) Y.units h s = .halt c g → MemRel (fun x => InParts s.regs s.mem (C.writes h) x ∨ (Y.units.toNat ≤ x ∧ x < Y.units.toNat + 8)) g.mem s.mem := by
  unfold metered
  cases s.mem.load .b8 Y.units with
  | none => exact ⟨fun _ e => (nomatch e), fun _ _ e => by cases e; exact .refl _ _⟩
  | some u =>
    dsimp only
    by_cases hu : 2 ^ 63 ≤ u.toNat
    · rw [ite_eq_left hu]; exact ⟨fun _ e => (nomatch e), fun _ _ e => by cases e; exact .refl _ _⟩
    rw [ite_eq_right hu]
    have hp : 0 ≤ u.toInt64.toInt := toInt64_nonneg (by omega)
    obtain ⟨k1, k2⟩ := veiled_alone (Y := Y) hS hC (h := h) (s := { s with cu := u.toInt64 }) hz hp hA hF
    cases e : veiled sys C Y h { s with cu := u.toInt64 } with
    | halt c q => exact ⟨fun _ e => (nomatch e), fun _ _ eg => by cases eg; exact (k2 c q e).mono fun _ => .inl⟩
    | cont q =>
      obtain ⟨a1, a2, a3, a4⟩ := k1 q e
      have a4 := a4.mono (T := fun x => InParts s.regs s.mem (C.writes h) x ∨ (Y.units.toNat ≤ x ∧ x < Y.units.toNat + 8)) fun _ => .inl
      dsimp only
      cases e2 : q.mem.store .b8 Y.units q.cu.toUInt64 with
      | none => exact ⟨fun _ e => (nomatch e), fun _ _ eg => by cases eg; exact a4⟩
      | some m =>
        refine ⟨fun _ eg => ?_, fun _ _ eg => (nomatch eg)⟩
        cases eg
        exact ⟨a1, a2, a3, a4.store_left e2 fun i hi => .inr ⟨by omega, by have : MemWidth.b8.bytes.toNat = 8 := rfl; omega⟩⟩

end

/-! ## A step, and a run -/

section
variable {Q : VerifiedProgram} {sys : SyscallHandler} {C : CallSpec} {Y : Lay} {R : Limit}

/-- What stays: `r10` and that there are no frames, if the lines are known, and that all regions are where they were. -/
structure Stays (good : Prop) (fp : UInt64) (m₀ : GuestMem) (s : VmState) : Prop where
  size : s.regs.size = 11
  fp : good → s.regs[10]! = fp ∧ s.frames = #[]
  lay : SameLay s.mem m₀

theorem set_size (a : Array UInt64) (i : Nat) (v : UInt64) : (a.set! i v).size = a.size := by simp

/-- One step: what it writes, and what stays. -/
theorem stepUnder_sound (hg : Q.cfg.enableStackFrameGaps = false) (hS : Obeys sys C) (hC : C.plain) {m₀ : GuestMem} (hA : Apart m₀) (hF : Fits m₀)
    (h1 : (dirtyOf Q Y).stack.toNat ≤ R.stack) (h2 : (dirtyOf Q Y).heap.toNat ≤ R.heap) {good : Prop}
    (hD : (¬ good ∧ (dirtyOf Q Y).stack = 0 - 1 ∧ (dirtyOf Q Y).heap = 0 - 1) ∨ (good ∧
      (∀ i, some i ∈ Q.insns.toList → match frameUse i with
        | .no => True | .other => False
        | .store off w => ∀ j, j < w.bytes.toNat → (dirtyOf Q Y).has ((Y.fp + offV off).toNat + j)) ∧
      ∀ x, Y.units.toNat ≤ x → x < Y.units.toNat + 8 → (dirtyOf Q Y).has x))
    {s : VmState} (hs : Stays good Y.fp m₀ s) :
    let W := fun x => R.under x ∨ (dirtyOf Q Y).has x ∨ ∃ h, Q.insns[s.pc]! = some (.callSyscall h) ∧ InParts s.regs s.mem (C.writes h) x
    (∀ g, stepUnder Q (metered (veiled sys C Y) Y.units) R s = .cont g → Stays good Y.fp m₀ g ∧ MemRel W g.mem s.mem) ∧
      ∀ c g, stepUnder Q (metered (veiled sys C Y) Y.units) R s = .halt c g → MemRel W g.mem s.mem := by
  intro W
  have all : ¬ good → ∀ x, R.under x := by
    intro hn x
    rcases hD with ⟨-, a, b⟩ | ⟨a, -⟩
    · rw [a] at h1; rw [b] at h2
      have : ((0 : UInt64) - 1).toNat = 2 ^ 64 - 1 := rfl
      unfold Limit.under
      omega
    · exact absurd a hn
  have same : ∀ {g : VmState}, g.mem = s.mem → MemRel W g.mem s.mem := fun e => by rw [e]; exact .refl _ _
  unfold stepUnder
  by_cases hstop : stopsAt Q R s = true
  · rw [ite_eq_left hstop]; exact ⟨fun _ e => (nomatch e), fun _ _ e => by cases e; exact .refl _ _⟩
  rw [ite_eq_right hstop]
  unfold stepInsn
  split
  · exact ⟨fun _ e => (nomatch e), fun _ _ e => by cases e; exact .refl _ _⟩
  split
  · exact ⟨fun _ e => (nomatch e), fun _ _ e => by cases e; exact .refl _ _⟩
  rename_i hpc
  cases hi : Q.insns[s.pc]! with
  | none => exact ⟨fun _ e => (nomatch e), fun _ _ e => by cases e; exact .refl _ _⟩
  | some i =>
    have hmem : some i ∈ Q.insns.toList := by
      by_cases hlt : s.pc < Q.insns.size
      · rw [getElem!_pos Q.insns s.pc hlt] at hi; rw [← hi]; simp
      · rw [getElem!_neg Q.insns s.pc hlt] at hi; cases hi
    have use : good → match frameUse i with
        | .no => True | .other => False
        | .store off w => ∀ j, j < w.bytes.toNat → (dirtyOf Q Y).has ((Y.fp + offV off).toNat + j) := by
      intro hy
      rcases hD with ⟨a, -⟩ | ⟨-, a, -⟩
      · exact absurd hy a
      · exact a i hmem
    -- a register is written that is not `r10`
    have wr : ∀ (d : Reg) (v : UInt64) (g : VmState), (good → d ≠ 10) → g.regs = (s.setReg d v).regs → g.frames = s.frames → g.mem = s.mem → Stays good Y.fp m₀ g ∧ MemRel W g.mem s.mem := by
      intro d v g hd er ef em
      refine ⟨⟨by rw [er]; exact (set_size _ _ _).trans hs.size, fun hy => ⟨?_, ef.trans (hs.fp hy).2⟩, by rw [em]; exact hs.lay⟩, same em⟩
      rw [er]
      have : d.toNat ≠ 10 := fun e => hd hy (UInt8.toNat_inj.mp e)
      exact (getElem_bang_set_bang_ne _ _ _ _ this).trans (hs.fp hy).1
    have still : ∀ (g : VmState), g.regs = s.regs → g.frames = s.frames → g.mem = s.mem → Stays good Y.fp m₀ g ∧ MemRel W g.mem s.mem := fun g er ef em =>
      ⟨⟨by rw [er]; exact hs.size, fun hy => by rw [er, ef]; exact hs.fp hy, by rw [em]; exact hs.lay⟩, same em⟩
    -- a store
    have st : ∀ (w : MemWidth) (d : Reg) (off : Int16) (v : UInt64) (m : GuestMem) (g : VmState), (good → d = 10 → ∀ j, j < w.bytes.toNat → (dirtyOf Q Y).has ((Y.fp + offV off).toNat + j)) →
        (d ≠ 10 → ∀ j, j < w.bytes.toNat → R.under ((s.getReg d + offV off).toNat + j)) →
        s.mem.storeWithCfg Q.cfg w (s.getReg d + offV off) v = some m → g.regs = s.regs → g.frames = s.frames → g.mem = m → Stays good Y.fp m₀ g ∧ MemRel W g.mem s.mem := by
      intro w d off v m g hd hu e er ef em
      have e : s.mem.store w (s.getReg d + offV off) v = some m := by
        unfold GuestMem.storeWithCfg at e; rw [hg] at e; exact e
      subst em
      refine ⟨⟨by rw [er]; exact hs.size, fun hy => by rw [er, ef]; exact hs.fp hy, (store_lay e).trans hs.lay⟩, (MemRel.refl W s.mem).store_left e fun j hj => ?_⟩
      by_cases hd' : d = 10
      · by_cases hy : good
        · subst hd'
          have : s.getReg 10 = Y.fp := (hs.fp hy).1
          rw [this]; exact .inr (.inl (hd hy rfl j hj))
        · exact .inl (all hy _)
      · exact .inl (hu hd' j hj)
    have limit : ∀ {a : UInt64} {w : MemWidth}, checkedStore s i = some (a, w) → ∀ j, j < w.bytes.toNat → R.under (a.toNat + j) := by
      intro a w e
      unfold stopsAt at hstop
      rw [hi, Option.bind_some, e] at hstop
      simpa using hstop
    clear hstop
    dsimp only
    cases i with
    | alu64Imm op d imm =>
      dsimp only; split
      · exact ⟨fun _ e => (nomatch e), fun _ _ e => by cases e; exact same rfl⟩
      · refine ⟨fun _ e => ?_, fun _ _ e => (nomatch e)⟩
        cases e; exact wr d _ _ (fun hy e => by have := use hy; rw [frameUse, ite_eq_left e] at this; exact this) rfl rfl rfl
    | alu64Reg op d r =>
      dsimp only; split
      · exact ⟨fun _ e => (nomatch e), fun _ _ e => by cases e; exact same rfl⟩
      · refine ⟨fun _ e => ?_, fun _ _ e => (nomatch e)⟩
        cases e; exact wr d _ _ (fun hy e => by have := use hy; rw [frameUse, ite_eq_left (.inl e)] at this; exact this) rfl rfl rfl
    | alu32Imm op d imm =>
      dsimp only; split
      · exact ⟨fun _ e => (nomatch e), fun _ _ e => by cases e; exact same rfl⟩
      · refine ⟨fun _ e => ?_, fun _ _ e => (nomatch e)⟩
        cases e; exact wr d _ _ (fun hy e => by have := use hy; rw [frameUse, ite_eq_left e] at this; exact this) rfl rfl rfl
    | alu32Reg op d r =>
      dsimp only; split
      · exact ⟨fun _ e => (nomatch e), fun _ _ e => by cases e; exact same rfl⟩
      · refine ⟨fun _ e => ?_, fun _ _ e => (nomatch e)⟩
        cases e; exact wr d _ _ (fun hy e => by have := use hy; rw [frameUse, ite_eq_left (.inl e)] at this; exact this) rfl rfl rfl
    | endian k d =>
      refine ⟨fun _ e => ?_, fun _ _ e => (nomatch e)⟩
      cases e; exact wr d _ _ (fun hy e => by have := use hy; rw [frameUse, ite_eq_left e] at this; exact this) rfl rfl rfl
    | lddw d v =>
      refine ⟨fun _ e => ?_, fun _ _ e => (nomatch e)⟩
      cases e; exact wr d _ _ (fun hy e => by have := use hy; rw [frameUse, ite_eq_left e] at this; exact this) rfl rfl rfl
    | ldx w d r off =>
      dsimp only; split
      · exact ⟨fun _ e => (nomatch e), fun _ _ e => by cases e; exact same rfl⟩
      · refine ⟨fun _ e => ?_, fun _ _ e => (nomatch e)⟩
        cases e; exact wr d _ _ (fun hy e => by have := use hy; rw [frameUse, ite_eq_left e] at this; exact this) rfl rfl rfl
    | stx w d r off =>
      dsimp only; split
      · exact ⟨fun _ e => (nomatch e), fun _ _ e => by cases e; exact same rfl⟩
      · rename_i m e1
        refine ⟨fun _ e => ?_, fun _ _ e => (nomatch e)⟩
        cases e
        refine st w d off _ m _ (fun hy hd => ?_) (fun hd => limit (by simp only [checkedStore, hd, ↓reduceIte])) e1 rfl rfl rfl
        have := use hy
        by_cases hr : r = 10
        · simp only [frameUse, hr, ↓reduceIte] at this
        · simpa only [frameUse, hr, hd, ↓reduceIte] using this
    | stImm w d off v =>
      dsimp only; split
      · exact ⟨fun _ e => (nomatch e), fun _ _ e => by cases e; exact same rfl⟩
      · rename_i m e1
        refine ⟨fun _ e => ?_, fun _ _ e => (nomatch e)⟩
        cases e
        refine st w d off _ m _ (fun hy hd => ?_) (fun hd => limit (by simp only [checkedStore, hd, ↓reduceIte])) e1 rfl rfl rfl
        have := use hy
        simpa only [frameUse, hd, ↓reduceIte] using this
    | ja off => exact ⟨fun _ e => by cases e; exact still _ rfl rfl rfl, fun _ _ e => (nomatch e)⟩
    | jcc64Imm c d off v => exact ⟨fun _ e => by cases e; exact still _ rfl rfl rfl, fun _ _ e => (nomatch e)⟩
    | jcc64Reg c d r off => exact ⟨fun _ e => by cases e; exact still _ rfl rfl rfl, fun _ _ e => (nomatch e)⟩
    | jcc32Imm c d off v => exact ⟨fun _ e => by cases e; exact still _ rfl rfl rfl, fun _ _ e => (nomatch e)⟩
    | jcc32Reg c d r off => exact ⟨fun _ e => by cases e; exact still _ rfl rfl rfl, fun _ _ e => (nomatch e)⟩
    | callImm t =>
      have hn : ¬ good := fun hy => use hy
      dsimp only; split
      · exact ⟨fun _ e => (nomatch e), fun _ _ e => by cases e; exact same rfl⟩
      split
      · exact ⟨fun _ e => (nomatch e), fun _ _ e => by cases e; exact same rfl⟩
      · refine ⟨fun _ e => ?_, fun _ _ e => (nomatch e)⟩
        cases e; exact ⟨⟨(set_size _ _ _).trans hs.size, fun hy => absurd hy hn, hs.lay⟩, same rfl⟩
    | callReg r =>
      have hn : ¬ good := fun hy => use hy
      dsimp only; split
      · exact ⟨fun _ e => (nomatch e), fun _ _ e => by cases e; exact same rfl⟩
      split
      · exact ⟨fun _ e => (nomatch e), fun _ _ e => by cases e; exact same rfl⟩
      split
      · exact ⟨fun _ e => (nomatch e), fun _ _ e => by cases e; exact same rfl⟩
      · refine ⟨fun _ e => ?_, fun _ _ e => (nomatch e)⟩
        cases e; exact ⟨⟨(set_size _ _ _).trans hs.size, fun hy => absurd hy hn, hs.lay⟩, same rfl⟩
    | exit =>
      dsimp only; split
      · rename_i hf
        have hn : ¬ good := fun hy => by rw [(hs.fp hy).2] at hf; exact absurd hf (by decide)
        refine ⟨fun _ e => ?_, fun _ _ e => (nomatch e)⟩
        cases e
        refine ⟨⟨?_, fun hy => absurd hy hn, hs.lay⟩, same rfl⟩
        simp only [VmState.setReg, set_size]; exact hs.size
      · exact ⟨fun _ e => (nomatch e), fun _ _ e => by cases e; exact same rfl⟩
    | callSyscall h =>
      have units : ∀ x, Y.units.toNat ≤ x ∧ x < Y.units.toNat + 8 → W x := by
        intro x hx
        by_cases hy : good
        · rcases hD with ⟨a, -⟩ | ⟨-, -, a⟩
          · exact absurd hy a
          · exact .inr (.inl (a x hx.1 hx.2))
        · exact .inl (all hy _)
      have hW : ∀ x, (InParts s.regs s.mem (C.writes h) x ∨ (Y.units.toNat ≤ x ∧ x < Y.units.toNat + 8)) → W x := fun x hx => hx.elim (fun hx => .inr (.inr ⟨h, hi, hx⟩)) (units x)
      dsimp only
      generalize hs' : ({ s with cu := s.cu - 1, pc := s.pc + (Insn.callSyscall h).slots } : VmState) = s'
      obtain ⟨k1, k2⟩ := metered_alone (Y := Y) hS hC (h := h) (s := s') (by subst hs'; exact hs.size) (by subst hs'; exact hA.same hs.lay.symm) (by subst hs'; exact hF.same hs.lay.symm)
      have e1 : s'.regs = s.regs := by subst hs'; rfl
      have e2 : s'.mem = s.mem := by subst hs'; rfl
      have e3 : s'.frames = s.frames := by subst hs'; rfl
      rw [e1, e2] at k1 k2
      rw [e3] at k1
      cases e : metered (veiled sys C Y) Y.units h s' with
      | cont g =>
        obtain ⟨a1, a2, a3, a4⟩ := k1 g e
        refine ⟨fun _ eg => ?_, fun _ _ eg => (nomatch eg)⟩
        cases eg
        exact ⟨⟨a1, fun hy => ⟨a2.trans (hs.fp hy).1, a3.trans (hs.fp hy).2⟩, a4.lay.trans hs.lay⟩, a4.mono hW⟩
      | halt c g =>
        refine ⟨fun _ eg => (nomatch eg), fun _ _ eg => ?_⟩
        cases eg
        exact (k2 c g e).mono hW

/-- **What the code can have written.** `R`: any limits that are not below what `dirtyOf` starts with. -/
theorem dirty_sound (hg : Q.cfg.enableStackFrameGaps = false) (hS : Obeys sys C) (hC : C.plain) (h1 : (dirtyOf Q Y).stack.toNat ≤ R.stack) (h2 : (dirtyOf Q Y).heap.toNat ≤ R.heap)
    {q : VmState} (hA : Apart q.mem) (hF : Fits q.mem) (hz : q.regs.size = 11) (hfp : q.regs[10]! = Y.fp) (hfr : q.frames = #[]) {n : Nat} {e : ExitCode} {z : VmState}
    (hrun : runUnder Q (metered (veiled sys C Y) Y.units) R n q = .halt e z) :
    MemRel (fun x => R.under x ∨ (dirtyOf Q Y).has x ∨ callWrites Q (metered (veiled sys C Y) Y.units) R C n q x) z.mem q.mem := by
  obtain ⟨good, hD⟩ : ∃ good : Prop, (¬ good ∧ (dirtyOf Q Y).stack = 0 - 1 ∧ (dirtyOf Q Y).heap = 0 - 1) ∨ (good ∧
      (∀ i, some i ∈ Q.insns.toList → match frameUse i with
        | .no => True | .other => False
        | .store off w => ∀ j, j < w.bytes.toNat → (dirtyOf Q Y).has ((Y.fp + offV off).toNat + j)) ∧
      ∀ x, Y.units.toNat ≤ x → x < Y.units.toNat + 8 → (dirtyOf Q Y).has x) := by
    rcases dirtyOf_sound Q Y with h | h
    · exact ⟨False, .inl ⟨id, h⟩⟩
    · exact ⟨True, .inr ⟨trivial, h⟩⟩
  have go : ∀ (n : Nat) (s : VmState), Stays good Y.fp q.mem s → runUnder Q (metered (veiled sys C Y) Y.units) R n s = .halt e z →
      MemRel (fun x => R.under x ∨ (dirtyOf Q Y).has x ∨ callWrites Q (metered (veiled sys C Y) Y.units) R C n s x) z.mem s.mem := by
    intro n
    induction n with
    | zero => intro s _ h; cases h; exact .refl _ _
    | succ n ih =>
      intro s hs h
      obtain ⟨k1, k2⟩ := stepUnder_sound hg hS hC hA hF h1 h2 hD hs
      unfold runUnder at h
      cases e1 : stepUnder Q (metered (veiled sys C Y) Y.units) R s with
      | halt c y =>
        rw [e1] at h; cases h
        exact (k2 _ _ e1).mono fun x hx => hx.elim .inl fun hx => .inr (hx.elim .inl fun hx => .inr (by unfold callWrites; exact .inl hx))
      | cont s' =>
        rw [e1] at h
        obtain ⟨a, b⟩ := k1 s' e1
        refine ((ih s' a h).mono fun x hx => ?_).trans (b.mono fun x hx => ?_)
        · exact hx.elim .inl fun hx => .inr (hx.elim .inl fun hx => .inr (by unfold callWrites; rw [e1]; exact .inr hx))
        · exact hx.elim .inl fun hx => .inr (hx.elim .inl fun hx => .inr (by unfold callWrites; exact .inl hx))
  exact go n q ⟨hz, fun _ => ⟨hfp, hfr⟩, .refl _⟩ hrun

end
end Trjitt.Decompile.Kind

#trjitt_verify_axioms Trjitt.Decompile.Kind.dirty_sound
#trjitt_verify_axioms Trjitt.Decompile.Kind.runUnder_run
