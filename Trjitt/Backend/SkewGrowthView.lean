-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Backend.RegionTableGrow
import Trjitt.RunReads

/-!
# A store opens reserved account data

A short account and the same account with a zero suffix run the same instructions up to
the first store into the suffix, provided no earlier load uses it. At that store the host
opens the whole available reserve and retries with the original meter. The two memories
are then identical. The outcome tags whether the reserve was opened, so an unused reserve
does not become part of the returned account.

The amount is the available room after account and transaction limits. A syscall can
inspect the length without executing an ldx, so its compatibility is a separate premise.
-/

namespace Trjitt.Backend.SkewGrowthView
open Sbpf Analysis RunReads Ir.SlotSpec X64HostOracle

structure Reserve where
  index : Nat
  room : Nat

def zeros (n : Nat) : ByteArray := ⟨Array.replicate n 0⟩

def pad (r : Reserve) (m : GuestMem) : GuestMem :=
  let g := m.extRegions[r.index]!
  { m with extRegions := m.extRegions.setIfInBounds r.index {g with data := g.data ++ zeros r.room} }

def expand (r : Reserve) (s : VmState) := withMem s (pad r s.mem)

variable {r : Reserve} {m : GuestMem} {cfg : AgaveConfig} {w : MemWidth} {a : UInt64}

theorem pad_grow (r : Reserve) (m : GuestMem) :
    pad r m = m.growExt r.index ((m.extRegions[r.index]!).data.size + r.room) (zeros r.room) := by
  have e : ∀ d : ByteArray, d.extract 0 (d.size + r.room) = d := by
    intro d
    apply ByteArray.ext
    rw [ByteArray.data_extract]
    apply Array.ext
    · rw [Array.size_extract]; change min (d.data.size + r.room) _ - 0 = _; omega
    · intros; simp
  simp only [pad, GuestMem.growExt, e]

@[simp] theorem pad_size (r : Reserve) (m : GuestMem) :
    (pad r m).extRegions.size = m.extRegions.size := Array.size_setIfInBounds

theorem pad_at (r : Reserve) (m : GuestMem) (i : Nat) :
    (pad r m).extRegions[i]! =
      if r.index = i ∧ i < m.extRegions.size then
        {m.extRegions[i]! with data := (m.extRegions[i]!).data ++ zeros r.room}
      else m.extRegions[i]! := by
  unfold pad
  dsimp only
  rw [getElem!_put]
  by_cases e : r.index = i
  · subst i; rfl
  · simp [e]

/-- Whether the *end* of a successful lookup falls in the reserve. Includes straddling accesses. -/
def tailAccess (r : Reserve) (cfg : AgaveConfig) (m : GuestMem) (w : MemWidth) (a : UInt64) : Bool :=
  match spotOf cfg m w.bytes a with
  | some (.ext i o) => i == r.index && decide ((m.extRegions[i]!).data.size - r.room < o + w.bytes.toNat)
  | _ => false

private theorem same_offset {i : Nat} (hi : i < m.extRegions.size)
    (ok : ∀ o, (m.extRegions[i]!).offsetOf a w.bytes = none →
      ((pad r m).extRegions[i]!).offsetOf a w.bytes = some o →
      i = r.index → o + w.bytes.toNat ≤ (m.extRegions[i]!).data.size) :
    ((pad r m).extRegions[i]!).offsetOf a w.bytes = (m.extRegions[i]!).offsetOf a w.bytes := by
  rw [pad_at] at ok ⊢
  by_cases h : r.index = i ∧ i < m.extRegions.size
  ·   simp only [ite_eq_left h, MemRegion.offsetOf, ByteArray.size_append] at ok ⊢
      split
      · split
        · split
          · rfl
          · next h1 h2 h3 => exact absurd (ok _ (by rw [ite_eq_left h1, ite_eq_right h3])
              (by rw [ite_eq_left h1, ite_eq_left h2]) h.1.symm) h3
        · split <;> first | rfl | omega
      · rfl
  · rw [ite_eq_right h]

private theorem lookup (r : Reserve) (m : GuestMem) (a : UInt64) (w : MemWidth) (j : Nat)
    (ok : ∀ o, findExtRegionIdxGo (pad r m).extRegions a w.bytes j = some (r.index, o) →
      o + w.bytes.toNat ≤ (m.extRegions[r.index]!).data.size) :
    findExtRegionIdxGo (pad r m).extRegions a w.bytes j = findExtRegionIdxGo m.extRegions a w.bytes j := by
  by_cases hj : j < m.extRegions.size
  · rw [findExtRegionIdxGo, dite_eq_left (show j < (pad r m).extRegions.size by simpa using hj),
        ← getElem!_pos] at ok ⊢
    conv => rhs; rw [findExtRegionIdxGo, dite_eq_left hj, ← getElem!_pos m.extRegions]
    have e : ((pad r m).extRegions[j]!).offsetOf a w.bytes = (m.extRegions[j]!).offsetOf a w.bytes := by
      refine same_offset hj ?_
      intro o _ h eq
      rw [h] at ok
      subst j
      exact ok o rfl
    rw [e] at ok ⊢
    cases h : (m.extRegions[j]!).offsetOf a w.bytes with
    | some o => rfl
    | none => rw [h] at ok; exact lookup r m a w (j+1) ok
  · rw [findExtRegionIdxGo, dite_eq_right (show ¬ j < (pad r m).extRegions.size by simpa using hj),
        findExtRegionIdxGo, dite_eq_right hj]
termination_by m.extRegions.size - j

theorem safeSpot (ok : tailAccess r cfg (pad r m) w a = false) :
    spotOf cfg (pad r m) w.bytes a = spotOf cfg m w.bytes a ∧
      ∀ o, spotOf cfg m w.bytes a = some (.ext r.index o) →
        o + w.bytes.toNat ≤ (m.extRegions[r.index]!).data.size := by
  have bound : ∀ o, spotOf cfg (pad r m) w.bytes a = some (.ext r.index o) →
      o + w.bytes.toNat ≤ (m.extRegions[r.index]!).data.size := by
    intro o h
    have hi := spotOf_ext h
    rw [pad_size] at hi
    unfold tailAccess at ok
    simp only [h, pad_at] at ok
    have hz : (zeros r.room).size = r.room := Array.size_replicate
    simp [hi, hz] at ok
    simpa only [getElem!_pos m.extRegions r.index hi] using ok
  suffices e : spotOf cfg (pad r m) w.bytes a = spotOf cfg m w.bytes a from
    ⟨e, fun o h => bound o (e.trans h)⟩
  have rest : ∀ (b : ∀ o, restOf (pad r m) w.bytes a = some (.ext r.index o) →
      o + w.bytes.toNat ≤ (m.extRegions[r.index]!).data.size),
      restOf (pad r m) w.bytes a = restOf m w.bytes a := by
    intro b
    unfold restOf at b ⊢
    simp only [show (pad r m).input = m.input from rfl, show (pad r m).heap = m.heap from rfl,
      show (pad r m).rodata = m.rodata from rfl] at b ⊢
    cases ei : m.input.offsetOf a w.bytes <;> try rfl
    cases eh : m.heap.offsetOf a w.bytes <;> try rfl
    cases er : m.rodata.offsetOf a w.bytes <;> try rfl
    simp only [ei, eh, er] at b
    unfold findExtRegionIdx at b ⊢
    rw [lookup r m a w 0 fun o h => b o (by rw [h]; rfl)]
  unfold spotOf at bound ⊢
  simp only [show (pad r m).stack = m.stack from rfl] at bound ⊢
  split
  · next h => cases e : m.stack.offsetOf a w.bytes <;> first | rfl | exact rest (by simpa only [h, e, ↓reduceIte] using bound)
  · next h =>
    cases e : m.stack.offsetOfGapped cfg.stackFrameSize a w.bytes <;> try rfl
    rw [ite_eq_right h, e] at bound
    dsimp only at bound ⊢
    by_cases ng : m.stack.isStackGapFault cfg a w.bytes = true
    · rw [ite_eq_left ng, ite_eq_left ng]
    · rw [ite_eq_right ng, ite_eq_right ng]
      rw [ite_eq_right ng] at bound
      exact rest bound

theorem load_safe (ok : tailAccess r cfg (pad r m) w a = false) :
    (pad r m).loadWithCfg cfg w a = m.loadWithCfg cfg w a := by
  obtain ⟨spot, bound⟩ := safeSpot ok
  rw [load_eq, load_eq, spot]
  cases e : spotOf cfg m w.bytes a with
  | none => rfl
  | some q =>
    refine congrArg some (read_same ?_)
    rintro _ ⟨k, hk, rfl⟩
    cases q with
    | flat rid o => cases rid <;> rfl
    | ext i o =>
      change (pad r m).extRegions[i]!.data.get! (o+k) = _
      rw [pad_at]
      split
      · next h =>
          have hb := bound o (by rw [h.1]; exact e)
          rw [h.1] at hb
          have lt : o+k < (m.extRegions[i]!).data.size := by omega
          change (_ ++ _ : ByteArray).data[o+k]! = (m.extRegions[i]!).data.data[o+k]!
          rw [ByteArray.data_append, getElem!_pos _ (o+k) (by rw [Array.size_append]; exact Nat.lt_add_right _ lt),
            getElem!_pos _ (o+k) lt, Array.getElem_append_left lt]
      · rfl

private theorem set_append (d z : ByteArray) (i : Nat) (x : UInt8) (h : i < d.size) :
    (d ++ z).set! i x = d.set! i x ++ z := by
  apply ByteArray.ext
  change (d ++ z).data.set! i x = _
  rw [ByteArray.data_append, ByteArray.data_append]
  change (d.data ++ z.data).set! i x = d.data.set! i x ++ z.data
  change i < d.data.size at h
  apply Array.ext
  · simp
  intro j h1 h2
  have hsize : j < d.data.size + z.data.size := by simpa using h1
  simp only [Array.set!_eq_setIfInBounds]
  rw [Array.getElem_setIfInBounds (by rw [Array.size_append]; omega)]
  by_cases hj : j < d.data.size
  · rw [Array.getElem_append_left hj, Array.getElem_append_left (by simpa using hj),
        Array.getElem_setIfInBounds hj]
  · rw [ite_eq_right (by omega), Array.getElem_append_right (by omega),
        Array.getElem_append_right (by simpa using Nat.le_of_not_lt hj)]
    simp

private theorem write_append (d z : ByteArray) (o : Nat) (w : MemWidth) (v : UInt64)
    (h : o + w.bytes.toNat ≤ d.size) :
    writeBytesLE (d ++ z) o w v = writeBytesLE d o w v ++ z := by
  cases w <;> simp only [MemWidth.bytes, UInt64.reduceToNat] at h <;> simp only [writeBytesLE] <;>
    repeat rw [set_append _ _ _ _ (by (try simp only [ByteArray.size_set!]); omega)]

private theorem put_ext (r : Reserve) (m : GuestMem) (w : MemWidth) (v : UInt64) (i o : Nat)
    (hi : i < m.extRegions.size) (hb : i = r.index → o + w.bytes.toNat ≤ (m.extRegions[i]!).data.size) :
    setAt (pad r m) (.ext i o) (writeBytesLE (pad r m).extRegions[i]!.data o w v) =
      pad r (setAt m (.ext i o) (writeBytesLE m.extRegions[i]!.data o w v)) := by
  suffices eq : (setAt (pad r m) (.ext i o) (writeBytesLE (pad r m).extRegions[i]!.data o w v)).extRegions =
      (pad r (setAt m (.ext i o) (writeBytesLE m.extRegions[i]!.data o w v))).extRegions from
    congrArg (fun a => {m with extRegions := a}) eq
  apply Array.ext
  · simp [setAt, Array.set!_eq_setIfInBounds]
  intro j h1 h2
  rw [← getElem!_pos _ j h1, ← getElem!_pos _ j h2, pad_at]
  simp only [setAt, pad_at, Array.set!_eq_setIfInBounds, Array.size_setIfInBounds, getElem!_put, pad_size]
  by_cases e : j = i
  · subst j
    by_cases f : i = r.index
    · simp only [← f, hi, and_self, ↓reduceIte, write_append _ _ _ _ _ (hb f)]
    · simp [Ne.symm f, hi]
  · simp [Ne.symm e]

theorem store_safe (v : UInt64) (ok : tailAccess r cfg (pad r m) w a = false) :
    (pad r m).storeWithCfg cfg w a v = (m.storeWithCfg cfg w a v).map (pad r) := by
  obtain ⟨spot, bound⟩ := safeSpot ok
  rw [store_eq, store_eq, spot]
  cases e : spotOf cfg m w.bytes a with
  | none => rfl
  | some q =>
    simp only [Option.bind_some, putAt_set]
    cases q with
    | flat rid o =>
      have h : regionAt (pad r m) (.flat rid o) = regionAt m (.flat rid o) := by cases rid <;> rfl
      rw [h]
      by_cases c : ((Spot.flat rid o).isRodata || !(regionAt m (.flat rid o)).writable) = true
      · rw [ite_eq_left c, ite_eq_left c]; rfl
      · rw [ite_eq_right c, ite_eq_right c]; cases rid <;> rfl
    | ext i o =>
      have hw : (pad r m).extRegions[i]!.writable = m.extRegions[i]!.writable := by rw [pad_at]; split <;> rfl
      simp only [regionAt, Spot.off, hw]
      have liftMap (b : Bool) (x : GuestMem) :
          (if b then (none : Option GuestMem) else some (pad r x)) =
            Option.map (pad r) (if b then none else some x) := by cases b <;> rfl
      rw [put_ext r m w v i o (spotOf_ext e) fun h => by subst i; exact bound o e]
      exact liftMap _ _

/-- The only host premise for calls before growth. A handler which discloses
the short length, for example, needs a separate simulation. -/
def Respects (r : Reserve) (sys : SyscallHandler) : Prop :=
  ∀ h s, sys h (expand r s) = mapVm (expand r) (sys h s)

theorem default_respects (r : Reserve) : Respects r defaultSyscallHandler := fun _ _ => rfl

/-- Distinguish a load from a store, including the CU and PC guards. -/
inductive Touch where
  | quiet | read | write
  deriving DecidableEq

def touch (r : Reserve) (p : VerifiedProgram) (s : VmState) : Touch :=
  if s.cu ≤ 0 then .quiet else if s.pc ≥ p.numSlots then .quiet else
  match p.insns[s.pc]! with
  | some (.ldx w _ src off) =>
    if tailAccess r p.cfg s.mem w (s.getReg src + sextOff off) then .read else .quiet
  | some (.stx w dst _ off) | some (.stImm w dst off _) =>
    if tailAccess r p.cfg s.mem w (s.getReg dst + sextOff off) then .write else .quiet
  | _ => .quiet

variable {p : VerifiedProgram} {sys : SyscallHandler} {s : VmState}

private theorem store_step (v : UInt64) (ok : tailAccess r p.cfg (pad r s.mem) w a = false) :
    storeOutcome p (expand r s) w a v = mapVm (expand r) (storeOutcome p s w a v) := by
  unfold storeOutcome
  rw [show (expand r s).mem = pad r s.mem from rfl, store_safe v ok]
  cases s.mem.storeWithCfg p.cfg w a v <;> rfl

private theorem readFalse {b : Bool} (e : (if b then Touch.read else .quiet) = .quiet) : b = false := by
  cases b <;> simp_all
private theorem writeFalse {b : Bool} (e : (if b then Touch.write else .quiet) = .quiet) : b = false := by
  cases b <;> simp_all

/-- A handler only owes a commuting square for the call actually made. -/
def CallOk (r : Reserve) (p : VerifiedProgram) (sys : SyscallHandler) (s : VmState) : Prop :=
  ∀ h, ¬ s.cu ≤ 0 → ¬ s.pc ≥ p.numSlots → p.insns[s.pc]! = some (.callSyscall h) →
    sys h (expand r (atCall s)) = mapVm (expand r) (sys h (atCall s))

set_option maxHeartbeats 800000 in
theorem step_quiet (hs : CallOk r p sys s) (hq : touch r p (expand r s) = .quiet) :
    stepInsn p sys (expand r s) = mapVm (expand r) (stepInsn p sys s) := by
  by_cases hc : s.cu ≤ 0
  · rw [stepInsn, ite_eq_left (show (expand r s).cu ≤ 0 from hc), stepInsn, ite_eq_left hc]; rfl
  by_cases hp : s.pc ≥ p.numSlots
  · simp only [stepInsn, expand, withMem, hc, hp, ↓reduceIte]; rfl
  have hc' : ¬ (expand r s).cu ≤ 0 := hc
  have hp' : ¬ (expand r s).pc ≥ p.numSlots := hp
  cases e : p.insns[s.pc]! with
  | none => simp only [stepInsn, expand, withMem, hc, hp, e, ↓reduceIte]; rfl
  | some ins =>
    have e' : p.insns[(expand r s).pc]! = some ins := e
    simp only [touch, hc', hp', e', ↓reduceIte] at hq
    cases hm : memFree ins with
    | true =>
      have h := step_memFree p sys sys s s.mem ins hc hp e hm
      have t := step_memFree p sys sys s (pad r s.mem) ins hc hp e hm
      change stepInsn p sys s = _ at h
      refine t.trans ?_
      conv => rhs; rw [h]
      cases stepInsn p sys s <;> rfl
    | false =>
      cases ins with
      | ldx w dst src off =>
        have ok : tailAccess r p.cfg (pad r s.mem) w (s.getReg src + sextOff off) = false :=
          readFalse (b := tailAccess r p.cfg (pad r s.mem) w (s.getReg src + sextOff off)) hq
        rw [stepInsn_ldx p sys s _ _ _ _ hc hp e, stepInsn_ldx p sys _ _ _ _ _ hc' hp' e']
        have el := load_safe ok
        simp only [VmState.getReg] at el
        simp only [expand, withMem, VmState.getReg, el]
        cases s.mem.loadWithCfg p.cfg w (s.regs[src.toNat]! + sextOff off) <;> rfl
      | stx w dst src off =>
        rw [stepInsn_stx p sys s _ _ _ _ hc hp e, stepInsn_stx p sys _ _ _ _ _ hc' hp' e']
        exact store_step _ (writeFalse (b := tailAccess r p.cfg (pad r s.mem) w (s.getReg dst + sextOff off)) hq)
      | stImm w dst off imm =>
        rw [stepInsn_stImm p sys s _ _ _ _ hc hp e, stepInsn_stImm p sys _ _ _ _ _ hc' hp' e']
        exact store_step _ (writeFalse (b := tailAccess r p.cfg (pad r s.mem) w (s.getReg dst + sextOff off)) hq)
      | callSyscall h =>
        have c := hs h hc hp e
        simp only [stepInsn, hc, hp, e, hc', hp', e', ↓reduceIte, Insn.slots]
        change (match sys h (expand r (atCall s)) with
          | .cont t => StepOutcome.cont t
          | .halt k t => .halt k {t with pc := s.pc}) =
          mapVm _ (match sys h (atCall s) with
          | .cont t => StepOutcome.cont t
          | .halt k t => .halt k {t with pc := s.pc})
        rw [c]
        cases sys h (atCall s) <;> rfl
      | _ => cases hm

/-- A property of the padded execution alone. Check every load through the
first store to the reserve. The account must allow this store. -/
def Safe (r : Reserve) (p : VerifiedProgram) (sys : SyscallHandler) : Nat → VmState → Prop
  | 0, _ => True
  | n+1, t =>
    match touch r p t with
    | .read => False
    | .write => t.mem.extRegions[r.index]!.writable = true
    | .quiet => match stepInsn p sys t with
      | .halt _ _ => True
      | .cont t' => Safe r p sys n t'

/-- The host executes on the short memory. Only the store guard consults
the reserved extent. On a hit it zero-extends the account and executes the
same instruction, charging neither extra fuel nor a second compute unit. -/
def runGrow (r : Reserve) (p : VerifiedProgram) (sys : SyscallHandler) : Nat → VmState → Bool × StepOutcome
  | 0, t => (false, .halt .outOfCompute t)
  | n+1, t =>
    let full := expand r t
    if touch r p full = .write ∧ full.mem.extRegions[r.index]!.writable = true then
      (true, runFuel p sys (n+1) full)
    else match stepInsn p sys t with
      | .halt c t' => (false, .halt c t')
      | .cont t' => runGrow r p sys n t'

/-- Compare final memories at the reserved length. All non-memory fields
(including the entire fault record) and the exit code agree literally. -/
def observe (r : Reserve) : Bool × StepOutcome → StepOutcome
  | (true, result) => result
  | (false, result) => mapVm (expand r) result

/-- Compatibility only up to the first growth, on the short execution.
A program with no calls in this prefix needs no information about sys. -/
def Calls (r : Reserve) (p : VerifiedProgram) (sys : SyscallHandler) : Nat → VmState → Prop
  | 0, _ => True
  | n+1, t => touch r p (expand r t) = .quiet →
    CallOk r p sys t ∧ match stepInsn p sys t with
    | .halt _ _ => True
    | .cont u => Calls r p sys n u

theorem Respects.calls (hs : Respects r sys) (fuel : Nat) : Calls r p sys fuel s := by
  induction fuel generalizing s with
  | zero => trivial
  | succ n ih =>
    rw [Calls]
    refine fun _ => ⟨fun h _ _ _ => hs h _, ?_⟩
    cases stepInsn p sys s with
    | halt _ _ => trivial
    | cont t => exact ih

theorem run_agrees_at (fuel : Nat) (calls : Calls r p sys fuel s)
    (safe : Safe r p sys fuel (expand r s)) :
    observe r (runGrow r p sys fuel s) = runFuel p sys fuel (expand r s) := by
  induction fuel generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [Safe] at safe
    rw [runGrow]
    dsimp only
    cases h : touch r p (expand r s) with
    | read => rw [h] at safe; exact False.elim safe
    | write =>
      rw [h] at safe
      rw [ite_eq_left ⟨rfl, safe⟩]; rfl
    | quiet =>
      rw [h] at safe
      rw [Calls] at calls
      obtain ⟨hs, tail⟩ := calls h
      simp only [reduceCtorEq, false_and, ↓reduceIte, runFuel, step_quiet hs h] at safe ⊢
      cases e : stepInsn p sys s with
      | halt c t => rfl
      | cont t => rw [e] at safe tail; exact ih tail safe

theorem run_agrees (hs : Respects r sys) (fuel : Nat)
    (safe : Safe r p sys fuel (expand r s)) :
    observe r (runGrow r p sys fuel s) = runFuel p sys fuel (expand r s) :=
  run_agrees_at fuel (hs.calls fuel) safe

/-- The 10 KiB case, with `m` the actual, short account. -/
theorem growth_10240 (i : Nat) (fuel : Nat)
    (hs : Respects ⟨i, maxPermittedDataIncrease⟩ sys)
    (safe : Safe ⟨i, maxPermittedDataIncrease⟩ p sys fuel
      (withMem s (s.mem.growExt i (s.mem.extRegions[i]!.data.size + 10240) (zeros 10240)))) :
    observe ⟨i, maxPermittedDataIncrease⟩ (runGrow ⟨i, maxPermittedDataIncrease⟩ p sys fuel s) =
    runFuel p sys fuel (withMem s (s.mem.growExt i (s.mem.extRegions[i]!.data.size + 10240) (zeros 10240))) := by
  have eq : expand ⟨i, maxPermittedDataIncrease⟩ s =
      withMem s (s.mem.growExt i (s.mem.extRegions[i]!.data.size + 10240) (zeros 10240)) := by
    unfold expand
    rw [pad_grow]; rfl
  rw [← eq] at safe ⊢
  exact run_agrees hs fuel safe

theorem checked_growth {S : Shape} {L : HostLayout} {i : Nat}
    (shape : S.Of m) (table : tableB S L = true)
    (space : canGrowExtB S L i (m.extRegions[i]!.data.size + maxPermittedDataIncrease) = true) :
    let r : Reserve := ⟨i, maxPermittedDataIncrease⟩
    let n := m.extRegions[i]!.data.size + maxPermittedDataIncrease
    (TableOk (L.growExt S i n) (pad r m) ∧ Regions (pad r m)) ∧ GrowFrame m (pad r m) i n := by
  dsimp only
  rw [pad_grow]
  apply canGrowExtB_layout_valid shape table space
  exact (show (zeros maxPermittedDataIncrease).size = maxPermittedDataIncrease from
    Array.size_replicate).trans (Nat.add_sub_cancel_left _ _).symm

#trjitt_verify_axioms run_agrees_at
#trjitt_verify_axioms growth_10240
#trjitt_verify_axioms checked_growth

end Trjitt.Backend.SkewGrowthView
