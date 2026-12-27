-- SPDX-License-Identifier: Apache-2.0
import Trjitt.AxiomGate
import Trjitt.Ir.SlotSpecFast
import Trjitt.Decompile.FissionTree
import Trjitt.Decompile.PoolFissionSlice
import Trjitt.CpiSem
import Trjitt.SolanaMemorySyscalls

/-!
# One prefix, a tree of residuals, and the program for the rest

`SlotSpecFast` runs a program up to the first branch on a byte that varies from call to call. Here the rest of the run is a
tree: `FissionCert.Tree`, evaluated by `runTree` on the bytes of the input and of every direct-mapped region. A leaf is a path
to the exit; a side nobody recorded is a `miss`, and then the call goes on in `pruneResumeBase P resumePc`, from the state
behind the prefix. So a miss loses the tree's comparisons and nothing of the prefix.

* `flat`: input and `extRegions` as one memory, a region at its distance from the input's address (`Sym.Ctx.extBase`).
* `ctxOf`: the symbolic executor's context in which every byte that the environment fixes is known. What the prefix decides
  folds away in it, so the conditions of a path are the branches behind the prefix (`Leaf`).
* `chkTree`: a leaf is reached only where the conditions of its path hold.
* `HybridPlan.check`, `HybridPlan.exec`, `hybridSemisym_exec_sound`: the plan, its run, and that the run is the program's.
* `HybridPlan.run`, `hybridSemisym_run_sound`: the same with the environment tested at run time, for every call.
* `hybridSemisym_batch_fission_sound`: a batch through `closure_fission_batch_sound`.

`certifyFissionTree` speaks of whole transactions and their accounts; a leaf here speaks of one program's `VmState`, with
stack, heap and units, because the other side of the branch goes on in the program. The two share the tree and `runTree`.

A path may use the four memory system calls. One that logs, invokes or derives an address has no leaf: `VmState` does not
hold the log, so what such a path writes there could not be stated, and the program does it.
-/

namespace Trjitt.Decompile.SlotSpecFission
open Sbpf SvmSyscalls Trjitt.Ir
open Trjitt.Ir.SlotSpec Trjitt.Ir.SlotSpecialize Trjitt.Ir.SlotSpecFast
open Trjitt.Decompile.FissionCert (FissionOp BinOp UnOp FissionTape Tree TSt Prog runTree tstep readM bit)
open Trjitt.Decompile.PoolFission.Slice (memKeys lookup_mem run_sound_le condCheck condCheck_holds)

/-! ## 1. The input and the direct-mapped regions as one memory -/

/-- Where region `i` starts, counted from the input's address. -/
def baseOf (m : GuestMem) (i : Nat) : Nat := ((m.extRegions[i]!).vaddr - m.input.vaddr).toNat

/-- Byte `k`: of one of the first `n` regions, or else of the input. -/
def pick (m : GuestMem) (k : Nat) : Nat → UInt8
  | 0 => m.input.data.get! k
  | n + 1 =>
    if baseOf m n ≤ k ∧ k < baseOf m n + (m.extRegions[n]!).data.size then (m.extRegions[n]!).data.get! (k - baseOf m n)
    else pick m k n

def endOf (m : GuestMem) : Nat → Nat
  | 0 => m.input.data.size
  | n + 1 => max (baseOf m n + (m.extRegions[n]!).data.size) (endOf m n)

/-- The input space: `Sym.Env.input` of a call. -/
def flat (m : GuestMem) : ByteArray :=
  ⟨(Array.range (endOf m m.extRegions.size)).map fun k => pick m k m.extRegions.size⟩

theorem flat_get! (m : GuestMem) {k : Nat} (h : k < endOf m m.extRegions.size) : (flat m).get! k = pick m k m.extRegions.size := by
  show ((Array.range _).map _)[k]! = _
  rw [getElem!_pos _ k (by rw [Array.size_map, Array.size_range]; exact h), Array.getElem_map, Array.getElem_range]

/-- No byte belongs to two of the regions. -/
structure Apart (m : GuestMem) : Prop where
  input : ∀ i, i < m.extRegions.size → ∀ k, k < m.input.data.size →
    ¬ (baseOf m i ≤ k ∧ k < baseOf m i + (m.extRegions[i]!).data.size)
  ext : ∀ i, i < m.extRegions.size → ∀ j, j < m.extRegions.size → i ≠ j → ∀ k,
    baseOf m i ≤ k ∧ k < baseOf m i + (m.extRegions[i]!).data.size →
      ¬ (baseOf m j ≤ k ∧ k < baseOf m j + (m.extRegions[j]!).data.size)

def apartB (m : GuestMem) : Bool :=
  allBelow (fun i =>
    ((m.extRegions[i]!).data.size == 0 || decide (m.input.data.size ≤ baseOf m i)) &&
    allBelow (fun j => i == j || decide (baseOf m i + (m.extRegions[i]!).data.size ≤ baseOf m j) ||
      decide (baseOf m j + (m.extRegions[j]!).data.size ≤ baseOf m i)) m.extRegions.size) m.extRegions.size

theorem apartB_sound {m : GuestMem} (h : apartB m = true) : Apart m := by
  constructor
  · intro i hi k hk hc
    have := allBelow_spec _ _ h i hi
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at this
    omega
  · intro i hi j hj hij k hc hd
    have := (Bool.and_eq_true_iff.mp (allBelow_spec _ _ h i hi)).2
    have := allBelow_spec _ _ this j hj
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at this
    omega

theorem pick_input {m : GuestMem} (h : Apart m) {k : Nat} (hk : k < m.input.data.size) :
    ∀ n, n ≤ m.extRegions.size → pick m k n = m.input.data.get! k ∧ k < endOf m n
  | 0, _ => ⟨rfl, hk⟩
  | n + 1, hn => by
    obtain ⟨h1, h2⟩ := pick_input h hk n (by omega)
    unfold pick endOf
    rw [ite_eq_right (h.input n (by omega) k hk)]
    exact ⟨h1, by omega⟩

theorem pick_ext {m : GuestMem} (h : Apart m) {i j : Nat} (hi : i < m.extRegions.size) (hj : j < (m.extRegions[i]!).data.size) :
    ∀ n, i < n → n ≤ m.extRegions.size →
      pick m (baseOf m i + j) n = (m.extRegions[i]!).data.get! j ∧ baseOf m i + j < endOf m n
  | 0, h0, _ => absurd h0 (Nat.not_lt_zero _)
  | n + 1, hin, hn => by
    unfold pick endOf
    by_cases e : i = n
    · subst e
      rw [ite_eq_left (by omega), Nat.add_sub_cancel_left]
      exact ⟨rfl, by omega⟩
    · obtain ⟨h1, h2⟩ := pick_ext h hi hj n (by omega) (by omega)
      rw [ite_eq_right (h.ext i hi n (by omega) e _ (by omega))]
      exact ⟨h1, by omega⟩

theorem flat_input {m : GuestMem} (h : Apart m) {k : Nat} (hk : k < m.input.data.size) : (flat m).get! k = m.input.data.get! k := by
  obtain ⟨h1, h2⟩ := pick_input h hk _ (Nat.le_refl _)
  rw [flat_get! m h2, h1]

theorem flat_ext {m : GuestMem} (h : Apart m) {i j : Nat} (hi : i < m.extRegions.size) (hj : j < (m.extRegions[i]!).data.size) :
    (flat m).get! (baseOf m i + j) = (m.extRegions[i]!).data.get! j := by
  obtain ⟨h1, h2⟩ := pick_ext h hi hj _ hi (Nat.le_refl _)
  rw [flat_get! m h2, h1]

section Layout
variable {T : Marks} {a t : GuestMem} (hm : MemRel T a t)
include hm

theorem baseOf_eq {i : Nat} (hi : i < t.extRegions.size) : baseOf a i = baseOf t i := by
  unfold baseOf; rw [(hm.ext i hi).vaddr, hm.input.vaddr]

theorem Apart.of_rel (h : Apart t) : Apart a := by
  constructor
  · intro i hi k hk
    rw [hm.extSize] at hi; rw [hm.input.size] at hk
    rw [baseOf_eq hm hi, (hm.ext i hi).size]
    exact h.input i hi k hk
  · intro i hi j hj hij k
    rw [hm.extSize] at hi hj
    rw [baseOf_eq hm hi, (hm.ext i hi).size, baseOf_eq hm hj, (hm.ext j hj).size]
    exact h.ext i hi j hj hij k

end Layout

/-! ## 2. The symbolic executor's context: what the environment fixes is known -/

/-- The unmarked bytes of a region that starts at `b`. -/
def knownOf (mk data : ByteArray) (b : Nat) : List (Nat × UInt8) :=
  ((List.range data.size).filter fun j => mk.get! j == 0).map fun j => (b + j, data.get! j)

theorem mem_knownOf {mk data : ByteArray} {b k : Nat} {v : UInt8} (h : (k, v) ∈ knownOf mk data b) :
    ∃ j, j < data.size ∧ mk.get! j = 0 ∧ k = b + j ∧ v = data.get! j := by
  simp only [knownOf, List.mem_map, List.mem_filter, List.mem_range, beq_iff_eq, Prod.mk.injEq] at h
  obtain ⟨j, ⟨h1, h2⟩, h3, h4⟩ := h
  exact ⟨j, h1, h2, h3.symm, h4.symm⟩

def ctxOf (env : SlotEnv) (p : VerifiedProgram) : Sym.Ctx :=
  let m := env.template.mem
  { ver := p.version, cfg := p.cfg, code := [(0, p.insns.extract 0 p.numSlots)]
    stack := ⟨m.stack.vaddr, m.stack.data.size⟩
    heap := ⟨m.heap.vaddr, m.heap.data.size⟩
    input := ⟨m.input.vaddr, m.input.data.size⟩
    rodata := ⟨m.rodata.vaddr, m.rodata.data.size⟩
    known := knownOf env.marks.input m.input.data 0 ++
      (List.range m.extRegions.size).flatMap fun i => knownOf env.marks.ext[i]! (m.extRegions[i]!).data (baseOf m i)
    ro := (List.range m.rodata.data.size).map fun j => (j, m.rodata.data.get! j)
    ext := m.extRegions.map fun r => ⟨r.vaddr, r.data.size, r.writable⟩
    keys := memKeys }

/-- The input space of a call. -/
def envOf (p : VerifiedProgram) (st : VmState) : Sym.Env := { ver := p.version, input := flat st.mem }

/-- The program's start, with the values that addresses take which are not constants. -/
def entryOf (env : SlotEnv) (guesses : List UInt64) : Sym.St :=
  { pc := env.template.pc, regs := env.template.regs.map Sym.E.k, frames := #[], stack := [], heap := [], input := []
    used := 0, steps := 0, guesses := guesses }

/-- Zero, and the same in every call. -/
def blank (mk data : ByteArray) : Bool := allBelow (fun j => mk.get! j == 0 && data.get! j == 0) data.size

/-- What the symbolic executor asks of the environment: a program's start, with registers that do not vary. -/
def entryOk (env : SlotEnv) : Bool :=
  let m := env.template.mem
  decide (env.template.frames.size = 0) && decide (env.template.regs.size = 11) &&
  allBelow (fun r => env.marks.regs.get! r == 0) 11 &&
  m.stack.writable && m.heap.writable && m.input.writable &&
  blank env.marks.stack m.stack.data && blank env.marks.heap m.heap.data && apartB m

theorem ctxOf_agrees (env : SlotEnv) (p : VerifiedProgram) : Sym.Agrees (ctxOf env p) p :=
  ⟨rfl, rfl, (PoolFission.Slice.sliceCtx_agrees (fun _ => false) p env.template memKeys).code⟩

theorem ctxOf_ext (env : SlotEnv) (p : VerifiedProgram) {i : Nat} (hi : i < env.template.mem.extRegions.size) :
    (ctxOf env p).ext[i]! = ⟨(env.template.mem.extRegions[i]!).vaddr, (env.template.mem.extRegions[i]!).data.size,
      (env.template.mem.extRegions[i]!).writable⟩ := by
  have h' : i < (ctxOf env p).ext.size := by simp [ctxOf, hi]
  rw [getElem!_pos _ i h', getElem!_pos _ i hi]
  simp [ctxOf]

theorem ctxOf_extBase (env : SlotEnv) (p : VerifiedProgram) {i : Nat} (hi : i < env.template.mem.extRegions.size) :
    (ctxOf env p).extBase i = baseOf env.template.mem i := by
  unfold Sym.Ctx.extBase baseOf
  rw [getElem!_pos _ i hi]
  simp [ctxOf, hi]

section Entry
variable {env : SlotEnv} {p : VerifiedProgram} {st : VmState} (hok : entryOk env = true) (hm : env.Matches st)
include hok hm

theorem apart_of : Apart st.mem := by
  simp only [entryOk, Bool.and_eq_true] at hok
  exact Apart.of_rel hm.mem (apartB_sound hok.2)

/-- A known byte is the call's byte. -/
theorem known_ok {k : Nat} {v : UInt8} (h : Sym.lookup (ctxOf env p).known k = some v) : (flat st.mem).get! k = v := by
  have ha := apart_of hok hm
  have hr := lookup_mem h
  simp only [ctxOf, List.mem_append, List.mem_flatMap, List.mem_range] at hr
  rcases hr with hr | ⟨i, hi, hr⟩
  · obtain ⟨j, h1, h2, rfl, rfl⟩ := mem_knownOf hr
    rw [Nat.zero_add, flat_input ha (by rw [hm.mem.input.size]; exact h1)]
    exact hm.mem.input.bytes j h1 h2
  · obtain ⟨j, h1, h2, rfl, rfl⟩ := mem_knownOf hr
    have hi' : i < st.mem.extRegions.size := by rw [hm.mem.extSize]; exact hi
    rw [← baseOf_eq hm.mem hi, flat_ext ha hi' (by rw [(hm.mem.ext i hi).size]; exact h1)]
    exact (hm.mem.ext i hi).bytes j h1 h2

theorem entry_rel (gs : List UInt64) : Sym.Rel (ctxOf env p) (envOf p st) st.cu.toInt (entryOf env gs) st := by
  have ha := apart_of hok hm
  have hok' := hok
  simp only [entryOk, Bool.and_eq_true, decide_eq_true_eq] at hok'
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, -⟩ := hok'
  have blankOk : ∀ {mk : ByteArray} {r s : MemRegion}, blank mk s.data = true → RegionRel mk r s → ∀ j, j < s.data.size → r.data.get! j = 0 := by
    intro mk r s hb hr j hj
    have := allBelow_spec _ _ hb j hj
    simp only [Bool.and_eq_true, beq_iff_eq] at this
    rw [hr.bytes j hj this.1, this.2]
  refine {
    pc := hm.pc
    nregs := by rw [hm.regs.size, h2]
    nsym := by simp [entryOf, h2]
    regs := fun i hi => ?_
    nframes := by rw [hm.frames.size, h1]; rfl
    frames := fun i hi => absurd hi (by simp [entryOf])
    cu := by simp [entryOf]
    stack := ⟨hm.mem.stack.vaddr, hm.mem.stack.size, by rw [hm.mem.stack.writable]; exact h4, fun j hj => ?_⟩
    heap := ⟨hm.mem.heap.vaddr, hm.mem.heap.size, by rw [hm.mem.heap.writable]; exact h5, fun j hj => ?_⟩
    input := ⟨hm.mem.input.vaddr, hm.mem.input.size, by rw [hm.mem.input.writable]; exact h6, fun j hj => ?_⟩
    rodata := ⟨by rw [hm.mem.rodata]; rfl, by rw [hm.mem.rodata]; rfl, fun j v hl _ => ?_⟩
    next := by rw [hm.mem.extSize]; simp [ctxOf]
    ext := fun i hi => ?_ }
  · have e : i.toUInt8.toNat = i := by simp [Nat.toUInt8, UInt8.toNat_ofNat', Nat.mod_eq_of_lt (show i < 256 by omega)]
    have h0 : env.marks.reg i.toUInt8 = false := by
      have := allBelow_spec _ _ h3 i hi
      unfold Marks.reg; rw [e]; simpa using this
    have hv := hm.regs.vals i.toUInt8 h0
    rw [e] at hv
    show st.regs[i]! = ((env.template.regs.map Sym.E.k)[i]!).eval _
    rw [hv, getElem!_pos (env.template.regs.map Sym.E.k) i (by simp [h2]; exact hi), getElem!_pos env.template.regs i (by omega)]
    simp [Sym.E.eval]
  · exact blankOk h7 hm.mem.stack j hj
  · exact blankOk h8 hm.mem.heap j hj
  · have hj' : j < st.mem.input.data.size := by rw [hm.mem.input.size]; exact hj
    show st.mem.input.data.get! j = _
    simp only [entryOf, Sym.St.cell, Sym.Log.byteAt]
    cases hl : Sym.lookup (ctxOf env p).known j with
    | some v => simp [Sym.E.eval, ← flat_input ha hj', known_ok hok hm hl]
    | none => simp [Sym.E.eval, envOf, flat_input ha hj']
  · have hr := lookup_mem hl
    simp only [ctxOf, List.mem_map, List.mem_range, Prod.mk.injEq] at hr
    obtain ⟨a, _, rfl, rfl⟩ := hr
    rw [hm.mem.rodata]
  · have hi0 : i < env.template.mem.extRegions.size := by simpa [ctxOf] using hi
    have hi' : i < st.mem.extRegions.size := by rw [hm.mem.extSize]; exact hi0
    rw [ctxOf_ext env p hi0]
    refine ⟨(hm.mem.ext i hi0).vaddr, (hm.mem.ext i hi0).size, (hm.mem.ext i hi0).writable, fun j hj => ?_⟩
    have hj' : j < (st.mem.extRegions[i]!).data.size := by rw [(hm.mem.ext i hi0).size]; exact hj
    have hf := flat_ext ha hi' hj'
    show (st.mem.extRegions[i]!).data.get! j = _
    simp only [entryOf, Sym.St.cell, Sym.extByteAt, Option.getD_none, ctxOf_extBase env p hi0, ← baseOf_eq hm.mem hi0]
    unfold Sym.inputByte
    cases hl : Sym.lookup (ctxOf env p).known (baseOf st.mem i + j) with
    | some v => simp [Sym.E.eval, ← hf, known_ok hok hm hl]
    | none => simp [Sym.E.eval, envOf, hf]

end Entry

/-! ## 3. Read-only data stays -/

def memOf : StepOutcome → GuestMem
  | .cont s => s.mem
  | .halt _ s => s.mem

/-- A handler that leaves the read-only region as it is. -/
def KeepsRodata (sys : SyscallHandler) : Prop := ∀ h s, RegsWf s → (memOf (sys h s)).rodata = s.mem.rodata

private theorem store_rodata {cfg : AgaveConfig} {m m' : GuestMem} {w : MemWidth} {va val : UInt64}
    (h : m.storeWithCfg cfg w va val = some m') : m'.rodata = m.rodata := by
  unfold GuestMem.storeWithCfg at h
  split at h
  · exact guestMem_store_preserves_rodata_all h
  · dsimp only at h
    repeat' split at h
    all_goals first
      | (cases h; done)
      | (injection h with h; subst h; rfl)
      | (cases h5 : storeExtRegions m.extRegions w va val with
          | none => rw [h5] at h; cases h
          | some _ => rw [h5] at h; injection h with h; subst h; rfl)

theorem step_rodata (p : VerifiedProgram) {sys : SyscallHandler} (hs : KeepsRodata sys) {s : VmState} (hr : RegsWf s) :
    (memOf (stepInsn p sys s)).rodata = s.mem.rodata := by
  unfold stepInsn
  split
  · rfl
  split
  · rfl
  split
  · rfl
  dsimp only
  split
  case h_8 =>
    split
    · rfl
    · rename_i h; exact store_rodata h
  case h_9 =>
    split
    · rfl
    · rename_i h; exact store_rodata h
  case h_16 =>
    rename_i h _
    have := hs h { s with cu := s.cu - 1, pc := s.pc + (Insn.callSyscall h).slots } hr
    split <;> (rename_i e; rw [e] at this; exact this)
  all_goals repeat' split
  all_goals rfl

theorem run_rodata (p : VerifiedProgram) {sys : SyscallHandler} (hw : SyscallPcWf sys) (hs : KeepsRodata sys) :
    ∀ (n : Nat) (s : VmState), RegsWf s → (memOf (runFuel p sys n s)).rodata = s.mem.rodata
  | 0, _, _ => rfl
  | n + 1, s, hr => by
    have h := step_rodata p hs hr
    have hr' := Trjitt.Cpi.insn_regs (p := p) hw.toSyscallWf hr
    unfold runFuel
    split
    · rename_i e; rw [e] at h; exact h
    · rename_i e; rw [e] at h hr'; rw [run_rodata p hw hs n _ hr']; exact h

/-! ## 4. The tree's values -/

/-- A value of the tree, as a term over the input space. -/
inductive W where
  | k (c : UInt64)
  | load (w : MemWidth) (a : Nat)
  | bin (op : BinOp) (a b : W)
  | un (op : UnOp) (a : W)
  deriving DecidableEq, Repr

def W.eval (M : FissionCert.Mem) : W → UInt64
  | .k c => c
  | .load w a => readM M a w
  | .bin op a b => op.eval (a.eval M) (b.eval M)
  | .un op a => op.eval (a.eval M)

/-- The input space as the tree reads it. -/
def view (b : ByteArray) : FissionCert.Mem := fun a => b.get! a

theorem readM_view (b : ByteArray) (a : Nat) (w : MemWidth) : readM (view b) a w = readInput b w a := by
  rw [Sym.readInput_window b w a]; rfl

/-- Sparse interpretation of the logical image. Last region wins even on
    overlapping layouts. Gaps and out-of-bounds probes both read zero. -/
def sparseByte (m : GuestMem) (k : Nat) : Nat → UInt8
  | 0 => if k < m.input.data.size then m.input.data.get! k else 0
  | n + 1 =>
    let b := baseOf m n
    let r := m.extRegions[n]!
    if b ≤ k ∧ k < b + r.data.size then r.data.get! (k - b) else sparseByte m k n

def sparse (m : GuestMem) : FissionCert.Mem := fun k => sparseByte m k m.extRegions.size

theorem sparse_eq (m : GuestMem) : sparse m = view (flat m) := by
  funext k
  have aux : ∀ n, sparseByte m k n = pick m k n ∧ (endOf m n ≤ k → pick m k n = 0) := by
    intro n
    induction n with
    | zero =>
      simp only [sparseByte, pick, endOf]
      by_cases h : k < m.input.data.size
      · exact ⟨ite_eq_left h, fun hn => by omega⟩
      · simp [h, get!_oob _ _ h]
    | succ n ih =>
      simp only [sparseByte, pick, endOf, ih.1]
      refine ⟨trivial, fun h => ?_⟩
      rw [ite_eq_right (by omega)]
      exact ih.2 (by omega)
  change sparseByte m k _ = (flat m).get! k
  rw [(aux _).1]
  by_cases h : k < endOf m m.extRegions.size
  · exact (flat_get! m h).symm
  · rw [(aux _).2 (by omega), get!_oob]
    show ¬ k < ((Array.range _).map _).size
    rw [Array.size_map, Array.size_range]
    exact h

/-- The leaf expressions have no free variables. Only byte and word
    reads depend on the representation of the input. -/
private def evalAt (ver : Version) (M : FissionCert.Mem) : Sym.E → UInt64
  | .k v => v
  | .var _ => 0
  | .byte j => (M j).toUInt64
  | .bsel i e => (evalAt ver M e >>> (8 * i).toUInt64) &&& 255
  | .cat w a b c d e f g h =>
    readInput (Sym.window (evalAt ver M a).toUInt8 (evalAt ver M b).toUInt8
      (evalAt ver M c).toUInt8 (evalAt ver M d).toUInt8 (evalAt ver M e).toUInt8
      (evalAt ver M f).toUInt8 (evalAt ver M g).toUInt8 (evalAt ver M h).toUInt8) w 0
  | .alu w32 imm op a b => (Sym.evalAlu ver w32 imm op (evalAt ver M a) (evalAt ver M b)).getD 0
  | .endian kind e => evalEndian kind (evalAt ver M e)
  | .rd w o => readM M o w

private theorem evalAt_eq (p : VerifiedProgram) (st : VmState) :
    evalAt p.version (sparse st.mem) = Sym.E.eval (envOf p st) := by
  rw [sparse_eq]
  funext e
  induction e <;> simp only [evalAt, Sym.E.eval, envOf, readM_view, *] <;> rfl

def sext (ver : Version) : UnOp := if ver.explicitSignExt then .zext32 else .sext32

/-- An operation of the executor as one of the tree. -/
def aluW (ver : Version) (w32 imm : Bool) (op : AluOp) (a b : W) : Option W :=
  if w32 then
    match op with
    | .add => some (.un (sext ver) (.bin .add a b))
    | .sub => if imm && ver.swapSubImm then none else some (.un (sext ver) (.bin .sub a b))
    | .mul => if ver.enablePqr then none else some (.un (sext ver) (.bin .mul a b))
    | .lsh => some (.bin .shl32 a b)
    | .rsh => some (.bin .shr32 a b)
    | .arsh => some (.bin .sar32 a b)
    | .div => some (.bin .div32 a b)
    | .mod => some (.bin .mod32 a b)
    | .mov => if !imm && ver.explicitSignExt then none else some (.un .zext32 b)
    | _ => none
  else
    match op with
    | .add => some (.bin .add a b)
    | .sub => if imm && ver.swapSubImm then none else some (.bin .sub a b)
    | .mul => some (.bin .mul a b)
    | .div => if imm && ver.enablePqr then none else some (.bin .div a b)
    | .mod => if imm && ver.enablePqr then none else some (.bin .mod a b)
    | .or => some (.bin .or a b)
    | .and => some (.bin .and a b)
    | .xor => some (.bin .xor a b)
    | .lsh => some (.bin .shl a b)
    | .rsh => some (.bin .shr a b)
    | .arsh => some (.bin .sar a b)
    | .neg => some (.un .neg a)
    | .mov => some b
    | .uhmul => if imm then none else some (.bin .umulh a b)
    | .shmul => some (.bin .smulh a b)
    | _ => none

theorem ext32 (ver : Version) (x : UInt64) :
    (sext ver).eval x = if ver.explicitSignExt then x.toUInt32.toUInt64 else sext32To64 (Int32.ofUInt32 x.toUInt32) := by
  unfold sext; split <;> rfl

theorem aluW_eval {ver : Version} {w32 imm : Bool} {op : AluOp} {a b c : W} (h : aluW ver w32 imm op a b = some c) (M : FissionCert.Mem) :
    c.eval M = (Sym.evalAlu ver w32 imm op (a.eval M) (b.eval M)).getD 0 := by
  unfold aluW at h
  unfold Sym.evalAlu
  cases w32 <;> cases op <;> simp only [Bool.false_eq_true, ite_true, ite_false, reduceCtorEq] at h ⊢ <;>
    (try split at h) <;> (try (cases h; done)) <;> injection h with h <;> subst h <;>
    simp_all [W.eval, BinOp.eval, UnOp.eval, evalAlu64, evalAlu32, ext32] <;> cases imm <;> (try simp_all) <;>
    cases he : ver.explicitSignExt <;> simp_all [sext, UnOp.eval, BinOp.eval, W.eval]

/-- An expression of the executor as a value of the tree. -/
def valW (ver : Version) : Sym.E → Option W
  | .k c => some (.k c)
  | .byte j => some (.load .b1 j)
  | .rd w o => some (.load w o)
  | .bsel i v => if i < 8 then (valW ver v).map fun x => .bin .and (.bin .shr x (.k (8 * i).toUInt64)) (.k 255) else none
  | .alu w32 imm op a b => (valW ver a).bind fun x => (valW ver b).bind fun y => aluW ver w32 imm op x y
  | .endian .be16 a => (valW ver a).map (.un .bswap16)
  | .endian .be32 a => (valW ver a).map (.un .bswap32)
  | .endian .be64 a => (valW ver a).map (.un .bswap64)
  | _ => none

theorem shift_mask : ∀ i, i < 8 → (8 * i).toUInt64 &&& 63 = (8 * i).toUInt64 := by decide

theorem valW_eval (ρ : Sym.Env) : ∀ {e : Sym.E} {x : W}, valW ρ.ver e = some x → x.eval (view ρ.input) = e.eval ρ
  | .k _, _, h => by cases h; rfl
  | .byte _, _, h => by cases h; exact readM_view _ _ _
  | .rd _ _, _, h => by cases h; exact readM_view _ _ _
  | .bsel i v, _, h => by
    simp only [valW] at h
    split at h
    · rename_i hi
      obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp h
      simp only [W.eval, BinOp.eval, Sym.E.eval, valW_eval ρ hy, shift_mask i hi]
    · cases h
  | .alu w32 imm op a b, _, h => by
    simp only [valW, Option.bind_eq_some_iff] at h
    obtain ⟨y, hy, z, hz, h⟩ := h
    rw [aluW_eval h, valW_eval ρ hy, valW_eval ρ hz]; rfl
  | .endian k a, _, h => by
    cases k <;> simp only [valW, reduceCtorEq, Option.map_eq_some_iff] at h
    all_goals
      obtain ⟨y, hy, rfl⟩ := h
      simp only [W.eval, UnOp.eval, Sym.E.eval, valW_eval ρ hy]

/-- A comparison, and whether its value is as the comparison says or the opposite. -/
def cmpW (c : JmpCond) (a b : W) : W :=
  match c with
  | .eq => .bin .eq a b
  | .ne => .bin .ne a b
  | .lt => .bin .ltu a b
  | .le => .bin .leu a b
  | .gt => .bin .ltu b a
  | .ge => .bin .leu b a
  | .slt => .bin .lts a b
  | .sle => .bin .les a b
  | .sgt => .bin .lts b a
  | .sge => .bin .les b a
  | .set => .bin .set a b

theorem bit_ne (b : Bool) : (bit b != 0) = b := by cases b <;> rfl

theorem cmpW_eval (c : JmpCond) (a b : W) (M : FissionCert.Mem) : ((cmpW c a b).eval M != 0) = evalJcc64 c (a.eval M) (b.eval M) := by
  cases c <;> simp only [cmpW, W.eval, BinOp.eval, bit_ne, evalJcc64, gt_iff_lt, ge_iff_le]

/-- A condition of a path as a fact about a value of the tree: not zero, or zero. -/
def condW (ver : Version) : Sym.Cond → Option (W × Bool)
  | .jcc false c a b t => (valW ver a).bind fun x => (valW ver b).map fun y => (cmpW c x y, t)
  | .jcc true c a b t =>
    if c = .eq ∨ c = .ne then (valW ver a).bind fun x => (valW ver b).map fun y => (cmpW c (.un .zext32 x) (.un .zext32 y), t) else none
  | .call _ => none

theorem zext_beq (a b : UInt64) : (a.toUInt32.toUInt64 == b.toUInt32.toUInt64) = (a.toUInt32 == b.toUInt32) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
  exact UInt32.toUInt64_inj

/-- What the tree has found out. -/
def Known (M : FissionCert.Mem) (F : List (W × Bool)) : Prop := ∀ q ∈ F, (q.1.eval M != 0) = q.2

theorem condW_holds {ρ : Sym.Env} {c : Sym.Cond} {q : W × Bool} (h : condW ρ.ver c = some q) (hq : (q.1.eval (view ρ.input) != 0) = q.2) :
    c.holds ρ := by
  cases c with
  | call c => cases h
  | jcc w32 c a b t =>
    cases w32 with
    | false =>
      simp only [condW, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨x, hx, y, hy, rfl⟩ := h
      rw [cmpW_eval, valW_eval ρ hx, valW_eval ρ hy] at hq
      exact hq
    | true =>
      simp only [condW] at h
      split at h
      · rename_i hc
        simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
        obtain ⟨x, hx, y, hy, rfl⟩ := h
        rw [cmpW_eval] at hq
        simp only [W.eval, UnOp.eval, valW_eval ρ hx, valW_eval ρ hy] at hq
        rcases hc with rfl | rfl
        · simp only [evalJcc64, zext_beq] at hq
          exact hq
        · simp only [evalJcc64, bne, zext_beq] at hq
          exact hq
      · cases h

/-! ## 5. The tree's check -/

/-- The value an operation gives, when it is one of those above. A call that is run again gives values too; no condition speaks of them. -/
def absOp (A : Array (Option W)) : FissionOp → Option W
  | .load w a => some (.load w a)
  | .bin op a b => (A.getD a none).bind fun x => (A.getD b none).map fun y => .bin op x y
  | .un op a => (A.getD a none).map (.un op)
  | _ => none

def learn (A : Array (Option W)) (a : Nat) (pol : Bool) (F : List (W × Bool)) : List (W × Bool) :=
  match A.getD a none with
  | some x => (x, pol) :: F
  | none => F

/-- Every leaf the tree can end in is `ok` with what is known there. -/
def chkTree (ok : Nat → List (W × Bool) → Bool) : Tree → Array (Option W) → List (W × Bool) → Bool
  | .op o k, A, F => chkTree ok k (A.push (absOp A o)) (match o with | .guard a pol => learn A a pol F | _ => F)
  | .branch a yes no, A, F => chkTree ok yes (A.push none) (learn A a true F) && chkTree ok no (A.push none) (learn A a false F)
  | .leaf i, _, F => ok i F
  | .miss, _, _ => true

/-- The values the machine holds are the terms the check holds. -/
def Holds (M : FissionCert.Mem) (A : Array (Option W)) (s : TSt) : Prop :=
  A.size = s.vals.size ∧ ∀ i x, A.getD i none = some x → s.v i = x.eval M

theorem Holds.push {M : FissionCert.Mem} {A : Array (Option W)} {s s' : TSt} (h : Holds M A s) {o : Option W} {x : UInt64}
    (hs : s'.vals = s.vals.push x) (hx : ∀ y, o = some y → x = y.eval M) : Holds M (A.push o) s' := by
  refine ⟨by rw [hs, Array.size_push, Array.size_push, h.1], fun i y hy => ?_⟩
  have hsz := h.1
  unfold TSt.v
  rw [hs]
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_push] at hy ⊢
  by_cases hi : i = A.size
  · rw [ite_eq_left hi] at hy
    rw [ite_eq_left (by omega)]
    exact hx y hy
  · rw [ite_eq_right hi] at hy
    rw [ite_eq_right (by omega)]
    have := h.2 i y (by rw [Array.getD_eq_getD_getElem?]; exact hy)
    rwa [TSt.v, Array.getD_eq_getD_getElem?] at this

theorem tstep_push {Ps : Array Prog} {t : FissionTape} {M : FissionCert.Mem} {A : Array (Option W)} {s s' : TSt} {o : FissionOp}
    (h : Holds M A s) (hs : tstep Ps t M s o = some s') : ∃ x, s'.vals = s.vals.push x ∧ ∀ y, absOp A o = some y → x = y.eval M := by
  have triv : ∀ {x : UInt64}, absOp A o = none → ∀ y, absOp A o = some y → x = y.eval M := fun h y e => by rw [h] at e; cases e
  cases o with
  | load w a => cases hs; exact ⟨_, rfl, fun y e => by cases e; rfl⟩
  | bin op a b =>
    cases hs
    refine ⟨_, rfl, fun y e => ?_⟩
    simp only [absOp, Option.bind_eq_some_iff, Option.map_eq_some_iff] at e
    obtain ⟨x, hx, z, hz, rfl⟩ := e
    simp only [W.eval, h.2 _ _ hx, h.2 _ _ hz]
  | un op a =>
    cases hs
    refine ⟨_, rfl, fun y e => ?_⟩
    simp only [absOp, Option.map_eq_some_iff] at e
    obtain ⟨x, hx, rfl⟩ := e
    simp only [W.eval, h.2 _ _ hx]
  | _ =>
    simp only [tstep] at hs
    repeat' split at hs
    all_goals first
      | (cases hs; done)
      | (cases hs; exact ⟨_, rfl, triv rfl⟩)

theorem learn_known {M : FissionCert.Mem} {A : Array (Option W)} {s : TSt} {F : List (W × Bool)} (h : Holds M A s) (hF : Known M F)
    {a : Nat} {pol : Bool} (hv : (s.v a != 0) = pol) : Known M (learn A a pol F) := by
  unfold learn
  split
  · rename_i x hx
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · rw [← h.2 _ _ hx]; exact hv
    · exact hF q hq
  · exact hF

/-- **A leaf is reached only where it is `ok`.** -/
theorem chkTree_sound {ok : Nat → List (W × Bool) → Bool} {Ps : Array Prog} {t : FissionTape} {M : FissionCert.Mem} :
    ∀ {T : Tree} {A : Array (Option W)} {F : List (W × Bool)} {s r : TSt} {i : Nat}, chkTree ok T A F = true → Holds M A s → Known M F →
      runTree Ps t M T s = some (i, r) → ∃ F', ok i F' = true ∧ Known M F'
  | .leaf j, _, F, _, _, _, hc, _, hF, hr => by
    simp only [runTree, Option.some.injEq, Prod.mk.injEq] at hr
    obtain ⟨rfl, _⟩ := hr
    exact ⟨F, hc, hF⟩
  | .miss, _, _, _, _, _, _, _, _, hr => by simp [runTree] at hr
  | .op o k, A, F, s, r, i, hc, hA, hF, hr => by
    simp only [runTree, Option.bind_eq_some_iff] at hr
    obtain ⟨s', hs, hk⟩ := hr
    obtain ⟨x, hx, hy⟩ := tstep_push hA hs
    refine chkTree_sound (T := k) hc (hA.push hx hy) ?_ hk
    cases o with
    | guard a pol =>
      simp only [tstep] at hs
      split at hs
      · rename_i hv; exact learn_known hA hF hv
      · cases hs
    | _ => exact hF
  | .branch a yes no, A, F, s, r, i, hc, hA, hF, hr => by
    simp only [chkTree, Bool.and_eq_true] at hc
    simp only [runTree] at hr
    have hp : Holds M (A.push none) (s.push 0) := hA.push (x := 0) rfl (fun _ h => by cases h)
    split at hr
    · rename_i hv; exact chkTree_sound (T := yes) hc.1 hp (learn_known hA hF hv) hr
    · rename_i hv; exact chkTree_sound (T := no) hc.2 hp (learn_known hA hF (by simpa using hv)) hr

/-! ## 6. Leaves -/

/-- A recorded path to the exit: the directions of its branches, the conditions it was found to need, and the state it ends in, in
terms of the call's bytes. -/
structure Leaf where
  hints : List Bool
  guesses : List UInt64 := []
  fuel : Nat
  conds : List Sym.Cond
  final : Sym.St
  deriving Inhabited

/-- The leaf is what the symbolic executor finds, and the path ends at the program's exit. -/
def Leaf.ok (env : SlotEnv) (p : VerifiedProgram) (L : Leaf) : Bool :=
  match Sym.run (ctxOf env p) none (fun _ => false) L.final.used L.fuel (entryOf env L.guesses) L.hints [] with
  | .ok (.exit σ, _, cs) => decide (σ = L.final ∧ cs = L.conds) && decide (L.final.frames.size = 0)
  | _ => false

/-- A region with the bytes the path leaves. -/
def render (ρ : Sym.Env) (r : MemRegion) (cell : Nat → Sym.E) : MemRegion :=
  { r with data := ⟨(Array.range r.data.size).map fun j => ((cell j).eval ρ).toUInt8⟩ }

/-- **What a leaf leaves behind**: registers, units and memory, computed from the call's bytes. -/
def Leaf.finish (env : SlotEnv) (p : VerifiedProgram) (L : Leaf) (st : VmState) : VmState :=
  let cx := ctxOf env p
  let ρ := envOf p st
  { st with
    regs := L.final.regs.map (·.eval ρ)
    pc := L.final.pc
    cu := Int64.ofInt (st.cu.toInt - L.final.used)
    frames := #[]
    mem := {
      rodata := st.mem.rodata
      stack := render ρ st.mem.stack (L.final.cell cx .stack)
      heap := render ρ st.mem.heap (L.final.cell cx .heap)
      input := render ρ st.mem.input (L.final.cell cx .input)
      extRegions := (Array.range st.mem.extRegions.size).map fun i => render ρ (st.mem.extRegions[i]!) (L.final.cell cx (.ext i)) } }

/- Build the known index directly from physical bytes. Inserting right to
   left also works on deliberately overlapping, unchecked templates. -/
private def addKnown (mk data : ByteArray) (b : Nat) :
    Nat → Std.HashMap Nat UInt8 → Std.HashMap Nat UInt8
  | 0, m => m
  | j + 1, m => addKnown mk data b j (if mk.get! j == 0 then m.insert (b + j) (data.get! j) else m)

private theorem addKnown_eq (mk data : ByteArray) (b : Nat) (xs : List (Nat × UInt8)) :
    addKnown mk data b data.size (Sym.byteIndex xs) = Sym.byteIndex (knownOf mk data b ++ xs) := by
  unfold knownOf
  generalize data.size = n
  induction n generalizing xs with
  | zero => simp [addKnown]
  | succ n ih =>
    rw [addKnown, List.range_succ, List.filter_append, List.map_append, List.append_assoc]
    by_cases h : mk.get! n == 0
    · rw [ite_eq_left h]
      simpa only [List.filter_cons, h, ↓reduceIte, List.filter_nil, List.map_cons, List.map_nil,
        List.cons_append, List.nil_append, Sym.byteIndex, List.foldr_cons] using ih ((b + n, data.get! n) :: xs)
    · simp [h, ih]

private def knownIndex (env : SlotEnv) : Std.HashMap Nat UInt8 :=
  let m := env.template.mem
  let ext := (List.range m.extRegions.size).foldr (fun i acc =>
    let data := m.extRegions[i]!.data
    addKnown env.marks.ext[i]! data (baseOf m i) data.size acc) ∅
  addKnown env.marks.input m.input.data 0 m.input.data.size ext

private theorem knownIndex_eq (env : SlotEnv) (p : VerifiedProgram) :
    knownIndex env = Sym.byteIndex (ctxOf env p).known := by
  let m := env.template.mem
  have aux : ∀ is : List Nat, is.foldr (fun i acc =>
      let data := m.extRegions[i]!.data
      addKnown env.marks.ext[i]! data (baseOf m i) data.size acc) (∅ : Std.HashMap Nat UInt8) =
      Sym.byteIndex (is.flatMap fun i => knownOf env.marks.ext[i]! m.extRegions[i]!.data (baseOf m i)) := by
    intro is
    induction is with
    | nil => rfl
    | cons i is ih => rw [List.foldr_cons, ih, List.flatMap_cons]; exact addKnown_eq _ _ _ _
  unfold knownIndex
  dsimp only
  rw [aux, addKnown_eq]
  rfl

private def renderAt (eval : Sym.E → UInt64) (r : MemRegion) (cell : Nat → Sym.E) : MemRegion :=
  { r with data := ⟨Array.ofFn (n := r.data.size) fun j => (eval (cell j.val)).toUInt8⟩ }

private theorem renderAt_eq (ρ : Sym.Env) : renderAt (Sym.E.eval ρ) = render ρ := by
  funext r cell
  have he : (Array.ofFn (n := r.data.size) fun j => ((cell j.val).eval ρ).toUInt8) =
      (Array.range r.data.size).map fun j => ((cell j).eval ρ).toUInt8 := by
    apply Array.ext
    · simp
    · intro i h₁ h₂; rw [Array.getElem_ofFn, Array.getElem_map, Array.getElem_range]
  simp only [renderAt, render, he]

/-- Finish uses only writable cells. No construction of code, rodata or
    the dense input space; each log is indexed once for the whole leaf. -/
def Leaf.finishFast (env : SlotEnv) (p : VerifiedProgram) (L : Leaf) (st : VmState) : VmState :=
  let idx : Sym.CellIndex := ⟨Sym.Log.index L.final.stack, Sym.Log.index L.final.heap,
    Sym.Log.index L.final.input, Sym.extIndex L.final.ext, knownIndex env⟩
  let cell := idx.cell (fun i => if i < env.template.mem.extRegions.size then baseOf env.template.mem i else 0)
    (fun _ => none)
  let eval := evalAt p.version (sparse st.mem)
  { st with
    regs := L.final.regs.map eval
    pc := L.final.pc
    cu := Int64.ofInt (st.cu.toInt - L.final.used)
    frames := #[]
    mem := {
      rodata := st.mem.rodata
      stack := renderAt eval st.mem.stack (cell .stack)
      heap := renderAt eval st.mem.heap (cell .heap)
      input := renderAt eval st.mem.input (cell .input)
      extRegions := (Array.range st.mem.extRegions.size).map fun i =>
        renderAt eval st.mem.extRegions[i]! (cell (.ext i)) } }

@[csimp] theorem Leaf.finish_eq_fast : Leaf.finish = Leaf.finishFast := by
  funext env p L st
  have he : (fun i => if i < env.template.mem.extRegions.size then baseOf env.template.mem i else 0) =
      (ctxOf env p).extBase := by
    funext i
    split
    · exact (ctxOf_extBase env p ‹_›).symm
    · rename_i h
      simp [Sym.Ctx.extBase, ctxOf, Array.getElem?_eq_none (Nat.le_of_not_gt h)]
  simp only [Leaf.finishFast, Leaf.finish, evalAt_eq, renderAt_eq, he, knownIndex_eq env p,
    ← Sym.St.index_cell (ctxOf env p) L.final]
  rfl

theorem render_eq {ρ : Sym.Env} {r s : MemRegion} {cell : Nat → Sym.E} (hv : s.vaddr = r.vaddr) (hz : s.data.size = r.data.size)
    (hw : s.writable = r.writable) (hb : ∀ j, j < r.data.size → s.data.get! j = ((cell j).eval ρ).toUInt8) : render ρ r cell = s := by
  have hd : (render ρ r cell).data = s.data := by
    apply Trjitt.Ir.SlotSpec.byteArray_ext_get!
    · show ((Array.range _).map _).size = _
      rw [Array.size_map, Array.size_range, hz]
    · intro i hi
      have hi' : i < r.data.size := by
        have e : (render ρ r cell).data.size = r.data.size := by
          show ((Array.range _).map _).size = _
          rw [Array.size_map, Array.size_range]
        omega
      rw [hb i hi']
      show ((Array.range r.data.size).map _)[i]! = _
      rw [getElem!_pos _ i (by rw [Array.size_map, Array.size_range]; exact hi'), Array.getElem_map, Array.getElem_range]
  cases s
  simp only [render] at hd hv hw ⊢
  subst hd hv hw; rfl

theorem Leaf.sound {env : SlotEnv} {p : VerifiedProgram} {L : Leaf} (hL : L.ok env p = true) (hok : entryOk env = true) {sys : SyscallHandler}
    {sv : SysvarTable} (hsys : Sym.SysOkOn memKeys p.cfg sv 1 {} sys) (hw : SyscallPcWf sys) (hro : KeepsRodata sys) {st : VmState} (hm : env.Matches st)
    (hcu : (L.final.used : Int) ≤ st.cu.toInt) (hc : ∀ c ∈ L.conds, c.holds (envOf p st)) {n : Nat} (hn : L.fuel ≤ n) :
    OutcomeObsEq (.halt .ok (L.finish env p st)) (runFuel p sys n st) := by
  unfold Leaf.ok at hL
  split at hL
  · rename_i σ hs cs hrun
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hL
    obtain ⟨⟨rfl, rfl⟩, hfr⟩ := hL
    have hR0 := entry_rel (p := p) hok hm L.guesses
    have hsys' : Sym.SysOkOn (ctxOf env p).keys (ctxOf env p).cfg sv (ctxOf env p).height (ctxOf env p).crypto sys := hsys
    have hsv : Sym.SvRel (ctxOf env p) (envOf p st) sv := Sym.SvRel.nil rfl _ sv
    obtain ⟨s', hR, k, hk, hf⟩ := run_sound_le (cx := ctxOf env p) (p := p) (sys := sys) (ρ := envOf p st) (c0 := st.cu.toInt)
      (oracle := none) (stop := fun _ => false) (budget := L.final.used) (sv := sv) (ctxOf_agrees env p) rfl hsys' hsv rfl hcu
      L.fuel (entryOf env L.guesses) st L.hints [] (.exit L.final) hs L.conds hR0 hrun hc
    have hrun' : runFuel p sys n st = .halt .ok s' := by
      have := hf (n - k)
      rwa [show k + (n - k) = n by omega] at this
    have hrod := run_rodata p hw hro n st (by unfold RegsWf; rw [hR0.nregs]; exact Nat.le_refl _)
    rw [hrun'] at hrod
    rw [hrun']
    simp only [Sym.Out.st] at hR
    have hreg : ∀ i, i < 11 → (L.finish env p st).regs[i]! = s'.regs[i]! := fun i hi => by
      rw [hR.regs i hi]
      show (L.final.regs.map _)[i]! = _
      rw [getElem!_pos (L.final.regs.map _) i (by rw [Array.size_map, hR.nsym]; exact hi), Array.getElem_map,
        getElem!_pos L.final.regs i (by rw [hR.nsym]; exact hi)]
    refine ⟨rfl, hR.pc.symm, ?_, ?_, ?_, fun _ => hreg 0 (by omega)⟩
    · show Int64.ofInt (st.cu.toInt - L.final.used) = s'.cu
      rw [← hR.cu, Int64.ofInt_toInt]
    · exact (Array.eq_empty_of_size_eq_zero (by rw [hR.nframes, hfr])).symm
    · have e1 := render_eq (r := st.mem.stack) (hR.stack.vaddr.trans hR0.stack.vaddr.symm) (hR.stack.size.trans hR0.stack.size.symm)
        (hR.stack.writable.trans hR0.stack.writable.symm) fun j hj => hR.stack.bytes j (by rw [← hR0.stack.size]; exact hj)
      have e2 := render_eq (r := st.mem.heap) (hR.heap.vaddr.trans hR0.heap.vaddr.symm) (hR.heap.size.trans hR0.heap.size.symm)
        (hR.heap.writable.trans hR0.heap.writable.symm) fun j hj => hR.heap.bytes j (by rw [← hR0.heap.size]; exact hj)
      have e3 := render_eq (r := st.mem.input) (hR.input.vaddr.trans hR0.input.vaddr.symm) (hR.input.size.trans hR0.input.size.symm)
        (hR.input.writable.trans hR0.input.writable.symm) fun j hj => hR.input.bytes j (by rw [← hR0.input.size]; exact hj)
      have e4 : (Array.range st.mem.extRegions.size).map (fun i => render (envOf p st) (st.mem.extRegions[i]!)
          (L.final.cell (ctxOf env p) (.ext i))) = s'.mem.extRegions := by
        apply Array.ext
        · rw [Array.size_map, Array.size_range, hR.next, hR0.next]
        · intro i h1 h2
          have hi : i < (ctxOf env p).ext.size := by rw [← hR.next]; exact h2
          rw [Array.getElem_map, Array.getElem_range, ← getElem!_pos s'.mem.extRegions i h2]
          have a := hR.ext i hi
          have b := hR0.ext i hi
          exact render_eq (a.vaddr.trans b.vaddr.symm) (a.size.trans b.size.symm) (a.writable.trans b.writable.symm)
            fun j hj => a.bytes j (by rw [← b.size]; exact hj)
      have e0 : s'.mem.rodata = st.mem.rodata := hrod
      show GuestMem.mk _ _ _ _ _ = _
      rw [e1, e2, e3, e4, ← e0]
  · cases hL

/-! ## 7. The plan -/

/-- A prefix, and for the rest a tree of paths. What the tree does not hold, `pruneResumeBase` of the program runs. -/
structure HybridPlan where
  env : SlotEnv
  pre : SparseFastPlan
  tape : FissionTape
  tree : Tree
  leaves : Array Leaf

/-- The conditions of leaf `i` are among what the tree knows. -/
def HybridPlan.leafOk (H : HybridPlan) (ver : Version) (i : Nat) (F : List (W × Bool)) : Bool :=
  match H.leaves[i]? with
  | some L => L.conds.all fun c => match condW ver c with
    | some q => F.contains q
    | none => false
  | none => false

/-- **The certificate.** `P` is the program that runs, `p` the one it was made from. -/
def HybridPlan.check (H : HybridPlan) (c : SyscallCfg) (allow : UInt32 → Bool) (M : SysModel) (P : PackedIrProg) (p : VerifiedProgram) : Bool :=
  (match evalFastPrefix c allow M H.env P true H.pre.steps with
   | some plan => checkSparseFastPlan H.env plan H.pre
   | none => false) &&
  entryOk H.env && H.leaves.all (Leaf.ok H.env p) &&
  chkTree (H.leafOk p.version) H.tree (H.tape.consts.map fun x => some (.k x)) []

/-- One shared residual per plan/program pair. The thunk is forced on the
    first funded miss. Its type ties the cache to the exact resume PC. -/
structure HybridPlan.Prepared (H : HybridPlan) (P : PackedIrProg) where
  residual : Thunk PackedIrProg
  correct : residual.get = pruneResumeBase P H.pre.resumePc

def HybridPlan.prepare (H : HybridPlan) (P : PackedIrProg) : H.Prepared P :=
  ⟨Thunk.mk fun _ => pruneResumeBase P H.pre.resumePc, rfl⟩

/-- Behind the prefix, the pruned program; without the units for the prefix, the program. -/
def HybridPlan.Prepared.rest {H : HybridPlan} {P : PackedIrProg} (R : H.Prepared P)
    (sys : SyscallHandler) (f : Nat) (st : VmState) : StepOutcome :=
  if (H.pre.cuCost : Int) ≤ st.cu.toInt then
    packedSemantics.runFuel R.residual.get sys f (H.pre.apply st (Int64.ofInt (st.cu.toInt - H.pre.cuCost)))
  else packedSemantics.runFuel P sys (H.pre.steps + f) st

def HybridPlan.rest (H : HybridPlan) (P : PackedIrProg) : SyscallHandler → Nat → VmState → StepOutcome :=
  (H.prepare P).rest

/-- The leaf a call ends in, when the tree holds it and the units reach. -/
def HybridPlan.hit (H : HybridPlan) (Ps : Array Prog) (st : VmState) : Option Nat :=
  (runTree Ps H.tape (sparse st.mem) H.tree { vals := H.tape.consts }).bind fun q =>
    if ((H.leaves.getD q.1 default).final.used : Int) ≤ st.cu.toInt then some q.1 else none

/-- **The run of a call that the environment describes**, with fuel `f` behind the prefix. -/
def HybridPlan.Prepared.exec {H : HybridPlan} {P : PackedIrProg} (R : H.Prepared P)
    (p : VerifiedProgram) (Ps : Array Prog) (sys : SyscallHandler) (f : Nat) (st : VmState) : StepOutcome :=
  match H.hit Ps st with
  | some i => .halt .ok ((H.leaves.getD i default).finish H.env p st)
  | none => R.rest sys f st

def HybridPlan.exec (H : HybridPlan) (P : PackedIrProg) :=
  (H.prepare P).exec

/-- `P` does what `p` does. -/
def Refines (P : PackedIrProg) (p : VerifiedProgram) (sys : SyscallHandler) : Prop :=
  ∀ f s, OutcomeObsEq (packedSemantics.runFuel P sys f s) (runFuel p sys f s)

theorem refines_lift {p : VerifiedProgram} (h : LiftExact p) (sys : SyscallHandler) : Refines (liftVerifiedProgram p) p sys :=
  fun f s => .of_eq (runPackedIrFuel_lift_eq_sbpf p h sys f s)

/-- What the host promises of its system calls. -/
structure HostOk (c : SyscallCfg) (allow : UInt32 → Bool) (M : SysModel) (p : VerifiedProgram) (sys : SyscallHandler) : Prop where
  model : M.Sound sys
  exact : Exact c allow sys
  frames : SyscallPcWf sys
  mem : ∃ sv, Sym.SysOkOn memKeys p.cfg sv 1 {} sys
  rodata : KeepsRodata sys

/-- The reference handler keeps these promises, with its memory calls in the prefix. -/
theorem hostOk_builtin (c : SyscallCfg) {p : VerifiedProgram} (hv : c.vm = p.cfg) (ha : c.checkAligned = true) (hd : c.stackHeight = 1)
    (hc : c.crypto = {}) : HostOk c (fun h => memKeys.contains h) (memModel c) p (solanaBuiltinSyscallHandler c) where
  model := memModel_sound c
  exact h s s' hm hs := by
    unfold slotHandler at hs
    split at hs
    · rename_i e; rcases e with rfl | rfl <;> exact absurd hm (by decide)
    · exact hs
  frames := solanaBuiltinSyscallHandler_pcWf c
  mem := ⟨c.sysvars, by have := Sym.sys_ok_builtin_on memKeys c ha; rwa [hv, hd, hc] at this⟩
  rodata h s hr := by
    cases e : solanaBuiltinSyscallHandler c h s with
    | cont s' => exact (solanaBuiltin_keeps hr (.inl e)).1.rodata
    | halt x s' => exact (solanaBuiltin_keeps hr (.inr ⟨_, e⟩)).1.rodata

private theorem apply_regs_size (m0 : GuestMem) :
    ∀ (ps : List RegBytePatch) (regs : Array UInt64), (ps.foldl (applyRegPatch m0) regs).size = regs.size
  | [], _ => rfl
  | p :: ps, regs => by simp only [List.foldl_cons, apply_regs_size, applyRegPatch, array_set_bang_size]

/-- **The handover keeps the prefix**: the pruned program, entered behind the prefix in the patched state, ends as the program does
that started at its beginning. -/
theorem handover_sound {c : SyscallCfg} {allow : UInt32 → Bool} {M : SysModel} {env : SlotEnv} {P : PackedIrProg} {plan : FastPrefixPlan}
    {sp : SparseFastPlan} (heval : evalFastPrefix c allow M env P true sp.steps = some plan) (hsp : checkSparseFastPlan env plan sp = true)
    {sys : SyscallHandler} (hM : M.Sound sys) (hX : Exact c allow sys) (hsys : SyscallPcWf sys) {st : VmState} (hm : env.Matches st)
    (hcu : (sp.cuCost : Int) ≤ st.cu.toInt) {cu : Int64} (hd : cu.toInt = st.cu.toInt - sp.cuCost) (f : Nat) :
    OutcomeObsEq (packedSemantics.runFuel (pruneResumeBase P sp.resumePc) sys f (sp.apply st cu))
      (packedSemantics.runFuel P sys (sp.steps + f) st) := by
  have happ := checkSparseFastPlan_apply_eq_of_eval heval hsp hM hX hm hcu hd
  have hsp' := hsp
  unfold checkSparseFastPlan at hsp'
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hsp'
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨eSteps, _⟩, eCu⟩, _⟩, eBase⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := hsp'
  obtain ⟨hag, _, _, hrun⟩ := evalFastPrefix_run heval hM hX hm (by rw [← eCu]; exact hcu) (by rw [← eCu]; exact hd)
  have hentry : EntryState (resumeBase P sp.resumePc) (sp.apply st cu) :=
    { regsWf := by
        show 11 ≤ (sp.regPatches.foldl (applyRegPatch st.mem) sp.baseRegs).size
        rw [← Array.foldl_toList, apply_regs_size, eBase]
        exact Nat.le_refl 11
      pc := rfl
      frames := rfl }
  have h1 := pruneResumeBase_run P sp.resumePc sys hsys f (sp.apply st cu) hentry
  have h2 := resumeBase_run P sp.resumePc hag sys f (sp.apply st cu)
  have h3 := DirectEntries.run_eq P sys (everywhere P.numSlots) hag f (sp.apply st cu)
  have h4 := DirectEntries.run_eq P sys (everywhere P.numSlots) hag (sp.steps + f) st
  refine h1.trans (h2.trans (h3.symm.trans ?_))
  show OutcomeObsEq (packedSemantics.runFuel (openBase P) sys f (sp.apply st cu)) _
  rw [happ, ← hrun f, ← eSteps]
  exact h4

/-- The longest path of the tree. -/
def HybridPlan.fuel (H : HybridPlan) : Nat := H.leaves.foldl (fun n L => max n L.fuel) 0

theorem HybridPlan.fuel_le (H : HybridPlan) {L : Leaf} (h : L ∈ H.leaves) : L.fuel ≤ H.fuel := by
  unfold HybridPlan.fuel
  rw [← Array.foldl_toList]
  have go : ∀ (l : List Leaf) (n : Nat), n ≤ l.foldl (fun n L => max n L.fuel) n ∧ ∀ L ∈ l, L.fuel ≤ l.foldl (fun n L => max n L.fuel) n := by
    intro l
    induction l with
    | nil => intro n; exact ⟨Nat.le_refl _, fun _ h => by cases h⟩
    | cons x l ih =>
      intro n
      obtain ⟨h1, h2⟩ := ih (max n x.fuel)
      refine ⟨by simp only [List.foldl_cons]; omega, fun L hL => ?_⟩
      rcases List.mem_cons.mp hL with rfl | hL
      · simp only [List.foldl_cons]; omega
      · exact h2 L hL
  exact (go _ 0).2 L (Array.mem_toList_iff.mpr h)

/-- **A call that the environment describes ends as the program ends it**: with the same exit code, units, memory (stack, heap, input and
every direct-mapped region) and `r0`; at a leaf of the tree, or in the pruned program behind the prefix, or in the program itself where the units do
not reach. -/
theorem hybridSemisym_exec_sound {c : SyscallCfg} {allow : UInt32 → Bool} {M : SysModel} {P : PackedIrProg} {p : VerifiedProgram} {H : HybridPlan}
    (hH : H.check c allow M P p = true) {sys : SyscallHandler} (hh : HostOk c allow M p sys) (hP : Refines P p sys) (Ps : Array Prog) {st : VmState}
    (hm : H.env.Matches st) {f : Nat} (hf : H.fuel ≤ H.pre.steps + f) :
    OutcomeObsEq (H.exec P p Ps sys f st) (runFuel p sys (H.pre.steps + f) st) := by
  simp only [HybridPlan.check, Bool.and_eq_true] at hH
  obtain ⟨⟨⟨hpre, hok⟩, hleaves⟩, htree⟩ := hH
  unfold HybridPlan.exec HybridPlan.Prepared.exec
  split
  rotate_left
  · rw [HybridPlan.Prepared.rest, HybridPlan.Prepared.correct]
    split
    · rename_i hcu
      split at hpre
      · rename_i plan heval
        refine (handover_sound heval hpre hh.model hh.exact hh.frames hm hcu ?_ f).trans (hP _ _)
        have h1 := Int64.le_toInt st.cu
        have h2 := Int64.toInt_lt st.cu
        exact Int64.toInt_ofInt_of_le (by omega) (by omega)
      · cases hpre
    · exact hP _ _
  · rename_i i hhit
    unfold HybridPlan.hit at hhit
    rw [sparse_eq] at hhit
    rw [Option.bind_eq_some_iff] at hhit
    obtain ⟨⟨i', r⟩, hr, hhit⟩ := hhit
    split at hhit
    rotate_left
    · cases hhit
    rename_i hcu
    cases hhit
    have h0 : Holds (view (flat st.mem)) (H.tape.consts.map fun x => some (W.k x)) { vals := H.tape.consts } := by
      refine ⟨by simp, fun i x hx => ?_⟩
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_map] at hx
      unfold TSt.v
      rw [Array.getD_eq_getD_getElem?]
      cases hg : H.tape.consts[i]? with
      | none => rw [hg] at hx; cases hx
      | some y => rw [hg] at hx; cases hx; rfl
    obtain ⟨F, hF, hK⟩ := chkTree_sound htree h0 (fun _ h => by cases h) hr
    unfold HybridPlan.leafOk at hF
    split at hF
    · rename_i L hL
      have hd : H.leaves.getD i' default = L := by rw [Array.getD_eq_getD_getElem?, hL]; rfl
      have hmem : L ∈ H.leaves := Array.mem_of_getElem? hL
      rw [hd] at hcu ⊢
      obtain ⟨sv, hsv⟩ := hh.mem
      refine Leaf.sound (Array.all_eq_true_iff_forall_mem.mp hleaves L hmem) hok hsv hh.frames hh.rodata hm hcu (fun c hc => ?_)
        (Nat.le_trans (H.fuel_le hmem) hf)
      have := List.all_eq_true.mp hF c hc
      split at this
      · rename_i q hq
        exact condW_holds (ρ := envOf p st) hq (hK q (by simpa using this))
      · cases this
    · cases hF

/-- Dispatch on a funded miss enters the pruned program at the resume
state, with the recorded prefix cost subtracted once. This equation holds even
for unchecked plans. See `handover_sound` and `hybridSemisym_exec_sound` for
the checked relation to guest execution. It does not measure host work. -/
theorem HybridPlan.exec_miss {H : HybridPlan} {Ps : Array Prog} {st : VmState} (h : H.hit Ps st = none) (hcu : (H.pre.cuCost : Int) ≤ st.cu.toInt)
    (P : PackedIrProg) (p : VerifiedProgram) (sys : SyscallHandler) (f : Nat) :
    H.exec P p Ps sys f st = packedSemantics.runFuel (pruneResumeBase P H.pre.resumePc) sys f
      (H.pre.apply st (Int64.ofInt (st.cu.toInt - H.pre.cuCost))) := by
  unfold HybridPlan.exec HybridPlan.Prepared.exec HybridPlan.Prepared.rest
  rw [h]
  exact ite_eq_left hcu

/-! ## 8. The environment, tested -/

def regionB (mk : ByteArray) (a t : MemRegion) : Bool :=
  decide (a.vaddr = t.vaddr) && a.writable == t.writable && decide (a.data.size = t.data.size) && decide (mk.size = t.data.size) &&
  allBelow (fun i => mk.get! i != 0 || a.data.get! i == t.data.get! i) t.data.size

theorem regionB_sound {mk : ByteArray} {a t : MemRegion} (h : regionB mk a t = true) : RegionRel mk a t := by
  simp only [regionB, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  refine ⟨h1, h2, h3, h4, fun i hi h0 => ?_⟩
  have := allBelow_spec _ _ h5 i hi
  simpa [h0] using this

/-- **The guards of the prefix**: everything the environment fixes, compared. -/
def guards (env : SlotEnv) (st : VmState) : Bool :=
  let t := env.template
  let T := env.marks
  decide (st.pc = t.pc) && decide (st.frames.size = 0) && decide (t.frames.size = 0) && decide (T.fm.size = 0) &&
  decide (st.regs.size = t.regs.size) && decide (t.regs.size = 11) && decide (11 ≤ T.regs.size) &&
  allBelow (fun r => T.regs.get! r != 0 || st.regs[r]! == t.regs[r]!) 11 &&
  regionB T.stack st.mem.stack t.mem.stack && regionB T.input st.mem.input t.mem.input && regionB T.heap st.mem.heap t.mem.heap &&
  (decide (st.mem.rodata.vaddr = t.mem.rodata.vaddr) && decide (st.mem.rodata.data = t.mem.rodata.data) &&
    st.mem.rodata.writable == t.mem.rodata.writable) &&
  decide (st.mem.extRegions.size = t.mem.extRegions.size) && decide (T.ext.size = t.mem.extRegions.size) &&
  allBelow (fun i => regionB (T.ext[i]!) (st.mem.extRegions[i]!) (t.mem.extRegions[i]!)) t.mem.extRegions.size

theorem guards_sound {env : SlotEnv} {st : VmState} (h : guards env st = true) : env.Matches st := by
  simp only [guards, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, ⟨⟨r1, r2⟩, r3⟩⟩, h13⟩, h14⟩, h15⟩ := h
  refine ⟨h1, ⟨by rw [h2, h3], by rw [h4, h3], fun i hi => absurd hi (by omega)⟩, ⟨h5, Nat.le_of_eq h6.symm, h7, fun r hr => ?_⟩, ?_⟩
  · by_cases hi : r.toNat < 11
    · have := allBelow_spec _ _ h8 r.toNat hi
      unfold Marks.reg at hr
      simpa [hr] using this
    · rw [getElem!_neg st.regs r.toNat (by omega), getElem!_neg env.template.regs r.toNat (by omega)]
  · refine ⟨regionB_sound h9, regionB_sound h10, regionB_sound h11, ?_, h13, h14, fun i hi => regionB_sound (allBelow_spec _ _ h15 i hi)⟩
    cases hs : st.mem.rodata; cases ht : env.template.mem.rodata
    rw [hs, ht] at r1 r2 r3
    simp only at r1 r2 r3
    subst r1 r2 r3; rfl

/-- **Any call**: the plan where its guards hold, the program where not. -/
def HybridPlan.Prepared.run {H : HybridPlan} {P : PackedIrProg} (R : H.Prepared P)
    (p : VerifiedProgram) (Ps : Array Prog) (sys : SyscallHandler) (f : Nat) (st : VmState) : StepOutcome :=
  if guards H.env st then R.exec p Ps sys f st else packedSemantics.runFuel P sys (H.pre.steps + f) st

def HybridPlan.run (H : HybridPlan) (P : PackedIrProg) :=
  (H.prepare P).run

theorem HybridPlan.Prepared.run_eq {H : HybridPlan} {P : PackedIrProg} (R : H.Prepared P) :
    R.run = H.run P := by
  funext p Ps sys f st
  simp only [HybridPlan.run, Prepared.run, Prepared.exec, Prepared.rest, Prepared.correct]

/-- **Any call ends as the program ends it.** -/
theorem hybridSemisym_run_sound {c : SyscallCfg} {allow : UInt32 → Bool} {M : SysModel} {P : PackedIrProg} {p : VerifiedProgram} {H : HybridPlan}
    (hH : H.check c allow M P p = true) {sys : SyscallHandler} (hh : HostOk c allow M p sys) (hP : Refines P p sys) (Ps : Array Prog) (st : VmState)
    {f : Nat} (hf : H.fuel ≤ H.pre.steps + f) :
    OutcomeObsEq (H.run P p Ps sys f st) (runFuel p sys (H.pre.steps + f) st) := by
  unfold HybridPlan.run HybridPlan.Prepared.run
  split
  · rename_i hg; exact hybridSemisym_exec_sound hH hh hP Ps (guards_sound hg) hf
  · exact hP _ _

/-! ## 9. Batches -/

section Batch
open Trjitt.Decompile.FastLane Trjitt.Decompile.PoolFission
variable {τ O A : Type}

/-- How a transaction enters the program and what its end does to the bank. `leave` sees of the end what `OutcomeObsEq` compares. -/
structure Marshal (τ O : Type) where
  enter : τ → BankState → VmState
  leave : τ → BankState → StepOutcome → BankState × O
  leave_obs : ∀ t b o o', OutcomeObsEq o o' → leave t b o = leave t b o'

/-- Bind the residual before constructing the per-transaction function.
    Returning the fission record keeps preparation outside the closure even
    after the compiler eta-expands function-valued declarations. -/
def HybridPlan.batchFission (H : HybridPlan) (P : PackedIrProg) (p : VerifiedProgram)
    (Ps : Array Prog) (sys : SyscallHandler) (f : Nat) (K : Marshal τ O) (L : Acc A)
    (failed : O → Bool) (hotKeys : List Pubkey) :=
  let R := H.prepare P
  closureFission L (fun t b => some (K.leave t b (R.run p Ps sys f (K.enter t b)))) failed hotKeys

/-- **A batch on shared accounts.** Phase 1 leaves for each transaction the plan's run as a function of the shared value, phase 2 passes that value
through the transactions in their order, and each run ends at a leaf, in the pruned program behind the prefix, or in the program, as its own bytes say.
The bank and the outcomes are those of the transactions executed one after another by the program. -/
theorem hybridSemisym_batch_fission_sound {c : SyscallCfg} {allow : UInt32 → Bool} {M : SysModel} {P : PackedIrProg} {p : VerifiedProgram} {H : HybridPlan}
    (hH : H.check c allow M P p = true) {sys : SyscallHandler} (hh : HostOk c allow M p sys) (hP : Refines P p sys) (Ps : Array Prog)
    {f : Nat} (hf : H.fuel ≤ H.pre.steps + f) (S : Sem τ O) (K : Marshal τ O)
    (hS : ∀ b t, S.step b t = K.leave t b (runFuel p sys (H.pre.steps + f) (K.enter t b)))
    (L : Acc A) (failed : O → Bool) (hotKeys : List Pubkey) (wfL : BankState → Bool) (bank0 : BankState) (txs : List τ)
    (hwfL : ∀ g, wfL g = true → L.wf g) (hkeys : ∀ k, L.keys k = true → k ∈ hotKeys)
    (hdisj : txs.Pairwise fun a b => ∀ k, S.writes a k = true → S.reads b k = true → L.keys k = true) :
    seqExec S bank0 txs =
      fissionBatchExec S L Acc.none DeltaAlg.none
        (H.batchFission P p Ps sys f K L failed hotKeys)
        (onLensB L wfL hotKeys bank0) (fun _ _ => true) bank0 txs := by
  unfold HybridPlan.batchFission
  refine closure_fission_batch_sound S L _ failed hotKeys wfL bank0 txs hwfL hkeys hdisj fun t _ s r hr => ?_
  cases hr
  rw [hS]
  exact (K.leave_obs _ _ _ _ (hybridSemisym_run_sound hH hh hP Ps _ hf)).symm

end Batch

end Trjitt.Decompile.SlotSpecFission

#trjitt_verify_axioms Trjitt.Decompile.SlotSpecFission.guards_sound
#trjitt_verify_axioms Trjitt.Decompile.SlotSpecFission.chkTree_sound
#trjitt_verify_axioms Trjitt.Decompile.SlotSpecFission.Leaf.sound
#trjitt_verify_axioms Trjitt.Decompile.SlotSpecFission.hostOk_builtin
#trjitt_verify_axioms Trjitt.Decompile.SlotSpecFission.handover_sound
#trjitt_verify_axioms Trjitt.Decompile.SlotSpecFission.hybridSemisym_exec_sound
#trjitt_verify_axioms Trjitt.Decompile.SlotSpecFission.hybridSemisym_run_sound
#trjitt_verify_axioms Trjitt.Decompile.SlotSpecFission.hybridSemisym_batch_fission_sound
