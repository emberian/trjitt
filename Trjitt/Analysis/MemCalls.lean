import Trjitt.Analysis.Domain
import Trjitt.Ir.SlotSpecSys
import Trjitt.Decompile.Contract

/-!
# The memory host calls of the reference handler (`Trjitt.Analysis`)

Facts about `sol_memcpy_`, `sol_memmove_`, `sol_memset_` and `sol_memcmp_` as
`Trjitt.SvmSyscalls.solanaBuiltinSyscallHandler` implements them, in the form the static
analysis consumes:

* `builtin_mem_eq`: such a call charges `memOpCuCost r3` and then applies `memEffect`, a
  function of the four argument registers and guest memory alone;
* `memModel` / `memCall_rel`: the abstract successor (template and markers) of a call that
  returns, built on `Trjitt.Ir.SlotSpec.builtinModel`; `sol_memcmp_` over marked bytes marks its
  four result bytes;
* `memEffect_frame`: a call writes input bytes only inside `memWriteOf`;
* `memEffect_setInput`: replacing input bytes outside `memReadsOf` changes nothing but the
  input bytes the call leaves behind, and those agree wherever the call wrote.
-/

namespace Trjitt.Analysis

open Trjitt.Sbpf Trjitt.Ir.SlotSpec Trjitt.SvmSyscalls

/-! ## Replacing the input bytes -/

/-- `m` with its input bytes replaced. -/
def setInput (m : GuestMem) (d : ByteArray) : GuestMem :=
  { m with input := { m.input with data := d } }

/-- `s` with its input bytes replaced. -/
def withInput (s : VmState) (d : ByteArray) : VmState :=
  { s with mem := { s.mem with input := { s.mem.input with data := d } } }

def mapVm (f : VmState → VmState) : StepOutcome → StepOutcome
  | .cont s => .cont (f s)
  | .halt c s => .halt c (f s)

/-! ## Byte ranges -/

private theorem byteArray_ext_get! {a b : ByteArray} (hsz : a.size = b.size)
    (h : ∀ i, i < a.size → a.get! i = b.get! i) : a = b := by
  apply ByteArray.ext
  apply Array.ext hsz
  intro i h1 h2
  have := h i h1
  show a.data[i] = b.data[i]
  have e1 : a.get! i = a.data[i] := getElem!_pos a.data i h1
  have e2 : b.get! i = b.data[i] := getElem!_pos b.data i h2
  rw [← e1, ← e2]; exact this

/-- A copy leaves every byte outside the destination range alone. -/
theorem blit_get!_out (dst : ByteArray) (dOff : Nat) (src : ByteArray) (sOff len i : Nat)
    (h : i < dOff ∨ dOff + len ≤ i) :
    (blitBytesSlice dst dOff src sOff len).get! i = dst.get! i := by
  by_cases hc : sOff + len ≤ src.size ∧ dOff + len ≤ dst.size
  · by_cases hi : i < dst.size
    · rw [blit_get! dst dOff src sOff len i hc.1 hc.2 hi, ite_of_not (by omega)]
    · rw [get!_oob _ _ (by rw [blitBytesSlice_size]; exact hi), get!_oob _ _ hi]
  · have hb : (decide (sOff + len ≤ src.size) && decide (dOff + len ≤ dst.size)) = false := by
      simpa using hc
    unfold blitBytesSlice
    simp only [hb, Bool.false_eq_true, ↓reduceIte]

/-- A copy depends on its source only through the copied range. -/
theorem blit_congr_src (dst : ByteArray) (dOff : Nat) (src src' : ByteArray) (sOff len : Nat)
    (hsz : src'.size = src.size)
    (h : ∀ k, k < len → src'.get! (sOff + k) = src.get! (sOff + k)) :
    blitBytesSlice dst dOff src' sOff len = blitBytesSlice dst dOff src sOff len := by
  by_cases hc : sOff + len ≤ src.size ∧ dOff + len ≤ dst.size
  · refine byteArray_ext_get! (by rw [blitBytesSlice_size, blitBytesSlice_size]) ?_
    intro i hi
    rw [blitBytesSlice_size] at hi
    rw [blit_get! dst dOff src' sOff len i (by rw [hsz]; exact hc.1) hc.2 hi,
        blit_get! dst dOff src sOff len i hc.1 hc.2 hi]
    by_cases hr : dOff ≤ i ∧ i < dOff + len
    · rw [ite_of_pos hr, ite_of_pos hr]
      exact h (i - dOff) (by omega)
    · rw [ite_of_not hr, ite_of_not hr]
  · have hb : (decide (sOff + len ≤ src.size) && decide (dOff + len ≤ dst.size)) = false := by
      simpa using hc
    have hb' : (decide (sOff + len ≤ src'.size) && decide (dOff + len ≤ dst.size)) = false := by
      rw [hsz]; exact hb
    unfold blitBytesSlice
    simp only [hb, hb', Bool.false_eq_true, ↓reduceIte]

/-! ## The four calls as a function of registers and memory -/

/-- The hashes of `sol_memcpy_`, `sol_memmove_`, `sol_memset_`, `sol_memcmp_`. -/
def isMemHash (h : UInt32) : Bool :=
  h == SYS_SOL_MEMCPY || h == SYS_SOL_MEMMOVE || h == SYS_SOL_MEMSET || h == SYS_SOL_MEMCMP

theorem isMemHash_cases {h : UInt32} (hh : isMemHash h = true) :
    h = SYS_SOL_MEMCPY ∨ h = SYS_SOL_MEMMOVE ∨ h = SYS_SOL_MEMSET ∨ h = SYS_SOL_MEMCMP := by
  simp only [isMemHash, Bool.or_eq_true, beq_iff_eq] at hh
  rcases hh with ((h1 | h1) | h1) | h1
  · exact Or.inl h1
  · exact Or.inr (Or.inl h1)
  · exact Or.inr (Or.inr (Or.inl h1))
  · exact Or.inr (Or.inr (Or.inr h1))

/-- What a memory call does to guest memory once its compute units are charged; an error is
    the exit code the call stops the program with. -/
def memEffect (c : SyscallCfg) (h : UInt32) (r1 r2 r3 r4 : UInt64) (m : GuestMem) :
    Except ExitCode GuestMem :=
  if h == SYS_SOL_MEMSET then
    match fillGuestSlice c.vm m r1 r3 r2.toUInt8 with
    | none => .error .accessViolation
    | some m' => .ok m'
  else if h == SYS_SOL_MEMCMP then
    match resolveReadSlice c.vm m r1 r3 with
    | none => .error .accessViolation
    | some (b1, off1) =>
      match resolveReadSlice c.vm m r2 r3 with
      | none => .error .accessViolation
      | some (b2, off2) =>
        match writeGuestSlice c.vm m r4
            (le32Bytes (compareBytesDiffAt b1 off1 b2 off2 r3.toNat).toUInt32) with
        | none => .error .accessViolation
        | some m' => if !hostAligned c m r4 4 4 then .error .syscallAbort else .ok m'
  else if h == SYS_SOL_MEMCPY && (r3 > 0 && absDiffU64 r1 r2 < r3) then .error .syscallAbort
  else
    match resolveReadSlice c.vm m r2 r3 with
    | none => .error .accessViolation
    | some (srcBuf, srcOff) =>
      match blitGuestSliceFrom c.vm m r1 srcBuf srcOff r3 with
      | none => .error .accessViolation
      | some m' => .ok m'

/-- A memory call of the reference handler: charge `memOpCuCost r3`, then `memEffect`, then
    `r0 := 0`. -/
def memCall (c : SyscallCfg) (h : UInt32) (st : VmState) : StepOutcome :=
  match consumeCu st (memOpCuCost (st.getReg 3)) with
  | none => .halt .outOfCompute { st with cu := -1 }
  | some st1 =>
    match memEffect c h (st.getReg 1) (st.getReg 2) (st.getReg 3) (st.getReg 4) st1.mem with
    | .error e => .halt e st1
    | .ok m' => .cont (({ st1 with mem := m' } : VmState).setReg 0 0)

theorem builtin_mem_eq (c : SyscallCfg) (h : UInt32) (hh : isMemHash h = true) (st : VmState) :
    solanaBuiltinSyscallHandler c h st = memCall c h st := by
  have a1 : (SYS_SOL_MEMCPY == SYS_ABORT) = false := by decide
  have a2 : (SYS_SOL_MEMCPY == SYS_SOL_PANIC) = false := by decide
  have a3 : (SYS_SOL_MEMCPY == SYS_SOL_LOG) = false := by decide
  have a4 : (SYS_SOL_MEMCPY == SYS_SOL_LOG_64 || SYS_SOL_MEMCPY == SYS_SOL_LOG_COMPUTE_UNITS) =
      false := by decide
  have a5 : (SYS_SOL_MEMCPY == SYS_SOL_MEMCPY) = true := by decide
  have a6 : (SYS_SOL_MEMCPY == SYS_SOL_MEMSET) = false := by decide
  have a7 : (SYS_SOL_MEMCPY == SYS_SOL_MEMCMP) = false := by decide
  have b1 : (SYS_SOL_MEMMOVE == SYS_ABORT) = false := by decide
  have b2 : (SYS_SOL_MEMMOVE == SYS_SOL_PANIC) = false := by decide
  have b3 : (SYS_SOL_MEMMOVE == SYS_SOL_LOG) = false := by decide
  have b4 : (SYS_SOL_MEMMOVE == SYS_SOL_LOG_64 || SYS_SOL_MEMMOVE == SYS_SOL_LOG_COMPUTE_UNITS) =
      false := by decide
  have b5 : (SYS_SOL_MEMMOVE == SYS_SOL_MEMCPY) = false := by decide
  have b6 : (SYS_SOL_MEMMOVE == SYS_SOL_MEMMOVE) = true := by decide
  have b7 : (SYS_SOL_MEMMOVE == SYS_SOL_MEMSET) = false := by decide
  have b8 : (SYS_SOL_MEMMOVE == SYS_SOL_MEMCMP) = false := by decide
  have c1 : (SYS_SOL_MEMSET == SYS_ABORT) = false := by decide
  have c2 : (SYS_SOL_MEMSET == SYS_SOL_PANIC) = false := by decide
  have c3 : (SYS_SOL_MEMSET == SYS_SOL_LOG) = false := by decide
  have c4 : (SYS_SOL_MEMSET == SYS_SOL_LOG_64 || SYS_SOL_MEMSET == SYS_SOL_LOG_COMPUTE_UNITS) =
      false := by decide
  have c5 : (SYS_SOL_MEMSET == SYS_SOL_MEMCPY) = false := by decide
  have c6 : (SYS_SOL_MEMSET == SYS_SOL_MEMMOVE) = false := by decide
  have c7 : (SYS_SOL_MEMSET == SYS_SOL_MEMSET) = true := by decide
  have d1 : (SYS_SOL_MEMCMP == SYS_ABORT) = false := by decide
  have d2 : (SYS_SOL_MEMCMP == SYS_SOL_PANIC) = false := by decide
  have d3 : (SYS_SOL_MEMCMP == SYS_SOL_LOG) = false := by decide
  have d4 : (SYS_SOL_MEMCMP == SYS_SOL_LOG_64 || SYS_SOL_MEMCMP == SYS_SOL_LOG_COMPUTE_UNITS) =
      false := by decide
  have d5 : (SYS_SOL_MEMCMP == SYS_SOL_MEMCPY) = false := by decide
  have d6 : (SYS_SOL_MEMCMP == SYS_SOL_MEMMOVE) = false := by decide
  have d7 : (SYS_SOL_MEMCMP == SYS_SOL_MEMSET) = false := by decide
  have d8 : (SYS_SOL_MEMCMP == SYS_SOL_MEMCMP) = true := by decide
  unfold solanaBuiltinSyscallHandler memCall memEffect
  rcases isMemHash_cases hh with rfl | rfl | rfl | rfl
  · simp only [a1, a2, a3, a4, a5, a6, a7, Bool.false_eq_true, ↓reduceIte, Bool.true_and]
    cases hc : consumeCu st (memOpCuCost (st.getReg 3)) with
    | none => rfl
    | some st1 =>
      dsimp only
      cases hov : (decide (st.getReg 3 > 0) && decide (absDiffU64 (st.getReg 1) (st.getReg 2) <
          st.getReg 3)) with
      | true => simp only [↓reduceIte]
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        cases hr : resolveReadSlice c.vm st1.mem (st.getReg 2) (st.getReg 3) with
        | none => rfl
        | some p =>
          obtain ⟨sb, so⟩ := p
          dsimp only
          cases hb : blitGuestSliceFrom c.vm st1.mem (st.getReg 1) sb so (st.getReg 3) <;> rfl
  · simp only [b1, b2, b3, b4, b5, b6, b7, b8, Bool.false_eq_true, ↓reduceIte, Bool.false_and]
    cases hc : consumeCu st (memOpCuCost (st.getReg 3)) with
    | none => rfl
    | some st1 =>
      dsimp only
      cases hr : resolveReadSlice c.vm st1.mem (st.getReg 2) (st.getReg 3) with
      | none => rfl
      | some p =>
        obtain ⟨sb, so⟩ := p
        dsimp only
        cases hb : blitGuestSliceFrom c.vm st1.mem (st.getReg 1) sb so (st.getReg 3) <;> rfl
  · simp only [c1, c2, c3, c4, c5, c6, c7, Bool.false_eq_true, ↓reduceIte]
    cases hc : consumeCu st (memOpCuCost (st.getReg 3)) with
    | none => rfl
    | some st1 =>
      dsimp only
      cases hf : fillGuestSlice c.vm st1.mem (st.getReg 1) (st.getReg 3) (st.getReg 2).toUInt8 <;>
        rfl
  · simp only [d1, d2, d3, d4, d5, d6, d7, d8, Bool.false_eq_true, ↓reduceIte]
    cases hc : consumeCu st (memOpCuCost (st.getReg 3)) with
    | none => rfl
    | some st1 =>
      dsimp only
      cases hr1 : resolveReadSlice c.vm st1.mem (st.getReg 1) (st.getReg 3) with
      | none => rfl
      | some p1 =>
        obtain ⟨b1', o1⟩ := p1
        dsimp only
        cases hr2 : resolveReadSlice c.vm st1.mem (st.getReg 2) (st.getReg 3) with
        | none => rfl
        | some p2 =>
          obtain ⟨b2', o2⟩ := p2
          dsimp only
          cases hw : writeGuestSlice c.vm st1.mem (st.getReg 4)
              (le32Bytes (compareBytesDiffAt b1' o1 b2' o2 (st.getReg 3).toNat).toUInt32) with
          | none => rfl
          | some m' =>
            dsimp only
            cases hal : hostAligned c st1.mem (st.getReg 4) 4 4 <;> rfl

/-! ## Compute units and the call stack -/

theorem consumeCu_frames (st : VmState) (f : Array CallFrame) (cost : UInt64) :
    consumeCu { st with frames := f } cost =
      (consumeCu st cost).map fun x => { x with frames := f } := by
  show (if (st.cu < 0 || cost > st.cu.toUInt64) = true then none
        else some { ({ st with frames := f } : VmState) with
          cu := Int64.ofUInt64 (st.cu.toUInt64 - cost) }) =
      Option.map (fun x : VmState => { x with frames := f })
        (if (st.cu < 0 || cost > st.cu.toUInt64) = true then none
         else some { st with cu := Int64.ofUInt64 (st.cu.toUInt64 - cost) })
  cases (st.cu < 0 || cost > st.cu.toUInt64) <;> rfl

/-- A memory call does not look at the call stack. -/
theorem memCall_frames (c : SyscallCfg) (h : UInt32) (st : VmState) (f : Array CallFrame) :
    memCall c h { st with frames := f } =
      mapVm (fun x => { x with frames := f }) (memCall c h st) := by
  show (match consumeCu { st with frames := f } (memOpCuCost (st.getReg 3)) with
      | none => StepOutcome.halt .outOfCompute { ({ st with frames := f } : VmState) with cu := -1 }
      | some st1 =>
        match memEffect c h (st.getReg 1) (st.getReg 2) (st.getReg 3) (st.getReg 4) st1.mem with
        | .error e => .halt e st1
        | .ok m' => .cont (({ st1 with mem := m' } : VmState).setReg 0 0)) = _
  rw [consumeCu_frames]
  unfold memCall
  cases hc : consumeCu st (memOpCuCost (st.getReg 3)) with
  | none => rfl
  | some st1 =>
    dsimp only [Option.map]
    cases memEffect c h (st.getReg 1) (st.getReg 2) (st.getReg 3) (st.getReg 4) st1.mem <;> rfl

/-- A memory call that returns has charged exactly `memOpCuCost r3`, applied `memEffect` to
    the memory and set `r0 := 0`. -/
theorem memCall_cont {c : SyscallCfg} {h : UInt32} {st s' : VmState}
    (hs : memCall c h st = .cont s') :
    ∃ st1 m', consumeCu st (memOpCuCost (st.getReg 3)) = some st1 ∧
      memEffect c h (st.getReg 1) (st.getReg 2) (st.getReg 3) (st.getReg 4) st.mem = .ok m' ∧
      s' = (({ st1 with mem := m' } : VmState).setReg 0 0) := by
  unfold memCall at hs
  cases hc : consumeCu st (memOpCuCost (st.getReg 3)) with
  | none => rw [hc] at hs; cases hs
  | some st1 =>
    rw [hc] at hs
    dsimp only at hs
    have hmem : st1.mem = st.mem := by
      have := congrArg VmState.mem (Decompile.Contract.consume_some hc).1
      exact this
    rw [hmem] at hs
    cases he : memEffect c h (st.getReg 1) (st.getReg 2) (st.getReg 3) (st.getReg 4) st.mem with
    | error e => rw [he] at hs; cases hs
    | ok m' => rw [he] at hs; injection hs with hs; exact ⟨st1, m', rfl, rfl, hs.symm⟩

theorem memCall_cu {c : SyscallCfg} {h : UInt32} {st s' : VmState}
    (hs : memCall c h st = .cont s') :
    s'.cu.toInt = st.cu.toInt - (memOpCuCost (st.getReg 3)).toNat := by
  obtain ⟨st1, m', hc, _, rfl⟩ := memCall_cont hs
  exact (Decompile.Contract.consume_some hc).2.2

theorem memCall_cont_frames {c : SyscallCfg} {h : UInt32} {st s' : VmState}
    (hs : memCall c h st = .cont s') : s'.frames = st.frames := by
  obtain ⟨st1, m', hc, _, rfl⟩ := memCall_cont hs
  have := congrArg VmState.frames (Decompile.Contract.consume_some hc).1
  exact this

theorem memEffect_error_ne_ok {c : SyscallCfg} {h : UInt32} {r1 r2 r3 r4 : UInt64} {m : GuestMem}
    {e : ExitCode} (he : memEffect c h r1 r2 r3 r4 m = .error e) : e ≠ .ok := by
  unfold memEffect at he
  repeat' (split at he)
  all_goals (cases he; try (intro hc; cases hc))

/-- A memory call never stops the program with `ExitCode.ok`. -/
theorem memCall_halt_ne_ok {c : SyscallCfg} {h : UInt32} {st s' : VmState} {e : ExitCode}
    (hs : memCall c h st = .halt e s') : e ≠ .ok := by
  unfold memCall at hs
  cases hc : consumeCu st (memOpCuCost (st.getReg 3)) with
  | none => rw [hc] at hs; cases hs; intro h'; cases h'
  | some st1 =>
    rw [hc] at hs
    dsimp only at hs
    cases he : memEffect c h (st.getReg 1) (st.getReg 2) (st.getReg 3) (st.getReg 4) st1.mem with
    | error e' =>
      rw [he] at hs
      cases hs
      exact memEffect_error_ne_ok he
    | ok m' => rw [he] at hs; cases hs

/-! ## The abstract successor of a call that returns -/

/-- `sol_memcmp_` over possibly marked bytes: the template's result, marked. -/
def modelCmpMarked (c : SyscallCfg) (t : VmState) (T : Marks) : Option (VmState × Marks) :=
  if T.reg 1 = false ∧ T.reg 2 = false ∧ T.reg 3 = false ∧ T.reg 4 = false ∧
      (t.getReg 3 == 0) = false then
    match locR c.vm t.mem (t.getReg 1) (t.getReg 3) with
    | none => none
    | some (r1, o1) =>
      match locR c.vm t.mem (t.getReg 2) (t.getReg 3) with
      | none => none
      | some (r2, o2) =>
        match locateWrite c.vm t.mem (t.getReg 4) 4 with
        | none => none
        | some (d, od) =>
          if (d.region t.mem).writable then
            some ((({ t with mem :=
                      copyData t.mem d od (cmpBytes t.mem r1 o1 r2 o2 (t.getReg 3).toNat) 0 4 } :
                    VmState)).setReg 0 0,
                  (T.setDst d (fillBytes (T.dst d) od 4 1)).setReg 0 false)
          else none
  else none

theorem modelCmpMarked_sound (c : SyscallCfg) (s t : VmState) (T : Marks) (t' : VmState)
    (T' : Marks) (hrel : PrefixRel T s t) (hm : modelCmpMarked c t T = some (t', T'))
    (s' : VmState) (hs : solanaBuiltinSyscallHandler c SYS_SOL_MEMCMP s = .cont s') :
    PrefixRel T' s' t' := by
  obtain ⟨cu, b1, off1, b2, off2, mem', hr1, hr2, hw, rfl⟩ := builtin_cmp_cont c s s' hs
  unfold modelCmpMarked at hm
  split at hm
  rotate_left
  · cases hm
  rename_i hg
  obtain ⟨hm1, hm2, hm3, hm4, hz⟩ := hg
  have e3 : s.getReg 3 = t.getReg 3 := hrel.regs.vals 3 hm3
  have e4 : s.getReg 4 = t.getReg 4 := hrel.regs.vals 4 hm4
  rw [e3, e4] at hw
  split at hm
  · cases hm
  rename_i r1 o1 hl1
  split at hm
  · cases hm
  rename_i r2 o2 hl2
  split at hm
  · cases hm
  rename_i d od hlw
  split at hm
  rotate_left
  · cases hm
  rename_i hwr
  injection hm with hm; injection hm with ha hb'; subst ha; subst hb'
  obtain ⟨hd, hbD⟩ := locateWrite_cases c.vm t.mem _ _ d od hrel.mem.extT hlw
  have hD := hrel.mem.dstRel d hd
  have hwA : (d.region s.mem).writable = true := hD.writable.trans hwr
  have hlwA : locateWrite c.vm s.mem (t.getReg 4) 4 = some (d, od) := by
    rw [hrel.mem.locateWrite_eq]; exact hlw
  unfold writeGuestSlice at hw
  have h4a : ((le32Bytes (compareBytesDiffAt b1 off1 b2 off2
      (t.getReg 3).toNat).toUInt32).size == 0) = false := rfl
  have h4b : ¬ ((le32Bytes (compareBytesDiffAt b1 off1 b2 off2
      (t.getReg 3).toNat).toUInt32).size ≥ UInt64.size) := by
    rw [le32Bytes_size]; decide
  simp only [h4a, Bool.false_eq_true, ↓reduceIte, h4b] at hw
  have h4c : UInt64.ofNat (le32Bytes (compareBytesDiffAt b1 off1 b2 off2
      (t.getReg 3).toNat).toUInt32).size = 4 := rfl
  rw [h4c, blitGuestSliceFrom_some c.vm s.mem _ _ _ 4 (by decide) d od hlwA hwA] at hw
  injection hw with hw; subst hw
  refine hrel.ret0_mem cu _ (Marks.setDst_regs _ _ _) _ _ (hrel.mem.setSlice d hd _ _ _ ?_)
  have hbD4 : od + 4 ≤ (d.region t.mem).data.size := hbD
  have hmkD : (T.dst d).size = (d.region t.mem).data.size := hD.mkSize
  refine hD.blit od 0 4 _ _ _ (Nat.le_refl 4) (Nat.le_refl 4) hbD4 (fillBytes_size _ _ _ _)
    (fun k hk hmk => ?_) (fun i _ hr' => ?_)
  · rw [fill_get!, ite_of_pos ⟨by omega, by omega, by rw [hmkD]; omega⟩] at hmk
    exact absurd hmk (by decide)
  · rw [fill_get!, ite_of_not (fun hh => hr' ⟨hh.1, hh.2.1⟩)]

/-- The abstract successor of a memory call that returns: `builtinModel` of the slot
    specializer, and for `sol_memcmp_` over marked bytes the template's result, marked. -/
def memModel (c : SyscallCfg) : SysModel := fun h t T =>
  if h = SYS_SOL_MEMCMP then
    match modelCmp c t T with
    | some r => some r
    | none => modelCmpMarked c t T
  else if isMemHash h = true then builtinModel c h t T
  else none

theorem memModel_sound (c : SyscallCfg) :
    (memModel c).Sound (solanaBuiltinSyscallHandler c) := by
  intro h s t T t' T' hrel hm s' hs
  unfold memModel at hm
  split at hm
  · rename_i hh
    subst hh
    split at hm
    · rename_i r heq
      injection hm with hm
      subst hm
      exact modelCmp_sound c s t T _ _ hrel heq s' hs
    · exact modelCmpMarked_sound c s t T t' T' hrel hm s' hs
  · split at hm
    · exact builtinModel_sound c h s t T t' T' hrel hm s' hs
    · cases hm

/-- **A memory call that returns lands in the abstract successor.** The call stacks need only
    be related frame by frame: the call does not look at them. -/
theorem memCall_rel (c : SyscallCfg) (h : UInt32) (hh : isMemHash h = true) (fm : Array FMark)
    (T : Marks) (st tt : VmState) (hpc : st.pc = tt.pc)
    (hfr : FramesRel fm st.frames tt.frames) (hregs : RegsRel T st.regs tt.regs)
    (hmem : MemRel T st.mem tt.mem) (t' : VmState) (T' : Marks)
    (hm : memModel c h tt T = some (t', T')) (s' : VmState)
    (hs : solanaBuiltinSyscallHandler c h st = .cont s') :
    ARel { t := t', T := T', fm := fm } s' := by
  have hrel0 : PrefixRel T { st with frames := tt.frames } tt := ⟨hpc, rfl, hregs, hmem⟩
  rw [builtin_mem_eq c h hh] at hs
  have hs0 : solanaBuiltinSyscallHandler c h { st with frames := tt.frames } =
      .cont { s' with frames := tt.frames } := by
    rw [builtin_mem_eq c h hh, memCall_frames, hs]; rfl
  have hP := memModel_sound c h _ tt T t' T' hrel0 hm _ hs0
  have hfs : s'.frames = st.frames := memCall_cont_frames hs
  have hft : tt.frames = t'.frames := hP.frames
  exact ⟨hP.pc, by show FramesRel fm s'.frames t'.frames; rw [hfs, ← hft]; exact hfr,
    hP.regs, hP.mem⟩

/-! ## Input bytes a call writes -/

/-- The input region keeps its length, no external region appears, and every input byte
    outside the range `wr = (offset, length)` keeps its value. -/
structure InputFrame (wr : Option (Nat × Nat)) (m m' : GuestMem) : Prop where
  size  : m'.input.data.size = m.input.data.size
  ext   : m'.extRegions = m.extRegions
  bytes : ∀ i, (∀ o n, wr = some (o, n) → (i < o ∨ o + n ≤ i)) →
    m'.input.data.get! i = m.input.data.get! i

theorem InputFrame.refl (wr : Option (Nat × Nat)) (m : GuestMem) : InputFrame wr m m :=
  ⟨rfl, rfl, fun _ _ => rfl⟩

/-- Input range `(offset, length)` of a syscall write of `len` bytes at `vaddr`, when it lands
    in the input region. -/
def inputWriteAt (cfg : AgaveConfig) (m : GuestMem) (vaddr len : UInt64) : Option (Nat × Nat) :=
  match locateWrite cfg m vaddr len with
  | some (.input, o) => some (o, len.toNat)
  | _ => none

/-- Input range a memory call may write: the four result bytes at `r4` for `sol_memcmp_`, the
    `r3` bytes at `r1` otherwise. -/
def memWriteOf (cfg : AgaveConfig) (h : UInt32) (r1 r3 r4 : UInt64) (m : GuestMem) :
    Option (Nat × Nat) :=
  if h == SYS_SOL_MEMCMP then inputWriteAt cfg m r4 4 else inputWriteAt cfg m r1 r3

theorem blitGuest_frame {cfg : AgaveConfig} {m m' : GuestMem} {dst : UInt64} {src : ByteArray}
    {so : Nat} {n : UInt64} (hext : m.extRegions = #[])
    (h : blitGuestSliceFrom cfg m dst src so n = some m') :
    InputFrame (inputWriteAt cfg m dst n) m m' := by
  unfold blitGuestSliceFrom at h
  split at h
  · injection h with h; subst h; exact InputFrame.refl _ _
  · split at h
    · rename_i d off hl
      split at h
      · injection h with h; subst h
        obtain ⟨hd, _⟩ := locateWrite_cases cfg m dst n d off hext hl
        rcases hd with rfl | rfl | rfl
        · exact ⟨rfl, rfl, fun _ _ => rfl⟩
        · refine ⟨blitBytesSlice_size _ _ _ _ _, rfl, fun i hi => ?_⟩
          exact blit_get!_out _ _ _ _ _ _ (hi off n.toNat (by simp only [inputWriteAt, hl]))
        · exact ⟨rfl, rfl, fun _ _ => rfl⟩
      · cases h
    · cases h

theorem fillGuest_frame {cfg : AgaveConfig} {m m' : GuestMem} {dst n : UInt64} {v : UInt8}
    (hext : m.extRegions = #[]) (h : fillGuestSlice cfg m dst n v = some m') :
    InputFrame (inputWriteAt cfg m dst n) m m' := by
  unfold fillGuestSlice at h
  split at h
  · injection h with h; subst h; exact InputFrame.refl _ _
  · split at h
    · rename_i d off hl
      split at h
      · injection h with h; subst h
        obtain ⟨hd, _⟩ := locateWrite_cases cfg m dst n d off hext hl
        rcases hd with rfl | rfl | rfl
        · exact ⟨rfl, rfl, fun _ _ => rfl⟩
        · refine ⟨fillBytes_size _ _ _ _, rfl, fun i hi => ?_⟩
          have := hi off n.toNat (by simp only [inputWriteAt, hl])
          show (fillBytes m.input.data off n.toNat v).get! i = m.input.data.get! i
          rw [fill_get!, ite_of_not (fun hh => by omega)]
        · exact ⟨rfl, rfl, fun _ _ => rfl⟩
      · cases h
    · cases h

theorem writeGuest4_eq (cfg : AgaveConfig) (m : GuestMem) (dst : UInt64) (x : UInt32) :
    writeGuestSlice cfg m dst (le32Bytes x) = blitGuestSliceFrom cfg m dst (le32Bytes x) 0 4 := by
  unfold writeGuestSlice
  have h4a : ((le32Bytes x).size == 0) = false := rfl
  have h4b : ¬ ((le32Bytes x).size ≥ UInt64.size) := by rw [le32Bytes_size]; decide
  simp only [h4a, Bool.false_eq_true, ↓reduceIte, h4b]
  rfl

/-- A memory call writes input bytes only inside `memWriteOf`. -/
theorem memEffect_frame {c : SyscallCfg} {h : UInt32} {r1 r2 r3 r4 : UInt64} {m m' : GuestMem}
    (hext : m.extRegions = #[]) (he : memEffect c h r1 r2 r3 r4 m = .ok m') :
    InputFrame (memWriteOf c.vm h r1 r3 r4 m) m m' := by
  unfold memEffect at he
  unfold memWriteOf
  split at he
  · rename_i hset
    have hh : h = SYS_SOL_MEMSET := beq_iff_eq.mp hset
    subst hh
    have hne : (SYS_SOL_MEMSET == SYS_SOL_MEMCMP) = false := by decide
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    split at he
    · cases he
    · rename_i mm hf
      injection he with he; subst he
      exact fillGuest_frame hext hf
  · split at he
    · rename_i hcmp
      simp only [hcmp, ↓reduceIte]
      split at he
      · cases he
      · split at he
        · cases he
        · split at he
          · cases he
          · rename_i mm hw
            split at he
            · cases he
            · injection he with he; subst he
              rw [writeGuest4_eq] at hw
              exact blitGuest_frame hext hw
    · rename_i hcmp
      simp only [hcmp, Bool.false_eq_true, ↓reduceIte]
      split at he
      · cases he
      · split at he
        · cases he
        · split at he
          · cases he
          · rename_i mm hb
            injection he with he; subst he
            exact blitGuest_frame hext hb

/-! ## Input bytes a call reads, and replacing the others -/

/-- Input range `(offset, length)` of a syscall read of `len` bytes at `vaddr`, when the
    read dispatch (`resolveReadSlice`) places it in the input region. -/
def inputReadAt (cfg : AgaveConfig) (m : GuestMem) (vaddr len : UInt64) : Option (Nat × Nat) :=
  if len == 0 then none
  else
    match locR cfg m vaddr len with
    | some (.input, o) => some (o, len.toNat)
    | _ => none

/-- Input ranges a memory call reads: the source of a copy, both operands of a comparison. -/
def memReadsOf (cfg : AgaveConfig) (h : UInt32) (r1 r2 r3 : UInt64) (m : GuestMem) :
    List (Nat × Nat) :=
  if h == SYS_SOL_MEMSET then []
  else if h == SYS_SOL_MEMCMP then
    (inputReadAt cfg m r1 r3).toList ++ (inputReadAt cfg m r2 r3).toList
  else (inputReadAt cfg m r2 r3).toList

theorem offsetOf_setData (r : MemRegion) (d : ByteArray) (hsz : d.size = r.data.size)
    (v n : UInt64) : MemRegion.offsetOf { r with data := d } v n = r.offsetOf v n := by
  unfold MemRegion.offsetOf
  dsimp only
  rw [hsz]

theorem locR_setInput (cfg : AgaveConfig) (m : GuestMem) (d : ByteArray)
    (hsz : d.size = m.input.data.size) (v n : UInt64) :
    locR cfg (setInput m d) v n = locR cfg m v n := by
  unfold locR setInput
  dsimp only
  rw [offsetOf_setData m.input d hsz]

theorem locateWrite_setInput (cfg : AgaveConfig) (m : GuestMem) (d : ByteArray)
    (hsz : d.size = m.input.data.size) (v n : UInt64) :
    locateWrite cfg (setInput m d) v n = locateWrite cfg m v n := by
  unfold locateWrite setInput
  dsimp only
  rw [offsetOf_setData m.input d hsz]

theorem hostAligned_setInput (c : SyscallCfg) (m : GuestMem) (d : ByteArray)
    (hsz : d.size = m.input.data.size) (v n : UInt64) (a : Nat) :
    hostAligned c (setInput m d) v n a = hostAligned c m v n a := by
  unfold hostAligned hostOffset setInput
  dsimp only
  rw [offsetOf_setData m.input d hsz]

/-- A syscall read resolves to the same place in both memories, and to buffers that agree on
    the bytes read whenever the replacement agrees on the input bytes read. -/
theorem resolveRead_setInput (cfg : AgaveConfig) (m : GuestMem) (d : ByteArray)
    (hsz : d.size = m.input.data.size) (v n : UInt64)
    (hag : ∀ o k, inputReadAt cfg m v n = some (o, k) →
      ∀ j, j < k → d.get! (o + j) = m.input.data.get! (o + j)) :
    (resolveReadSlice cfg m v n = none ∧ resolveReadSlice cfg (setInput m d) v n = none) ∨
    ∃ b b' o, resolveReadSlice cfg m v n = some (b, o) ∧
      resolveReadSlice cfg (setInput m d) v n = some (b', o) ∧ b'.size = b.size ∧
      ∀ k, k < n.toNat → b'.get! (o + k) = b.get! (o + k) := by
  by_cases hz : (n == 0) = true
  · right
    refine ⟨ByteArray.empty, ByteArray.empty, 0, ?_, ?_, rfl, fun _ _ => rfl⟩
    · unfold resolveReadSlice; simp only [hz, ↓reduceIte]
    · unfold resolveReadSlice; simp only [hz, ↓reduceIte]
  · have hz' : (n == 0) = false := by simpa using hz
    have hL : resolveReadSlice cfg (setInput m d) v n =
        match m.stack.sliceOffset cfg v n with
        | some off => some (m.stack.data, off)
        | none =>
          match m.input.offsetOf v n with
          | some off => some (d, off)
          | none =>
            match m.heap.offsetOf v n with
            | some off => some (m.heap.data, off)
            | none =>
              match m.rodata.offsetOf v n with
              | some off => some (m.rodata.data, off)
              | none =>
                match findExtRegionIdx m.extRegions v n with
                | some (i, off) => some ((m.extRegions[i]!).data, off)
                | none => none := by
      unfold resolveReadSlice setInput
      dsimp only
      rw [offsetOf_setData m.input d hsz]
      simp only [hz', Bool.false_eq_true, ↓reduceIte]
      rfl
    have hR : resolveReadSlice cfg m v n =
        match m.stack.sliceOffset cfg v n with
        | some off => some (m.stack.data, off)
        | none =>
          match m.input.offsetOf v n with
          | some off => some (m.input.data, off)
          | none =>
            match m.heap.offsetOf v n with
            | some off => some (m.heap.data, off)
            | none =>
              match m.rodata.offsetOf v n with
              | some off => some (m.rodata.data, off)
              | none =>
                match findExtRegionIdx m.extRegions v n with
                | some (i, off) => some ((m.extRegions[i]!).data, off)
                | none => none := by
      unfold resolveReadSlice
      simp only [hz', Bool.false_eq_true, ↓reduceIte]
      rfl
    rw [hL, hR]
    cases h1 : m.stack.sliceOffset cfg v n with
    | some o => right; exact ⟨_, _, o, rfl, rfl, rfl, fun _ _ => rfl⟩
    | none =>
      cases h2 : m.input.offsetOf v n with
      | some o =>
        right
        refine ⟨m.input.data, d, o, rfl, rfl, hsz, fun k hk => ?_⟩
        exact hag o n.toNat (by
          simp only [inputReadAt, hz', Bool.false_eq_true, ↓reduceIte, locR, h1, h2]) k hk
      | none =>
        cases h3 : m.heap.offsetOf v n with
        | some o => right; exact ⟨_, _, o, rfl, rfl, rfl, fun _ _ => rfl⟩
        | none =>
          cases h4 : m.rodata.offsetOf v n with
          | some o => right; exact ⟨_, _, o, rfl, rfl, rfl, fun _ _ => rfl⟩
          | none =>
            cases h5 : findExtRegionIdx m.extRegions v n with
            | none => left; exact ⟨rfl, rfl⟩
            | some p =>
              obtain ⟨i, o⟩ := p
              right; exact ⟨_, _, o, rfl, rfl, rfl, fun _ _ => rfl⟩

private theorem blit_not_fit (dst : ByteArray) (dOff : Nat) (src : ByteArray) (sOff len : Nat)
    (h : ¬ sOff + len ≤ src.size) : blitBytesSlice dst dOff src sOff len = dst := by
  have hb : (decide (sOff + len ≤ src.size) && decide (dOff + len ≤ dst.size)) = false := by
    simp [h]
  unfold blitBytesSlice
  simp only [hb, Bool.false_eq_true, ↓reduceIte]

/-- Copying agreeing sources into two buffers: afterwards each byte is the same in both, or
    untouched in both. -/
theorem blit_pair_get! (dst dst' : ByteArray) (dOff : Nat) (src src' : ByteArray) (sOff len : Nat)
    (hd : dst'.size = dst.size) (hfit : dOff + len ≤ dst.size) (hs : src'.size = src.size)
    (hag : ∀ k, k < len → src'.get! (sOff + k) = src.get! (sOff + k)) (i : Nat) :
    (blitBytesSlice dst' dOff src' sOff len).get! i = (blitBytesSlice dst dOff src sOff len).get! i ∨
    ((blitBytesSlice dst' dOff src' sOff len).get! i = dst'.get! i ∧
      (blitBytesSlice dst dOff src sOff len).get! i = dst.get! i) := by
  by_cases hsf : sOff + len ≤ src.size
  · by_cases hr : dOff ≤ i ∧ i < dOff + len
    · left
      rw [blit_get! dst' dOff src' sOff len i (by rw [hs]; exact hsf) (by rw [hd]; exact hfit)
          (by rw [hd]; omega),
        blit_get! dst dOff src sOff len i hsf hfit (by omega), ite_of_pos hr, ite_of_pos hr]
      exact hag (i - dOff) (by omega)
    · right
      exact ⟨blit_get!_out _ _ _ _ _ _ (by omega), blit_get!_out _ _ _ _ _ _ (by omega)⟩
  · right
    rw [blit_not_fit dst' dOff src' sOff len (by rw [hs]; exact hsf),
      blit_not_fit dst dOff src sOff len hsf]
    exact ⟨rfl, rfl⟩

theorem fill_pair_get! (dst dst' : ByteArray) (off len : Nat) (v : UInt8)
    (hd : dst'.size = dst.size) (i : Nat) :
    (fillBytes dst' off len v).get! i = (fillBytes dst off len v).get! i ∨
    ((fillBytes dst' off len v).get! i = dst'.get! i ∧
      (fillBytes dst off len v).get! i = dst.get! i) := by
  rw [fill_get!, fill_get!, hd]
  by_cases hr : off ≤ i ∧ i < off + len ∧ i < dst.size
  · left; rw [ite_of_pos hr, ite_of_pos hr]
  · right; rw [ite_of_not hr, ite_of_not hr]; exact ⟨rfl, rfl⟩

private theorem region_writable_setInput (m : GuestMem) (d : ByteArray) (ds : SliceDst)
    (hd : ds = .stack ∨ ds = .input ∨ ds = .heap) :
    (ds.region (setInput m d)).writable = (ds.region m).writable := by
  rcases hd with rfl | rfl | rfl <;> rfl

/-- A syscall copy into both memories from agreeing sources. -/
theorem blitGuest_setInput (cfg : AgaveConfig) (m : GuestMem) (d : ByteArray)
    (hext : m.extRegions = #[]) (hsz : d.size = m.input.data.size) (dst : UInt64)
    (src src' : ByteArray) (so : Nat) (n : UInt64) (hs : src'.size = src.size)
    (hag : ∀ k, k < n.toNat → src'.get! (so + k) = src.get! (so + k)) :
    ∃ d', d'.size = d.size ∧
      blitGuestSliceFrom cfg (setInput m d) dst src' so n =
        (blitGuestSliceFrom cfg m dst src so n).map (fun m' => setInput m' d') ∧
      (blitGuestSliceFrom cfg m dst src so n = none → d' = d) ∧
      (∀ m', blitGuestSliceFrom cfg m dst src so n = some m' →
        ∀ i, d'.get! i = m'.input.data.get! i ∨
          (d'.get! i = d.get! i ∧ m'.input.data.get! i = m.input.data.get! i)) := by
  unfold blitGuestSliceFrom
  by_cases hz : (n == 0) = true
  · simp only [hz, ↓reduceIte]
    refine ⟨d, rfl, rfl, fun _ => rfl, ?_⟩
    intro m' hm' i
    injection hm' with hm'; subst hm'
    exact Or.inr ⟨rfl, rfl⟩
  · have hz' : (n == 0) = false := by simpa using hz
    simp only [hz', Bool.false_eq_true, ↓reduceIte, locateWrite_setInput cfg m d hsz]
    cases hl : locateWrite cfg m dst n with
    | none => exact ⟨d, rfl, rfl, fun _ => rfl, fun m' hm' => by cases hm'⟩
    | some p =>
      obtain ⟨ds, off⟩ := p
      obtain ⟨hd, hb⟩ := locateWrite_cases cfg m dst n ds off hext hl
      dsimp only
      rw [region_writable_setInput m d ds hd]
      cases hw : (ds.region m).writable with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact ⟨d, rfl, rfl, fun _ => rfl, fun m' hm' => by cases hm'⟩
      | true =>
        simp only [↓reduceIte]
        rcases hd with rfl | rfl | rfl
        · refine ⟨d, rfl, ?_, (fun h => by cases h), ?_⟩
          · show some ((setInput m d).setSlice .stack
                (blitBytesSlice m.stack.data off src' so n.toNat)) = _
            rw [blit_congr_src _ _ src src' so n.toNat hs hag]; rfl
          · intro m' hm' i
            injection hm' with hm'; subst hm'
            exact Or.inr ⟨rfl, rfl⟩
        · refine ⟨blitBytesSlice d off src' so n.toNat, blitBytesSlice_size _ _ _ _ _, rfl,
            (fun h => by cases h), ?_⟩
          intro m' hm' i
          injection hm' with hm'; subst hm'
          exact blit_pair_get! m.input.data d off src src' so n.toNat hsz hb hs hag i
        · refine ⟨d, rfl, ?_, (fun h => by cases h), ?_⟩
          · show some ((setInput m d).setSlice .heap
                (blitBytesSlice m.heap.data off src' so n.toNat)) = _
            rw [blit_congr_src _ _ src src' so n.toNat hs hag]; rfl
          · intro m' hm' i
            injection hm' with hm'; subst hm'
            exact Or.inr ⟨rfl, rfl⟩

/-- A syscall fill of both memories. -/
theorem fillGuest_setInput (cfg : AgaveConfig) (m : GuestMem) (d : ByteArray)
    (hext : m.extRegions = #[]) (hsz : d.size = m.input.data.size) (dst n : UInt64) (v : UInt8) :
    ∃ d', d'.size = d.size ∧
      fillGuestSlice cfg (setInput m d) dst n v =
        (fillGuestSlice cfg m dst n v).map (fun m' => setInput m' d') ∧
      (fillGuestSlice cfg m dst n v = none → d' = d) ∧
      (∀ m', fillGuestSlice cfg m dst n v = some m' →
        ∀ i, d'.get! i = m'.input.data.get! i ∨
          (d'.get! i = d.get! i ∧ m'.input.data.get! i = m.input.data.get! i)) := by
  unfold fillGuestSlice
  by_cases hz : (n == 0) = true
  · simp only [hz, ↓reduceIte]
    refine ⟨d, rfl, rfl, fun _ => rfl, ?_⟩
    intro m' hm' i
    injection hm' with hm'; subst hm'
    exact Or.inr ⟨rfl, rfl⟩
  · have hz' : (n == 0) = false := by simpa using hz
    simp only [hz', Bool.false_eq_true, ↓reduceIte, locateWrite_setInput cfg m d hsz]
    cases hl : locateWrite cfg m dst n with
    | none => exact ⟨d, rfl, rfl, fun _ => rfl, fun m' hm' => by cases hm'⟩
    | some p =>
      obtain ⟨ds, off⟩ := p
      obtain ⟨hd, hb⟩ := locateWrite_cases cfg m dst n ds off hext hl
      dsimp only
      rw [region_writable_setInput m d ds hd]
      cases hw : (ds.region m).writable with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact ⟨d, rfl, rfl, fun _ => rfl, fun m' hm' => by cases hm'⟩
      | true =>
        simp only [↓reduceIte]
        rcases hd with rfl | rfl | rfl
        · refine ⟨d, rfl, rfl, (fun h => by cases h), ?_⟩
          intro m' hm' i
          injection hm' with hm'; subst hm'
          exact Or.inr ⟨rfl, rfl⟩
        · refine ⟨fillBytes d off n.toNat v, fillBytes_size _ _ _ _, rfl, (fun h => by cases h), ?_⟩
          intro m' hm' i
          injection hm' with hm'; subst hm'
          exact fill_pair_get! m.input.data d off n.toNat v hsz i
        · refine ⟨d, rfl, rfl, (fun h => by cases h), ?_⟩
          intro m' hm' i
          injection hm' with hm'; subst hm'
          exact Or.inr ⟨rfl, rfl⟩

/-- `r'` is the outcome `r` of a memory effect after the input bytes `d` were substituted: the
    same error, or the same memory up to input bytes `d'`; and each byte of `d'` equals the
    byte the unsubstituted run leaves, or neither run touched it. -/
def EffRel (m : GuestMem) (d : ByteArray) (r r' : Except ExitCode GuestMem) : Prop :=
  ∃ d', d'.size = d.size ∧ r' = r.map (fun m' => setInput m' d') ∧
    (∀ e, r = .error e → d' = d) ∧
    (∀ m', r = .ok m' → ∀ i, d'.get! i = m'.input.data.get! i ∨
      (d'.get! i = d.get! i ∧ m'.input.data.get! i = m.input.data.get! i))

theorem EffRel.err (m : GuestMem) (d : ByteArray) (e : ExitCode) :
    EffRel m d (.error e) (.error e) :=
  ⟨d, rfl, rfl, fun _ _ => rfl, fun _ h => by cases h⟩

theorem EffRel.ok (m : GuestMem) (d : ByteArray) (mm : GuestMem) (d' : ByteArray)
    (h1 : d'.size = d.size)
    (h4 : ∀ i, d'.get! i = mm.input.data.get! i ∨
      (d'.get! i = d.get! i ∧ mm.input.data.get! i = m.input.data.get! i)) :
    EffRel m d (.ok mm) (.ok (setInput mm d')) :=
  ⟨d', h1, rfl, (fun _ h => by cases h), fun m' h => by cases h; exact h4⟩

private def optErr (o : Option GuestMem) : Except ExitCode GuestMem :=
  match o with
  | none => .error .accessViolation
  | some m' => .ok m'

private theorem EffRel.ofOpt {m : GuestMem} {d : ByteArray} {o o' : Option GuestMem}
    (h : ∃ d', d'.size = d.size ∧ o' = o.map (fun m' => setInput m' d') ∧ (o = none → d' = d) ∧
      (∀ m', o = some m' → ∀ i, d'.get! i = m'.input.data.get! i ∨
        (d'.get! i = d.get! i ∧ m'.input.data.get! i = m.input.data.get! i))) :
    EffRel m d (optErr o) (optErr o') := by
  obtain ⟨d', h1, h2, h3, h4⟩ := h
  subst h2
  cases o with
  | none => exact EffRel.err m d _
  | some mm => exact EffRel.ok m d mm d' h1 (h4 mm rfl)

/-- **Replacing input bytes a memory call does not read.** -/
theorem memEffect_setInput (c : SyscallCfg) (h : UInt32) (r1 r2 r3 r4 : UInt64) (m : GuestMem)
    (d : ByteArray) (hext : m.extRegions = #[]) (hsz : d.size = m.input.data.size)
    (hrd : ∀ o n, (o, n) ∈ memReadsOf c.vm h r1 r2 r3 m →
      ∀ j, j < n → d.get! (o + j) = m.input.data.get! (o + j)) :
    EffRel m d (memEffect c h r1 r2 r3 r4 m) (memEffect c h r1 r2 r3 r4 (setInput m d)) := by
  by_cases hset : (h == SYS_SOL_MEMSET) = true
  · have e : ∀ mm, memEffect c h r1 r2 r3 r4 mm =
        optErr (fillGuestSlice c.vm mm r1 r3 r2.toUInt8) := fun mm => by
      unfold memEffect optErr; simp only [hset, ↓reduceIte]
    rw [e, e]
    exact EffRel.ofOpt (fillGuest_setInput c.vm m d hext hsz r1 r3 r2.toUInt8)
  · have hset' : (h == SYS_SOL_MEMSET) = false := by simpa using hset
    by_cases hcmp : (h == SYS_SOL_MEMCMP) = true
    · have e : ∀ mm, memEffect c h r1 r2 r3 r4 mm =
          match resolveReadSlice c.vm mm r1 r3 with
          | none => .error .accessViolation
          | some (b1, off1) =>
            match resolveReadSlice c.vm mm r2 r3 with
            | none => .error .accessViolation
            | some (b2, off2) =>
              match writeGuestSlice c.vm mm r4
                  (le32Bytes (compareBytesDiffAt b1 off1 b2 off2 r3.toNat).toUInt32) with
              | none => .error .accessViolation
              | some m' => if !hostAligned c mm r4 4 4 then .error .syscallAbort else .ok m' :=
        fun mm => by unfold memEffect; simp only [hset', hcmp, Bool.false_eq_true, ↓reduceIte]
      have hm : memReadsOf c.vm h r1 r2 r3 m =
          (inputReadAt c.vm m r1 r3).toList ++ (inputReadAt c.vm m r2 r3).toList := by
        unfold memReadsOf; simp only [hset', hcmp, Bool.false_eq_true, ↓reduceIte]
      rw [hm] at hrd
      have R1 := resolveRead_setInput c.vm m d hsz r1 r3 (fun o k hk j hj =>
        hrd o k (by rw [hk]; simp) j hj)
      have R2 := resolveRead_setInput c.vm m d hsz r2 r3 (fun o k hk j hj =>
        hrd o k (by rw [hk]; simp) j hj)
      rw [e, e]
      rcases R1 with ⟨h1a, h1b⟩ | ⟨b1, b1', o1, h1a, h1b, hs1, hg1⟩
      · rw [h1a, h1b]; exact EffRel.err m d _
      · rcases R2 with ⟨h2a, h2b⟩ | ⟨b2, b2', o2, h2a, h2b, hs2, hg2⟩
        · rw [h1a, h1b, h2a, h2b]; exact EffRel.err m d _
        · rw [h1a, h1b, h2a, h2b]
          dsimp only
          have hcd : compareBytesDiffAt b1' o1 b2' o2 r3.toNat =
              compareBytesDiffAt b1 o1 b2 o2 r3.toNat :=
            compareGo_congr b1' b2' b1 b2 r3.toNat o1 o2 (fun k hk => ⟨hg1 k hk, hg2 k hk⟩)
          rw [hcd, hostAligned_setInput c m d hsz, writeGuest4_eq, writeGuest4_eq]
          obtain ⟨d', h1, h2, h3, h4⟩ := blitGuest_setInput c.vm m d hext hsz r4
            (le32Bytes (compareBytesDiffAt b1 o1 b2 o2 r3.toNat).toUInt32)
            (le32Bytes (compareBytesDiffAt b1 o1 b2 o2 r3.toNat).toUInt32) 0 4 rfl
            (fun _ _ => rfl)
          rw [h2]
          cases hw : blitGuestSliceFrom c.vm m r4
              (le32Bytes (compareBytesDiffAt b1 o1 b2 o2 r3.toNat).toUInt32) 0 4 with
          | none => exact EffRel.err m d _
          | some mm =>
            cases hal : hostAligned c m r4 4 4 with
            | false => exact EffRel.err m d _
            | true => exact EffRel.ok m d mm d' h1 (h4 mm hw)
    · have hcmp' : (h == SYS_SOL_MEMCMP) = false := by simpa using hcmp
      have hm : memReadsOf c.vm h r1 r2 r3 m = (inputReadAt c.vm m r2 r3).toList := by
        unfold memReadsOf; simp only [hset', hcmp', Bool.false_eq_true, ↓reduceIte]
      rw [hm] at hrd
      by_cases hov : (h == SYS_SOL_MEMCPY && (decide (r3 > 0) && decide (absDiffU64 r1 r2 < r3))) = true
      · have e : ∀ mm, memEffect c h r1 r2 r3 r4 mm = .error .syscallAbort := fun mm => by
          unfold memEffect; simp only [hset', hcmp', hov, Bool.false_eq_true, ↓reduceIte]
        rw [e, e]; exact EffRel.err m d _
      · have hov' : (h == SYS_SOL_MEMCPY &&
            (decide (r3 > 0) && decide (absDiffU64 r1 r2 < r3))) = false := by simpa using hov
        have e : ∀ mm, memEffect c h r1 r2 r3 r4 mm =
            match resolveReadSlice c.vm mm r2 r3 with
            | none => .error .accessViolation
            | some (sb, so) => optErr (blitGuestSliceFrom c.vm mm r1 sb so r3) := fun mm => by
          unfold memEffect optErr
          simp only [hset', hcmp', hov', Bool.false_eq_true, ↓reduceIte]
        rw [e, e]
        rcases resolveRead_setInput c.vm m d hsz r2 r3 (fun o k hk j hj =>
          hrd o k (by rw [hk]; simp) j hj) with ⟨ha, hb⟩ | ⟨b, b', o, ha, hb, hs, hg⟩
        · rw [ha, hb]; exact EffRel.err m d _
        · rw [ha, hb]
          exact EffRel.ofOpt (blitGuest_setInput c.vm m d hext hsz r1 b b' o r3 hs hg)

theorem consumeCu_withInput (st : VmState) (d : ByteArray) (cost : UInt64) :
    consumeCu (withInput st d) cost = (consumeCu st cost).map fun x => withInput x d := by
  show (if (st.cu < 0 || cost > st.cu.toUInt64) = true then none
        else some { (withInput st d) with cu := Int64.ofUInt64 (st.cu.toUInt64 - cost) }) =
      Option.map (fun x : VmState => withInput x d)
        (if (st.cu < 0 || cost > st.cu.toUInt64) = true then none
         else some { st with cu := Int64.ofUInt64 (st.cu.toUInt64 - cost) })
  cases (st.cu < 0 || cost > st.cu.toUInt64) <;> rfl

/-- **A memory call under substituted input bytes.** When `d` agrees with the input bytes the
    call reads, the call on `withInput st d` does what it does on `st`, leaving input bytes
    `d'`; each byte of `d'` equals the byte the call leaves in `st`'s input, or neither run
    touched it. -/
theorem memCall_withInput (c : SyscallCfg) (h : UInt32) (st : VmState) (d : ByteArray)
    (hext : st.mem.extRegions = #[]) (hsz : d.size = st.mem.input.data.size)
    (hrd : ∀ o n,
      (o, n) ∈ memReadsOf c.vm h (st.getReg 1) (st.getReg 2) (st.getReg 3) st.mem →
      ∀ j, j < n → d.get! (o + j) = st.mem.input.data.get! (o + j)) :
    ∃ d', d'.size = d.size ∧
      memCall c h (withInput st d) = mapVm (fun x => withInput x d') (memCall c h st) ∧
      (∀ e s', memCall c h st = .halt e s' → d' = d) ∧
      (∀ s', memCall c h st = .cont s' →
        ∀ i, d'.get! i = s'.mem.input.data.get! i ∨
          (d'.get! i = d.get! i ∧ s'.mem.input.data.get! i = st.mem.input.data.get! i)) := by
  obtain ⟨d', h1, h2, h3, h4⟩ := memEffect_setInput c h (st.getReg 1) (st.getReg 2) (st.getReg 3)
    (st.getReg 4) st.mem d hext hsz hrd
  have hL : memCall c h (withInput st d) =
      match consumeCu (withInput st d) (memOpCuCost (st.getReg 3)) with
      | none => .halt .outOfCompute { withInput st d with cu := -1 }
      | some st1 =>
        match memEffect c h (st.getReg 1) (st.getReg 2) (st.getReg 3) (st.getReg 4) st1.mem with
        | .error e => .halt e st1
        | .ok m' => .cont (({ st1 with mem := m' } : VmState).setReg 0 0) := rfl
  rw [hL, consumeCu_withInput]
  unfold memCall
  cases hc : consumeCu st (memOpCuCost (st.getReg 3)) with
  | none =>
    dsimp only [Option.map]
    exact ⟨d, rfl, rfl, fun _ _ _ => rfl, fun s' hs' => by cases hs'⟩
  | some st1 =>
    obtain ⟨hst1, _, _⟩ := Decompile.Contract.consume_some hc
    generalize st1.cu = c1 at hst1
    subst hst1
    dsimp only [Option.map]
    have h2' : memEffect c h (st.getReg 1) (st.getReg 2) (st.getReg 3) (st.getReg 4)
        (withInput { st with cu := c1 } d).mem =
        (memEffect c h (st.getReg 1) (st.getReg 2) (st.getReg 3) (st.getReg 4) st.mem).map
          (fun m' => setInput m' d') := h2
    rw [h2']
    cases he : memEffect c h (st.getReg 1) (st.getReg 2) (st.getReg 3) (st.getReg 4) st.mem with
    | error e =>
      have hd : d' = d := h3 e he
      subst hd
      exact ⟨d', rfl, rfl, fun _ _ _ => rfl, fun s' hs' => by cases hs'⟩
    | ok mm =>
      refine ⟨d', h1, rfl, (fun e s' hs' => by cases hs'), ?_⟩
      intro s' hs'
      injection hs' with hs'
      subst hs'
      exact h4 mm he

#trjitt_verify_axioms builtin_mem_eq
#trjitt_verify_axioms memModel_sound
#trjitt_verify_axioms memCall_rel
#trjitt_verify_axioms memEffect_frame
#trjitt_verify_axioms memCall_withInput

end Trjitt.Analysis
