-- SPDX-License-Identifier: Apache-2.0
import Trjitt.AxiomGate
import Trjitt.Ir.SlotSpecFastIntrinsics

/-!
# Prepared pool- and user-general prefix specialization (`Trjitt.Ir.SlotSpecFast`)

`SlotSpecialize.specialize` and `specializeBehind` construct a pruned residual program and run the
whole-program optimizer and native backend on every specialization (`O(numSlots)` across `60k..240k`
slots). Most of the runtime gain of specialization, however, comes from skipping the invariant
validation and deserialization prefix — entrypoint account-table checks, discriminator dispatch,
owner/authority checks, sysvar reads, memory copies/comparisons, and PDA derivations — while keeping
both user accounts (`--any-user`) and mutating pool reserve words marked unknown and tracked by
provenance (`SlotSpec.Prov` over `srcBytes m`, covering flat `input` and direct-mapped `extRegions`).

`planPrepared` discovers a cut and replays it once on the cached open program. For top-level
cuts, coverage accounting takes work proportional to instructions and bytes written. Initial
provenance, final certification and extraction still traverse memory. Region lookup and the
modeled syscalls have their own costs. Whenever `covered a` (`agree a a = true`) holds at the cut-point `a`,
every register, stack frame, stack byte, heap byte, input byte, and direct-mapped external subregion
byte of the post-prefix state is uniquely determined by `a` and `srcBytes st.mem`
(`materializeTrail_eq`).

Because the resumed program `resumeBase P plan.resumePc` retains every slot of `P` unchanged,
`fastPrefix_sound` requires **no `CallsLand` hypothesis** even when `P` executes indirect `callx`
instructions after the prefix.
-/

namespace Trjitt.Ir.SlotSpecFast

open Trjitt.Sbpf Trjitt.SvmSyscalls Trjitt.Backend
open Trjitt.Ir.SlotSpec Trjitt.Ir.SlotSpecialize
open Trjitt.Decompile.FissionCert (byteOf word_ext)
set_option linter.deprecated false

/-! ## 1. Exact state materialization from a covered `Trail` -/

/-- Value of one post-prefix byte from its mark, provenance source `x`, and template byte `tmpl`. -/
@[inline] def evalSrc (I : ByteArray) (marked : Bool) (x : Nat) (tmpl : UInt8) : UInt8 :=
  if !marked then tmpl
  else if x ≤ 256 then (x - 1).toUInt8
  else I.get! (x - 257)

theorem evalSrc_eq {I : ByteArray} {marked : Bool} {x : Nat} {tmpl actual : UInt8}
    (hcov : same (srcAt marked x tmpl) (srcAt marked x tmpl) = true)
    (hunm : marked = false → actual = tmpl)
    (hsrc : SrcOk I x actual) :
    actual = evalSrc I marked x tmpl := by
  unfold evalSrc
  cases marked with
  | false => simp [hunm rfl]
  | true =>
    simp only [same, srcAt, ↓reduceIte, Bool.and_eq_true, bne_iff_ne, ne_eq, beq_self_eq_true, and_true] at hcov
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rcases hsrc with rfl | ⟨_, h2, rfl⟩ | ⟨h2, rfl⟩
    · exact absurd rfl hcov
    · rw [if_pos h2]
    · rw [if_neg (by omega)]

/-- Pack 8 little-endian bytes `f 0 .. f 7` into a `UInt64`. -/
def packWord (f : Nat → UInt8) : UInt64 :=
  readRegionBytes ⟨0, ⟨(Array.range 8).map f⟩, false⟩ .b8 0

theorem byteOf_packWord (f : Nat → UInt8) {i : Nat} (hi : i < 8) :
    byteOf (packWord f) i = f i := by
  unfold packWord
  rw [read_byte _ .b8 0 hi, bytes_toNat_b8, if_pos hi, Nat.zero_add]
  show ((Array.range 8).map f)[i]! = f i
  rw [getElem!_pos _ i (by rw [Array.size_map, Array.size_range]; exact hi),
      Array.getElem_map, Array.getElem_range]

/-- Materialize an 8-byte register or saved-register word from `(marked, srcs, tmpl)`. -/
def evalWord (I : ByteArray) (marked : Bool) (a : Srcs) (tmpl : UInt64) : UInt64 :=
  if !marked then tmpl
  else packWord (fun i => evalSrc I true (a.getD i 0) (byteOf tmpl i))

theorem evalWord_eq {I : ByteArray} {marked : Bool} {a : Srcs} {tmpl actual : UInt64}
    (hcov : sameWord marked a tmpl marked a tmpl = true)
    (hunm : marked = false → actual = tmpl)
    (hsrc : RegOk I a actual) :
    actual = evalWord I marked a tmpl := by
  unfold evalWord
  cases marked with
  | false => simp [hunm rfl]
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    refine word_ext fun i hi => ?_
    rw [byteOf_packWord _ hi]
    exact evalSrc_eq (allBelow_spec _ _ hcov i hi) (fun h => by cases h) (hsrc i hi)

/-- Materialize one call-stack frame from `(FMark, savedSrcs, templateFrame)`. -/
def evalFrame (I : ByteArray) (m : FMark) (x : Srcs × Srcs × Srcs × Srcs) (f : CallFrame) : CallFrame :=
  { f with
    savedR6 := evalWord I m.m6 x.1 f.savedR6
    savedR7 := evalWord I m.m7 x.2.1 f.savedR7
    savedR8 := evalWord I m.m8 x.2.2.1 f.savedR8
    savedR9 := evalWord I m.m9 x.2.2.2 f.savedR9 }

/-- Materialize one memory region from `(markBytes, srcArray, templateRegion)`. -/
def evalRegion (I : ByteArray) (mk : ByteArray) (a : Array Nat) (r : MemRegion) : MemRegion :=
  { r with
    data := ⟨(Array.range r.data.size).map fun i =>
      evalSrc I (mk.get! i != 0) (a.getD i 0) (r.data.get! i)⟩ }

theorem evalRegion_eq {I : ByteArray} {mk : ByteArray} {a : Array Nat} {tmpl actual : MemRegion}
    (hcov : sameBytes mk a tmpl mk a tmpl = true)
    (hrel : RegionRel mk actual tmpl)
    (hsrc : MemOk I a actual.data) :
    actual = evalRegion I mk a tmpl := by
  simp only [sameBytes, Bool.and_eq_true, decide_eq_true_eq] at hcov
  obtain ⟨⟨⟨_, _⟩, _⟩, hall⟩ := hcov
  have hsz := hrel.size
  have hd : actual.data = (evalRegion I mk a tmpl).data := by
    apply byteArray_ext_get!
    · show actual.data.size = ((Array.range tmpl.data.size).map _).size
      rw [Array.size_map, Array.size_range, hsz]
    · intro i hi
      have hiT : i < tmpl.data.size := by
        change i < ((Array.range tmpl.data.size).map _).size at hi
        rwa [Array.size_map, Array.size_range] at hi
      have hiA : i < actual.data.size := by omega
      have hrhs : (evalRegion I mk a tmpl).data.get! i =
          evalSrc I (mk.get! i != 0) (a.getD i 0) (tmpl.data.get! i) := by
        show ((Array.range tmpl.data.size).map _)[i]! = _
        rw [getElem!_pos _ i (by rw [Array.size_map, Array.size_range]; exact hiT),
            Array.getElem_map, Array.getElem_range]
      rw [hrhs]
      exact evalSrc_eq (allBelow_spec _ _ hall i hiT)
        (fun hm => hrel.bytes i hiT (by simpa using hm))
        (hsrc i hiA)
  have hv : actual.vaddr = (evalRegion I mk a tmpl).vaddr := hrel.vaddr
  have hw : actual.writable = (evalRegion I mk a tmpl).writable := hrel.writable
  cases actual; cases tmpl
  simp only [evalRegion] at hd hv hw ⊢
  subst hd hv hw; rfl

/-- Exact post-prefix `VmState` materialized for call `st` at remaining budget `cu`. -/
def materializeTrail (st : VmState) (a : Trail) (cu : Int64) : VmState :=
  let I := srcBytes st.mem
  { st with
    regs := (Array.range 11).map fun r =>
      evalWord I (a.T.regs.get! r != 0) (a.S.regs.getD r #[]) a.t.regs[r]!
    pc := a.t.pc
    cu := cu
    frames := (Array.range a.t.frames.size).map fun k =>
      evalFrame I a.T.fm[k]! a.S.fr[k]! a.t.frames[k]!
    mem := {
      rodata := st.mem.rodata
      stack  := evalRegion I a.T.stack a.S.stack a.t.mem.stack
      heap   := evalRegion I a.T.heap a.S.heap a.t.mem.heap
      input  := evalRegion I a.T.input a.S.input a.t.mem.input
      extRegions := (Array.range a.t.mem.extRegions.size).map fun idx =>
        evalRegion I (a.T.ext[idx]!) (a.S.ext.getD idx #[]) (a.t.mem.extRegions[idx]!)
    } }

/-- Given the starting call `st` and a covered trail, reconstruct the
    post-prefix VM using the caller's source bytes and remaining CU.
    `On.cu` fixes that balance to `st.cu.toInt - a.k`. The starting state
    also supplies the unchanged return and fault fields and rodata. -/
theorem materializeTrail_eq {st : VmState} {s : PackedIrState} {a : Trail}
    (hon : On (srcBytes st.mem) st s a) (hcov : covered a = true) :
    s.vm = materializeTrail st a s.vm.cu := by
  unfold covered at hcov
  simp only [agree, Bool.and_eq_true, decide_eq_true_eq] at hcov
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, gr⟩, _⟩, g3⟩, _⟩, g5⟩, g6⟩, g7⟩, g8⟩, _⟩, g10⟩ := hcov
  have hregs : s.vm.regs =
      ((Array.range 11).map fun r =>
        evalWord (srcBytes st.mem) (a.T.regs.get! r != 0) (a.S.regs.getD r #[]) a.t.regs[r]!) := by
    have z1 := hon.rel.regs.size
    apply Array.ext
    · rw [Array.size_map, Array.size_range, z1, gr]
    · intro i h1 h2
      have hi : i < 11 := by rw [z1, gr] at h1; exact h1
      rw [Array.getElem_map, Array.getElem_range, ← getElem!_pos s.vm.regs i h1]
      have e : i.toUInt8.toNat = i := by
        simp [Nat.toUInt8, UInt8.toNat_ofNat', Nat.mod_eq_of_lt (show i < 256 by omega)]
      exact evalWord_eq (allBelow_spec _ _ g3 i hi)
        (fun m => by have := hon.rel.regs.vals i.toUInt8 (by unfold Marks.reg; rw [e]; exact m); rwa [e] at this)
        (hon.copy.regs i hi)
  have hframes : s.vm.frames =
      ((Array.range a.t.frames.size).map fun k =>
        evalFrame (srcBytes st.mem) a.T.fm[k]! a.S.fr[k]! a.t.frames[k]!) := by
    have zf := hon.rel.frames.size
    apply Array.ext
    · rw [Array.size_map, Array.size_range, zf]
    · intro k h1 h2
      have hk : k < a.t.frames.size := by rw [← zf]; exact h1
      rw [Array.getElem_map, Array.getElem_range, ← getElem!_pos s.vm.frames k h1]
      have hf := allBelow_spec _ _ g5 k hk
      simp only [sameFrame, Bool.and_eq_true, decide_eq_true_eq] at hf
      obtain ⟨⟨⟨⟨⟨_, _⟩, f6⟩, f7⟩, f8⟩, f9⟩ := hf
      have rf := hon.rel.frames.rel k hk
      obtain ⟨c6, c7, c8, c9⟩ := hon.copy.fr k h1
      have k6 := evalWord_eq f6 rf.r6 c6
      have k7 := evalWord_eq f7 rf.r7 c7
      have k8 := evalWord_eq f8 rf.r8 c8
      have k9 := evalWord_eq f9 rf.r9 c9
      have k10 := rf.r10
      have kret := rf.ret
      cases hsf : s.vm.frames[k]!
      cases htf : a.t.frames[k]!
      rw [hsf] at k6 k7 k8 k9 k10 kret
      rw [htf] at k6 k7 k8 k9 k10 kret
      dsimp only [evalFrame] at k6 k7 k8 k9 k10 kret ⊢
      subst k6 k7 k8 k9 k10 kret; rfl
  have mStack := evalRegion_eq g6 hon.rel.mem.stack hon.copy.stack
  have mHeap  := evalRegion_eq g7 hon.rel.mem.heap hon.copy.heap
  have mInput := evalRegion_eq g8 hon.rel.mem.input hon.copy.input
  have mRo    := hon.ro
  have mExt : s.vm.mem.extRegions =
      ((Array.range a.t.mem.extRegions.size).map fun idx =>
        evalRegion (srcBytes st.mem) (a.T.ext[idx]!) (a.S.ext.getD idx #[]) (a.t.mem.extRegions[idx]!)) := by
    have ze := hon.rel.mem.extSize
    apply Array.ext
    · rw [Array.size_map, Array.size_range, ze]
    · intro idx h1 h2
      have hidx : idx < a.t.mem.extRegions.size := by rw [← ze]; exact h1
      rw [Array.getElem_map, Array.getElem_range, ← getElem!_pos s.vm.mem.extRegions idx h1]
      exact evalRegion_eq (allBelow_spec _ _ g10 idx hidx) (hon.rel.mem.ext idx hidx) (hon.copy.ext idx h1)
  have hpc := hon.rel.pc
  have hfv := hon.fv; have hfl := hon.fl; have hfk := hon.fk
  have hrd := hon.rd; have hrp := hon.rp
  cases s with
  | mk vm w0 w1 wm =>
    cases vm with
    | mk r1 pc1 cu1 fr1 m1 fv1 fl1 fk1 rd1 rp1 =>
      cases m1 with
      | mk ro1 st1 hp1 in1 ex1 =>
        dsimp only [materializeTrail] at hregs hframes mStack mHeap mInput mRo mExt hpc hfv hfl hfk hrd hrp ⊢
        subst hregs hframes mStack mHeap mInput mRo mExt hpc hfv hfl hfk hrd hrp
        rfl

/-! ## 2. Prefix discovery and certification -/

/-- A certified zero-re-JIT prefix plan over flat `input` and direct-mapped `extRegions`. -/
structure FastPrefixPlan where
  /-- Number of sBPF instructions skipped. -/
  steps  : Nat
  /-- Post-prefix abstract trail (`trail.t.pc` is `resumePc`, `trail.k` is exact CU cost). -/
  trail  : Trail
  deriving Inhabited

@[inline] def FastPrefixPlan.resumePc (p : FastPrefixPlan) : Nat := p.trail.t.pc
@[inline] def FastPrefixPlan.cuCost (p : FastPrefixPlan) : Nat := p.trail.k
@[inline] def FastPrefixPlan.apply (p : FastPrefixPlan) (st : VmState) (cu : Int64) : VmState :=
  materializeTrail st p.trail cu

/-- A destination range, without retaining any part of the old memory. -/
private structure WriteRange where
  loc : SlotLoc
  off : Nat
  len : Nat

private def syscallRange (c : SyscallCfg) (t : @& VmState) (r : Reg) (len : Nat) :
    List WriteRange :=
  match writeSpot c.vm t.mem (t.getReg r) len with
  | none => []
  | some (d, off) =>
    let loc := match d with
      | .stack => SlotLoc.flat .stack
      | .heap => .flat .heap
      | .input => .flat .input
      | .ext idx => .ext idx
    [⟨loc, off, len⟩]

/-- Discovery hints for the writes admitted by sysSkip and scalar stores. The host model
    writes a 32-byte address and optionally a disjoint bump byte. Logging writes nothing.
    The independent replay checks coverage even for callers with a different model. -/
private def stepWrites (c : SyscallCfg) (P : @& PackedIrProg) (t : @& VmState)
    (op : IrOpView) : List WriteRange :=
  match op with
  | .stx w dst _ off | .stImm w dst off _ =>
    match locateAll P.cfg t.mem w.bytes (t.getReg dst + sextInt64 off.toInt) with
    | some (loc, o) => [⟨loc, o, w.bytes.toNat⟩]
    | none => []
  | .callSyscall h =>
    if h == SYS_SOL_MEMCPY || h == SYS_SOL_MEMMOVE || h == SYS_SOL_MEMSET then
      syscallRange c t 1 (t.getReg 3).toNat
    else if h == SYS_SOL_MEMCMP then syscallRange c t 4 4
    else if isTypedGetter h then
      match sysvarImage c h with
      | some bs => syscallRange c t 1 bs.size
      | none => []
    else if h == SYS_SOL_CREATE_PROGRAM_ADDRESS then syscallRange c t 4 32
    else if h == SYS_SOL_TRY_FIND_PROGRAM_ADDRESS then
      syscallRange c t 4 32 ++ syscallRange c t 5 1
    else []
  | _ => []

private def missingBytes (mk : @& ByteArray) (src : @& Array Nat) (off len : Nat) : Nat := Id.run do
  let mut missing := 0
  for i in [off : Nat.min mk.size (off + len)] do
    if mk.get! i != 0 && src.getD i 0 == 0 then missing := missing + 1
  return missing

private def missingWrites (a : @& Trail) (writes : @& List WriteRange) : Nat := Id.run do
  let mut missing := 0
  for w in writes do
    missing := missing + missingBytes (a.T.loc w.loc) (a.S.loc w.loc) w.off w.len
  return missing

private def fastWordCovered (mk : Bool) (src : @& Srcs) : Bool :=
  if !mk then true
  else Id.run do
    for i in [:8] do
      if src.getD i 0 == 0 then return false
    return true

private def wordsCovered (a : @& Trail) : Bool := Id.run do
  for r in [:11] do
    if !fastWordCovered (a.T.regs.get! r != 0) (a.S.regs.getD r #[]) then return false
  for k in [:a.t.frames.size] do
    let fm := a.T.fm[k]!
    let fs := a.S.fr[k]!
    if !fastWordCovered fm.m6 fs.1 || !fastWordCovered fm.m7 fs.2.1 ||
       !fastWordCovered fm.m8 fs.2.2.1 || !fastWordCovered fm.m9 fs.2.2.2 then return false
  return true

/-- Store-by-store accounting also handles aliases and partly overwritten words. -/
private def observe (c : SyscallCfg) (P : PackedIrProg) : Intrinsics.Watch :=
  fun op a missing =>
    let writes := stepWrites c P a.t op
    let remaining := missing - missingWrites a writes
    ⟨remaining, fun b => missingWrites b writes⟩

@[inline] private def advance (c : SyscallCfg) (allow : UInt32 → Bool) (M : SysModel) (P : PackedIrProg)
    (table : Intrinsics.Table P) (topLevelOnly : Bool) (op : IrOpView) (fuel missing : Nat)
    (a : Trail) : Option Intrinsics.Hit := Id.run do
  -- Only a top-level search can ignore the cut points inside a call.
  if let .callImm g := op then
    if topLevelOnly then
      let some b := Intrinsics.decodedStep c allow M P op a | return none
      let some h := Intrinsics.follow table g.toNat (observe c P) missing (fuel-1) b | return none
      return some { h with steps := h.steps + 1 }
  let writes := stepWrites c P a.t op
  let remaining := missing - missingWrites a writes
  let some b := Intrinsics.decodedStep c allow M P op a | return none
  return some ⟨1, b, remaining + missingWrites b writes⟩

/-- Untrusted discovery. Subtract the overwritten bytes before consuming the trail and
    count the replacements afterwards. For top-level cuts the other work per candidate
    is bounded by the eleven registers. A log over budget cannot fit at any later cut. -/
private def scanWith (c : SyscallCfg) (allow : UInt32 → Bool) (M : SysModel) (P : PackedIrProg)
    (table : Intrinsics.Table P)
    (topLevelOnly : Bool) (maxLog : Option Nat) :
    Nat → Nat → Nat → Nat → Trail → Option Nat → Option Nat
  | 0, _, _, _, _, best => best
  | fuel + 1, steps, missing, logSize, a, best =>
    if a.t.pc ≥ P.numSlots then best else
    let op := P.getSlot a.t.pc
    let logSize := match op with
      | .callSyscall h => if h == SYS_SOL_LOG then logSize + 4 + (a.t.getReg 2).toNat else logSize
      | _ => logSize
    if maxLog.any (logSize > ·) then best else
    match advance c allow M P table topLevelOnly op (fuel+1) missing a with
    | none => best
    | some ⟨n, b, count⟩ =>
      if n = 0 then best else
      let ok := count == 0 && (!topLevelOnly || b.t.frames.isEmpty) &&
        b.t.pc < P.numSlots && wordsCovered b
      let best' := if ok then some (steps + n) else best
      scanWith c allow M P table topLevelOnly maxLog (fuel+1-n) (steps+n) count logSize b best'
termination_by fuel _ _ _ _ _ => fuel
decreasing_by omega

def scanFastPrefix (c : SyscallCfg) (allow : UInt32 → Bool) (M : SysModel) (P : PackedIrProg)
    (topLevelOnly : Bool) (maxLog : Option Nat) :=
  scanWith c allow M P {} topLevelOnly maxLog

/-- Every initially marked input or external byte has its own source. Only stack and
    heap marks can be uncovered at entry, and both masks start clear in the C ABI. -/
private def discover (initial : Prov) (c : SyscallCfg) (allow : UInt32 → Bool) (M : SysModel) (env : SlotEnv)
    (opened : PackedIrProg) (topLevelOnly : Bool) (maxLog : Option Nat) (missing : Nat)
    (table : Intrinsics.Table opened := {}) : Option Nat :=
  let init : Trail := ⟨env.template, env.marks, initial, 0⟩
  scanWith c allow M opened table topLevelOnly maxLog env.maxSteps 0 missing 0 init none

/-- Check a `FastPrefixPlan` without cached program facts: `P` has valid
    `DirectEntries`, `env.template` starts at call depth `0`, `skipRun` reaches a covered trail `a`
    in `steps > 0` steps (at call depth `0` when `topLevelOnly = true`). -/
def evalFastPrefix (c : SyscallCfg) (allow : UInt32 → Bool) (M : SysModel)
    (env : SlotEnv) (P : PackedIrProg) (topLevelOnly : Bool) (steps : Nat) : Option FastPrefixPlan :=
  if (DirectEntries.scan P P.numSlots 0 (BitSet.empty P.numSlots)).isSome &&
     decide (env.template.frames.size = 0) && decide (0 < steps) then
    match skipRun c allow M (openBase P) steps
        ⟨env.template, env.marks, .start env.template env.marks, 0⟩ with
    | none => none
    | some a =>
      if (!topLevelOnly || decide (a.t.frames.size = 0)) && covered a then
        some ⟨steps, a⟩
      else none
  else none

/-- Plan a cut on a lifted program. For repeated host calls use `planPrepared`. -/
def planFastPrefix (c : SyscallCfg) (allow : UInt32 → Bool) (M : SysModel)
    (env : SlotEnv) (P : PackedIrProg) (topLevelOnly : Bool := true) : Option FastPrefixPlan :=
  let T := env.marks
  let missing := missingBytes T.stack #[] 0 T.stack.size + missingBytes T.heap #[] 0 T.heap.size
  (discover (.start env.template env.marks) c allow M env (openBase P) topLevelOnly none missing).bind
    (evalFastPrefix c allow M env P topLevelOnly)

/-! ## 3. Mechanized Soundness (Zero `CallsLand` Premise, Full `extRegions` Generality) -/

theorem evalFastPrefix_run {c : SyscallCfg} {allow : UInt32 → Bool} {M : SysModel}
    {env : SlotEnv} {P : PackedIrProg} {topLevelOnly : Bool} {steps : Nat} {plan : FastPrefixPlan}
    (hok : evalFastPrefix c allow M env P topLevelOnly steps = some plan)
    {sys : SyscallHandler} (hM : M.Sound sys) (hX : Exact c allow sys)
    {st : VmState} (hm : env.Matches st) (hcu : (plan.cuCost : Int) ≤ st.cu.toInt)
    {cu : Int64} (hd : cu.toInt = st.cu.toInt - plan.cuCost) :
    (∀ i, i < P.numSlots → DirectEntries.agrees P i = true) ∧
    (topLevelOnly = true → plan.trail.t.frames.size = 0) ∧
    PrefixRel plan.trail.T (plan.apply st cu) plan.trail.t ∧
    ∀ f, packedSemantics.runFuel (openBase P) sys (plan.steps + f) st =
         packedSemantics.runFuel (openBase P) sys f (plan.apply st cu) := by
  unfold evalFastPrefix at hok
  split at hok
  rotate_left
  · cases hok
  rename_i hg0
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hg0
  obtain ⟨⟨gScan, gFr0⟩, _⟩ := hg0
  split at hok
  · cases hok
  rename_i a hrun
  split at hok
  rotate_left
  · cases hok
  rename_i hg1
  injection hok with hok; subst hok
  obtain ⟨gTop, gCov⟩ := Bool.and_eq_true_iff.mp hg1
  have hm' : PrefixRel env.marks st env.template := hm
  have hon0 : On (srcBytes st.mem) st { vm := st }
      ⟨env.template, env.marks, .start env.template env.marks, 0⟩ :=
    ⟨hm', .startAll hm'.mem (by rw [hm'.frames.size]; exact gFr0),
     rfl, rfl, rfl, by simp, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨s', hon', hsteps⟩ := skipRun_run hM hX steps _ a { vm := st } hrun hon0 hcu
  have hcuEq : s'.vm.cu = cu := Int64.toInt_inj.mp (by rw [hon'.cu, hd]; rfl)
  have hvmEq : s'.vm = FastPrefixPlan.apply ⟨steps, a⟩ st cu := by
    unfold FastPrefixPlan.apply
    dsimp only
    rw [← hcuEq]
    exact materializeTrail_eq hon' gCov
  have hsEq : s' = { vm := FastPrefixPlan.apply ⟨steps, a⟩ st cu } := by
    have w0 := hon'.win0; have w1 := hon'.win1; have wm := hon'.warm
    obtain ⟨v, _, _, _⟩ := s'
    simp only at w0 w1 wm hvmEq
    subst w0 w1 wm hvmEq; rfl
  refine ⟨scan_agrees P gScan, fun ht => ?_, hvmEq ▸ hon'.rel, fun f => ?_⟩
  · simp only [ht, Bool.not_true, Bool.false_or, decide_eq_true_eq] at gTop
    exact gTop
  · rw [hsEq] at hsteps
    exact hsteps f

/-- **Top-level zero-re-JIT prefix specialization (`fastPrefix_sound`).**
    For every call `st` matching `env` (across flat `input` and direct-mapped `extRegions`, with
    both user accounts and mutating pool reserves allowed to vary) whose budget covers `plan.cuCost`,
    entering `resumeBase P plan.resumePc` in `plan.apply st cu` gives the exact `OutcomeObsEq`
    result of running `P` from `st` at fuel `plan.steps + f` — with **no `CallsLand` premise**. -/
theorem fastPrefix_sound {c : SyscallCfg} {allow : UInt32 → Bool} {M : SysModel}
    {env : SlotEnv} {P : PackedIrProg} {plan : FastPrefixPlan}
    (h : planFastPrefix c allow M env P true = some plan)
    {sys : SyscallHandler} (hM : M.Sound sys) (hX : Exact c allow sys)
    {st : VmState} (hm : env.Matches st) (hcu : (plan.cuCost : Int) ≤ st.cu.toInt)
    {cu : Int64} (hd : cu.toInt = st.cu.toInt - plan.cuCost) (f : Nat) :
    OutcomeObsEq
      (packedSemantics.runFuel (resumeBase P plan.resumePc) sys f (plan.apply st cu))
      (packedSemantics.runFuel P sys (plan.steps + f) st) := by
  obtain ⟨steps, _, heval⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨hag, _, _, hsteps⟩ := evalFastPrefix_run heval hM hX hm hcu hd
  have h1 := resumeBase_run P plan.resumePc hag sys f (plan.apply st cu)
  have h2 := DirectEntries.run_eq P sys (everywhere P.numSlots) hag f (plan.apply st cu)
  have h3 := DirectEntries.run_eq P sys (everywhere P.numSlots) hag (plan.steps + f) st
  refine OutcomeObsEq.trans h1 (OutcomeObsEq.trans (OutcomeObsEq.symm h2) ?_)
  show OutcomeObsEq (packedSemantics.runFuel (openBase P) sys f (plan.apply st cu)) _
  rw [← hsteps f]
  exact h3

/-- **Arbitrary-depth prefix specialization (`fastPrefixDeep_sound`).**
    Sound even when the cut-point lies inside nested internal sBPF function calls (`frames.size > 0`). -/
theorem fastPrefixDeep_sound {c : SyscallCfg} {allow : UInt32 → Bool} {M : SysModel}
    {env : SlotEnv} {P : PackedIrProg} {plan : FastPrefixPlan}
    (h : planFastPrefix c allow M env P false = some plan)
    {sys : SyscallHandler} (hM : M.Sound sys) (hX : Exact c allow sys)
    {st : VmState} (hm : env.Matches st) (hcu : (plan.cuCost : Int) ≤ st.cu.toInt)
    {cu : Int64} (hd : cu.toInt = st.cu.toInt - plan.cuCost) (f : Nat) :
    OutcomeObsEq
      (packedSemantics.runFuel (openBase P) sys f (plan.apply st cu))
      (packedSemantics.runFuel P sys (plan.steps + f) st) := by
  obtain ⟨steps, _, heval⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨hag, _, _, hsteps⟩ := evalFastPrefix_run heval hM hX hm hcu hd
  rw [← hsteps f]
  exact DirectEntries.run_eq P sys (everywhere P.numSlots) hag (_ + f) st

/-! ## 4. Proved Sparse Delta Patch Plan (`< 15 ns` C application, zero full-stack copy) -/

/-- Source buffer of a copied initial call byte (`input` or `extRegions[idx]`). -/
inductive SrcLoc where
  | input
  | ext (idx : Nat)
  deriving DecidableEq, Inhabited

@[inline] def SrcLoc.data (m : GuestMem) : SrcLoc → ByteArray
  | .input   => m.input.data
  | .ext idx => (m.extRegions[idx]!).data

@[inline] def SrcLoc.base (m : GuestMem) : SrcLoc → Nat
  | .input   => 0
  | .ext idx => extSrcBase m idx

@[inline] def SrcLoc.valid (m : GuestMem) : SrcLoc → Bool
  | .input   => true
  | .ext idx => decide (idx < m.extRegions.size)

theorem SrcLoc.valid_size_eq {T : Marks} {a t : GuestMem} (hm : MemRel T a t) {sl : SrcLoc}
    (hv : sl.valid t = true) :
    sl.valid a = true ∧ (sl.data a).size = (sl.data t).size ∧ sl.base a = sl.base t := by
  cases sl with
  | input => exact ⟨rfl, hm.input.size, rfl⟩
  | ext idx =>
    have hidx : idx < t.extRegions.size := of_decide_eq_true hv
    have hidxA : idx < a.extRegions.size := by rw [hm.extSize]; exact hidx
    exact ⟨decide_eq_true hidxA, (hm.ext idx hidx).size, hm.extSrcBase_eq idx⟩

theorem SrcLoc.srcOk {m : GuestMem} {sl : SrcLoc} {off : Nat}
    (hv : sl.valid m = true) (ho : off < (sl.data m).size) :
    SrcOk (srcBytes m) (257 + sl.base m + off) ((sl.data m).get! off) := by
  cases sl with
  | input =>
    dsimp only [SrcLoc.base, SrcLoc.data] at ho ⊢
    rw [Nat.add_zero]
    exact .inr (.inr ⟨by omega, by rw [Nat.add_sub_cancel_left, srcBytes_input_get! m off ho]⟩)
  | ext idx =>
    have hidx : idx < m.extRegions.size := of_decide_eq_true hv
    dsimp only [SrcLoc.base, SrcLoc.data] at ho ⊢
    rw [Nat.add_assoc]
    exact .inr (.inr ⟨by omega, by rw [Nat.add_sub_cancel_left, srcBytes_ext_get! m idx off hidx ho]⟩)

/-- Prefix offsets of external regions within the initial source image. -/
structure SrcIndex where
  inputSize : Nat
  bases : Array Nat
  total : Nat

def SrcIndex.build (m : GuestMem) : SrcIndex := Id.run do
  let mut bases := Array.emptyWithCapacity m.extRegions.size
  let mut off := m.input.data.size
  for r in m.extRegions do
    bases := bases.push off
    off := off + r.data.size
  return ⟨m.input.data.size, bases, off⟩

/-- Upper bound picks the last equal base, skipping any empty regions. -/
def resolveSrc (ix : SrcIndex) (p : Nat) : Option (SrcLoc × Nat) := Id.run do
  if p < ix.inputSize then return some (.input, p)
  if p ≥ ix.total then return none
  let mut lo := 0
  let mut hi := ix.bases.size
  while lo < hi do
    let mid := (lo + hi) / 2
    if ix.bases[mid]! ≤ p then lo := mid + 1 else hi := mid
  if lo == 0 then return none
  let idx := lo - 1
  return some (.ext idx, p - ix.bases[idx]!)

/-- One byte patch into a guest register `0 .. 10`. -/
structure RegBytePatch where
  reg    : UInt8
  byte   : UInt8
  srcLoc : SrcLoc
  srcOff : Nat
  deriving Inhabited

/-- Replace byte `b` (`< 8`) of 64-bit word `w` with `val`. -/
def setWordByte (w : UInt64) (b : Nat) (val : UInt8) : UInt64 :=
  packWord (fun i => if i = b then val else byteOf w i)

theorem byteOf_setWordByte (w : UInt64) (b : Nat) (val : UInt8) {i : Nat} (hi : i < 8) :
    byteOf (setWordByte w b val) i = if i = b then val else byteOf w i :=
  byteOf_packWord _ hi

/-- Coalesced sparse patch on one memory region (`stack`, `heap`, `input`, or `extRegions[idx]`). -/
inductive RegionPatch where
  | constRun (dstOff : Nat) (bytes : ByteArray)
  | copyRun  (dstOff : Nat) (srcLoc : SrcLoc) (srcOff : Nat) (len : Nat)
  deriving Inhabited

def applyRegionPatch (m0 : GuestMem) (r : MemRegion) : RegionPatch → MemRegion
  | .constRun dstOff bs => { r with data := blitBytesSlice r.data dstOff bs 0 bs.size }
  | .copyRun dstOff sl so len => { r with data := blitBytesSlice r.data dstOff (sl.data m0) so len }

def applyRegionPatches (m0 : GuestMem) (r : MemRegion) (ps : Array RegionPatch) : MemRegion :=
  ps.foldl (applyRegionPatch m0) r

def applyRegPatch (m0 : GuestMem) (regs : Array UInt64) (p : RegBytePatch) : Array UInt64 :=
  let r := p.reg.toNat
  let b := p.byte.toNat
  let val := (p.srcLoc.data m0).get! p.srcOff
  regs.set! r (setWordByte (regs.getD r 0) b val)

/-- Certified sparse delta plan: writes only base registers + sparse register/memory deltas. -/
structure SparseFastPlan where
  steps        : Nat
  resumePc     : Nat
  cuCost       : Nat
  baseRegs     : Array UInt64
  regPatches   : Array RegBytePatch
  stackPatches : Array RegionPatch
  heapPatches  : Array RegionPatch
  inputPatches : Array RegionPatch
  extPatches   : Array (Array RegionPatch)
  deriving Inhabited

/-- Apply `SparseFastPlan` to concrete pre-call state `st` at remaining budget `cu`. -/
def SparseFastPlan.apply (sp : SparseFastPlan) (st : VmState) (cu : Int64) : VmState :=
  let m0 := st.mem
  { st with
    regs := sp.regPatches.foldl (applyRegPatch m0) sp.baseRegs
    pc := sp.resumePc
    cu := cu
    frames := #[]
    mem := {
      rodata := m0.rodata
      stack  := applyRegionPatches m0 m0.stack sp.stackPatches
      heap   := applyRegionPatches m0 m0.heap sp.heapPatches
      input  := applyRegionPatches m0 m0.input sp.inputPatches
      extRegions := (Array.range m0.extRegions.size).map fun idx =>
        applyRegionPatches m0 (m0.extRegions[idx]!) (sp.extPatches.getD idx #[])
    } }

/-! ### 4.1 Symbolic checker for sparse patches -/

def stepRegionPatchSym (mTmpl : GuestMem) (sym : ByteArray × Array Nat × MemRegion)
    (p : RegionPatch) : Option (ByteArray × Array Nat × MemRegion) :=
  let (mk, src, tmpl) := sym
  match p with
  | .constRun dstOff bs =>
    if decide (mk.size = tmpl.data.size) && decide (dstOff + bs.size ≤ tmpl.data.size) then
      some (fillBytes mk dstOff bs.size 0,
            putSrc (padZeros src (dstOff + bs.size)) dstOff bs.size (fun _ => 0),
            { tmpl with data := blitBytesSlice tmpl.data dstOff bs 0 bs.size })
    else none
  | .copyRun dstOff sl so len =>
    if sl.valid mTmpl && decide (mk.size = tmpl.data.size) &&
       decide (so + len ≤ (sl.data mTmpl).size) && decide (dstOff + len ≤ tmpl.data.size) then
      let start := 257 + sl.base mTmpl + so
      some (fillBytes mk dstOff len 1,
            putSrc (padZeros src (dstOff + len)) dstOff len (fun k => start + k),
            tmpl)
    else none

theorem stepRegionPatchSym_sound {T0 : Marks} {m0 mTmpl : GuestMem} (hm0 : MemRel T0 m0 mTmpl)
    {cur : MemRegion} {sym sym' : ByteArray × Array Nat × MemRegion} {p : RegionPatch}
    (hrel : RegionRel sym.1 cur sym.2.2) (hsrc : MemOk (srcBytes m0) sym.2.1 cur.data)
    (hstep : stepRegionPatchSym mTmpl sym p = some sym') :
    RegionRel sym'.1 (applyRegionPatch m0 cur p) sym'.2.2 ∧
    MemOk (srcBytes m0) sym'.2.1 (applyRegionPatch m0 cur p).data := by
  rcases sym with ⟨mk, src, tmpl⟩
  cases p with
  | constRun dstOff bs =>
    simp only [stepRegionPatchSym, Bool.and_eq_true, decide_eq_true_eq] at hstep
    split at hstep
    rotate_left
    · cases hstep
    rename_i hg
    injection hstep with hstep; subst hstep
    obtain ⟨_, hb⟩ := hg
    refine ⟨?_, ?_⟩
    · exact hrel.blit dstOff 0 bs.size bs bs (fillBytes mk dstOff bs.size 0)
        (by omega) (by omega) hb (fillBytes_size _ _ _ _)
        (fun _ _ _ => rfl) (fun i _ hr => fill_marks_out _ _ _ _ hr)
    · refine (hsrc.pad _).put (blitBytesSlice_size _ _ _ _ _)
        (fun _ _ _ => SrcOk.none) (fun i hi hn => ?_)
      rw [blit_get! _ _ _ _ _ _ (by omega) (by rw [hrel.size]; exact hb) hi, ite_of_not hn]
  | copyRun dstOff sl so len =>
    simp only [stepRegionPatchSym, Bool.and_eq_true, decide_eq_true_eq] at hstep
    split at hstep
    rotate_left
    · cases hstep
    rename_i hg
    injection hstep with hstep; subst hstep
    obtain ⟨⟨⟨hvT, hmkSz⟩, hso⟩, hdst⟩ := hg
    obtain ⟨hv0, hsz0, hbase0⟩ := SrcLoc.valid_size_eq hm0 hvT
    have hso0 : so + len ≤ (sl.data m0).size := by rw [hsz0]; exact hso
    have hdst0 : dstOff + len ≤ cur.data.size := by rw [hrel.size]; exact hdst
    refine ⟨?_, ?_⟩
    · refine hrel.update (blitBytesSlice cur.data dstOff (sl.data m0) so len) tmpl.data
        (fillBytes mk dstOff len 1) (blitBytesSlice_size _ _ _ _ _) rfl (fillBytes_size _ _ _ _) ?_
      intro i hi hm
      by_cases hr : dstOff ≤ i ∧ i < dstOff + len
      · rw [fill_get!, ite_of_pos ⟨hr.1, hr.2, by rw [hmkSz]; exact hi⟩] at hm
        exact absurd hm (by decide)
      · rw [blit_get! _ _ _ _ _ _ hso0 hdst0 (by rw [hrel.size]; exact hi), ite_of_not hr]
        refine hrel.bytes i hi ?_
        rwa [fill_get!, ite_of_not (fun hh => hr ⟨hh.1, hh.2.1⟩)] at hm
    · refine (hsrc.pad _).put (blitBytesSlice_size _ _ _ _ _)
        (fun k hk hi => ?_) (fun i hi hn => ?_)
      · rw [blit_get! _ _ _ _ _ _ hso0 hdst0 hi, ite_of_pos ⟨by omega, by omega⟩,
            Nat.add_sub_cancel_left, ← hbase0, Nat.add_assoc]
        exact SrcLoc.srcOk hv0 (by omega)
      · rw [blit_get! _ _ _ _ _ _ hso0 hdst0 hi, ite_of_not hn]

theorem foldl_regionPatchSym_sound {T0 : Marks} {m0 mTmpl : GuestMem} (hm0 : MemRel T0 m0 mTmpl) :
    ∀ (ps : List RegionPatch) (cur : MemRegion) (sym sym' : ByteArray × Array Nat × MemRegion),
      RegionRel sym.1 cur sym.2.2 →
      MemOk (srcBytes m0) sym.2.1 cur.data →
      ps.foldlM (stepRegionPatchSym mTmpl) sym = some sym' →
      RegionRel sym'.1 (ps.foldl (applyRegionPatch m0) cur) sym'.2.2 ∧
      MemOk (srcBytes m0) sym'.2.1 (ps.foldl (applyRegionPatch m0) cur).data
  | [], cur, sym, sym', hrel, hsrc, h => by injection h with h; subst h; exact ⟨hrel, hsrc⟩
  | p :: ps, cur, sym, sym', hrel, hsrc, h => by
    simp only [List.foldlM, bind, Option.bind_eq_some_iff] at h
    obtain ⟨sym1, hs1, hrest⟩ := h
    obtain ⟨hr1, hc1⟩ := stepRegionPatchSym_sound hm0 hrel hsrc hs1
    exact foldl_regionPatchSym_sound hm0 ps (applyRegionPatch m0 cur p) sym1 sym' hr1 hc1 hrest

/-- Keep list induction in the correctness lemmas and consume the patch arrays directly. -/
private def foldPatches {α β : Type} (ps : Array α) (step : β → α → Option β) (init : β) :=
  ps.toList.foldlM step init

@[inline] private def foldPatchesFast {α β : Type} (ps : Array α) (step : β → α → Option β) (init : β) :=
  ps.foldlM step init

@[csimp] private theorem foldPatches_eq_fast : @foldPatches = @foldPatchesFast := by
  funext α β ps step init
  exact Array.foldlM_toList

def checkRegionPatches (mTmpl : GuestMem) (initSym : ByteArray × Array Nat × MemRegion)
    (postMk : ByteArray) (postSrc : Array Nat) (postTmpl : MemRegion)
    (ps : Array RegionPatch) : Bool :=
  match foldPatches ps (stepRegionPatchSym mTmpl) initSym with
  | none => false
  | some (mkF, srcF, tmplF) => sameBytes postMk postSrc postTmpl mkF srcF tmplF

theorem checkRegionPatches_sound {T0 : Marks} {m0 mTmpl : GuestMem} (hm0 : MemRel T0 m0 mTmpl)
    {initCur postCur : MemRegion} {initSym : ByteArray × Array Nat × MemRegion}
    {postMk : ByteArray} {postSrc : Array Nat} {postTmpl : MemRegion} {ps : Array RegionPatch}
    (hInitRel : RegionRel initSym.1 initCur initSym.2.2)
    (hInitSrc : MemOk (srcBytes m0) initSym.2.1 initCur.data)
    (hPostRel : RegionRel postMk postCur postTmpl)
    (hPostSrc : MemOk (srcBytes m0) postSrc postCur.data)
    (hchk : checkRegionPatches mTmpl initSym postMk postSrc postTmpl ps = true) :
    applyRegionPatches m0 initCur ps = postCur := by
  unfold checkRegionPatches foldPatches at hchk
  cases hf : ps.toList.foldlM (stepRegionPatchSym mTmpl) initSym with
  | none => simp [hf] at hchk
  | some symF =>
    rcases symF with ⟨mkF, srcF, tmplF⟩
    rw [hf] at hchk
    obtain ⟨hrF, hcF⟩ := foldl_regionPatchSym_sound hm0 ps.toList initCur initSym (mkF, srcF, tmplF)
      hInitRel hInitSrc hf
    unfold applyRegionPatches
    rw [← Array.foldl_toList]
    exact (sameBytes_sound hchk hPostRel hrF hPostSrc hcF).symm

def stepRegPatchSym (mTmpl : GuestMem) (sym : ByteArray × Array Srcs × Array UInt64)
    (p : RegBytePatch) : Option (ByteArray × Array Srcs × Array UInt64) :=
  let (rmk, rsrc, rvals) := sym
  let r := p.reg.toNat
  let b := p.byte.toNat
  if decide (r < 11) && decide (b < 8) && decide (rvals.size = 11) && decide (rsrc.size = 11) &&
     decide (rmk.size = 11) && p.srcLoc.valid mTmpl && decide (p.srcOff < (p.srcLoc.data mTmpl).size) then
    let oldS := rsrc[r]!
    let curW := rvals[r]!
    let baseS : Srcs :=
      if rmk.get! r == 0 then (Array.range 8).map fun i => (byteOf curW i).toNat + 1
      else padZeros oldS 8
    let newS := baseS.set! b (257 + p.srcLoc.base mTmpl + p.srcOff)
    some (rmk.set! r 1, rsrc.set! r newS, rvals)
  else none

theorem stepRegPatchSym_sound {T0 : Marks} {m0 mTmpl : GuestMem} (hm0 : MemRel T0 m0 mTmpl)
    {regs : Array UInt64} {sym sym' : ByteArray × Array Srcs × Array UInt64} {p : RegBytePatch}
    (hrSz : regs.size = 11)
    (hrel : ∀ r, r < 11 → sym.1.get! r = 0 → regs[r]! = sym.2.2[r]!)
    (hsrc : ∀ r, r < 11 → RegOk (srcBytes m0) (sym.2.1[r]!) regs[r]!)
    (hstep : stepRegPatchSym mTmpl sym p = some sym') :
    (applyRegPatch m0 regs p).size = 11 ∧
    (∀ r, r < 11 → sym'.1.get! r = 0 → (applyRegPatch m0 regs p)[r]! = sym'.2.2[r]!) ∧
    (∀ r, r < 11 → RegOk (srcBytes m0) (sym'.2.1[r]!) (applyRegPatch m0 regs p)[r]!) := by
  rcases sym with ⟨rmk, rsrc, rvals⟩
  simp only [stepRegPatchSym, Bool.and_eq_true, decide_eq_true_eq] at hstep
  split at hstep
  rotate_left
  · cases hstep
  rename_i hg
  injection hstep with hstep; subst hstep
  obtain ⟨⟨⟨⟨⟨⟨hrLt, hbLt⟩, hvSz⟩, hsSz⟩, hmSz⟩, hvT⟩, hsoT⟩ := hg
  obtain ⟨hv0, hsz0, hbase0⟩ := SrcLoc.valid_size_eq hm0 hvT
  have hso0 : p.srcOff < (p.srcLoc.data m0).size := by rw [hsz0]; exact hsoT
  refine ⟨by simp [applyRegPatch, array_set_bang_size, hrSz], fun q hq hmq => ?_, fun q hq => ?_⟩
  · by_cases heq : p.reg.toNat = q
    · subst heq
      rw [get!_set!, if_pos ⟨rfl, by omega⟩] at hmq
      exact absurd hmq (by decide)
    · rw [get!_set!, if_neg (fun hh => heq hh.1)] at hmq
      simp only [applyRegPatch]
      rw [getElem_bang_set_bang_ne _ _ _ _ heq]
      exact hrel q hq hmq
  · simp only [applyRegPatch]
    by_cases heq : p.reg.toNat = q
    · subst heq
      have hgetR : regs.getD p.reg.toNat 0 = regs[p.reg.toNat]! := by
        rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega), getElem!_pos _ _ (by omega)]; rfl
      rw [getElem_bang_set_bang_self _ _ _ (by omega), getElem_bang_set_bang_self _ _ _ (by omega), hgetR]
      intro i hi
      rw [byteOf_setWordByte _ _ _ hi]
      have hbaseSz : ((if rmk.get! p.reg.toNat == 0 then
          (Array.range 8).map fun j => (byteOf rvals[p.reg.toNat]! j).toNat + 1
        else padZeros rsrc[p.reg.toNat]! 8) : Srcs).size ≥ 8 := by
        split
        · rw [Array.size_map, Array.size_range]; exact Nat.le_refl _
        · exact padZeros_size _ 8
      rw [getD_set!]
      by_cases hib : p.byte.toNat = i
      · subst hib
        rw [if_pos ⟨rfl, by omega⟩, if_pos rfl, ← hbase0]
        exact SrcLoc.srcOk hv0 hso0
      · rw [if_neg (fun hh => hib hh.1)]
        rw [show (if i = p.byte.toNat then (p.srcLoc.data m0).get! p.srcOff else byteOf regs[p.reg.toNat]! i) =
              byteOf regs[p.reg.toNat]! i from if_neg (fun hh => hib hh.symm)]
        cases hmk0 : rmk.get! p.reg.toNat == 0
        · simp only [Bool.false_eq_true, ↓reduceIte, padZeros_getD]
          exact hsrc p.reg.toNat hrLt i hi
        · simp only [↓reduceIte]
          have hmk0' : rmk.get! p.reg.toNat = 0 := eq_of_beq hmk0
          rw [Array.getD_eq_getD_getElem?, Array.getElem?_map, Array.getElem?_range, if_pos hi,
              hrel p.reg.toNat hrLt hmk0']
          exact SrcOk.known
    · rw [getElem_bang_set_bang_ne _ _ _ _ heq, getElem_bang_set_bang_ne _ _ _ _ heq]
      exact hsrc q hq

theorem foldl_regPatchSym_sound {T0 : Marks} {m0 mTmpl : GuestMem} (hm0 : MemRel T0 m0 mTmpl) :
    ∀ (ps : List RegBytePatch) (regs : Array UInt64) (sym sym' : ByteArray × Array Srcs × Array UInt64),
      regs.size = 11 →
      (∀ r, r < 11 → sym.1.get! r = 0 → regs[r]! = sym.2.2[r]!) →
      (∀ r, r < 11 → RegOk (srcBytes m0) (sym.2.1[r]!) regs[r]!) →
      ps.foldlM (stepRegPatchSym mTmpl) sym = some sym' →
      (ps.foldl (applyRegPatch m0) regs).size = 11 ∧
      (∀ r, r < 11 → sym'.1.get! r = 0 → (ps.foldl (applyRegPatch m0) regs)[r]! = sym'.2.2[r]!) ∧
      (∀ r, r < 11 → RegOk (srcBytes m0) (sym'.2.1[r]!) (ps.foldl (applyRegPatch m0) regs)[r]!)
  | [], regs, sym, sym', hsz, hrel, hsrc, h => by injection h with h; subst h; exact ⟨hsz, hrel, hsrc⟩
  | p :: ps, regs, sym, sym', hsz, hrel, hsrc, h => by
    simp only [List.foldlM, bind, Option.bind_eq_some_iff] at h
    obtain ⟨sym1, hs1, hrest⟩ := h
    obtain ⟨hsz1, hr1, hc1⟩ := stepRegPatchSym_sound hm0 hsz hrel hsrc hs1
    exact foldl_regPatchSym_sound hm0 ps (applyRegPatch m0 regs p) sym1 sym' hsz1 hr1 hc1 hrest

private abbrev checkFrom (S0 : Prov) (env : SlotEnv) (plan : FastPrefixPlan) (sp : SparseFastPlan) : Bool :=
  let a := plan.trail
  let t0 := env.template
  let T0 := env.marks
  decide (sp.steps = plan.steps) &&
  decide (sp.resumePc = plan.resumePc) &&
  decide (sp.cuCost = plan.cuCost) &&
  decide (a.t.frames.size = 0) &&
  decide (sp.baseRegs.size = 11) &&
  decide (t0.mem.extRegions.size = a.t.mem.extRegions.size) &&
  (match foldPatches sp.regPatches (stepRegPatchSym t0.mem)
      (⟨Array.replicate 11 0⟩, Array.replicate 11 #[], sp.baseRegs) with
   | none => false
   | some (rmk, rsrc, rvals) =>
     decide (rmk.size = 11) && decide (rsrc.size = 11) && decide (rvals.size = 11) &&
     allBelow (fun r =>
       sameWord (a.T.regs.get! r != 0) (a.S.regs.getD r #[]) a.t.regs[r]!
                (rmk.get! r != 0) (rsrc[r]!) (rvals[r]!)) 11) &&
  checkRegionPatches t0.mem (T0.stack, S0.stack, t0.mem.stack) a.T.stack a.S.stack a.t.mem.stack sp.stackPatches &&
  checkRegionPatches t0.mem (T0.heap, S0.heap, t0.mem.heap) a.T.heap a.S.heap a.t.mem.heap sp.heapPatches &&
  checkRegionPatches t0.mem (T0.input, S0.input, t0.mem.input) a.T.input a.S.input a.t.mem.input sp.inputPatches &&
  allBelow (fun idx =>
    checkRegionPatches t0.mem (T0.ext[idx]!, S0.ext.getD idx #[], t0.mem.extRegions[idx]!)
      (a.T.ext[idx]!) (a.S.ext.getD idx #[]) (a.t.mem.extRegions[idx]!)
      (sp.extPatches.getD idx #[])) t0.mem.extRegions.size

def checkSparseFastPlan (env : SlotEnv) (plan : FastPrefixPlan) (sp : SparseFastPlan) : Bool :=
  checkFrom (.start env.template env.marks) env plan sp

/-! ### 4.2 Untrusted sparse run extractor -/

/-- The trail shares untouched vectors with the initial state. Equality of the data and
    marks alone is insufficient: a copy can change a source without changing either. -/
@[inline] private def unchanged (a b : Array Nat) (m n d e : ByteArray) : Bool :=
  withPtrEq a b (fun _ => decide (a = b)) (fun h => by simp [h]) &&
  withPtrEq m n (fun _ => decide (m = n)) (fun h => by simp [h]) &&
  withPtrEq d e (fun _ => decide (d = e)) (fun h => by simp [h])

private theorem unchanged_eq (a b : Array Nat) (m n d e : ByteArray) :
    unchanged a b m n d e = true ↔ (a = b ∧ m = n) ∧ d = e := by
  simp only [unchanged, withPtrEq, Bool.and_eq_true, decide_eq_true_eq]

/-- Behind the words from `i` on that are known on both sides and the same: 32 bytes at a time, then 8. -/
def skipSame (m0 m1 d0 d1 : @& ByteArray) (lim i : Nat) : Nat :=
  let diff (i : Nat) : UInt64 := FastByteSlab.baReadU64LE m0 i ||| FastByteSlab.baReadU64LE m1 i ||| (FastByteSlab.baReadU64LE d0 i ^^^ FastByteSlab.baReadU64LE d1 i)
  if i + 32 ≤ lim then
    if (diff i ||| diff (i + 8) ||| diff (i + 16) ||| diff (i + 24)) == 0 then skipSame m0 m1 d0 d1 lim (i + 32)
    else if diff i == 0 then skipSame m0 m1 d0 d1 lim (i + 8) else i
  else if i + 8 ≤ lim then if diff i == 0 then skipSame m0 m1 d0 d1 lim (i + 8) else i
  else i
termination_by lim - i

/-- Extract coalesced sparse `RegionPatch`es turning `(preMk, d0)` into `(postMk, postSrc, d1)`.
    Untrusted (independently verified by `checkSparseFastPlan`): uses an untouched-region fast path
    plus an 8-byte `baReadU64LE` word scan to skip zeroed stack prefixes and invariant buffers 8× faster. -/
def extractRegionPatches (ix : SrcIndex) (mTmpl : GuestMem) (selfLoc : Option SrcLoc)
    (preMk d0 postMk : ByteArray) (postSrc : Array Nat) (d1 : ByteArray)
    (preSrc : Array Nat := #[]) : Array RegionPatch := Id.run do
  if unchanged preSrc postSrc preMk postMk d0 d1 then
    return #[]
  let selfBase := selfLoc.map fun loc => match loc with
    | .input => 0
    | .ext idx => ix.bases[idx]!
  let n := d1.size
  let wordLim := Nat.min n (Nat.min d0.size (Nat.min preMk.size postMk.size))
  let mut out : Array RegionPatch := #[]
  let mut i : Nat := 0
  while i < n do
    i := skipSame preMk postMk d0 d1 wordLim i
    if i ≥ n then break
    let mk := postMk.get! i != 0
    let s  := postSrc.getD i 0
    let constVal? : Option UInt8 :=
      if !mk then some (d1.get! i)
      else if s != 0 && s ≤ 256 then some (s - 1).toUInt8
      else none
    match constVal? with
    | some v =>
      if preMk.get! i == 0 && i < d0.size && d0.get! i == v then
        i := i + 1
      else
        let start := i
        let mut bs := ByteArray.empty.push v
        i := i + 1
        while i < n do
          let mk2 := postMk.get! i != 0
          let s2  := postSrc.getD i 0
          let cv2 : Option UInt8 :=
            if !mk2 then some (d1.get! i)
            else if s2 != 0 && s2 ≤ 256 then some (s2 - 1).toUInt8
            else none
          match cv2 with
          | some v2 =>
            if preMk.get! i == 0 && i < d0.size && d0.get! i == v2 then break
            bs := bs.push v2
            i := i + 1
          | none => break
        out := out.push (.constRun start bs)
    | none =>
      if s ≥ 257 then
        if let some base := selfBase then
          if preMk.get! i != 0 && s == 257 + base + i then
            i := i + 1
            continue
        match resolveSrc ix (s - 257) with
        | some (sl, so) =>
          let start := i
          let mut len := 1
          i := i + 1
          while i < n do
            let mk2 := postMk.get! i != 0
            let s2  := postSrc.getD i 0
            if mk2 && s2 == s + len && so + len < (sl.data mTmpl).size then
              if selfLoc == some sl && so + len == i && preMk.get! i != 0 then break
              len := len + 1
              i := i + 1
            else break
          out := out.push (.copyRun start sl so len)
        | none => i := i + 1
      else i := i + 1
  return out

/-- Extract base registers + sparse `RegBytePatch`es from `(a.t, a.T, a.S)`. -/
def extractRegPatches (ix : SrcIndex) (a : Trail) : Array UInt64 × Array RegBytePatch := Id.run do
  let mut base := Array.emptyWithCapacity 11
  let mut ps : Array RegBytePatch := #[]
  for r in [:11] do
    let mk := a.T.regs.get! r != 0
    let tmplW := a.t.regs[r]!
    if !mk then
      base := base.push tmplW
    else
      let srcs := a.S.regs.getD r #[]
      let mut w : UInt64 := 0
      for b in [:8] do
        let s := srcs.getD b 0
        if s != 0 && s ≤ 256 then
          w := w ||| ((s - 1).toUInt64 <<< (8 * b).toUInt64)
        else if s ≥ 257 then
          match resolveSrc ix (s - 257) with
          | some (sl, so) => ps := ps.push ⟨r.toUInt8, b.toUInt8, sl, so⟩
          | none => pure ()
      base := base.push w
  return (base, ps)

/-- Build and certify a `SparseFastPlan` from a `FastPrefixPlan`. -/
private def buildFrom (S0 : Prov) (env : SlotEnv) (plan : FastPrefixPlan) : Option SparseFastPlan :=
  let a := plan.trail
  let t0 := env.template
  let T0 := env.marks
  let ix := SrcIndex.build t0.mem
  let (baseRegs, regPatches) := extractRegPatches ix a
  let sp : SparseFastPlan := {
    steps := plan.steps
    resumePc := plan.resumePc
    cuCost := plan.cuCost
    baseRegs
    regPatches
    stackPatches := extractRegionPatches ix t0.mem none T0.stack t0.mem.stack.data a.T.stack a.S.stack a.t.mem.stack.data S0.stack
    heapPatches  := extractRegionPatches ix t0.mem none T0.heap t0.mem.heap.data a.T.heap a.S.heap a.t.mem.heap.data S0.heap
    inputPatches := extractRegionPatches ix t0.mem (some .input) T0.input t0.mem.input.data a.T.input a.S.input a.t.mem.input.data S0.input
    extPatches   := (Array.range t0.mem.extRegions.size).map fun idx =>
      extractRegionPatches ix t0.mem (some (.ext idx)) (T0.ext[idx]!) (t0.mem.extRegions[idx]!).data
        (a.T.ext[idx]!) (a.S.ext.getD idx #[]) (a.t.mem.extRegions[idx]!).data (S0.ext.getD idx #[])
  }
  if checkFrom S0 env plan sp then some sp else none

def buildSparseFastPlan (env : SlotEnv) (plan : FastPrefixPlan) : Option SparseFastPlan :=
  buildFrom (.start env.template env.marks) env plan

/-- Plan the prefix and emit verified sparse patches without cached program facts. -/
def planSparseFastPrefix (c : SyscallCfg) (allow : UInt32 → Bool) (M : SysModel)
    (env : SlotEnv) (P : PackedIrProg) : Option (FastPrefixPlan × SparseFastPlan) :=
  match planFastPrefix c allow M env P true with
  | none => none
  | some plan => (buildSparseFastPlan env plan).map fun sp => (plan, sp)

/-! ### Prepared online evaluation -/

/-- Facts about this particular lifted program. The proofs erase, leaving the opened
    program ready for both discovery and replay. A failed scan disables specialization. -/
structure PreparedPrefix (P : PackedIrProg) where
  opened : PackedIrProg
  intrinsics : Intrinsics.Table opened
  opened_eq : opened = openBase P
  scanOk : (DirectEntries.scan P P.numSlots 0 (BitSet.empty P.numSlots)).isSome = true

def preparePrefix (P : PackedIrProg) : Option (PreparedPrefix P) :=
  if h : (DirectEntries.scan P P.numSlots 0 (BitSet.empty P.numSlots)).isSome then
    let opened := openBase P
    some ⟨opened, Intrinsics.prepare opened, rfl, h⟩
  else none

private def evalFrom (initial : Prov) {P : PackedIrProg} (pp : PreparedPrefix P) (c : SyscallCfg)
    (allow : UInt32 → Bool) (M : SysModel) (env : SlotEnv) (steps : Nat) :
    Option (FastPrefixPlan × ByteArray × Nat) :=
  if decide (env.template.frames.size = 0) && decide (0 < steps) then
    match Intrinsics.replay pp.intrinsics c allow M steps
        ⟨env.template, env.marks, initial, 0⟩ (ByteArray.empty, 0) with
    | none => none
    | some (a, out) =>
      if decide (a.t.frames.size = 0) && covered a then some (⟨steps, a⟩, out) else none
  else none

def evalPrepared {P : PackedIrProg} (pp : PreparedPrefix P) (c : SyscallCfg)
    (allow : UInt32 → Bool) (M : SysModel) (env : SlotEnv) (steps : Nat) :
    Option (FastPrefixPlan × ByteArray × Nat) :=
  evalFrom (.start env.template env.marks) pp c allow M env steps

theorem evalPrepared_eq {P : PackedIrProg} (pp : PreparedPrefix P) (c : SyscallCfg)
    (allow : UInt32 → Bool) (M : SysModel) (env : SlotEnv) (steps : Nat) :
    evalPrepared pp c allow M env steps =
      (evalFastPrefix c allow M env P true steps).map fun plan =>
        (plan, skippedCalls c allow M (openBase P) steps
          ⟨env.template, env.marks, .start env.template env.marks, 0⟩ (ByteArray.empty, 0)) := by
  simp only [evalPrepared, evalFrom, Intrinsics.replay_eq, pp.opened_eq, evalFastPrefix, pp.scanOk, Bool.true_and,
    Bool.not_true, Bool.false_or]
  split
  · cases skipRun c allow M (openBase P) steps
      ⟨env.template, env.marks, .start env.template env.marks, 0⟩ with
    | none => rfl
    | some a => simp only [Option.map_some]; split <;> rfl
  · rfl

/-- The ABI supplies clear initial stack and heap masks. Only discovery uses that hint.
    Check the entry and actual encoded size again before publishing the patches. -/
def planPrepared {P : PackedIrProg} (pp : PreparedPrefix P) (c : SyscallCfg)
    (allow : UInt32 → Bool) (M : SysModel) (env : SlotEnv) (maxLog : Nat) :
    Option (SparseFastPlan × ByteArray × Nat) := do
  let steps ← discover (.start env.template env.marks) c allow M env pp.opened true (some maxLog) 0 pp.intrinsics
  let (plan, out) ← evalPrepared pp c allow M env steps
  let sp ← buildSparseFastPlan env plan
  if sp.resumePc < P.numSlots ∧ out.1.size ≤ maxLog then some (sp, out) else none

/-- Keep a single initial provenance vector alive across discovery, replay, extraction and
    certification. Copies of the trail share each untouched region with that vector. -/
private def planShared {P : PackedIrProg} (pp : PreparedPrefix P) (c : SyscallCfg)
    (allow : UInt32 → Bool) (M : SysModel) (env : SlotEnv) (maxLog : Nat) :
    Option (SparseFastPlan × ByteArray × Nat) := do
  let initial := Prov.start env.template env.marks
  let steps ← discover initial c allow M env pp.opened true (some maxLog) 0 pp.intrinsics
  let (plan, out) ← evalFrom initial pp c allow M env steps
  let sp ← buildFrom initial env plan
  if sp.resumePc < P.numSlots ∧ out.1.size ≤ maxLog then some (sp, out) else none

@[csimp] private theorem planPrepared_eq_shared : @planPrepared = @planShared := rfl

/-- A prepared result supplies the same two premises as the general handover proof,
    and the same records as a separate skippedCalls walk. -/
theorem planPrepared_checked {P : PackedIrProg} {pp : PreparedPrefix P} {c : SyscallCfg}
    {allow : UInt32 → Bool} {M : SysModel} {env : SlotEnv} {maxLog : Nat}
    {sp : SparseFastPlan} {out : ByteArray × Nat}
    (h : planPrepared pp c allow M env maxLog = some (sp, out)) :
    sp.resumePc < P.numSlots ∧ out.1.size ≤ maxLog ∧
    out = skippedCalls c allow M (openBase P) sp.steps
      ⟨env.template, env.marks, .start env.template env.marks, 0⟩ (ByteArray.empty, 0) ∧
    ∃ plan, evalFastPrefix c allow M env P true sp.steps = some plan ∧
      checkSparseFastPlan env plan sp = true := by
  simp only [planPrepared, bind, Option.bind_eq_some_iff, evalPrepared_eq, Option.map_eq_some_iff] at h
  obtain ⟨steps, _, _, ⟨plan, he, rfl⟩, sp', hb, hr⟩ := h
  dsimp only at hr hb
  split at hr
  · rename_i hg
    cases hr
    unfold buildSparseFastPlan buildFrom at hb
    dsimp only at hb
    split at hb
    · rename_i hchk
      cases hb
      have hp : plan.steps = steps := by
        unfold evalFastPrefix at he
        split at he <;> try contradiction
        split at he <;> try contradiction
        split at he <;> try contradiction
        cases he
        rfl
      refine ⟨hg.1, hg.2, ?_, plan, ?_, hchk⟩
      · dsimp only
        rw [hp]
      · dsimp only
        rw [hp]
        exact he
    · cases hb
  · cases hr

/-! ### 4.3 End-to-end Sparse Patch Soundness -/

/-- `checkSparseFastPlan_apply_eq` from the two checks alone: how the cut-point `steps` was found is no premise. -/
theorem checkSparseFastPlan_apply_eq_of_eval {c : SyscallCfg} {allow : UInt32 → Bool} {M : SysModel}
    {env : SlotEnv} {P : PackedIrProg} {steps : Nat} {plan : FastPrefixPlan} {sp : SparseFastPlan}
    (heval : evalFastPrefix c allow M env P true steps = some plan)
    (hsp : checkSparseFastPlan env plan sp = true)
    {sys : SyscallHandler} (hM : M.Sound sys) (hX : Exact c allow sys)
    {st : VmState} (hm : env.Matches st) (hcu : (sp.cuCost : Int) ≤ st.cu.toInt)
    {cu : Int64} (hd : cu.toInt = st.cu.toInt - sp.cuCost) :
    sp.apply st cu = plan.apply st cu := by
  have hsp' := hsp
  unfold checkSparseFastPlan checkFrom foldPatches at hsp'
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hsp'
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨eSteps, ePc⟩, eCu⟩, eFr0⟩, eBaseSz⟩, eExtSz⟩, hRegFold⟩, hStack⟩, hHeap⟩, hInput⟩, hExt⟩ := hsp'
  have hcuPlan : (plan.cuCost : Int) ≤ st.cu.toInt := by rw [← eCu]; exact hcu
  have hdPlan : cu.toInt = st.cu.toInt - plan.cuCost := by rw [← eCu]; exact hd
  obtain ⟨_, _, hPostRel, _⟩ := evalFastPrefix_run heval hM hX hm hcuPlan hdPlan
  -- Also obtain `On` at `plan.trail` for `Copy plan.trail.S`
  have hm0 : PrefixRel env.marks st env.template := hm
  unfold evalFastPrefix at heval
  split at heval; rotate_left; · cases heval
  rename_i hg0
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hg0
  split at heval; · cases heval
  rename_i a hrun
  split at heval; rotate_left; · cases heval
  injection heval with heval; subst heval
  have hon0 : On (srcBytes st.mem) st { vm := st }
      ⟨env.template, env.marks, .start env.template env.marks, 0⟩ :=
    ⟨hm0, .startAll hm0.mem (by rw [hm0.frames.size]; exact hg0.1.2),
     rfl, rfl, rfl, by simp, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨s', hon', _⟩ := skipRun_run hM hX steps _ a { vm := st } hrun hon0 hcuPlan
  have hcuEq : s'.vm.cu = cu := Int64.toInt_inj.mp (by rw [hon'.cu, hdPlan]; rfl)
  have hvmEq : FastPrefixPlan.apply ⟨steps, a⟩ st cu = s'.vm := by
    unfold FastPrefixPlan.apply; dsimp only
    rw [← hcuEq]
    exact (materializeTrail_eq hon' (Bool.and_eq_true_iff.mp (by assumption)).2).symm
  rw [hvmEq]
  have hStartCopy := Copy.startAll hm0.mem (s := st) (by rw [hm0.frames.size]; exact hg0.1.2)
  -- 1. Registers
  split at hRegFold
  · cases hRegFold
  rename_i rmk rsrc rvals hrFold
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hRegFold
  obtain ⟨⟨⟨hrmkSz, hrsrcSz⟩, hrvalsSz⟩, hrSame⟩ := hRegFold
  obtain ⟨hOutRegSz, hOutRegRel, hOutRegSrc⟩ := foldl_regPatchSym_sound hm0.mem
    sp.regPatches.toList sp.baseRegs (⟨Array.replicate 11 0⟩, Array.replicate 11 #[], sp.baseRegs)
    (rmk, rsrc, rvals) eBaseSz (fun _ _ _ => rfl)
    (fun r hr => by
      have : (Array.replicate 11 (#[] : Srcs))[r]! = #[] := by
        rw [getElem!_pos _ r (by simp [hr])]; simp
      rw [this]; exact RegOk.none) hrFold
  have eqRegs : (sp.regPatches.foldl (applyRegPatch st.mem) sp.baseRegs) = s'.vm.regs := by
    rw [← Array.foldl_toList]
    have zS := hon'.rel.regs.size
    have zT : a.t.regs.size = 11 := by
      have hc := (Bool.and_eq_true_iff.mp (by assumption : (!true || decide (a.t.frames.size = 0)) && covered a = true)).2
      unfold covered at hc; simp only [agree, Bool.and_eq_true, decide_eq_true_eq] at hc
      exact hc.1.1.1.1.1.1.1.1.1.2
    apply Array.ext (by omega)
    intro r h1 h2
    have hr : r < 11 := by omega
    have e : r.toUInt8.toNat = r := by
      simp [Nat.toUInt8, UInt8.toNat_ofNat', Nat.mod_eq_of_lt (show r < 256 by omega)]
    have hw := sameWord_sound (allBelow_spec _ _ hrSame r hr)
      (fun m => by have := hon'.rel.regs.vals r.toUInt8 (by unfold Marks.reg; rw [e]; exact m); rwa [e] at this)
      (fun m => hOutRegRel r hr (by dsimp only; simpa using m))
      (hon'.copy.regs r hr) (hOutRegSrc r hr)
    rw [← getElem!_pos _ r h1, ← getElem!_pos s'.vm.regs r h2]
    exact hw.symm
  -- 2. Stack, Heap, Input, ExtRegions
  have eqStack := checkRegionPatches_sound hm0.mem hm0.mem.stack hStartCopy.stack
    hon'.rel.mem.stack hon'.copy.stack hStack
  have eqHeap := checkRegionPatches_sound hm0.mem hm0.mem.heap hStartCopy.heap
    hon'.rel.mem.heap hon'.copy.heap hHeap
  have eqInput := checkRegionPatches_sound hm0.mem hm0.mem.input hStartCopy.input
    hon'.rel.mem.input hon'.copy.input hInput
  have eqExt : ((Array.range st.mem.extRegions.size).map fun idx =>
      applyRegionPatches st.mem (st.mem.extRegions[idx]!) (sp.extPatches.getD idx #[])) =
      s'.vm.mem.extRegions := by
    have z0 := hm0.mem.extSize
    have z1 := hon'.rel.mem.extSize
    dsimp only at eExtSz
    apply Array.ext (by rw [Array.size_map, Array.size_range]; omega)
    intro idx h1 h2
    rw [Array.size_map, Array.size_range] at h1
    have hidxT0 : idx < env.template.mem.extRegions.size := by omega
    have hidxT1 : idx < a.t.mem.extRegions.size := by omega
    rw [Array.getElem_map, Array.getElem_range, ← getElem!_pos s'.vm.mem.extRegions idx h2]
    exact checkRegionPatches_sound hm0.mem (hm0.mem.ext idx hidxT0) (hStartCopy.ext idx h1)
      (hon'.rel.mem.ext idx hidxT1) (hon'.copy.ext idx h2)
      (allBelow_spec _ _ hExt idx hidxT0)
  have eqFr : s'.vm.frames = #[] :=
    Array.eq_empty_of_size_eq_zero (by rw [hon'.rel.frames.size]; exact eFr0)
  have eqPc : sp.resumePc = s'.vm.pc := by rw [ePc, hon'.rel.pc]; rfl
  have eqRo := hon'.ro.symm
  have eqFv := hon'.fv.symm; have eqFl := hon'.fl.symm; have eqFk := hon'.fk.symm
  have eqRd := hon'.rd.symm; have eqRp := hon'.rp.symm
  cases s' with
  | mk vm w0 w1 wm =>
    cases vm with
    | mk r1 pc1 cu1 fr1 m1 fv1 fl1 fk1 rd1 rp1 =>
      cases m1 with
      | mk ro1 st1 hp1 in1 ex1 =>
        dsimp only [SparseFastPlan.apply] at eqRegs eqStack eqHeap eqInput eqExt eqFr eqPc hcuEq eqRo eqFv eqFl eqFk eqRd eqRp ⊢
        subst eqRegs eqStack eqHeap eqInput eqExt eqFr eqPc hcuEq eqRo eqFv eqFl eqFk eqRd eqRp
        rfl

theorem checkSparseFastPlan_apply_eq {c : SyscallCfg} {allow : UInt32 → Bool} {M : SysModel}
    {env : SlotEnv} {P : PackedIrProg} {plan : FastPrefixPlan} {sp : SparseFastPlan}
    (hplan : planFastPrefix c allow M env P true = some plan)
    (hsp : checkSparseFastPlan env plan sp = true)
    {sys : SyscallHandler} (hM : M.Sound sys) (hX : Exact c allow sys)
    {st : VmState} (hm : env.Matches st) (hcu : (sp.cuCost : Int) ≤ st.cu.toInt)
    {cu : Int64} (hd : cu.toInt = st.cu.toInt - sp.cuCost) :
    sp.apply st cu = plan.apply st cu := by
  obtain ⟨_, _, heval⟩ := Option.bind_eq_some_iff.mp hplan
  exact checkSparseFastPlan_apply_eq_of_eval heval hsp hM hX hm hcu hd

/-- **Sparse delta fast-prefix soundness (`sparseFastPrefix_sound`).**
    Applying ONLY the sparse register and memory patches `sp.apply st cu` (`< 15 ns` in C, zero
    256 KiB stack snapshot copy) and entering `resumeBase P sp.resumePc` produces the exact
    `OutcomeObsEq` outcome of `P` at fuel `sp.steps + f`, with **no `CallsLand` premise** and full
    direct-mapped `extRegions` + `--any-user` + mutating pool-reserve generality. -/
theorem sparseFastPrefix_sound {c : SyscallCfg} {allow : UInt32 → Bool} {M : SysModel}
    {env : SlotEnv} {P : PackedIrProg} {plan : FastPrefixPlan} {sp : SparseFastPlan}
    (h : planSparseFastPrefix c allow M env P = some (plan, sp))
    {sys : SyscallHandler} (hM : M.Sound sys) (hX : Exact c allow sys)
    {st : VmState} (hm : env.Matches st) (hcu : (sp.cuCost : Int) ≤ st.cu.toInt)
    {cu : Int64} (hd : cu.toInt = st.cu.toInt - sp.cuCost) (f : Nat) :
    OutcomeObsEq
      (packedSemantics.runFuel (resumeBase P sp.resumePc) sys f (sp.apply st cu))
      (packedSemantics.runFuel P sys (sp.steps + f) st) := by
  unfold planSparseFastPrefix at h
  cases hp : planFastPrefix c allow M env P true with
  | none => simp [hp] at h
  | some p =>
    rw [hp] at h
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨sp', hbuild, heq⟩ := h
    injection heq with e1 e2
    subst e1; subst e2
    unfold buildSparseFastPlan buildFrom at hbuild
    dsimp only at hbuild
    split at hbuild
    rotate_left
    · cases hbuild
    rename_i hchk
    injection hbuild with hbuild
    subst hbuild
    have happly := checkSparseFastPlan_apply_eq hp hchk hM hX hm hcu hd
    rw [happly]
    exact fastPrefix_sound hp hM hX hm hcu hd f

/-! ## 5. Proved Call-Graph-Pruned Resume Program (`pruneResumeBase`) -/

/-- Plain lifted sBPF opcode (or `.empty`) with no indirect `callReg` and no multi-slot macro/fusion op. -/
@[inline] def isPlainNoCallxOp : IrOpView → Bool
  | .empty | .alu64Imm _ _ _ | .alu64Reg _ _ _ | .alu32Imm _ _ _ | .alu32Reg _ _ _
  | .endian _ _ | .lddw _ _ | .ldx _ _ _ _ | .stx _ _ _ _ | .stImm _ _ _ _
  | .ja _ | .jcc64Imm _ _ _ _ | .jcc64Reg _ _ _ _ | .jcc32Imm _ _ _ _ | .jcc32Reg _ _ _ _
  | .callImm _ | .callSyscall _ | .exit => true
  | _ => false

/-- Overwrite every unreachable non-`.empty`, non-`.lddw` slot with `.exit` (preserving `OpHeads`
    and `TargetIrWf` across `0 .. numSlots` while eliminating unreachable `callReg`, branches,
    and calls so `OptPreset` / `buildBlockBoundsCfg` / `buildMachPlan` / `codeFor` emit only
    reachable blocks across both x86-64 and ARM64). -/
private def copyKeptSlots (slots : ByteArray) (S : @& BitSet) (numSlots : Nat) : ByteArray := Id.run do
  let (exitLo, exitHi) := IrOpView.exit.encodeSlot
  let mut out := slots
  for pc in [:numSlots] do
    if !S.test pc then
      let base := 16 * pc
      if base + 16 ≤ out.size then
        let tag := IrOpView.byte0 (FastByteSlab.baReadU64LE out base)
        if tag != 0 && tag != 6 && tag != 18 then
          out := FastByteSlab.baWriteU64LE out base exitLo
          out := FastByteSlab.baWriteU64LE out (base + 8) exitHi
  return out

/-- Intersect `leaders` with reachable set `S` and ensure `resumePc` is a leader. -/
private def maskResumeLeaders (leaders S : @& BitSet) (numSlots resumePc : Nat) : BitSet := Id.run do
  let nBytes := (numSlots + 7) / 8
  let mut bs := zeroByteArray nBytes
  let lim := Nat.min nBytes (Nat.min leaders.bytes.size S.bytes.size)
  for i in [:lim] do
    let b := leaders.bytes.get! i &&& S.bytes.get! i
    if b != 0 then
      bs := bs.set! i b
  return (⟨numSlots, bs⟩ : BitSet).set resumePc

/-- Trusted static certificate for a call-graph-pruned resume program: `noKeptCallx`, closed under
    all static successors of `B` (including every syscall continuation, so valid for any `SyscallPcWf`
    handler), plain non-macro slots, identical raw slots on `S`, and `resumePc` kept & marked leader. -/
def certifyResumePrune (B : PackedIrProg) (ns : ByteArray) (L : BitSet) (S : BitSet) : Bool :=
  let R : PackedIrProg := { B with slots := ns, leaders := L }
  decide (ns.size = B.slots.size) &&
  (!decide (B.entryPc < B.numSlots) || R.isLeader B.entryPc) &&
  inS S B.numSlots B.entryPc &&
  noKeptCallx B S &&
  allBelow (fun pc => !S.test pc ||
    (R.getSlotRaw pc == B.getSlotRaw pc &&
     isPlainNoCallxOp (B.getSlot pc) &&
     succsOk (fun _ => false) S B.numSlots pc (B.getSlot pc))) B.numSlots

/-- What the code generators ask of the rest: outside of `S` a slot holds a plain operation of `B`, or an `.exit` in place of
    an operation of one slot, and every block start of the result is one of `B`. -/
def certifyShape (B : PackedIrProg) (ns : ByteArray) (L S : BitSet) : Bool :=
  let R : PackedIrProg := { B with slots := ns, leaders := L }
  decide ((B.numSlots + 7) / 8 ≤ L.bytes.size) &&
  allBelow (fun pc => (!L.test pc || B.isLeader pc) &&
    (S.test pc ||
     (R.getSlotRaw pc == IrOpView.exit.encodeSlot && (B.getSlot pc).slotStride == 1 && !(B.getSlot pc == .empty)) ||
     (R.getSlotRaw pc == B.getSlotRaw pc && isPlainNoCallxOp (B.getSlot pc)))) B.numSlots

/-- Compute the reachable slot bitset from `resumePc`, overwrite unreachable non-`.empty`/non-`.lddw`
    slots with `.exit` (preserving `OpHeads` / `TargetIrWf`), prune unreachable `leaders`, and certify
    closure + `noKeptCallx`. Falls back to `resumeBase P resumePc` whenever any reachable indirect
    `callReg` exists or certification fails. -/
def pruneResumeBase (P : PackedIrProg) (resumePc : Nat) : PackedIrProg :=
  let B := resumeBase P resumePc
  let S := closureLoop (fun _ => false) B (2 * B.numSlots + 2) #[resumePc] (BitSet.empty B.numSlots)
  if noKeptCallx B S then
    let ns := copyKeptSlots B.slots S B.numSlots
    let L := maskResumeLeaders B.leaders S B.numSlots resumePc
    if certifyResumePrune B ns L S && certifyShape B ns L S then { B with slots := ns, leaders := L } else B
  else B

private theorem certifyResumePrune_step (B : PackedIrProg) (ns : ByteArray) (L S : BitSet)
    (hcert : certifyResumePrune B ns L S = true) (sys : SyscallHandler) (hsys : SyscallPcWf sys) :
    let R : PackedIrProg := { B with slots := ns, leaders := L }
    let Inv : PackedIrState → PackedIrState → Prop := fun s2 s1 =>
      s2 = s1 ∧ RegsWf s1.vm ∧ s1.coldMidBlock = false ∧
      inS S B.numSlots s1.vm.pc = true ∧ FramesIn S B.numSlots s1.vm.frames
    ∀ s2 s1, Inv s2 s1 → StepOutcomeRel Inv (stepPackedIr R sys s2) (stepPackedIr B sys s1) := by
  intro R Inv s2 s1 hinv
  obtain ⟨rfl, hwf, hwarm, hin, hfr⟩ := hinv
  simp only [certifyResumePrune, Bool.and_eq_true, decide_eq_true_eq] at hcert
  obtain ⟨⟨⟨⟨_, _⟩, _⟩, _⟩, hall⟩ := hcert
  by_cases hcu : s2.vm.cu ≤ 0
  · simp only [stepPackedIr, hcu, ↓reduceIte]; exact ⟨rfl, rfl⟩
  by_cases hlt : s2.vm.pc < B.numSlots
  rotate_left
  · have hge : s2.vm.pc ≥ B.numSlots := Nat.le_of_not_gt hlt
    simp only [stepPackedIr, R, hcu, hge, ↓reduceIte]; exact ⟨rfl, rfl⟩
  have hR := step_warm R sys s2 hcu hlt hwarm
  have hB := step_warm B sys s2 hcu hlt hwarm
  have htest := inS_test hin hlt
  have hslot := allBelow_spec _ _ hall s2.vm.pc hlt
  simp only [htest, Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at hslot
  obtain ⟨⟨hraw, hplain⟩, hsucc⟩ := hslot
  have hsame : R.getSlot s2.vm.pc = B.getSlot s2.vm.pc := getSlot_eq_of_raw R B s2.vm.pc hraw
  rw [hR, hB, hsame]
  have setReg_wf : ∀ (vm : VmState) (r : Reg) (v : UInt64), RegsWf vm → RegsWf (vm.setReg r v) :=
    fun vm r v h => by show 11 ≤ (vm.regs.set! r.toNat v).size; rw [array_set_bang_size]; exact h
  have hstepEq : stepOpView R sys (B.getSlot s2.vm.pc) { s2 with coldMidBlock := false } false =
      stepOpView B sys (B.getSlot s2.vm.pc) { s2 with coldMidBlock := false } false := by
    cases hop : B.getSlot s2.vm.pc with
    | callImm tgtU32 =>
      rw [hop] at hsucc
      simp only [succsOk, Bool.and_eq_true] at hsucc
      have hcond : (decide (tgtU32.toNat ≥ R.numSlots) || (R.getSlot tgtU32.toNat == .empty)) =
          (decide (tgtU32.toNat ≥ B.numSlots) || (B.getSlot tgtU32.toNat == .empty)) := by
        by_cases hge : tgtU32.toNat ≥ B.numSlots
        · simp [R, hge]
        · have htlt : tgtU32.toNat < B.numSlots := Nat.lt_of_not_ge hge
          have hst := inS_test hsucc.1 htlt
          have htslot := allBelow_spec _ _ hall tgtU32.toNat htlt
          simp only [hst, Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at htslot
          have hteq := getSlot_eq_of_raw R B tgtU32.toNat htslot.1.1
          simp [R, hge, hteq]
      simp only [stepOpView, R, Bool.false_and] at hcond ⊢
      rw [hcond]
    | empty | alu64Imm _ _ _ | alu64Reg _ _ _ | alu32Imm _ _ _ | alu32Reg _ _ _
    | endian _ _ | lddw _ _ | ldx _ _ _ _ | stx _ _ _ _ | stImm _ _ _ _
    | ja _ | jcc64Imm _ _ _ _ | jcc64Reg _ _ _ _ | jcc32Imm _ _ _ _ | jcc32Reg _ _ _ _
    | callSyscall _ | exit =>
      simp only [stepOpView, R, Bool.false_and]
    | callReg _ | nop _ | frameBump _ | fastFrameLoad _ _ _ | fastFrameStoreReg _ _ _
    | fastFrameStoreImm _ _ _ | checkedWindow _ _ _ _ _ | fastWinLoad _ _ _ _ _ _
    | fastWinStoreReg _ _ _ _ _ _ | fastWinStoreImm _ _ _ _ _ _ | fusedCmpBranch _ _ _ _ _ _ _ _ _
    | macroOp _ _ _ _ _ _ _ _ _ _ =>
      rw [hop] at hplain; cases hplain
  rw [hstepEq]
  cases hop : B.getSlot s2.vm.pc with
  | empty =>
    simp only [stepOpView]; exact ⟨rfl, rfl⟩
  | alu64Imm aop dst imm =>
    rw [hop] at hsucc
    simp only [stepOpView, IrOpView.slotSpan]
    split
    · exact ⟨rfl, rfl⟩
    · exact ⟨rfl, setReg_wf _ _ _ hwf, rfl, hsucc, hfr⟩
  | alu64Reg aop dst src =>
    rw [hop] at hsucc
    simp only [stepOpView, IrOpView.slotSpan]
    split
    · exact ⟨rfl, rfl⟩
    · exact ⟨rfl, setReg_wf _ _ _ hwf, rfl, hsucc, hfr⟩
  | alu32Imm aop dst imm =>
    rw [hop] at hsucc
    simp only [stepOpView, IrOpView.slotSpan]
    split
    · exact ⟨rfl, rfl⟩
    · exact ⟨rfl, setReg_wf _ _ _ hwf, rfl, hsucc, hfr⟩
  | alu32Reg aop dst src =>
    rw [hop] at hsucc
    simp only [stepOpView, IrOpView.slotSpan]
    split
    · exact ⟨rfl, rfl⟩
    · exact ⟨rfl, setReg_wf _ _ _ hwf, rfl, hsucc, hfr⟩
  | endian k dst =>
    rw [hop] at hsucc
    simp only [stepOpView, IrOpView.slotSpan]
    exact ⟨rfl, setReg_wf _ _ _ hwf, rfl, hsucc, hfr⟩
  | lddw dst imm64 =>
    rw [hop] at hsucc
    simp only [stepOpView, IrOpView.slotSpan]
    exact ⟨rfl, setReg_wf _ _ _ hwf, rfl, hsucc, hfr⟩
  | ldx w dst src off =>
    rw [hop] at hsucc
    simp only [stepOpView, IrOpView.slotSpan]
    split
    · exact ⟨rfl, rfl⟩
    · exact ⟨rfl, setReg_wf _ _ _ hwf, rfl, hsucc, hfr⟩
  | stx w dst src off =>
    rw [hop] at hsucc
    simp only [stepOpView, IrOpView.slotSpan]
    split
    · exact ⟨rfl, rfl⟩
    · exact ⟨rfl, hwf, rfl, hsucc, hfr⟩
  | stImm w dst off imm =>
    rw [hop] at hsucc
    simp only [stepOpView, IrOpView.slotSpan]
    split
    · exact ⟨rfl, rfl⟩
    · exact ⟨rfl, hwf, rfl, hsucc, hfr⟩
  | ja off =>
    rw [hop] at hsucc
    simp only [stepOpView]
    exact ⟨rfl, hwf, rfl, hsucc, hfr⟩
  | jcc64Imm c dst off imm =>
    rw [hop] at hsucc
    simp only [succsOk, Bool.and_eq_true] at hsucc
    simp only [stepOpView, IrOpView.slotSpan]
    refine ⟨rfl, hwf, rfl, ?_, hfr⟩
    show inS S B.numSlots (if _ then _ else _) = true
    split
    · exact hsucc.1
    · exact hsucc.2
  | jcc64Reg c dst src off =>
    rw [hop] at hsucc
    simp only [succsOk, Bool.and_eq_true] at hsucc
    simp only [stepOpView, IrOpView.slotSpan]
    refine ⟨rfl, hwf, rfl, ?_, hfr⟩
    show inS S B.numSlots (if _ then _ else _) = true
    split
    · exact hsucc.1
    · exact hsucc.2
  | jcc32Imm c dst off imm =>
    rw [hop] at hsucc
    simp only [succsOk, Bool.and_eq_true] at hsucc
    simp only [stepOpView, IrOpView.slotSpan]
    refine ⟨rfl, hwf, rfl, ?_, hfr⟩
    show inS S B.numSlots (if _ then _ else _) = true
    split
    · exact hsucc.1
    · exact hsucc.2
  | jcc32Reg c dst src off =>
    rw [hop] at hsucc
    simp only [succsOk, Bool.and_eq_true] at hsucc
    simp only [stepOpView, IrOpView.slotSpan]
    refine ⟨rfl, hwf, rfl, ?_, hfr⟩
    show inS S B.numSlots (if _ then _ else _) = true
    split
    · exact hsucc.1
    · exact hsucc.2
  | callImm tgtU32 =>
    rw [hop] at hsucc
    simp only [succsOk, Bool.and_eq_true] at hsucc
    obtain ⟨htgt, hret⟩ := hsucc
    simp only [stepOpView, IrOpView.slotSpan]
    split
    · exact ⟨rfl, rfl⟩
    · split
      · exact ⟨rfl, rfl⟩
      · exact ⟨rfl, setReg_wf _ _ _ hwf, rfl, htgt, framesIn_push hfr _ hret⟩
  | callSyscall hash =>
    rw [hop] at hsucc
    simp only [succsOk, Bool.false_or] at hsucc
    simp only [stepOpView, IrOpView.slotSpan]
    cases hs : sys hash { s2.vm with cu := s2.vm.cu - 1, pc := s2.vm.pc + 1 } with
    | halt c vm' => exact ⟨rfl, rfl⟩
    | cont vm' =>
      obtain ⟨hwf', hpc', hfr'⟩ := hsys hash { s2.vm with cu := s2.vm.cu - 1, pc := s2.vm.pc + 1 } vm' hwf hs
      exact ⟨rfl, hwf', rfl, hpc' ▸ hsucc, hfr' ▸ hfr⟩
  | exit =>
    simp only [stepOpView]
    split
    · rename_i hpos
      refine ⟨rfl, ?_, rfl, framesIn_back hfr hpos, framesIn_pop hfr⟩
      exact setReg_wf _ _ _ (setReg_wf _ _ _ (setReg_wf _ _ _ (setReg_wf _ _ _ (setReg_wf _ _ _ hwf))))
    · exact ⟨rfl, rfl⟩
  | callReg _ | nop _ | frameBump _ | fastFrameLoad _ _ _ | fastFrameStoreReg _ _ _
  | fastFrameStoreImm _ _ _ | checkedWindow _ _ _ _ _ | fastWinLoad _ _ _ _ _ _
  | fastWinStoreReg _ _ _ _ _ _ | fastWinStoreImm _ _ _ _ _ _ | fusedCmpBranch _ _ _ _ _ _ _ _ _
  | macroOp _ _ _ _ _ _ _ _ _ _ =>
    rw [hop] at hplain; cases hplain

/-- **Call-graph-pruned resume soundness (`pruneResumeBase_run`).**
    Running `pruneResumeBase P resumePc` from any valid entry state at `resumePc` produces the
    exact `OutcomeObsEq` outcome of `resumeBase P resumePc` at every fuel and for every
    `SyscallPcWf` handler — with **zero `CallsLand` hypothesis** (only prunes when `noKeptCallx`
    and full static successor closure are certified). -/
theorem pruneResumeBase_run (P : PackedIrProg) (resumePc : Nat)
    (sys : SyscallHandler) (hsys : SyscallPcWf sys) (fuel : Nat) (st : VmState)
    (hst : EntryState (resumeBase P resumePc) st) :
    OutcomeObsEq
      (packedSemantics.runFuel (pruneResumeBase P resumePc) sys fuel st)
      (packedSemantics.runFuel (resumeBase P resumePc) sys fuel st) := by
  unfold pruneResumeBase
  dsimp only
  split
  · split
    · rename_i hcert
      replace hcert := (Bool.and_eq_true_iff.mp hcert).1
      have hEntryInS : inS (closureLoop (fun _ => false) (resumeBase P resumePc)
          (2 * (resumeBase P resumePc).numSlots + 2) #[resumePc]
          (BitSet.empty (resumeBase P resumePc).numSlots)) (resumeBase P resumePc).numSlots resumePc = true := by
        have hc := hcert
        simp only [certifyResumePrune, Bool.and_eq_true] at hc
        exact hc.1.1.2
      refine runFuel_obsEq_of_stepRel
        (fun s2 s1 => s2 = s1 ∧ RegsWf s1.vm ∧ s1.coldMidBlock = false ∧
          inS _ (resumeBase P resumePc).numSlots s1.vm.pc = true ∧
          FramesIn _ (resumeBase P resumePc).numSlots s1.vm.frames)
        (fun _ _ h => by rw [h.1])
        (certifyResumePrune_step (resumeBase P resumePc) _ _ _ hcert sys hsys)
        fuel st ⟨rfl, hst.regsWf, rfl, hst.pc ▸ hEntryInS, fun i hi => by
          rw [hst.frames] at hi; exact absurd hi (Nat.not_lt_zero _)⟩
    · exact OutcomeObsEq.refl _
  · exact OutcomeObsEq.refl _

/-- Either nothing was pruned, or both certificates hold of what was. -/
theorem pruneResumeBase_cases (P : PackedIrProg) (resumePc : Nat) :
    pruneResumeBase P resumePc = resumeBase P resumePc ∨
    ∃ (ns : ByteArray) (L S : BitSet), certifyResumePrune (resumeBase P resumePc) ns L S = true ∧
      certifyShape (resumeBase P resumePc) ns L S = true ∧
      pruneResumeBase P resumePc = { resumeBase P resumePc with slots := ns, leaders := L } := by
  unfold pruneResumeBase; dsimp only
  split
  · split
    · rename_i h
      obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
      exact .inr ⟨_, _, _, h1, h2, rfl⟩
    · exact .inl rfl
  · exact .inl rfl

theorem pruneResumeBase_entryPc (P : PackedIrProg) (resumePc : Nat) :
    (pruneResumeBase P resumePc).entryPc = resumePc := by
  unfold pruneResumeBase; dsimp only
  split
  · split <;> rfl
  · rfl

theorem pruneResumeBase_numSlots (P : PackedIrProg) (resumePc : Nat) :
    (pruneResumeBase P resumePc).numSlots = P.numSlots := by
  unfold pruneResumeBase; dsimp only
  split
  · split <;> rfl
  · rfl

theorem pruneResumeBase_wf (P : PackedIrProg) (resumePc : Nat)
    (hwf : PackedIrWf (resumeBase P resumePc)) :
    PackedIrWf (pruneResumeBase P resumePc) := by
  unfold pruneResumeBase; dsimp only
  split
  · split
    · rename_i hcert
      replace hcert := (Bool.and_eq_true_iff.mp hcert).1
      simp only [certifyResumePrune, Bool.and_eq_true, decide_eq_true_eq] at hcert
      obtain ⟨⟨⟨⟨hsz, hlead⟩, _⟩, _⟩, _⟩ := hcert
      have hlt : (resumeBase P resumePc).entryPc < (resumeBase P resumePc).numSlots := hwf.entryLt
      simp only [hlt, decide_true, Bool.not_true, Bool.false_or] at hlead
      exact ⟨hsz.trans hwf.slotsSize, hwf.rawSize, hlt, hlead⟩
    · exact hwf
  · exact hwf

private theorem foldl_applyRegPatch_size (m0 : GuestMem) :
    ∀ (ps : List RegBytePatch) (regs : Array UInt64),
      (ps.foldl (applyRegPatch m0) regs).size = regs.size
  | [], _ => rfl
  | p :: ps, regs => by
    simp only [List.foldl_cons, foldl_applyRegPatch_size, applyRegPatch, array_set_bang_size]

/-- **End-to-end pruned sparse fast-prefix soundness (`sparseFastPrefix_pruned_sound`).**
    Applies only sparse register/memory patches `sp.apply st cu` and enters the call-graph-pruned
    residual `pruneResumeBase P sp.resumePc`, producing the exact `OutcomeObsEq` outcome of `P` at
    fuel `sp.steps + f` with **zero `CallsLand` hypothesis**. -/
theorem sparseFastPrefix_pruned_sound {c : SyscallCfg} {allow : UInt32 → Bool} {M : SysModel}
    {env : SlotEnv} {P : PackedIrProg} {plan : FastPrefixPlan} {sp : SparseFastPlan}
    (h : planSparseFastPrefix c allow M env P = some (plan, sp))
    {sys : SyscallHandler} (hM : M.Sound sys) (hX : Exact c allow sys) (hsys : SyscallPcWf sys)
    {st : VmState} (hm : env.Matches st) (hcu : (sp.cuCost : Int) ≤ st.cu.toInt)
    {cu : Int64} (hd : cu.toInt = st.cu.toInt - sp.cuCost) (f : Nat) :
    OutcomeObsEq
      (packedSemantics.runFuel (pruneResumeBase P sp.resumePc) sys f (sp.apply st cu))
      (packedSemantics.runFuel P sys (sp.steps + f) st) := by
  have hbaseSz : sp.baseRegs.size = 11 := by
    unfold planSparseFastPrefix at h
    cases hp : planFastPrefix c allow M env P true with
    | none => simp [hp] at h
    | some p =>
      rw [hp] at h
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨sp', hbuild, heq⟩ := h
      injection heq with e1 e2; subst e1; subst e2
      unfold buildSparseFastPlan buildFrom at hbuild; dsimp only at hbuild
      split at hbuild; rotate_left; · cases hbuild
      rename_i hchk
      injection hbuild with hbuild; subst hbuild
      unfold checkFrom at hchk
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
      exact hchk.1.1.1.1.1.1.2
  have hentry : EntryState (resumeBase P sp.resumePc) (sp.apply st cu) :=
    { regsWf := by
        show 11 ≤ (sp.regPatches.foldl (applyRegPatch st.mem) sp.baseRegs).size
        rw [← Array.foldl_toList, foldl_applyRegPatch_size, hbaseSz]
        exact Nat.le_refl 11
      pc := rfl
      frames := rfl }
  exact OutcomeObsEq.trans
    (pruneResumeBase_run P sp.resumePc sys hsys f (sp.apply st cu) hentry)
    (sparseFastPrefix_sound h hM hX hm hcu hd f)

#trjitt_verify_axioms unchanged_eq
#trjitt_verify_axioms planPrepared_eq_shared
#trjitt_verify_axioms evalPrepared_eq
#trjitt_verify_axioms planPrepared_checked
#trjitt_verify_axioms foldPatches_eq_fast
#trjitt_verify_axioms materializeTrail_eq
#trjitt_verify_axioms fastPrefix_sound
#trjitt_verify_axioms fastPrefixDeep_sound
#trjitt_verify_axioms sparseFastPrefix_sound
#trjitt_verify_axioms pruneResumeBase_run
#trjitt_verify_axioms pruneResumeBase_wf
#trjitt_verify_axioms sparseFastPrefix_pruned_sound

end Trjitt.Ir.SlotSpecFast
