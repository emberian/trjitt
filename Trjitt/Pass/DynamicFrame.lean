/-
  Trjitt.Pass.DynamicFrame
  Universal (`∀ prog`) sBPF v1/v2 Dynamic `r10` Stack-Frame Fast-Path Pass.

  In sBPF v1 and v2 (`Version.manualStackFrameBump = true`, SIMD-0166), callees allocate
  and release stack frames dynamically via `add64 r10, imm`. This pass scans straight-line
  runs following `add64 r10, delta` for all `[r10 + off]` loads and stores (whether raw
  canonical `Sbpf.Insn` or already-windowed `WindowedRce` ops), hoists a single coalesced
  stack-region window check directly into `IrOp.frameBump`, and rewrites every covered
  `[r10 + off]` access into direct stack-region offset ops (`fastStackLoad`,
  `fastStackStoreReg`, `fastStackStoreImm`) with zero disjointness checks and exact
  slow-path fallback on edge-of-stack violations.

  Zero `sorry`, zero `bv_decide`, zero `native_decide` — strictly standard Lean axioms.
-/

import Trjitt.Pass.Ir
import Trjitt.Tactics.PassSim

namespace Trjitt.Pass.DynamicFrame

open Trjitt.Sbpf
open Trjitt.Pass.Ir
open Trjitt.Tactics.PassSim

/-! ### 1. Dynamic `r10` Stack-Frame Scanner & Pure Total Rewriter -/

/-- Maximum coalesced dynamic stack-frame window span in bytes (4 KiB sBPF frame). -/
abbrev maxStackWindowSpan : Nat := 4096

/-- Kind of direct `[r10 + off]` stack memory operation. -/
inductive StackAccessOp where
  | load     (w : MemWidth) (dst : Reg) (off : Int16)
  | storeReg (w : MemWidth) (src : Reg) (off : Int16)
  | storeImm (w : MemWidth) (off : Int16) (imm : Int32)
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Convert a `StackAccessOp` to its direct fast stack-region `IrOp`. -/
def stackAccessToIrOp : StackAccessOp → IrOp
  | .load w dst off     => .fastStackLoad w dst off
  | .storeReg w src off => .fastStackStoreReg w src off
  | .storeImm w off imm => .fastStackStoreImm w off imm

/-- Extract a `[r10 + off]` stack access from either a canonical `Sbpf.Insn` or an
    already-windowed `WindowedRce` memory op (so `windowedRce >>> dynamicFrame` upgrades
    `r10` accesses directly onto the stack fast path without redundant checks!). -/
def extractStackAccess : IrOp → Option (Int × Nat × Bool × StackAccessOp)
  | .sbpf (.ldx w dst src off) =>
    if src == 10 then some (off.toInt, w.bytes.toNat, false, .load w dst off) else none
  | .sbpf (.stx w dst src off) =>
    if dst == 10 then some (off.toInt, w.bytes.toNat, true, .storeReg w src off) else none
  | .sbpf (.stImm w dst off imm) =>
    if dst == 10 then some (off.toInt, w.bytes.toNat, true, .storeImm w off imm) else none
  | .checkedWindow _ _ _ _ (.load w dst base off) =>
    if base == 10 then some (off.toInt, w.bytes.toNat, false, .load w dst off) else none
  | .checkedWindow _ _ _ _ (.storeReg w base src off) =>
    if base == 10 then some (off.toInt, w.bytes.toNat, true, .storeReg w src off) else none
  | .checkedWindow _ _ _ _ (.storeImm w base off imm) =>
    if base == 10 then some (off.toInt, w.bytes.toNat, true, .storeImm w off imm) else none
  | .fastMemLoad w dst base off =>
    if base == 10 then some (off.toInt, w.bytes.toNat, false, .load w dst off) else none
  | .fastMemStoreReg w base src off =>
    if base == 10 then some (off.toInt, w.bytes.toNat, true, .storeReg w src off) else none
  | .fastMemStoreImm w base off imm =>
    if base == 10 then some (off.toInt, w.bytes.toNat, true, .storeImm w off imm) else none
  | _ => none

/-- Whether an `IrOp` modifies `r10` or ends a straight-line basic-block run. -/
def opStopsStackRun : IrOp → Bool
  | .sbpf (.alu64Imm _ dst _) | .sbpf (.alu64Reg _ dst _)
  | .sbpf (.alu32Imm _ dst _) | .sbpf (.alu32Reg _ dst _)
  | .sbpf (.endian _ dst)     | .sbpf (.lddw dst _)
  | .sbpf (.ldx _ dst _ _)    | .fastMemLoad _ dst _ _
  | .fastStackLoad _ dst _    => dst == 10
  | .checkedWindow _ _ _ _ (.load _ dst _ _) => dst == 10
  | .frameBump _ _ _ _ => true
  | .sbpf (.ja _) | .sbpf (.jcc64Imm _ _ _ _) | .sbpf (.jcc64Reg _ _ _ _)
  | .sbpf (.jcc32Imm _ _ _ _) | .sbpf (.jcc32Reg _ _ _ _)
  | .sbpf (.callImm _) | .sbpf (.callSyscall _) | .sbpf (.callReg _)
  | .sbpf .exit | .fusedCmpBranch _ _ => true
  | _ => false

/-- Scan forward after an `add64 r10, delta` collecting `[r10 + off]` accesses within
    a single coalesced stack-frame window (`span ≤ 4096`). Structurally recursive on `rem`. -/
def scanStackRun (ops : Array (Option IrOp)) (isLeader : Array Bool)
    (hasAcc : Bool) (minOff maxEnd : Int) (writable : Bool)
    (sites : List (Nat × StackAccessOp)) :
    Nat → Nat → (Bool × Int × Int × Bool × List (Nat × StackAccessOp))
  | 0, _ => (hasAcc, minOff, maxEnd, writable, sites)
  | rem + 1, pc =>
    if pc ≥ ops.size || isLeader[pc]! then
      (hasAcc, minOff, maxEnd, writable, sites)
    else
      match ops[pc]! with
      | none => (hasAcc, minOff, maxEnd, writable, sites)
      | some op =>
        if opStopsStackRun op then
          (hasAcc, minOff, maxEnd, writable, sites)
        else
          match extractStackAccess op with
          | some (off, width, isWrite, sop) =>
            let accEnd := off + (width : Int)
            let newMin := cond hasAcc (min off minOff) off
            let newMax := cond hasAcc (max accEnd maxEnd) accEnd
            if newMax - newMin ≤ (maxStackWindowSpan : Int) then
              scanStackRun ops isLeader true newMin newMax (writable || isWrite)
                (sites ++ [(pc, sop)]) rem (pc + 1)
            else
              (hasAcc, minOff, maxEnd, writable, sites)
          | none =>
            -- Note: `lddw` spans 2 slots (`pc` and `pc+1 = none`), so stop safely on `lddw`.
            match op with
            | .sbpf (.lddw _ _) => (hasAcc, minOff, maxEnd, writable, sites)
            | _ => scanStackRun ops isLeader hasAcc minOff maxEnd writable sites rem (pc + 1)

/-- Apply direct stack-access rewrites for every collected site in the frame run. -/
def applyStackSites (ops : Array (Option IrOp)) : List (Nat × StackAccessOp) → Array (Option IrOp)
  | [] => ops
  | (pc, sop) :: rest =>
    applyStackSites (ops.set! pc (some (stackAccessToIrOp sop))) rest

/-- Forward pass over `[pc .. ops.size)` rewriting `add64 r10, delta` + following `[r10 + off]`
    accesses into `frameBump` + `fastStackLoad`/`fastStackStore*`. -/
def dynamicFrameAux (isLeader : Array Bool) : Nat → Nat → Array (Option IrOp) → Array (Option IrOp)
  | 0, _, ops => ops
  | fuel + 1, pc, ops =>
    if pc ≥ ops.size then ops
    else
      match ops[pc]! with
      | some (.sbpf (.alu64Imm .add dst delta)) =>
        if dst == 10 then
          let (hasAcc, minOff, maxEnd, wr, sites) :=
            scanStackRun ops isLeader false 0 0 false [] fuel (pc + 1)
          if hasAcc then
            let span := (maxEnd - minOff).toNat
            let ops1 := ops.set! pc (some (.frameBump delta minOff span wr))
            let ops2 := applyStackSites ops1 sites
            dynamicFrameAux isLeader fuel (pc + 1) ops2
          else
            dynamicFrameAux isLeader fuel (pc + 1) ops
        else
          dynamicFrameAux isLeader fuel (pc + 1) ops
      | _ => dynamicFrameAux isLeader fuel (pc + 1) ops

/-- **Pass 3 (`dynamicFrame`):** Pure total sBPF v1/v2 dynamic `r10` stack-frame fast-path pass. -/
def dynamicFrame (prog : IrProg) : IrProg :=
  if prog.version.manualStackFrameBump then
    { prog with ops := dynamicFrameAux prog.isLeader prog.ops.size 0 prog.ops }
  else
    prog

/-- Count `(frameBumpCount, fastStackOpCount)` emitted by `dynamicFrame`. -/
def countDynamicFrameOps (prog : IrProg) : Nat × Nat :=
  prog.ops.foldl (fun (fb, fs) slot =>
    match slot with
    | some (.frameBump _ _ _ _) => (fb + 1, fs)
    | some (.fastStackLoad _ _ _)
    | some (.fastStackStoreReg _ _ _)
    | some (.fastStackStoreImm _ _ _) => (fb, fs + 1)
    | _ => (fb, fs)) (0, 0)

/-! ### 2. Universal (`∀ prog`) Exact Execution Equivalence Proof (`dynamicFrame_sound`) -/

/-- Whether an `IrOp` has exact `r10`-based memory semantics matching `StackAccessOp`. -/
inductive IsR10MemOp : IrOp → StackAccessOp → Prop where
  | sbpfLoad (w : MemWidth) (dst : Reg) (off : Int16) :
      IsR10MemOp (.sbpf (.ldx w dst 10 off)) (.load w dst off)
  | sbpfStoreReg (w : MemWidth) (src : Reg) (off : Int16) :
      IsR10MemOp (.sbpf (.stx w 10 src off)) (.storeReg w src off)
  | sbpfStoreImm (w : MemWidth) (off : Int16) (imm : Int32) :
      IsR10MemOp (.sbpf (.stImm w 10 off imm)) (.storeImm w off imm)
  | checkedLoad (b : Reg) (m : Int) (s : Nat) (wr : Bool) (w : MemWidth) (dst : Reg) (off : Int16) :
      IsR10MemOp (.checkedWindow b m s wr (.load w dst 10 off)) (.load w dst off)
  | checkedStoreReg (b : Reg) (m : Int) (s : Nat) (wr : Bool) (w : MemWidth) (src : Reg) (off : Int16) :
      IsR10MemOp (.checkedWindow b m s wr (.storeReg w 10 src off)) (.storeReg w src off)
  | checkedStoreImm (b : Reg) (m : Int) (s : Nat) (wr : Bool) (w : MemWidth) (off : Int16) (imm : Int32) :
      IsR10MemOp (.checkedWindow b m s wr (.storeImm w 10 off imm)) (.storeImm w off imm)
  | fastLoad (w : MemWidth) (dst : Reg) (off : Int16) :
      IsR10MemOp (.fastMemLoad w dst 10 off) (.load w dst off)
  | fastStoreReg (w : MemWidth) (src : Reg) (off : Int16) :
      IsR10MemOp (.fastMemStoreReg w 10 src off) (.storeReg w src off)
  | fastStoreImm (w : MemWidth) (off : Int16) (imm : Int32) :
      IsR10MemOp (.fastMemStoreImm w 10 off imm) (.storeImm w off imm)

/-- Per-slot semantic invariant connecting `dynamicFrame` output ops to input ops. -/
inductive DynFrameSlotRel : Option IrOp → Option IrOp → Prop where
  | refl (o : Option IrOp) : DynFrameSlotRel o o
  | bump (delta : Int32) (minOff : Int) (span : Nat) (wr : Bool) :
      DynFrameSlotRel (some (.frameBump delta minOff span wr))
                      (some (.sbpf (.alu64Imm .add 10 delta)))
  | stackOp {origOp : IrOp} {sop : StackAccessOp} (h : IsR10MemOp origOp sop) :
      DynFrameSlotRel (some (stackAccessToIrOp sop)) (some origOp)

theorem DynFrameSlotRel.trans {a b c : Option IrOp}
    (h1 : DynFrameSlotRel a b) (h2 : DynFrameSlotRel b c) : DynFrameSlotRel a c := by
  cases h1 with
  | refl _ => exact h2
  | bump delta minOff span wr =>
    generalize hm : some (IrOp.sbpf (Insn.alu64Imm .add 10 delta)) = mid at h2
    cases h2 with
    | refl _ => rw [← hm]; exact .bump delta minOff span wr
    | bump _ _ _ _ => cases hm
    | stackOp h =>
      rename_i origOp sop
      cases sop <;> simp [stackAccessToIrOp] at hm
  | stackOp h =>
    rename_i origOp sop
    generalize hm : some origOp = mid at h2
    cases h2 with
    | refl _ => rw [← hm]; exact .stackOp h
    | bump _ _ _ _ =>
      injection hm with hm; subst hm; cases h
    | stackOp h' =>
      rename_i origOp2 sop2
      injection hm with hm
      cases sop2 <;> simp only [stackAccessToIrOp] at hm <;> (subst hm; cases h)

theorem DynFrameSlotRel.isNone_eq {a b : Option IrOp} (h : DynFrameSlotRel a b) :
    a.isNone = b.isNone := by
  cases h <;> rfl

private theorem extractStackAccess_spec {op : IrOp} {off : Int} {width : Nat}
    {wr : Bool} {sop : StackAccessOp}
    (h : extractStackAccess op = some (off, width, wr, sop)) :
    IsR10MemOp op sop := by
  cases op with
  | sbpf insn =>
    cases insn <;> simp [extractStackAccess] at h
    all_goals
      obtain ⟨h10, _, _, _, rfl⟩ := h
      subst h10; constructor
  | checkedWindow b m s w body =>
    cases body <;> simp [extractStackAccess] at h
    all_goals
      obtain ⟨h10, _, _, _, rfl⟩ := h
      subst h10; constructor
  | fastMemLoad w dst base off =>
    simp [extractStackAccess] at h
    obtain ⟨h10, _, _, _, rfl⟩ := h; subst h10; constructor
  | fastMemStoreReg w base src off =>
    simp [extractStackAccess] at h
    obtain ⟨h10, _, _, _, rfl⟩ := h; subst h10; constructor
  | fastMemStoreImm w base off imm =>
    simp [extractStackAccess] at h
    obtain ⟨h10, _, _, _, rfl⟩ := h; subst h10; constructor
  | _ => simp [extractStackAccess] at h

private theorem scanStackRun_sites_spec (ops : Array (Option IrOp)) (isLeader : Array Bool) :
    ∀ (rem pc : Nat) (hasAcc : Bool) (minOff maxEnd : Int) (wr : Bool)
      (sites : List (Nat × StackAccessOp)),
      (∀ s ∈ sites, s.1 < ops.size ∧ ∃ origOp, ops[s.1]! = some origOp ∧ IsR10MemOp origOp s.2) →
      ∀ s ∈ (scanStackRun ops isLeader hasAcc minOff maxEnd wr sites rem pc).2.2.2.2,
        s.1 < ops.size ∧ ∃ origOp, ops[s.1]! = some origOp ∧ IsR10MemOp origOp s.2
  | 0, _, _, _, _, _, _, hinit => hinit
  | rem + 1, pc, hasAcc, minOff, maxEnd, wr, sites, hinit => by
    unfold scanStackRun
    split
    · exact hinit
    · rename_i hlt_cond
      have hpc_lt : pc < ops.size := by
        simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hlt_cond
        omega
      cases hop : ops[pc]! with
      | none => exact hinit
      | some op =>
        dsimp only
        split
        · exact hinit
        · cases hex : extractStackAccess op with
          | none =>
            dsimp only
            cases op with
            | sbpf insn =>
              cases insn with
              | lddw _ _ => exact hinit
              | _ => exact scanStackRun_sites_spec ops isLeader rem (pc + 1) hasAcc minOff maxEnd wr sites hinit
            | _ => exact scanStackRun_sites_spec ops isLeader rem (pc + 1) hasAcc minOff maxEnd wr sites hinit
          | some tuple =>
            rcases tuple with ⟨off, width, isWrite, sop⟩
            dsimp only
            split
            · have hsites' : ∀ s ∈ sites ++ [(pc, sop)],
                  s.1 < ops.size ∧ ∃ origOp, ops[s.1]! = some origOp ∧ IsR10MemOp origOp s.2 := by
                intro s hs
                rcases List.mem_append.mp hs with h1 | h2
                · exact hinit s h1
                · simp only [List.mem_singleton] at h2
                  subst h2
                  exact ⟨hpc_lt, op, hop, extractStackAccess_spec hex⟩
              exact scanStackRun_sites_spec ops isLeader rem (pc + 1) true _ _ _ _ hsites'
            · exact hinit

private theorem applyStackSites_spec (ops0 : Array (Option IrOp)) :
    ∀ (sites : List (Nat × StackAccessOp)) (ops : Array (Option IrOp)),
      ops.size = ops0.size →
      (∀ i : Nat, DynFrameSlotRel ops[i]! ops0[i]!) →
      (∀ s ∈ sites, s.1 < ops0.size ∧ ∃ origOp, ops0[s.1]! = some origOp ∧ IsR10MemOp origOp s.2) →
      (applyStackSites ops sites).size = ops0.size ∧
      (∀ i : Nat, DynFrameSlotRel (applyStackSites ops sites)[i]! ops0[i]!)
  | [], ops, hsz, hrel, _ => ⟨hsz, hrel⟩
  | (pc, sop) :: rest, ops, hsz, hrel, hsites => by
    simp only [applyStackSites]
    obtain ⟨hpc_lt, origOp, horig, his⟩ := hsites (pc, sop) (List.mem_cons_self ..)
    have hrest := fun s hs => hsites s (List.mem_cons_of_mem _ hs)
    apply applyStackSites_spec ops0 rest (ops.set! pc (some (stackAccessToIrOp sop)))
      (by simp [hsz]) _ hrest
    intro i
    by_cases heq : i = pc
    · subst heq
      rw [getElem_bang_set_bang_self ops i _ (by omega), horig]
      exact .stackOp his
    · rw [getElem_bang_set_bang_ne ops pc i _ heq]
      exact hrel i

private theorem dynamicFrameAux_spec (isLeader : Array Bool) :
    ∀ (fuel pc : Nat) (ops : Array (Option IrOp)),
      (dynamicFrameAux isLeader fuel pc ops).size = ops.size ∧
      (∀ i : Nat, DynFrameSlotRel (dynamicFrameAux isLeader fuel pc ops)[i]! ops[i]!)
  | 0, _, ops => ⟨rfl, fun _ => .refl _⟩
  | fuel + 1, pc, ops => by
    unfold dynamicFrameAux
    split
    · exact ⟨rfl, fun _ => .refl _⟩
    · rename_i hge
      have hpc_lt : pc < ops.size := by omega
      cases hop : ops[pc]! with
      | none => exact dynamicFrameAux_spec isLeader fuel (pc + 1) ops
      | some op =>
        dsimp only
        cases op with
        | sbpf insn =>
          cases insn with
          | alu64Imm aop dst delta =>
            cases aop with
            | add =>
              dsimp only
              split
              · rename_i h10
                have hdst10 : dst = 10 := beq_iff_eq.mp h10
                subst hdst10
                have hscan_sites := scanStackRun_sites_spec ops isLeader fuel (pc + 1)
                  false 0 0 false [] (fun _ h => nomatch h)
                generalize hres : scanStackRun ops isLeader false 0 0 false [] fuel (pc + 1) = res at hscan_sites ⊢
                rcases res with ⟨hasAcc, minOff, maxEnd, wr, sites⟩
                dsimp only at hscan_sites ⊢
                split
                · let ops1 := ops.set! pc (some (.frameBump delta minOff (maxEnd - minOff).toNat wr))
                  have h1_sz : ops1.size = ops.size := array_set_bang_size ops pc _
                  have h1_rel : ∀ i : Nat, DynFrameSlotRel ops1[i]! ops[i]! := by
                    intro i
                    by_cases heq : i = pc
                    · subst heq
                      rw [getElem_bang_set_bang_self ops i _ hpc_lt, hop]
                      exact .bump delta minOff (maxEnd - minOff).toNat wr
                    · rw [getElem_bang_set_bang_ne ops pc i _ heq]
                      exact .refl _
                  obtain ⟨h2_sz, h2_rel⟩ := applyStackSites_spec ops sites ops1 h1_sz h1_rel hscan_sites
                  obtain ⟨h3_sz, h3_rel⟩ := dynamicFrameAux_spec isLeader fuel (pc + 1) (applyStackSites ops1 sites)
                  exact ⟨h3_sz.trans h2_sz, fun i => (h3_rel i).trans (h2_rel i)⟩
                · exact dynamicFrameAux_spec isLeader fuel (pc + 1) ops
              · exact dynamicFrameAux_spec isLeader fuel (pc + 1) ops
            | _ => exact dynamicFrameAux_spec isLeader fuel (pc + 1) ops
          | _ => exact dynamicFrameAux_spec isLeader fuel (pc + 1) ops
        | _ => exact dynamicFrameAux_spec isLeader fuel (pc + 1) ops

/-- Core single-step bisimulation for `dynamicFrame` (`SameVmStep`), discharged via
    `trjitt_ir_sim` + `trjitt_mem_window`! -/
theorem dynamicFrame_sameVmStep (prog : IrProg) (sys : SyscallHandler) :
    SameVmStep (dynamicFrame prog) prog sys := by
  unfold dynamicFrame
  split
  · obtain ⟨_, hrel⟩ := dynamicFrameAux_spec prog.isLeader prog.ops.size 0 prog.ops
    let prog' : IrProg := { prog with ops := dynamicFrameAux prog.isLeader prog.ops.size 0 prog.ops }
    have hnone : ∀ pc : Nat, prog'.ops[pc]!.isNone = prog.ops[pc]!.isNone :=
      fun pc => (hrel pc).isNone_eq
    intro st1 st2 hv1 hv2 hvm
    have hr : DynFrameSlotRel prog'.ops[st1.vm.pc]! prog.ops[st1.vm.pc]! := hrel st1.vm.pc
    generalize h1 : prog'.ops[st1.vm.pc]! = o1 at hr
    generalize h2 : prog.ops[st1.vm.pc]! = o2 at hr
    cases hr with
    | refl _ =>
      exact stepIr_same_op_eq (prog1 := prog') (prog2 := prog) sys rfl rfl hnone hv1 hv2 hvm (by rw [← hvm, h1, h2])
    | bump delta minOff span wr =>
      cases st1 with | mk vm1 win1 swin1 =>
      cases st2 with | mk vm2 win2 swin2 =>
      simp only at hvm h1 h2; subst hvm
      unfold stepIr
      by_cases hcu : vm1.cu ≤ 0
      · simp [hcu]
      · by_cases hpc : vm1.pc ≥ prog.numSlots
        · simp [hcu, hpc]
        · simp only [prog'] at h1
          simp only [hcu, hpc, ↓reduceIte, h1, h2, stepSbpfIr, evalAlu64, IrState.setReg, Insn.slots]
    | stackOp his =>
      cases st1 with | mk vm1 win1 swin1 =>
      cases st2 with | mk vm2 win2 swin2 =>
      simp only at hvm h1 h2; subst hvm
      unfold stepIr
      by_cases hcu : vm1.cu ≤ 0
      · simp [hcu]
      · by_cases hpc : vm1.pc ≥ prog.numSlots
        · simp [hcu, hpc]
        · simp only [prog'] at h1
          simp only [hcu, hpc, ↓reduceIte, h1, h2]
          have hv1' : IrStateValid { vm := { vm1 with cu := vm1.cu - 1 }, win := win1, stackWin := swin1 } :=
            irStateValid_with_cu_pc hv1 (vm1.cu - 1) vm1.pc
          have hv2' : IrStateValid { vm := { vm1 with cu := vm1.cu - 1 }, win := win2, stackWin := swin2 } :=
            irStateValid_with_cu_pc hv2 (vm1.cu - 1) vm1.pc
          cases his with
          | sbpfLoad _ _ _ | sbpfStoreReg _ _ _ | sbpfStoreImm _ _ _
          | fastLoad _ _ _ | fastStoreReg _ _ _ | fastStoreImm _ _ _ =>
            simp only [stackAccessToIrOp]
            trjitt_ir_sim
          | checkedLoad b m s wr _ _ _ | checkedStoreReg b m s wr _ _ _ | checkedStoreImm b m s wr _ _ _ =>
            have hvw : ∀ lw, checkWindow vm1.mem b (({ vm1 with cu := vm1.cu - 1 } : VmState).getReg b) m s wr = some lw →
                WinValid { vm1 with cu := vm1.cu - 1 } lw :=
              fun lw hlw => checkWindow_valid { vm1 with cu := vm1.cu - 1 } b m s wr hlw
            simp only [stackAccessToIrOp]
            trjitt_ir_sim
  · intro st1 st2 hv1 hv2 hvm
    exact stepIr_same_op_eq sys rfl rfl (fun _ => rfl) hv1 hv2 hvm (by rw [hvm])

/-- **Universal Pass 3 Soundness Theorem (`dynamicFrame_sound`):**
    For ALL IR programs `prog`, syscall handlers `sys`, fuel `fuel`, and VM states `st`,
    `dynamicFrame prog` executes 100% identically to `prog`! -/
theorem dynamicFrame_sound (prog : IrProg) (sys : SyscallHandler)
    (fuel : Nat) (st : VmState) :
    runIrFuel (dynamicFrame prog) sys fuel st = runIrFuel prog sys fuel st :=
  runIrFuel_eq_of_sameVmStep (dynamicFrame_sameVmStep prog sys) fuel st

end Trjitt.Pass.DynamicFrame
