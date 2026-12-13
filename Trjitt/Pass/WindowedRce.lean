/-
  Trjitt.Pass.WindowedRce
  Universal (`∀ prog`) Coalesced Windowed Range-Check Elimination Pass.

  Scans straight-line basic-block runs for memory loads/stores off an unmodified base
  register `r_base` whose offsets `[off_i, off_i + w_i)` fit inside a single coalesced
  window `[minOff, minOff + span)` (`span ≤ 4096`), rewriting the leading access into
  `IrOp.checkedWindow` and every subsequent covered access into `IrOp.fastMemLoad` /
  `IrOp.fastMemStoreReg` / `IrOp.fastMemStoreImm`.

  Edge-of-buffer guarantee: if the wide `span` check fails (e.g., partial-success near
  the end of a memory region, 64-bit wraparound, or RO segment), `checkedWindow` produces
  `win := none` without faulting early and every subsequent `fastMem*` executes the exact
  slow-path `GuestMem.load`/`store`, preserving bit-exact `SbpfSem` behavior on EVERY input!

  Zero `sorry`, zero `bv_decide`, zero `native_decide` — strictly standard Lean axioms.
-/

import Trjitt.Pass.Ir
import Trjitt.Tactics.PassSim

namespace Trjitt.Pass.WindowedRce

open Trjitt.Sbpf
open Trjitt.Pass.Ir
open Trjitt.Tactics.PassSim

/-! ### 1. Universal 64-bit Window Subsumption Re-Export -/

/-- Universal 64-bit no-wraparound & region-containment theorem for coalesced memory windows. -/
theorem memRegion_window_subsumes (r : MemRegion) (baseVal : UInt64)
    (minOff off : Int) (span : Nat) (w : MemWidth) (baseHostOff : Nat)
    (hspan : span < UInt64.size)
    (hnowrap : (baseVal + sextInt64 minOff).toNat + span < UInt64.size)
    (hwin : r.offsetOf (baseVal + sextInt64 minOff) (UInt64.ofNat span) = some baseHostOff)
    (hlo : minOff ≤ off)
    (hhi : off + (w.bytes.toNat : Int) ≤ minOff + (span : Int)) :
    r.offsetOf (baseVal + sextInt64 off) w.bytes =
      some (baseHostOff + (off - minOff).toNat) :=
  Ir.memRegion_window_subsumes r baseVal minOff off span w baseHostOff hspan hnowrap hwin hlo hhi

/-! ### 2. Straight-Line Coalescing Scanner & Pure Total Rewriter -/

/-- Maximum coalesced window span in bytes (`4096` = 1 page). -/
abbrev maxWindowSpan : Nat := 4096

/-- Extract `(baseReg, signedOff, widthBytes, isWrite, fastMemOp)` from a canonical memory op. -/
def extractMemAccess : IrOp → Option (Reg × Int × Nat × Bool × FastMemOp)
  | .sbpf (.ldx w dst src off) =>
    some (src, off.toInt, w.bytes.toNat, false, .load w dst src off)
  | .sbpf (.stx w dst src off) =>
    some (dst, off.toInt, w.bytes.toNat, true, .storeReg w dst src off)
  | .sbpf (.stImm w dst off imm) =>
    some (dst, off.toInt, w.bytes.toNat, true, .storeImm w dst off imm)
  | _ => none

/-- Convert a `FastMemOp` into its standalone fast-memory `IrOp` form. -/
def fastMemOpToIrOp : FastMemOp → IrOp
  | .load w dst base off     => .fastMemLoad w dst base off
  | .storeReg w base src off => .fastMemStoreReg w base src off
  | .storeImm w base off imm => .fastMemStoreImm w base off imm

/-- Whether an `IrOp` may write register `r` (clobbering a tracked base pointer). -/
def opWritesReg (op : IrOp) (r : Reg) : Bool :=
  match op with
  | .sbpf (.alu64Imm _ dst _) | .sbpf (.alu64Reg _ dst _)
  | .sbpf (.alu32Imm _ dst _) | .sbpf (.alu32Reg _ dst _)
  | .sbpf (.endian _ dst)     | .sbpf (.lddw dst _)
  | .sbpf (.ldx _ dst _ _)    | .fastMemLoad _ dst _ _
  | .fastStackLoad _ dst _ => dst == r
  | .checkedWindow _ _ _ _ (.load _ dst _ _) => dst == r
  | .frameBump _ _ _ _ => r == 10
  | .sbpf (.callImm _) | .sbpf (.callReg _) | .sbpf (.callSyscall _) | .sbpf .exit => true
  | _ => false

/-- Whether an `IrOp` terminates a straight-line basic-block run (or spans 2 slots like `lddw`). -/
def opEndsStraightLine : IrOp → Bool
  | .sbpf (.ja _) | .sbpf (.jcc64Imm _ _ _ _) | .sbpf (.jcc64Reg _ _ _ _)
  | .sbpf (.jcc32Imm _ _ _ _) | .sbpf (.jcc32Reg _ _ _ _)
  | .sbpf (.callImm _) | .sbpf (.callSyscall _) | .sbpf (.callReg _)
  | .sbpf .exit | .sbpf (.lddw _ _) | .fusedCmpBranch _ _
  | .checkedWindow _ _ _ _ _ => true
  | _ => false

/-- Scan forward through a straight-line basic-block run collecting all memory accesses off
    an unmodified `base` register whose bounding span fits within `maxWindowSpan` (4096 bytes).
    Structurally recursive on `rem : Nat` (zero `partial`). -/
def scanWindowRun (ops : Array (Option IrOp)) (isLeader : Array Bool)
    (base : Reg) (minOff maxEnd : Int) (writable : Bool)
    (sites : List (Nat × FastMemOp)) :
    Nat → Nat → (Int × Int × Bool × List (Nat × FastMemOp))
  | 0, _ => (minOff, maxEnd, writable, sites)
  | rem + 1, pc =>
    if pc ≥ ops.size || isLeader[pc]! then
      (minOff, maxEnd, writable, sites)
    else
      match ops[pc]! with
      | none => (minOff, maxEnd, writable, sites)
      | some op =>
        if opEndsStraightLine op then
          (minOff, maxEnd, writable, sites)
        else
          match extractMemAccess op with
          | some (b, off, width, isWrite, fop) =>
            if b == base then
              let newMin := min off minOff
              let accEnd := off + (width : Int)
              let newMax := max accEnd maxEnd
              if newMax - newMin ≤ (maxWindowSpan : Int) then
                let sites' := sites ++ [(pc, fop)]
                let wr' := writable || isWrite
                if opWritesReg op base then
                  (newMin, newMax, wr', sites')
                else
                  scanWindowRun ops isLeader base newMin newMax wr' sites' rem (pc + 1)
              else
                (minOff, maxEnd, writable, sites)
            else if opWritesReg op base then
              (minOff, maxEnd, writable, sites)
            else
              scanWindowRun ops isLeader base minOff maxEnd writable sites rem (pc + 1)
          | none =>
            if opWritesReg op base then
              (minOff, maxEnd, writable, sites)
            else
              scanWindowRun ops isLeader base minOff maxEnd writable sites rem (pc + 1)

/-- Apply fast-memory rewrites for every collected follow-up site in a coalesced window run. -/
def applyFollowSites (ops : Array (Option IrOp)) : List (Nat × FastMemOp) → Array (Option IrOp)
  | [] => ops
  | (pc, fop) :: rest =>
    applyFollowSites (ops.set! pc (some (fastMemOpToIrOp fop))) rest

/-- Forward pass over `[pc .. ops.size)` coalescing multi-access straight-line runs into
    single `checkedWindow` guards + `fastMemLoad`/`fastMemStore*` sequences. -/
def windowedRceAux (isLeader : Array Bool) : Nat → Nat → Array (Option IrOp) → Array (Option IrOp)
  | 0, _, ops => ops
  | fuel + 1, pc, ops =>
    if pc ≥ ops.size then ops
    else
      match ops[pc]! with
      | some op =>
        match extractMemAccess op with
        | some (base, off, width, isWrite, leadBody) =>
          if opWritesReg op base then
            windowedRceAux isLeader fuel (pc + 1) ops
          else
            let (minOff, maxEnd, wr, sites) :=
              scanWindowRun ops isLeader base off (off + (width : Int)) isWrite [] fuel (pc + 1)
            if sites.isEmpty then
              windowedRceAux isLeader fuel (pc + 1) ops
            else
              let span := (maxEnd - minOff).toNat
              let ops1 := ops.set! pc (some (.checkedWindow base minOff span wr leadBody))
              let ops2 := applyFollowSites ops1 sites
              windowedRceAux isLeader fuel (pc + 1) ops2
        | none => windowedRceAux isLeader fuel (pc + 1) ops
      | none => windowedRceAux isLeader fuel (pc + 1) ops

/-- **Pass 2 (`windowedRce`):** Pure total coalesced windowed range-check elimination pass. -/
def windowedRce (prog : IrProg) : IrProg :=
  { prog with ops := windowedRceAux prog.isLeader prog.ops.size 0 prog.ops }

/-- Count `(checkedWindowCount, fastMemOpCount)` emitted by `windowedRce`. -/
def countWindowedOps (prog : IrProg) : Nat × Nat :=
  prog.ops.foldl (fun (cw, fm) slot =>
    match slot with
    | some (.checkedWindow _ _ _ _ _) => (cw + 1, fm)
    | some (.fastMemLoad _ _ _ _)
    | some (.fastMemStoreReg _ _ _ _)
    | some (.fastMemStoreImm _ _ _ _) => (cw, fm + 1)
    | _ => (cw, fm)) (0, 0)

/-! ### 3. Universal (`∀ prog`) Exact Execution Equivalence Proof (`windowedRce_sound`) -/

/-- Exact per-slot semantic invariant connecting `windowedRce` output ops to original ops. -/
inductive RceSlotRel : Option IrOp → Option IrOp → Prop where
  | refl (o : Option IrOp) : RceSlotRel o o
  | checkedLoad (base' : Reg) (minOff : Int) (span : Nat) (wr : Bool)
      (w : MemWidth) (dst base : Reg) (off : Int16) :
      RceSlotRel (some (.checkedWindow base' minOff span wr (.load w dst base off)))
                 (some (.sbpf (.ldx w dst base off)))
  | checkedStoreReg (base' : Reg) (minOff : Int) (span : Nat) (wr : Bool)
      (w : MemWidth) (base src : Reg) (off : Int16) :
      RceSlotRel (some (.checkedWindow base' minOff span wr (.storeReg w base src off)))
                 (some (.sbpf (.stx w base src off)))
  | checkedStoreImm (base' : Reg) (minOff : Int) (span : Nat) (wr : Bool)
      (w : MemWidth) (base : Reg) (off : Int16) (imm : Int32) :
      RceSlotRel (some (.checkedWindow base' minOff span wr (.storeImm w base off imm)))
                 (some (.sbpf (.stImm w base off imm)))
  | fastLoad (w : MemWidth) (dst base : Reg) (off : Int16) :
      RceSlotRel (some (.fastMemLoad w dst base off))
                 (some (.sbpf (.ldx w dst base off)))
  | fastStoreReg (w : MemWidth) (base src : Reg) (off : Int16) :
      RceSlotRel (some (.fastMemStoreReg w base src off))
                 (some (.sbpf (.stx w base src off)))
  | fastStoreImm (w : MemWidth) (base : Reg) (off : Int16) (imm : Int32) :
      RceSlotRel (some (.fastMemStoreImm w base off imm))
                 (some (.sbpf (.stImm w base off imm)))

theorem RceSlotRel.trans {a b c : Option IrOp}
    (h1 : RceSlotRel a b) (h2 : RceSlotRel b c) : RceSlotRel a c := by
  cases h1 with
  | refl _ => exact h2
  | checkedLoad _ _ _ _ _ _ _ _ => cases h2; constructor
  | checkedStoreReg _ _ _ _ _ _ _ _ => cases h2; constructor
  | checkedStoreImm _ _ _ _ _ _ _ _ => cases h2; constructor
  | fastLoad _ _ _ _ => cases h2; constructor
  | fastStoreReg _ _ _ _ => cases h2; constructor
  | fastStoreImm _ _ _ _ => cases h2; constructor

theorem RceSlotRel.isNone_eq {a b : Option IrOp} (h : RceSlotRel a b) :
    a.isNone = b.isNone := by
  cases h <;> rfl

/-- Matching canonical `Sbpf.Insn` for a `FastMemOp`. -/
def fastMemOpToSbpf : FastMemOp → Insn
  | .load w dst base off     => .ldx w dst base off
  | .storeReg w base src off => .stx w base src off
  | .storeImm w base off imm => .stImm w base off imm

private theorem extractMemAccess_spec {op : IrOp} {base : Reg} {off : Int}
    {width : Nat} {wr : Bool} {fop : FastMemOp}
    (h : extractMemAccess op = some (base, off, width, wr, fop)) :
    op = .sbpf (fastMemOpToSbpf fop) := by
  cases op with
  | sbpf insn =>
    cases insn <;> simp [extractMemAccess] at h
    all_goals
      obtain ⟨_, _, _, _, rfl⟩ := h
      rfl
  | _ => simp [extractMemAccess] at h

private theorem scanWindowRun_sites_spec (ops : Array (Option IrOp)) (isLeader : Array Bool)
    (base : Reg) :
    ∀ (rem pc : Nat) (minOff maxEnd : Int) (wr : Bool) (sites : List (Nat × FastMemOp)),
      (∀ s ∈ sites, s.1 < ops.size ∧ ops[s.1]! = some (.sbpf (fastMemOpToSbpf s.2))) →
      ∀ s ∈ (scanWindowRun ops isLeader base minOff maxEnd wr sites rem pc).2.2.2,
        s.1 < ops.size ∧ ops[s.1]! = some (.sbpf (fastMemOpToSbpf s.2))
  | 0, _, _, _, _, _, hinit => hinit
  | rem + 1, pc, minOff, maxEnd, wr, sites, hinit => by
    unfold scanWindowRun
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
        · cases hex : extractMemAccess op with
          | none =>
            dsimp only
            split
            · exact hinit
            · exact scanWindowRun_sites_spec ops isLeader base rem (pc + 1) minOff maxEnd wr sites hinit
          | some tuple =>
            rcases tuple with ⟨b, off, width, isWrite, fop⟩
            dsimp only
            split
            · split
              · have hop_eq : op = .sbpf (fastMemOpToSbpf fop) := extractMemAccess_spec hex
                have hsites' : ∀ s ∈ sites ++ [(pc, fop)],
                    s.1 < ops.size ∧ ops[s.1]! = some (.sbpf (fastMemOpToSbpf s.2)) := by
                  intro s hs
                  rcases List.mem_append.mp hs with h1 | h2
                  · exact hinit s h1
                  · simp only [List.mem_singleton] at h2
                    subst h2
                    exact ⟨hpc_lt, by rw [hop, hop_eq]⟩
                split
                · exact hsites'
                · exact scanWindowRun_sites_spec ops isLeader base rem (pc + 1) _ _ _ _ hsites'
              · exact hinit
            · split
              · exact hinit
              · exact scanWindowRun_sites_spec ops isLeader base rem (pc + 1) minOff maxEnd wr sites hinit

private theorem rceSlotRel_fastMemOp (fop : FastMemOp) :
    RceSlotRel (some (fastMemOpToIrOp fop)) (some (.sbpf (fastMemOpToSbpf fop))) := by
  cases fop <;> constructor

private theorem rceSlotRel_checkedWindow (base : Reg) (minOff : Int) (span : Nat) (wr : Bool)
    (fop : FastMemOp) :
    RceSlotRel (some (.checkedWindow base minOff span wr fop)) (some (.sbpf (fastMemOpToSbpf fop))) := by
  cases fop <;> constructor

private theorem applyFollowSites_spec (ops0 : Array (Option IrOp)) :
    ∀ (sites : List (Nat × FastMemOp)) (ops : Array (Option IrOp)),
      ops.size = ops0.size →
      (∀ i : Nat, RceSlotRel ops[i]! ops0[i]!) →
      (∀ s ∈ sites, s.1 < ops0.size ∧ ops0[s.1]! = some (.sbpf (fastMemOpToSbpf s.2))) →
      (applyFollowSites ops sites).size = ops0.size ∧
      (∀ i : Nat, RceSlotRel (applyFollowSites ops sites)[i]! ops0[i]!)
  | [], ops, hsz, hrel, _ => ⟨hsz, hrel⟩
  | (pc, fop) :: rest, ops, hsz, hrel, hsites => by
    simp only [applyFollowSites]
    have hpc := hsites (pc, fop) (List.mem_cons_self ..)
    have hrest := fun s hs => hsites s (List.mem_cons_of_mem _ hs)
    apply applyFollowSites_spec ops0 rest (ops.set! pc (some (fastMemOpToIrOp fop)))
      (by simp [hsz]) _ hrest
    intro i
    by_cases heq : i = pc
    · subst heq
      rw [getElem_bang_set_bang_self ops i _ (by omega), hpc.2]
      exact rceSlotRel_fastMemOp fop
    · rw [getElem_bang_set_bang_ne ops pc i _ heq]
      exact hrel i

private theorem windowedRceAux_spec (isLeader : Array Bool) :
    ∀ (fuel pc : Nat) (ops : Array (Option IrOp)),
      (windowedRceAux isLeader fuel pc ops).size = ops.size ∧
      (∀ i : Nat, RceSlotRel (windowedRceAux isLeader fuel pc ops)[i]! ops[i]!)
  | 0, _, ops => ⟨rfl, fun _ => .refl _⟩
  | fuel + 1, pc, ops => by
    unfold windowedRceAux
    split
    · exact ⟨rfl, fun _ => .refl _⟩
    · rename_i hge
      have hpc_lt : pc < ops.size := by omega
      cases hop : ops[pc]! with
      | none => exact windowedRceAux_spec isLeader fuel (pc + 1) ops
      | some op =>
        dsimp only
        cases hex : extractMemAccess op with
        | none => exact windowedRceAux_spec isLeader fuel (pc + 1) ops
        | some tuple =>
          rcases tuple with ⟨base, off, width, isWrite, leadBody⟩
          dsimp only
          split
          · exact windowedRceAux_spec isLeader fuel (pc + 1) ops
          · have hscan_sites := scanWindowRun_sites_spec ops isLeader base fuel (pc + 1)
              off (off + (width : Int)) isWrite [] (fun _ h => nomatch h)
            generalize hres : scanWindowRun ops isLeader base off (off + (width : Int)) isWrite [] fuel (pc + 1) = res at hscan_sites ⊢
            rcases res with ⟨minOff, maxEnd, wr, sites⟩
            dsimp only at hscan_sites ⊢
            split
            · exact windowedRceAux_spec isLeader fuel (pc + 1) ops
            · have hop_eq : op = .sbpf (fastMemOpToSbpf leadBody) := extractMemAccess_spec hex
              let ops1 := ops.set! pc (some (.checkedWindow base minOff (maxEnd - minOff).toNat wr leadBody))
              have h1_sz : ops1.size = ops.size := array_set_bang_size ops pc _
              have h1_rel : ∀ i : Nat, RceSlotRel ops1[i]! ops[i]! := by
                intro i
                by_cases heq : i = pc
                · subst heq
                  rw [getElem_bang_set_bang_self ops i _ hpc_lt, hop, hop_eq]
                  exact rceSlotRel_checkedWindow base minOff (maxEnd - minOff).toNat wr leadBody
                · rw [getElem_bang_set_bang_ne ops pc i _ heq]
                  exact .refl _
              obtain ⟨h2_sz, h2_rel⟩ := applyFollowSites_spec ops sites ops1 h1_sz h1_rel hscan_sites
              obtain ⟨h3_sz, h3_rel⟩ := windowedRceAux_spec isLeader fuel (pc + 1) (applyFollowSites ops1 sites)
              exact ⟨h3_sz.trans h2_sz, fun i => (h3_rel i).trans (h2_rel i)⟩

/-- Core single-step bisimulation: any two `IrProg`s related slot-wise by `RceSlotRel`
    execute identically on `VmState` (`SameVmStep`), discharged via `trjitt_ir_sim` + `trjitt_mem_window`! -/
theorem windowedRce_sameVmStep (prog : IrProg) (sys : SyscallHandler) :
    SameVmStep (windowedRce prog) prog sys := by
  obtain ⟨_, hrel⟩ := windowedRceAux_spec prog.isLeader prog.ops.size 0 prog.ops
  have hnone : ∀ pc : Nat, (windowedRce prog).ops[pc]!.isNone = prog.ops[pc]!.isNone :=
    fun pc => (hrel pc).isNone_eq
  intro st1 st2 hv1 hv2 hvm
  have hr : RceSlotRel (windowedRce prog).ops[st1.vm.pc]! prog.ops[st1.vm.pc]! := hrel st1.vm.pc
  generalize h1 : (windowedRce prog).ops[st1.vm.pc]! = o1 at hr
  generalize h2 : prog.ops[st1.vm.pc]! = o2 at hr
  cases hr with
  | refl _ =>
    exact stepIr_same_op_eq (prog1 := windowedRce prog) (prog2 := prog) sys rfl rfl hnone hv1 hv2 hvm (by rw [← hvm, h1, h2])
  | checkedLoad base' minOff span wr w dst base off =>
    cases st1 with | mk vm1 win1 swin1 =>
    cases st2 with | mk vm2 win2 swin2 =>
    simp only at hvm h1 h2; subst hvm
    unfold stepIr
    by_cases hcu : vm1.cu ≤ 0
    · simp [hcu]
    · by_cases hpc : vm1.pc ≥ prog.numSlots
      · simp [windowedRce, hcu, hpc]
      · simp only [windowedRce] at h1
        simp only [windowedRce, hcu, hpc, ↓reduceIte, h1, h2]
        have hvw : ∀ lw, checkWindow vm1.mem base' (({ vm1 with cu := vm1.cu - 1 } : VmState).getReg base') minOff span wr = some lw →
            WinValid { vm1 with cu := vm1.cu - 1 } lw :=
          fun lw hlw => checkWindow_valid { vm1 with cu := vm1.cu - 1 } base' minOff span wr hlw
        trjitt_ir_sim
  | checkedStoreReg base' minOff span wr w base src off =>
    cases st1 with | mk vm1 win1 swin1 =>
    cases st2 with | mk vm2 win2 swin2 =>
    simp only at hvm h1 h2; subst hvm
    unfold stepIr
    by_cases hcu : vm1.cu ≤ 0
    · simp [hcu]
    · by_cases hpc : vm1.pc ≥ prog.numSlots
      · simp [windowedRce, hcu, hpc]
      · simp only [windowedRce] at h1
        simp only [windowedRce, hcu, hpc, ↓reduceIte, h1, h2]
        have hvw : ∀ lw, checkWindow vm1.mem base' (({ vm1 with cu := vm1.cu - 1 } : VmState).getReg base') minOff span wr = some lw →
            WinValid { vm1 with cu := vm1.cu - 1 } lw :=
          fun lw hlw => checkWindow_valid { vm1 with cu := vm1.cu - 1 } base' minOff span wr hlw
        trjitt_ir_sim
  | checkedStoreImm base' minOff span wr w base off imm =>
    cases st1 with | mk vm1 win1 swin1 =>
    cases st2 with | mk vm2 win2 swin2 =>
    simp only at hvm h1 h2; subst hvm
    unfold stepIr
    by_cases hcu : vm1.cu ≤ 0
    · simp [hcu]
    · by_cases hpc : vm1.pc ≥ prog.numSlots
      · simp [windowedRce, hcu, hpc]
      · simp only [windowedRce] at h1
        simp only [windowedRce, hcu, hpc, ↓reduceIte, h1, h2]
        have hvw : ∀ lw, checkWindow vm1.mem base' (({ vm1 with cu := vm1.cu - 1 } : VmState).getReg base') minOff span wr = some lw →
            WinValid { vm1 with cu := vm1.cu - 1 } lw :=
          fun lw hlw => checkWindow_valid { vm1 with cu := vm1.cu - 1 } base' minOff span wr hlw
        trjitt_ir_sim
  | fastLoad w dst base off =>
    cases st1 with | mk vm1 win1 swin1 =>
    cases st2 with | mk vm2 win2 swin2 =>
    simp only at hvm h1 h2; subst hvm
    unfold stepIr
    by_cases hcu : vm1.cu ≤ 0
    · simp [hcu]
    · by_cases hpc : vm1.pc ≥ prog.numSlots
      · simp [windowedRce, hcu, hpc]
      · simp only [windowedRce] at h1
        simp only [windowedRce, hcu, hpc, ↓reduceIte, h1, h2]
        have hv1' : IrStateValid { vm := { vm1 with cu := vm1.cu - 1 }, win := win1, stackWin := swin1 } :=
          irStateValid_with_cu_pc hv1 (vm1.cu - 1) vm1.pc
        trjitt_ir_sim
  | fastStoreReg w base src off =>
    cases st1 with | mk vm1 win1 swin1 =>
    cases st2 with | mk vm2 win2 swin2 =>
    simp only at hvm h1 h2; subst hvm
    unfold stepIr
    by_cases hcu : vm1.cu ≤ 0
    · simp [hcu]
    · by_cases hpc : vm1.pc ≥ prog.numSlots
      · simp [windowedRce, hcu, hpc]
      · simp only [windowedRce] at h1
        simp only [windowedRce, hcu, hpc, ↓reduceIte, h1, h2]
        have hv1' : IrStateValid { vm := { vm1 with cu := vm1.cu - 1 }, win := win1, stackWin := swin1 } :=
          irStateValid_with_cu_pc hv1 (vm1.cu - 1) vm1.pc
        trjitt_ir_sim
  | fastStoreImm w base off imm =>
    cases st1 with | mk vm1 win1 swin1 =>
    cases st2 with | mk vm2 win2 swin2 =>
    simp only at hvm h1 h2; subst hvm
    unfold stepIr
    by_cases hcu : vm1.cu ≤ 0
    · simp [hcu]
    · by_cases hpc : vm1.pc ≥ prog.numSlots
      · simp [windowedRce, hcu, hpc]
      · simp only [windowedRce] at h1
        simp only [windowedRce, hcu, hpc, ↓reduceIte, h1, h2]
        have hv1' : IrStateValid { vm := { vm1 with cu := vm1.cu - 1 }, win := win1, stackWin := swin1 } :=
          irStateValid_with_cu_pc hv1 (vm1.cu - 1) vm1.pc
        trjitt_ir_sim

/-- **Universal Pass 2 Soundness Theorem (`windowedRce_sound`):**
    For ALL IR programs `prog`, syscall handlers `sys`, fuel `fuel`, and VM states `st`
    (including partial-success edge-of-buffer accesses, 64-bit wraparound, RO writes, and
    arbitrary memory layouts!), `windowedRce prog` executes 100% identically to `prog`! -/
theorem windowedRce_sound (prog : IrProg) (sys : SyscallHandler)
    (fuel : Nat) (st : VmState) :
    runIrFuel (windowedRce prog) sys fuel st = runIrFuel prog sys fuel st :=
  runIrFuel_eq_of_sameVmStep (windowedRce_sameVmStep prog sys) fuel st

end Trjitt.Pass.WindowedRce
