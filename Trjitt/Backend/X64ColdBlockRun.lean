import Trjitt.Backend.X64ColdCompiled
import Trjitt.Backend.X64ColdPath

/-!
# The replays' entry into the stepper of a compiled program

`compiled_entries` places the shared entry. `path_toks`: the words of a run are words the stepper knows.
-/

namespace Trjitt.Backend.X64ColdCompiled
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

open BitVec ZellicX86 ZellicX86.Decode Trjitt.Sbpf Trjitt.Ir
open Trjitt.Tactics Trjitt.Tactics.ZellicX86Sim Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Encoder Trjitt.Emit.X64Step Trjitt.Emit.X64Stepper
open Trjitt.Backend Trjitt.Backend.X64IsaLemmas
open Trjitt.Backend.X64CodeBuf Trjitt.Backend.X64EmitOps Trjitt.Backend.X64Emit
open Trjitt.Backend.X64Proofs Trjitt.Backend.X64ColdStepper Trjitt.Backend.ColdOp
open Trjitt.Backend.X64HostOracle (HostCallContract)
open Trjitt.Backend.X64OpSimCall (oracleEnv)
open Trjitt.Backend.X64StoreFault (ServesFaults)
open Trjitt.Backend.X64Adequacy Trjitt.Backend.X64Rel Trjitt.Backend.X64MemBetween
open Trjitt.Backend.TargetCfgSim Trjitt.Backend.CodeSep Trjitt.Backend.X64SliceSim Trjitt.Backend.X64BranchSites
open Trjitt.Backend.X64LayoutProofs Trjitt.Backend.X64DriverWalk Trjitt.Backend.X64DriverTotal
open Trjitt.Backend.X64CallKit Trjitt.Backend.X64OpSimTrap
open Trjitt.Backend.X64ColdSim
open Trjitt.Backend.X64ColdOoc (as_list jmp_as_list)

set_option synthInstance.maxSize 4000000
set_option synthInstance.maxHeartbeats 2000000
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

/-! ## The entry -/

theorem l_push64 (b : CodeBuf) (r : X64Reg) : emitPush64 b r = emitX64List b (Trjitt.Emit.X64Encoder.push64 r) :=
  as_list (emitPush64_bytes b r) (by rcases b with ⟨_, _, _⟩; rfl) (by rcases b with ⟨_, _, _⟩; rfl)

theorem deoptEntry_items (b : CodeBuf) (t : UInt32) : emitDeoptEntry b t = emitItems b (deoptEntryItems t) := by
  unfold emitDeoptEntry
  dsimp only
  rw [as_list (emitMov32rr_bytes b rcx rdx) (by rcases b with ⟨_, _, _⟩; rfl) (by rcases b with ⟨_, _, _⟩; rfl),
    as_list (emitShift32imm_bytes _ .shr rcx 22) rfl rfl, as_list (emitAlu64ri32_bytes _ .sub rcx 256) rfl rfl,
    as_list (emitAlu32ri32_bytes _ .and rdx 0x3fffff) rfl rfl, jmp_as_list]
  rfl

section

variable {ir : PackedIrProg} {plan : MachPlan}

theorem runEntry_state (hr : hasRuns (sExtStore ir (drvInp plan)) = true) :
    (sRunEntry ir (drvInp plan)).cb = emitItems (sExtStore ir (drvInp plan)).cb (deoptEntryItems (ir.numSlots + 16).toUInt32) := by
  have e : sRunEntry ir (drvInp plan) = (((sExtStore ir (drvInp plan)).markTargetHere (ir.numSlots + 14).toUInt32).withCb fun b =>
      emitDeoptEntry b (ir.numSlots + 16).toUInt32) := by
    unfold sRunEntry runEntryPhase
    exact ite_eq_left hr
  rw [e, withCb_cb, markTargetHere_cb, deoptEntry_items]

variable (h : DriverFits ir plan)
include h

local notation "hf" => fixedIds_lt h
local notation "hk" => skip_fault ir (drvInp plan)

/-- **The entry in a compiled program with cold runs.** -/
theorem compiled_entries (hr : hasRuns (sExtStore ir (drvInp plan)) = true) :
    EntriesAt (compileX64 ir plan).code (land ir plan) (ir.numSlots + 14).toUInt32 (ir.numSlots + 16).toUInt32 := by
  have hcb := runEntry_state hr
  have hst := st_extStore h
  have T := t_runEntry ir (drvInp plan) hf hk h.small
  have hS := small_of_reach T.reach h.small
  have hbase := hst.base
  have hlt : ir.numSlots + 14 < (sExtStore ir (drvInp plan)).targetOffs.size := by unfold fixedIds at hbase; omega
  have hlate : Grew (sRunEntry ir (drvInp plan)).cb (sFaultTable ir (drvInp plan)).cb :=
    ((r_midEntry ir _ hf hk).tab.cb.trans (r_core ir _ hf hk h.small).tab.cb).trans (r_faultTable ir _ hf hk).tab.cb
  have hg : Grew (sExtStore ir (drvInp plan)).cb (sRunEntry ir (drvInp plan)).cb := (r_runEntry ir (drvInp plan) hf hk).tab.cb
  have n14 := fixed_toNat ir (drvInp plan) hf (k := 14) (by decide)
  have ho : (sRunEntry ir (drvInp plan)).targetOffs[ir.numSlots + 14]! = (sExtStore ir (drvInp plan)).cb.bytes.size.toUInt32 := by
    have e : sRunEntry ir (drvInp plan) = (((sExtStore ir (drvInp plan)).markTargetHere (ir.numSlots + 14).toUInt32).withCb fun b =>
        emitDeoptEntry b (ir.numSlots + 16).toUInt32) := by
      unfold sRunEntry runEntryPhase
      exact ite_eq_left hr
    rw [e, withCb_tasks, mark_offs _ _ hst.skip, n14, set!_get!_eq _ hlt]
  have L14 : LabelAt ir plan (ir.numSlots + 14) (sExtStore ir (drvInp plan)).cb (sRunEntry ir (drvInp plan)).cb :=
    label_mk h hst.tab.wf hg T.reach.tab.cb (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hlt (r_runEntry ir (drvInp plan) hf hk).tab.size) T.reach.tab.size)
      (by rw [tail_keep T (Nat.lt_of_lt_of_le hlt (r_runEntry ir (drvInp plan) hf hk).tab.size) (not_at_ne (by decide)), ho]) (Or.inl (Nat.le_add_right _ _))
      fun e => by rw [e]; exact inside_late h hst.tab.wf (hg.trans hlate)
  have I14 := items_label h L14 (deoptEntryItems (ir.numSlots + 16).toUInt32) hcb fun opc t hm => by
    simp only [deoptEntryItems, List.mem_cons, reduceCtorEq, List.not_mem_nil, false_or, or_false, Item.rel.injEq] at hm
    rw [hm.2]; exact fixed_lt h (by decide)
  have e : land ir plan (ir.numSlots + 14).toUInt32 = finalAt ir plan (ir.numSlots + 14) := land_fixed h (by decide)
  exact ⟨by rw [e]; exact I14, by rw [e]; exact L14.inside⟩

omit h in
/-- A run leaves references. -/
theorem issued_refs {p q : ColdPool} {toks : List Token} (hi : Issued p toks q) : p.refs.size < q.refs.size := by
  have push : ∀ (p : ColdPool) (i : UInt32), p.refs.size < (p.pushRef i).refs.size := fun p i => by
    obtain ⟨_, refs, _, _⟩ := p
    show refs.size < (ColdPool.pushIndex refs i).size
    rw [pushIndex_eq, CodeBuf.pushBytes_size]
    unfold refBytes
    split <;> simp
  induction hi with
  | stop p => exact push p 0
  | @next p q toks w lit _ ih =>
    have := (poolLe_intern p w lit).refs.1
    have := push (p.intern w lit).1 (p.intern w lit).2
    omega

omit h in
/-- The words of a run are words the stepper knows. -/
theorem path_toks (hw : PackedIrWf ir) (hop : OperandWf ir) {last pc : Nat} {toks : List Token} (hl : ColdPath ir last pc toks)
    (hs : ∀ q, pc ≤ q → q < last → X64ColdMacro.ColdSlot ir q) : ∀ t ∈ toks, ColdTok ir.version t := by
  induction hl with
  | stop => intro t ht; cases ht
  | next lt hlt dec _ ih =>
    intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · exact X64ColdMacro.cold_tok hop lt (hs _ (Nat.le_refl _) hlt) dec
    · exact ih (fun q h1 h2 => hs q (by omega) h2) t ht

#trjitt_verify_axioms compiled_entries

end

end Trjitt.Backend.X64ColdCompiled
