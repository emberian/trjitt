import Trjitt.Backend.X64LoopSuperblockLayout
import Trjitt.Backend.X64LoopGuardSim
import Trjitt.Backend.X64BlockFunded

/-!
# One round of an unrolled loop

`emitIteration` is a run of plain slots and the block's latch, which jumps to a label of the loop instead of a guest pc. `iter_run`
simulates one of them wherever it stands: behind it the guest has paid for the whole block and is at the loop's start or behind the
block, and the host is behind the copy or at the label. `LPath` is the guest's way there.
-/

namespace Trjitt.Backend.X64BlockRun

open ZellicX86
open Trjitt.Sbpf Trjitt.Ir
open Trjitt.Tactics Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Encoder Trjitt.Emit.X64Step Trjitt.Emit.MemAndCallSim
open Trjitt.Backend Trjitt.Backend.X64IsaLemmas Trjitt.Backend.X64Proofs
open Trjitt.Backend.X64CodeBuf Trjitt.Backend.X64EmitOps Trjitt.Backend.X64Emit
open Trjitt.Backend.TargetCfgSim Trjitt.Backend.CodeSep
open Trjitt.Backend.X64Rel Trjitt.Backend.X64SliceSim Trjitt.Backend.X64BranchSites
open Trjitt.Backend.X64LayoutProofs Trjitt.Backend.X64DriverWalk Trjitt.Backend.X64DriverTotal
open Trjitt.Backend.X64HostOracle Trjitt.Backend.X64SlowSite Trjitt.Backend.X64OpSimMem
open Trjitt.Backend.X64OpSimSlow Trjitt.Backend.X64RunSlots Trjitt.Backend.X64OpSimFused Trjitt.Backend.X64OpSimLatch
open Trjitt.Backend.Arm64SliceSim (cu_pos_of_funded cu_pred_toInt)
open Trjitt.Backend.LoopSuperblock (supported dest? safeAlu)

/-! ## The guest's side -/

/-- An operation of a loop: a plain one, or a latch. -/
def LoopOp (op : IrOpView) : Prop := supported true op = true ∨ ∃ pc d, dest? pc op = some d

/-- Guest steps through operations of a loop, `n` units in all. -/
inductive LPath (ir : PackedIrProg) (sys : SyscallHandler) : Nat → PackedIrState → PackedIrState → Prop
  | refl (st : PackedIrState) : LPath ir sys 0 st st
  | step {c n : Nat} {st st' st'' : PackedIrState} (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
      (hop : LoopOp (ir.getSlot st.vm.pc)) (t : Took ir sys c st st') (hd : st'.vm.cu.toInt = st.vm.cu.toInt - c) (hc : 0 < c)
      (r : LPath ir sys n st' st'') : LPath ir sys (n + c) st st''

theorem LPath.trans {ir : PackedIrProg} {sys : SyscallHandler} {n n' : Nat} {st st' st'' : PackedIrState} (h : LPath ir sys n st st')
    (h' : LPath ir sys n' st' st'') : LPath ir sys (n' + n) st st'' := by
  induction h with
  | refl => exact h'
  | step a b c d e f g _ ih => rw [← Nat.add_assoc]; exact .step a b c d e f g (ih h')

theorem LPath.debit {ir : PackedIrProg} {sys : SyscallHandler} {n : Nat} {st st' : PackedIrState} (h : LPath ir sys n st st') :
    st'.vm.cu.toInt = st.vm.cu.toInt - n := by
  induction h with
  | refl => omega
  | step _ _ _ _ _ hd _ _ ih => omega

/-- What a funded step of the loop costs. -/
theorem took_debit {ir : PackedIrProg} {sys : SyscallHandler} {c : Nat} {st st' : PackedIrState} (hop : LoopOp (ir.getSlot st.vm.pc))
    (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false) (hd : ∀ pc d, dest? pc (ir.getSlot st.vm.pc) = some d → ∃ d', dest? st.vm.pc (ir.getSlot st.vm.pc) = some d')
    (fund : ((ir.getSlot st.vm.pc).maxCu : Int) ≤ st.vm.cu.toInt) (t : Took ir sys c st st') :
    c = (ir.getSlot st.vm.pc).maxCu ∧ st'.vm.cu.toInt = st.vm.cu.toInt - c := by
  have key : ∀ {s : PackedIrState}, LoopSuperblock.Hop ir sys st s → c = (ir.getSlot st.vm.pc).maxCu ∧ st'.vm.cu.toInt = st.vm.cu.toInt - c := by
    intro s H
    have e : c = (ir.getSlot st.vm.pc).maxCu ∧ st' = s := by
      rcases H.step with ⟨h1, h2⟩ | ⟨h1, short, h2⟩ <;> rcases t with ⟨t, hc⟩ | ⟨_, t, hc⟩ <;> rw [h2] at t
      · injection t with t; exact ⟨hc.trans h1.symm, t.symm⟩
      · cases t
      · cases t
      · injection t with e1 e2 _; exact ⟨by omega, e2.symm⟩
    obtain ⟨e1, rfl⟩ := e
    exact ⟨e1, by rw [e1]; exact H.debit⟩
  have no : ∀ {code : ExitCode} {vm : VmState}, stepPackedIr ir sys st = .halt code vm → False := fun h => by
    rcases t with ⟨t, -⟩ | ⟨_, t, -⟩ <;> rw [h] at t <;> cases t
  rcases hop with h | ⟨pc, d, h⟩
  · rcases LoopSuperblock.supported_step (sys := sys) hcold hpc h fund with ⟨s, H, -⟩ | ⟨_, _, H, -⟩
    · exact key H
    · exact (no H).elim
  · obtain ⟨d', h⟩ := hd pc d h
    rcases LoopSuperblock.latch_step (sys := sys) hcold hpc h fund with ⟨s, H, -⟩ | ⟨_, _, H, -⟩
    · exact key H
    · exact (no H).elim

theorem dest_any {pc : Nat} {op : IrOpView} {d : Nat} (h : dest? pc op = some d) (q : Nat) : ∃ d', dest? q op = some d' := by
  cases op with
  | fusedCmpBranch w32 isImm a c dst src off x y =>
    cases hs : safeAlu a with
    | false => simp [dest?, hs] at h
    | true => exact ⟨_, by simp [dest?, hs]; rfl⟩
  | _ => first | exact ⟨_, rfl⟩ | cases h

/-! ## The body of a copy -/

/-- A slot of an unrolled loop. -/
def LoopSlot (fast : Bool) (F : Nat) (xmm : X64Xmm.Plan) (pc : Nat) (op : IrOpView) : Prop :=
  BlockOp fast F xmm pc op ∨ ∃ c, op = .nop c

/-- Copies are emitted without the vector plan. -/
theorem BlockOp.bare {fast : Bool} {F : Nat} {xmm : X64Xmm.Plan} {pc : Nat} {op : IrOpView} (h : BlockOp fast F xmm pc op) :
    BlockOp fast F #[] pc op := by
  cases h with
  | run h _ =>
    refine .run h ?_
    unfold FrameHome
    split <;> trivial
  | jcc h => exact .jcc h
  | fused _ _ _ _ _ _ _ _ _ h h' => exact .fused _ _ _ _ _ _ _ _ _ h h'
  | ja => exact .ja _

theorem LoopSlot.meta {fast : Bool} {F : Nat} {xmm : X64Xmm.Plan} {pc : Nat} {op : IrOpView} (h : LoopSlot fast F xmm pc op) :
    op.slotStride = op.slotSpan ∧ 1 ≤ op.maxCu := by
  rcases h with h | ⟨c, rfl⟩
  · exact ⟨h.meta.1, h.meta.2.1⟩
  · exact ⟨rfl, by rw [LoopSuperblock.nop_cu]; exact Nat.le_max_left _ _⟩

/-- A slot of a copy's body. -/
def BodyFrag (fast : Bool) (F : Nat) : Frag := fun _ env pc op => LoopSlot fast F env.xmm pc op ∧ supported true op = true

theorem bodyFrag_emitted {fast : Bool} {F : Nat} {ir : PackedIrProg} {env : SliceEnv} (hslow : env.forceSlowWin = false) :
    EmittedByOp (BodyFrag fast F) ir env := by
  rintro s pc cu hlt ⟨h | ⟨c, h⟩, -⟩
  · exact sliceOp_block s hlt hslow h
  · rcases s with ⟨tk, b⟩
    unfold sliceOp
    rw [emitX64SliceBody.go]
    simp only [ge_iff_le, Nat.not_le.mpr hlt, ↓reduceIte, hslow, h]
    rfl

/-- The walk from a slot of the loop to its latch: what it costs, and that its slots are plain. -/
theorem chain_walk {ir : PackedIrProg} {k : SliceKind} {mem : Bool} {stop pc cu : Nat} {t : LoopSuperblock.Tail}
    (c : LoopSuperblock.Chain ir k mem stop t pc cu) : Reach.Strides ir pc t.pc ∧ blockCuSum ir pc t.pc + (ir.getSlot t.pc).maxCu = cu ∧
      ∀ q, Reach.Strides ir pc q → q < t.pc → supported mem (ir.getSlot q) = true := by
  induction c with
  | latch => exact ⟨.refl _, by rw [blockCuSum_of_ge ir (Nat.le_refl _), Nat.zero_add], fun q h1 h2 => by have := h1.le; omega⟩
  | @step pc cu lt _ ok rest ih =>
    have hle := rest.le_tail
    have hp := (ir.getSlot pc).slotStride_pos
    obtain ⟨i1, i2, i3⟩ := ih
    refine ⟨.step i1, by rw [blockCuSum_of_lt ir (by omega)]; omega, fun q h1 h2 => ?_⟩
    cases h1 with
    | refl => exact ok
    | step h1 => exact i3 q h1 h2

/-- Every slot of the loop is plain or its latch. -/
theorem chain_ops {ir : PackedIrProg} {k : SliceKind} {mem : Bool} {stop pc cu : Nat} {t : LoopSuperblock.Tail}
    (c : LoopSuperblock.Chain ir k mem stop t pc cu) {q : Nat} (hq : Reach.Strides ir pc q) (hlt : q < stop) :
    supported mem (ir.getSlot q) = true ∨ ∃ d, dest? q (ir.getSlot q) = some d := by
  induction c with
  | latch h _ hd =>
    cases hq with
    | refl => exact .inr ⟨_, hd⟩
    | step hq => have := hq.le; omega
  | step _ _ ok _ ih =>
    cases hq with
    | refl => exact .inl ok
    | step hq => exact ih hq

section Run
variable {ver : Version} {env : HostEnv} {a : X64Arch} {sys : SyscallHandler}
  {H : HostCallContract ver a.profile env sys} {cb : CodeBuf} {offs : Array UInt32} {tid : UInt32}
  {T : FixedTargets} {B N : Nat} {S0 S1 : EmitState} {L : X64Site} {top F : Nat} {fast : Bool} {g : HostSide}
  {ir : PackedIrProg} {plan : MachPlan} {bmax : Nat}

/-- **The slots of a copy in front of its latch.** -/
theorem copy_body {xmm : X64Xmm.Plan} {ePc pc cu pcE cuE len : Nat} {s e : EmitState} (X : BlockCtx ver ir L T bmax)
    (I : ImageOk a H ir.cfg cb offs tid T B N) (P : Placed cb offs tid T B N S0 S1)
    (h : Slots ir plan bmax false false (fun q op => q < ePc ∧ LoopSlot fast F xmm q op ∧ supported true op = true) s pc cu e pcE cuE len)
    (hcost : cuE ≤ bmax) : Walk B S0 s → Walk B e S1 → ∀ (st : PackedIrState) (ms : X64Arch.MachineState),
      Cursor ver ir.cfg a.profile.feat env L top fast F (finalizeX64CodeBuf cb offs tid).1 (x64RemapOff cb offs s.cb.bytes.size) (bmax - cu) pc st ms.1 →
      ∃ (j : Nat) (st' : PackedIrState) (mt : X64Arch.MachineState) (k : Nat), LPath ir sys j st st' ∧ StepN (a.oracleMachine H) k (ms, g) (mt, g) ∧
        ((j + cu = cuE ∧ Cursor ver ir.cfg a.profile.feat env L top fast F (finalizeX64CodeBuf cb offs tid).1
            (x64RemapOff cb offs e.cb.bytes.size) (bmax - cuE) pcE st' mt.1) ∨
          LoopOp (ir.getSlot st'.vm.pc) ∧ st'.coldMidBlock = false ∧ RunHalt a H ir.cfg L top S1 cb offs tid ir st' mt g) := by
  induction h with
  | nil s pc cu => exact fun _ _ st ms C => ⟨0, st, ms, 0, .refl _, .zero _, .inl ⟨Nat.zero_add _, C⟩⟩
  | @cons s e pc cu pcE cuE len hq hlt hr ih =>
    intro h0 h1 st ms C
    have hw1 : Walk B s (slotOut ir plan bmax false false pc cu s) := inferInstance
    have hw2 := (hr.walk B).trans h1
    have hle := hr.cu_le
    have hpc := C.pc
    have hfund := C.fund
    obtain ⟨-, hsl, hsup⟩ := hq
    have hm := hsl.meta.2
    have em : opCuMax (ir.getSlot pc) = (ir.getSlot pc).maxCu := rfl
    have hcu : ¬ st.vm.cu ≤ 0 := by rw [Int64.le_iff_toInt_le]; show ¬ st.vm.cu.toInt ≤ 0; omega
    have step : (∃ (c : Nat) (st' : PackedIrState) (mt : X64Arch.MachineState) (k : Nat), Took ir sys c st st' ∧
        StepN (a.oracleMachine H) k (ms, g) (mt, g) ∧ Cursor ver ir.cfg a.profile.feat env L top fast F (finalizeX64CodeBuf cb offs tid).1
          (x64RemapOff cb offs (slotOut ir plan bmax false false pc cu s).cb.bytes.size) (bmax - (cu + opCuMax (ir.getSlot pc)))
          (pc + (ir.getSlot pc).slotSpan) st' mt.1) ∨ RunHalt a H ir.cfg L top S1 cb offs tid ir st ms g := by
      rcases hsl with hsl | ⟨c, hnop⟩
      · rcases slot_step (g := g) X I P h0 hw2 hsl hlt (by omega) C with ⟨c, st', mt, k, t1, t2, -, C', -⟩ | ⟨c, tgt, st', mt, k, t1, t2, t3, C'⟩ | hh
        · exact .inl ⟨c, st', mt, k, t1, t2, C'⟩
        · exfalso
          revert t3 hsup
          cases ir.getSlot pc <;> first | exact fun _ h => h.elim | exact fun h => absurd h Bool.false_ne_true
        · exact .inr hh
      · have hc : opCuMax (ir.getSlot pc) = Nat.max 1 c.toNat := by rw [em, hnop, LoopSuperblock.nop_cu]
        have hm1 : 1 ≤ Nat.max 1 c.toNat := Nat.le_max_left _ _
        have hrel := C.rel
        rw [show bmax - cu = (bmax - (cu + Nat.max 1 c.toNat)) + Nat.max 1 c.toNat by omega] at hrel
        have h := X64OpSim.sim_nop a env.code.base (sys := sys) hcu (by rw [hpc]; exact hlt) C.cold (by rw [hpc]; exact hnop) (by omega) hrel C.at_
        obtain ⟨st', mt, k, r⟩ := cursor_of_span (H := H) (g := g) (by omega) C h
        have eO : slotOut ir plan bmax false false pc cu s = s := by unfold slotOut; rw [hnop]; rfl
        refine .inl ⟨_, st', mt, k, r.1, r.2.1, ?_⟩
        rw [eO, hc, hnop]
        rw [hpc] at r
        exact r.2.2.1
    rcases step with ⟨c, st', mt, k, t1, t2, C'⟩ | hh
    · have hop : LoopOp (ir.getSlot st.vm.pc) := by rw [hpc]; exact .inl hsup
      obtain ⟨d1, d2⟩ := took_debit hop (by rw [hpc]; exact hlt) C.cold (fun _ _ h => dest_any h _) (by rw [hpc]; omega) t1
      rw [hpc] at d1
      obtain ⟨j, st'', mu, k', p1, p2, p3⟩ := ih hcost (h0.trans hw1) h1 st' mt C'
      exact ⟨j + c, st'', mu, k + k', .step hcu (by rw [hpc]; exact hlt) C.cold hop t1 d2 (by omega) p1, t2.trans p2,
        p3.imp_left fun ⟨e1, C2⟩ => ⟨by omega, C2⟩⟩
    · exact ⟨0, st, ms, 0, .refl _, .zero _, .inr ⟨by rw [hpc]; exact .inl hsup, C.cold, hh⟩⟩

/-! ## The latch -/

/-- The latch of a copy: a conditional branch, alone or fused, that jumps to a label of the loop. The guest is at `d` or behind the latch. -/
theorem latch_run {xmm : X64Xmm.Plan} {q d cuB : Nat} {s : EmitState} {id : UInt32} {inv : Bool} (X : BlockCtx ver ir L T bmax)
    (I : ImageOk a H ir.cfg cb offs tid T B N) (P : Placed cb offs tid T B N S0 S1) (hop : BlockOp fast F xmm q (ir.getSlot q))
    (hdest : dest? q (ir.getSlot q) = some d) (hlt : q < ir.numSlots) (hcost : cuB + opCuMax (ir.getSlot q) = bmax)
    (h0 : Walk B S0 s) (h1 : Walk B (emitX64Op ir plan s q (ir.getSlot q) bmax cuB false false false (some (id, inv))) S1)
    (hid : id.toNat < offs.size) (hv : ValidX64TargetOff cb offs[id.toNat]!.toNat)
    (hin : x64RemapOff cb offs offs[id.toNat]!.toNat < (finalizeX64CodeBuf cb offs tid).1.size)
    {st : PackedIrState} {ms : X64Arch.MachineState}
    (C : Cursor ver ir.cfg a.profile.feat env L top fast F (finalizeX64CodeBuf cb offs tid).1 (x64RemapOff cb offs s.cb.bytes.size)
      (opCuMax (ir.getSlot q)) q st ms.1) :
    ∃ (tkn : Bool) (st' : PackedIrState) (mt : X64Arch.MachineState) (k : Nat), Took ir sys (opCuMax (ir.getSlot q)) st st' ∧
      StepN (a.oracleMachine H) k (ms, g) (mt, g) ∧ Cursor ver ir.cfg a.profile.feat env L top fast F (finalizeX64CodeBuf cb offs tid).1
        (if (tkn != inv) then x64RemapOff cb offs offs[id.toNat]!.toNat
         else x64RemapOff cb offs (emitX64Op ir plan s q (ir.getSlot q) bmax cuB false false false (some (id, inv))).cb.bytes.size) 0
        (if tkn then d else q + (ir.getSlot q).slotSpan) st' mt.1 := by
  have hws : Walk B s (emitX64Op ir plan s q (ir.getSlot q) bmax cuB false false false (some (id, inv))) := inferInstance
  have G := P.good_at h0 (hws.trans h1)
  have ext := P.ext_at (h0.trans hws) h1
  obtain ⟨HL, hM⟩ := C.inv.mem
  have hpc := C.pc
  subst hpc
  have hfund := C.fund
  have hrel := C.rel
  rcases s with ⟨tk, b⟩
  generalize hopv : ir.getSlot st.vm.pc = op at hop hcost ext hdest hfund hrel ⊢
  cases hop with
  | run hr hx => exfalso; cases hr <;> first | (rename_i h _; cases h <;> cases hdest) | cases hdest
  | ja off => cases hdest
  | jcc hj =>
    rename_i off
    have hc : opCuMax op = 1 := by cases hj <;> rfl
    have hsp : op.slotSpan = 1 := by cases hj <;> rfl
    have hd : d = jumpTargetPc st.vm.pc off := by cases hj <;> (injection hdest with e; exact e.symm)
    rw [hc] at hfund hrel ⊢
    rw [hsp, hd]
    have hcu : ¬ st.vm.cu ≤ 0 := cu_pos_of_funded (m := 0) hfund
    obtain ⟨cond, cmp, rho, tkn, hany, hrho⟩ := hj.any st.vm
    have h := jcc_emitX64Op_redirect a env.code.base (sys := sys) (n := 0) hany hcu hlt C.cold hopv (srcOk_of hM hrho) hrel G.wf
      I.wf P.buf ext hid hv hin C.at_
    have h := X64OpSim.SlotStep.toSpan (h.weaken fun _ _ _ _ q => q.quiet)
    obtain ⟨st', mt, k, r⟩ := cursor_of_span (H := H) (g := g) (by rw [hopv, hc]; exact Nat.le_refl _) C h
    exact ⟨tkn, st', mt, k, r.1, r.2.1, r.2.2.1⟩
  | fused w32 isImm op cond dr src off aluImm cmpImm hok hs =>
    have hc : opCuMax (.fusedCmpBranch w32 isImm op cond dr.val.toUInt8 src off aluImm cmpImm) = 2 := rfl
    have hsafe : safeAlu op = true := by
      cases hs : safeAlu op with
      | true => rfl
      | false => simp [dest?, hs] at hdest
    have hd : d = jumpTargetPc (st.vm.pc + 1) off := by simpa [dest?, hsafe] using hdest.symm
    have hnt : NoTrap op := by cases op <;> first | trivial | exact absurd hsafe (by decide)
    rw [hc] at hfund hrel ⊢
    rw [hd]
    have hcu : ¬ st.vm.cu ≤ 0 := cu_pos_of_funded (m := 1) (by omega)
    have h := fused_emitX64Op_redirect a env.code.base (sys := sys) (tk := tk) (plan := plan) (w0 := false) (w1 := false)
      (slow := false) (n := 0) hok (fun hi => srcOk_of hM (hs hi)) hcu hlt C.cold hopv (by omega) hrel G.wf I.wf P.buf
      (fun hw => by
        have hg : Grew (emitAluAt ⟨tk, b⟩ ir.version st.vm.pc.toUInt32 (bmax - min bmax (cuB + 1)) false false w32 isImm op dr.val.toUInt8 src aluImm).cb
            (emitX64Op ir plan ⟨tk, b⟩ st.vm.pc (.fusedCmpBranch w32 isImm op cond dr.val.toUInt8 src off aluImm cmpImm) bmax cuB false false
              false (some (id, inv))).cb := by
          unfold emitX64Op
          simp only [hw, ↓reduceIte]
          infer_instance
        have hle := Nat.le_trans hg.le ext.bytes.1
        have hbuf := P.buf
        exact (((inferInstance : Walk B (⟨tk, b⟩ : EmitState) (emitAluAt ⟨tk, b⟩ ir.version st.vm.pc.toUInt32
          (bmax - min bmax (cuB + 1)) false false w32 isImm op dr.val.toUInt8 src aluImm)).cb).ext (by omega) G.wf).2)
      ext (fun h => absurd hnt h) hid hv hin C.at_
    rcases h with ⟨v, tkn, _, _, h⟩ | h
    · obtain ⟨st', mt, k, r⟩ := cursor_of_span (H := H) (g := g) (by rw [hopv, hc]; exact Nat.le_refl _) C h
      exact ⟨tkn, st', mt, k, r.1, r.2.1, r.2.2.1⟩
    · exfalso
      obtain ⟨v, hv⟩ := noTrap_val (ver := ir.version) (vm := st.vm) hok hnt dr.val.toUInt8 src aluImm
      obtain ⟨short, h2⟩ := guest_fused_cont (sys := sys) hcu hlt C.cold hopv hv (by omega)
      rcases h with ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ <;> rw [h2] at h <;> cases h

/-- **One copy of the loop**, wherever it stands: from behind its debit to behind the copy or the label `id`. -/
theorem iter_run {t : LoopSuperblock.Tail} {blk : MachBlock} {s : EmitState} {id : UInt32} {inv : Bool}
    (X : BlockCtx ver ir L T blk.blockMaxCu.toNat) (I : ImageOk a H ir.cfg cb offs tid T B N) (P : Placed cb offs tid T B N S0 S1)
    (hn : blk.endPc.toNat ≤ ir.numSlots)
    (hch : LoopSuperblock.Chain ir .plain false blk.endPc.toNat t blk.startPc.toNat blk.blockMaxCu.toNat)
    (hsl : ∀ q, Reach.Strides ir blk.startPc.toNat q → q < blk.endPc.toNat → LoopSlot fast F #[] q (ir.getSlot q))
    (h0 : Walk B S0 s) (h1 : Walk B (emitIteration ir plan s blk t (some (id, inv))) S1)
    (hid : id.toNat < offs.size) (hv : ValidX64TargetOff cb offs[id.toNat]!.toNat)
    (hin : x64RemapOff cb offs offs[id.toNat]!.toNat < (finalizeX64CodeBuf cb offs tid).1.size)
    {st : PackedIrState} {ms : X64Arch.MachineState}
    (C : Cursor ver ir.cfg a.profile.feat env L top fast F (finalizeX64CodeBuf cb offs tid).1 (x64RemapOff cb offs s.cb.bytes.size)
      blk.blockMaxCu.toNat blk.startPc.toNat st ms.1) :
    ∃ (j : Nat) (st' : PackedIrState) (mt : X64Arch.MachineState) (k : Nat), LPath ir sys j st st' ∧ StepN (a.oracleMachine H) k (ms, g) (mt, g) ∧
      ((j = blk.blockMaxCu.toNat ∧ ∃ tkn : Bool, Cursor ver ir.cfg a.profile.feat env L top fast F (finalizeX64CodeBuf cb offs tid).1
          (if (tkn != inv) then x64RemapOff cb offs offs[id.toNat]!.toNat
           else x64RemapOff cb offs (emitIteration ir plan s blk t (some (id, inv))).cb.bytes.size) 0
          (if tkn then t.target else blk.endPc.toNat) st' mt.1) ∨
        LoopOp (ir.getSlot st'.vm.pc) ∧ st'.coldMidBlock = false ∧ RunHalt a H ir.cfg L top S1 cb offs tid ir st' mt g) := by
  obtain ⟨hT1, hT2, hT3⟩ := hch.tail_end
  obtain ⟨w1, w2, w3⟩ := chain_walk hch
  have hle := hch.le_tail
  have hlt : t.pc < blk.endPc.toNat := by have := (ir.getSlot t.pc).slotStride_pos; omega
  have hmem : ∀ op : IrOpView, supported false op = true → supported true op = true := fun op h => by
    cases op <;> first | rfl | exact h
  -- the body's slots
  obtain ⟨len, R, -⟩ := run_of_covered (G := BodyFrag fast F) (ir := ir) (env := ⟨plan, t.pc, blk.blockMaxCu.toNat, false, false, false, #[]⟩)
    (by show t.pc ≤ _; omega) (fun _ _ h => h.1.meta) _ blk.startPc.toNat 0 (Nat.le_refl _) w1
    (fun q h1 h2 => ⟨hsl q h1 (by have h2 : q < t.pc := h2; omega), hmem _ (w3 q h1 h2)⟩)
  have S := slots_of_run (env := ⟨plan, t.pc, blk.blockMaxCu.toNat, false, false, false, #[]⟩) (bodyFrag_emitted rfl) R (Nat.le_refl _)
    (t.pc - blk.startPc.toNat + 1) s (Nat.lt_succ_self _)
  have eI : emitIteration ir plan s blk t (some (id, inv)) = emitX64Op ir plan (goE ir ⟨plan, t.pc, blk.blockMaxCu.toNat, false, false, false, #[]⟩
      blk.startPc.toNat 0 (t.pc - blk.startPc.toNat + 1) s.toEmitTasks s.cb) t.pc (ir.getSlot t.pc) blk.blockMaxCu.toNat
      (blk.blockMaxCu.toNat - (ir.getSlot t.pc).maxCu) false false false (some (id, inv)) := rfl
  rw [eI] at h1 ⊢
  generalize goE ir ⟨plan, t.pc, blk.blockMaxCu.toNat, false, false, false, #[]⟩ blk.startPc.toNat 0 (t.pc - blk.startPc.toNat + 1)
    s.toEmitTasks s.cb = e at S h1 ⊢
  have we := S.walk B
  have hm := (hsl t.pc w1 hlt).meta
  have em : opCuMax (ir.getSlot t.pc) = (ir.getSlot t.pc).maxCu := rfl
  obtain ⟨j, st1, m1, k1, p1, p2, p3⟩ := copy_body (g := g) (cuE := 0 + blockCuSum ir blk.startPc.toNat t.pc) X I P S (by omega) h0
    ((inferInstance : Walk B e _).trans h1) st ms C
  rcases p3 with ⟨e1, C1⟩ | hh
  · have hB : BlockOp fast F #[] t.pc (ir.getSlot t.pc) := by
      rcases hsl t.pc w1 hlt with h | ⟨c, h⟩
      · exact h
      · rw [h] at hT2; cases hT2
    rw [show blk.blockMaxCu.toNat - (0 + blockCuSum ir blk.startPc.toNat t.pc) = opCuMax (ir.getSlot t.pc) by omega] at C1
    have hf := C1.fund
    have hpc1 : st1.vm.pc = t.pc := C1.pc
    obtain ⟨tkn, st2, m2, k2, q1, q2, C2⟩ := latch_run (g := g) X I P hB hT2 (by omega) (by omega) (h0.trans we) h1 hid hv hin C1
    have hop : LoopOp (ir.getSlot st1.vm.pc) := .inr ⟨t.pc, _, by rw [hpc1]; exact hT2⟩
    obtain ⟨-, d2⟩ := took_debit hop (by rw [hpc1]; omega) C1.cold (fun _ _ h => dest_any h _) (by rw [hpc1]; exact hf) q1
    have hcu : ¬ st1.vm.cu ≤ 0 := by rw [Int64.le_iff_toInt_le]; show ¬ st1.vm.cu.toInt ≤ 0; omega
    refine ⟨_, st2, m2, _, p1.trans (.step hcu (by rw [hpc1]; omega) C1.cold hop q1 d2 (by omega) (.refl _)), p2.trans q2, .inl ⟨by omega, tkn, ?_⟩⟩
    rw [← hT1, hm.1]; exact C2
  · exact ⟨j, st1, m1, k1, p1, p2, .inr hh⟩

end Run

#trjitt_verify_axioms chain_walk
#trjitt_verify_axioms chain_ops
#trjitt_verify_axioms copy_body
#trjitt_verify_axioms latch_run
#trjitt_verify_axioms iter_run

end Trjitt.Backend.X64BlockRun
