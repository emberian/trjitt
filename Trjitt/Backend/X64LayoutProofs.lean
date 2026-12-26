import Trjitt.Backend.X64BranchSites
import Trjitt.Backend.X64MeterSim

/-!
# Layout of slices and ordinary blocks, from the x86-64 driver

`emitX64SliceBody` is unfolded one slot at a time (`go_succ`): each iteration is the
single-slot emission `sliceOp` followed by the rest of the loop. For a fragment whose slots
extend a well-formed cursor (`FragGrows`), a run of slots (`Run`) emitted by the loop carries
the `Laid` chain `sim_run` and `trace_run` consume, with `CodeBufFixupsWf` at every cursor
(`laid_run`).

`emitX64Block_ordinary` and `emitOrdinaryBlock_empty` reduce `emitX64Block` on a block with no
incoming vector state and no explicit slices to the header mark, what the meter has at its head
(`Meter.emit`), and one slice body. `block_layout` places the header, the meter head, the body
and the final `ja` of such a block in every buffer extending the block's emission, and
`block_trace` is the simulation of a funded entry into it: from the block-entry boundary at the
header (`-m.phi`) the host runs the meter head, the body and the jump, and the guest takes
exactly the block's steps, exiting with debit `m.paid - (len + 1)`.
-/

namespace Trjitt.Backend.X64LayoutProofs

open ZellicX86
open Trjitt.Sbpf
open Trjitt.Ir
open Trjitt.Tactics
open Trjitt.Tactics.ZellicX86Sim
open Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Encoder
open Trjitt.Emit.X64Step
open Trjitt.Emit.X64Stepper
open Trjitt.Backend
open Trjitt.Backend.X64IsaLemmas
open Trjitt.Backend.X64CodeBuf
open Trjitt.Backend.X64EmitOps
open Trjitt.Backend.X64Emit
open Trjitt.Backend.X64Proofs
open Trjitt.Backend.TargetCfgSim
open Trjitt.Backend.CodeSep
open Trjitt.Backend.X64Rel
open Trjitt.Backend.CfgTraceSim
open Trjitt.Backend.X64SliceSim
open Trjitt.Backend.X64BranchSites
open Trjitt.Backend.X64MeterSim
open Trjitt.Backend.Arm64SliceSim (ContPath)

/-! ## The slice loop, one slot at a time -/

/-- `emitX64SliceBody`'s loop at the parameters of `env`. -/
abbrev goE (ir : PackedIrProg) (env : SliceEnv) (pc cu fuel : Nat) (tk : EmitTasks)
    (b : CodeBuf) : EmitState :=
  emitX64SliceBody.go ir env.plan env.endPc env.paid env.win0Spilled env.win1Spilled
    env.forceSlowWin env.xmm env.memStart pc cu fuel tk b

theorem emitX64SliceBody_eq (ir : PackedIrProg) (plan : MachPlan) (st : EmitState)
    (sPc ePc : Nat) (paid : Int) (cuStart : Nat) (w0 w1 slow : Bool) (xmm : X64Xmm.Plan) (memStart : Option Nat) :
    emitX64SliceBody ir plan st sPc ePc paid cuStart w0 w1 slow xmm memStart =
      goE ir ⟨plan, ePc, paid, w0, w1, slow, xmm, memStart⟩ sPc cuStart (ePc - sPc + 1) st.toEmitTasks
        st.cb := rfl

/-- **One iteration of the slice loop.** Below the slice end, the loop emits the slot at `pc`
    exactly as `sliceOp` does and continues from the cursor and tasks `sliceOp` returns. -/
theorem go_succ (ir : PackedIrProg) (env : SliceEnv) (pc cu fuel : Nat) (tk : EmitTasks)
    (b : CodeBuf) (hlt : pc < env.endPc) :
    goE ir env pc cu (fuel + 1) tk b =
      goE ir env (pc + opSlotAdvance (ir.getSlot pc)) (cu + opCuMax (ir.getSlot pc)) fuel
        (sliceOp ir env pc cu tk b).toEmitTasks (sliceOp ir env pc cu tk b).cb := by
  simp only [goE, sliceOp, emitX64SliceBody.go, ge_iff_le, Nat.not_le.mpr hlt, ↓reduceIte]
  generalize ir.getSlot pc = op
  cases op with
  | fastFrameStoreReg w src off =>
    cases w <;> repeat' (first | (with_reducible rfl) | split | rfl)
  | fastFrameLoad w dst off =>
    cases w <;> repeat' (first | (with_reducible rfl) | split | rfl)
  | _ => repeat' (first | (with_reducible rfl) | split | rfl)

/-- At or past the slice end the loop emits nothing. -/
theorem go_done (ir : PackedIrProg) (env : SliceEnv) (pc cu fuel : Nat) (tk : EmitTasks)
    (b : CodeBuf) (hge : env.endPc ≤ pc) : goE ir env pc cu fuel tk b = ⟨tk, b⟩ := by
  cases fuel with
  | zero => simp only [goE, emitX64SliceBody.go]
  | succ f => simp only [goE, emitX64SliceBody.go, ge_iff_le, hge, ↓reduceIte]

/-- With one unit of fuel the loop is `sliceOp`. -/
theorem sliceOp_eq_go (ir : PackedIrProg) (env : SliceEnv) (pc cu : Nat) (tk : EmitTasks)
    (b : CodeBuf) : sliceOp ir env pc cu tk b = goE ir env pc cu 1 tk b := rfl

/-- The last slot of a slice: the loop returns what `sliceOp` returns for it. -/
theorem go_last (ir : PackedIrProg) (env : SliceEnv) (pc cu fuel : Nat) (tk : EmitTasks)
    (b : CodeBuf) (hlt : pc < env.endPc)
    (hend : env.endPc ≤ pc + opSlotAdvance (ir.getSlot pc)) :
    goE ir env pc cu (fuel + 1) tk b = sliceOp ir env pc cu tk b := by
  rw [go_succ ir env pc cu fuel tk b hlt, go_done ir env _ _ _ _ _ hend]

/-! ## Fragments that extend the cursor -/

/-- Every slot of the fragment is emitted by appending to the cursor, and, when the result
    stays below 4 GiB (a fixup stores its patch offset in 32 bits), by extending a well-formed
    cursor to a well-formed one. -/
def FragGrows (frag : Frag) : Prop :=
  ∀ (ir : PackedIrProg) (env : SliceEnv) (pc cu : Nat) (tk : EmitTasks) (b : CodeBuf),
    frag ir env pc (ir.getSlot pc) → pc < env.endPc →
    b.bytes.size ≤ (sliceOp ir env pc cu tk b).cb.bytes.size ∧
    ((sliceOp ir env pc cu tk b).cb.bytes.size < 2 ^ 32 → CodeBufFixupsWf b →
      X64Ext b (sliceOp ir env pc cu tk b).cb ∧
      CodeBufFixupsWf (sliceOp ir env pc cu tk b).cb)

/-- Every slot of the fragment leaves the emitter's target table and task queues alone. -/
def FragQuiet (frag : Frag) : Prop :=
  ∀ (ir : PackedIrProg) (env : SliceEnv) (pc cu : Nat) (tk : EmitTasks) (b : CodeBuf),
    frag ir env pc (ir.getSlot pc) → pc < env.endPc →
    (sliceOp ir env pc cu tk b).toEmitTasks = tk

/-- Every slot of the fragment is charged one unit by the emitter's running count. -/
def FragUnit (frag : Frag) : Prop :=
  ∀ (ir : PackedIrProg) (env : SliceEnv) (pc : Nat), frag ir env pc (ir.getSlot pc) →
    opCuMax (ir.getSlot pc) = 1

theorem FragGrows.mono {f g : Frag} (h : FragGrows f)
    (hfg : ∀ ir env pc op, g ir env pc op → f ir env pc op) : FragGrows g :=
  fun ir env pc cu tk b hg => h ir env pc cu tk b (hfg _ _ _ _ hg)

theorem FragQuiet.mono {f g : Frag} (h : FragQuiet f)
    (hfg : ∀ ir env pc op, g ir env pc op → f ir env pc op) : FragQuiet g :=
  fun ir env pc cu tk b hg => h ir env pc cu tk b (hfg _ _ _ _ hg)

theorem FragUnit.mono {f g : Frag} (h : FragUnit f)
    (hfg : ∀ ir env pc op, g ir env pc op → f ir env pc op) : FragUnit g :=
  fun ir env pc hg => h ir env pc (hfg _ _ _ _ hg)

theorem FragGrows.union {f g : Frag} (hf : FragGrows f) (hg : FragGrows g) :
    FragGrows (fun ir env pc op => f ir env pc op ∨ g ir env pc op) :=
  fun ir env pc cu tk b h => h.elim (hf ir env pc cu tk b) (hg ir env pc cu tk b)

syntax "x64_pfx" : tactic
macro_rules
  | `(tactic| x64_pfx) => `(tactic| first
      | exact CodeBuf.IsPrefix.refl _
      | (simp only [emitAlu32rr_bytes, emitMov32ri_bytes, emitMov64ri32_bytes, emitMov64ri_bytes,
          emitAlu64rr_bytes, emitAlu64ri32_bytes, emitTest64rr_bytes, emitMov64rr_bytes,
          emitMov32rr_bytes, emitNeg64_bytes, emitShift64cl_bytes, emitImul64Wide_bytes,
          emitMul64_bytes, emitImul64rr_bytes, emitImul64rri32_bytes, emitRor16imm_bytes,
          emitBswap32_bytes, emitBswap64_bytes, emitMovzx16_64_bytes]
         repeat (first
           | exact CodeBuf.isPrefix_pushBytes _ _
           | refine CodeBuf.IsPrefix.trans ?_ (CodeBuf.isPrefix_pushBytes _ _))
         done)
      | (split <;> x64_pfx))

theorem pfx_sext32 (b : CodeBuf) (r : X64Reg) (imm : Int32) :
    CodeBuf.IsPrefix b.bytes (emitSext32Compact b r imm).bytes := by
  unfold emitSext32Compact
  x64_pfx

theorem pfx_lddw (b : CodeBuf) (dst : Sbpf.Reg) (imm : UInt64) :
    CodeBuf.IsPrefix b.bytes (emitX64Lddw b dst imm).bytes := by
  unfold emitX64Lddw
  split
  · exact isPrefix_emitImm64Compact _ _ _
  · exact CodeBuf.IsPrefix.refl _

theorem pfx_endian (b : CodeBuf) (k : EndianKind) (dst : Sbpf.Reg) :
    CodeBuf.IsPrefix b.bytes (emitX64Endian b k dst).bytes := by
  unfold emitX64Endian
  split
  · exact CodeBuf.IsPrefix.refl _
  · cases k <;> x64_pfx

theorem pfx_alu64RegPure (b : CodeBuf) (op : AluOp) (dst src : X64Reg) :
    CodeBuf.IsPrefix b.bytes (emitX64Alu64RegPure b op dst src).1.bytes := by
  cases op <;> (unfold emitX64Alu64RegPure; x64_pfx)

theorem pfx_alu64ri32 (b : CodeBuf) (op : X64AluOp) (dst : X64Reg) (imm : Int32) :
    CodeBuf.IsPrefix b.bytes (emitAlu64ri32 b op dst imm).bytes := by
  x64_pfx

theorem pfx_test64rr (b : CodeBuf) (x y : X64Reg) :
    CodeBuf.IsPrefix b.bytes (emitTest64rr b x y).bytes := by
  x64_pfx

theorem pure_test64rr (b : CodeBuf) (x y : X64Reg) :
    (emitTest64rr b x y).fixups = b.fixups ∧ b.bytes.size ≤ (emitTest64rr b x y).bytes.size :=
  ⟨rfl, (pfx_test64rr b x y).1⟩

theorem pfx_imul64rri32 (b : CodeBuf) (dst src : X64Reg) (imm : Int32) :
    CodeBuf.IsPrefix b.bytes (emitImul64rri32 b dst src imm).bytes := by
  x64_pfx

/-- A covered slot appends bytes, records no fixup and leaves the tasks alone. -/
theorem covered_pure {ir : PackedIrProg} {env : SliceEnv} {pc cu : Nat} {tk : EmitTasks}
    {b : CodeBuf} (hend : pc < env.endPc) (hc : Covered ir env (ir.getSlot pc)) :
    (sliceOp ir env pc cu tk b).toEmitTasks = tk ∧
    (sliceOp ir env pc cu tk b).cb.fixups = b.fixups ∧
    CodeBuf.IsPrefix b.bytes (sliceOp ir env pc cu tk b).cb.bytes := by
  generalize hop : ir.getSlot pc = op at hc
  cases hc with
  | lddw d imm =>
    rw [sliceOp_lddw hend hop]
    exact ⟨rfl, (pure_lddw _ _ _).1, pfx_lddw _ _ _⟩
  | endian k d =>
    rw [sliceOp_endian hend hop]
    exact ⟨rfl, (pure_endian _ _ _).1, pfx_endian _ _ _⟩
  | alu64Reg aop d s hpure hnr =>
    rw [sliceOp_alu64Reg hend (pure_noTrap hpure) hop,
      alu64RegToBuf_pure b aop hpure d s env.win0Spilled env.win1Spilled hnr]
    exact ⟨rfl, (pure_alu64RegPure _ _ _ _).1, pfx_alu64RegPure _ _ _ _⟩
  | alu64ImmRi aop xop f d imm hform hswap =>
    rw [sliceOp_alu64Imm hend (riForm_noTrap hform) hop,
      alu64ImmToBuf_ri ir.version b hform hswap d imm]
    split
    · exact ⟨rfl, rfl, CodeBuf.IsPrefix.refl _⟩
    · exact ⟨rfl, (pure_alu64ri32 _ _ _ _).1, pfx_alu64ri32 _ _ _ _⟩
  | mov64Imm d imm =>
    rw [sliceOp_alu64Imm (aop := .mov) hend trivial hop, alu64ImmToBuf_mov]
    exact ⟨rfl, (pure_sext32 _ _ _).1, pfx_sext32 _ _ _⟩
  | mul64Imm d imm =>
    rw [sliceOp_alu64Imm (aop := .mul) hend trivial hop, alu64ImmToBuf_mul]
    exact ⟨rfl, (pure_imul64rri32 _ _ _ _).1, pfx_imul64rri32 _ _ _ _⟩

theorem fragGrows_covered : FragGrows covered := by
  intro ir env pc cu tk b hc hend
  obtain ⟨_, hfix, hpre⟩ := covered_pure (cu := cu) (tk := tk) (b := b) hend hc
  exact ⟨hpre.1, fun _ hw => ⟨X64Ext.of_pure hpre hfix, hw.of_appendBytes hfix hpre.1⟩⟩

theorem fragQuiet_covered : FragQuiet covered :=
  fun _ _ _ _ _ _ hc hend => (covered_pure hend hc).1

theorem fragUnit_covered : FragUnit covered := by
  intro ir env pc hc
  generalize ir.getSlot pc = op at hc
  cases hc <;> rfl

/-- The fragment of unconditional jumps. -/
def jaFrag : Frag := fun _ _ _ op => ∃ off, op = .ja off

/-- A `ja` slot extends the cursor via `emitLocalBranch`, which may pin earlier fixups. -/
theorem fragGrows_ja : FragGrows jaFrag := by
  intro ir env pc cu tk b hc hend
  obtain ⟨off, hop⟩ := hc
  rw [sliceOp_ja_bound hend hop]
  dsimp only
  generalize resolveJumpTarget tk.targets (jumpTargetPc pc off) = tid
  generalize boundOffset ⟨tk, b⟩ tid = target
  have hsz2 : b.bytes.size + 2 ≤ (emitLocalBranch b none tid target).bytes.size := by
    rw [emitLocalBranch_none]
    split
    · rw [emitBackEdge_size]; exact Nat.le_refl _
    · rw [emitJmpRelaxFixup_size]; omega
  exact ⟨by omega, fun h32 hw =>
    ⟨ext_emitLocalBranch b none tid target (by omega), wf_emitLocalBranch hw none tid target (by omega)⟩⟩

theorem fragQuiet_ja : FragQuiet jaFrag := by
  intro ir env pc cu tk b hc hend
  obtain ⟨off, hop⟩ := hc
  rw [sliceOp_ja_bound hend hop]

/-! ## A run of slots and its layout -/

/-- `len` slots of the fragment from `pc`, with the emitter's running unit count going from
    `cu` to `cuEnd` and the slot cursor ending at `pcEnd`. Each slot is below the slice end and
    inside the program. -/
inductive Run (frag : Frag) (ir : PackedIrProg) (env : SliceEnv) :
    Nat → Nat → Nat → Nat → Nat → Prop where
  | nil (pc cu : Nat) : Run frag ir env pc cu pc cu 0
  | cons {pc cu pcEnd cuEnd len : Nat} :
      pc < env.endPc → pc < ir.numSlots → frag ir env pc (ir.getSlot pc) →
      Run frag ir env (pc + (ir.getSlot pc).slotSpan) (cu + opCuMax (ir.getSlot pc))
        pcEnd cuEnd len →
      Run frag ir env pc cu pcEnd cuEnd (len + 1)

theorem Run.mono {f g : Frag} (hfg : ∀ ir env pc op, f ir env pc op → g ir env pc op)
    {ir : PackedIrProg} {env : SliceEnv} {pc cu pcEnd cuEnd len : Nat}
    (h : Run f ir env pc cu pcEnd cuEnd len) : Run g ir env pc cu pcEnd cuEnd len := by
  induction h with
  | nil pc cu => exact .nil pc cu
  | cons hlt hnum hfrag _ ih => exact .cons hlt hnum (hfg _ _ _ _ hfrag) ih

theorem slotSpan_pos (op : IrOpView) : 0 < op.slotSpan := by
  cases op with
  | macroOp _ sp _ _ _ _ _ _ _ _ =>
    simp only [IrOpView.slotSpan]
    by_cases h0 : (sp == 0) = true
    · simp only [h0, ↓reduceIte]; omega
    · simp only [h0, Bool.false_eq_true, ↓reduceIte]
      have hne : sp ≠ 0 := fun h => h0 (beq_iff_eq.mpr h)
      have hnt : sp.toNat ≠ 0 := fun h => hne (UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h))
      omega
  | _ => simp [IrOpView.slotSpan]

/-- A run advances the slot cursor by at least its length. -/
theorem Run.len_le {frag : Frag} {ir : PackedIrProg} {env : SliceEnv}
    {pc cu pcEnd cuEnd len : Nat} (h : Run frag ir env pc cu pcEnd cuEnd len) :
    pc + len ≤ pcEnd := by
  induction h with
  | nil pc cu => exact Nat.le_refl _
  | @cons pc cu pcEnd cuEnd len _ _ _ _ ih =>
    have := slotSpan_pos (ir.getSlot pc)
    omega

/-- In a fragment of one-unit slots the running count advances by the length. -/
theorem Run.cu_eq {frag : Frag} (hu : FragUnit frag) {ir : PackedIrProg} {env : SliceEnv}
    {pc cu pcEnd cuEnd len : Nat} (h : Run frag ir env pc cu pcEnd cuEnd len) :
    cuEnd = cu + len := by
  induction h with
  | nil pc cu => rfl
  | @cons pc cu pcEnd cuEnd len _ _ hfrag _ ih =>
    rw [ih, hu ir env pc hfrag]
    omega

/-- **Layout of a run.** The loop given `len` more units of fuel than `fuel` emits the run
    and continues with `fuel` from the state the loop reaches with exactly `len` units. The
    cursor only grows; and when it stays below 4 GiB and started well formed, it extends the
    start, is well formed, and every buffer extending it carries the `Laid` chain of the run. -/
theorem laid_run {frag : Frag} (hg : FragGrows frag) {ir : PackedIrProg} {env : SliceEnv}
    {pc cu pcEnd cuEnd len : Nat} (hr : Run frag ir env pc cu pcEnd cuEnd len) :
    ∀ (fuel : Nat) (tk : EmitTasks) (b : CodeBuf),
      goE ir env pc cu (fuel + len) tk b =
        goE ir env pcEnd cuEnd fuel (goE ir env pc cu len tk b).toEmitTasks
          (goE ir env pc cu len tk b).cb ∧
      b.bytes.size ≤ (goE ir env pc cu len tk b).cb.bytes.size ∧
      ((goE ir env pc cu len tk b).cb.bytes.size < 2 ^ 32 → CodeBufFixupsWf b →
        X64Ext b (goE ir env pc cu len tk b).cb ∧
        CodeBufFixupsWf (goE ir env pc cu len tk b).cb ∧
        ∀ cb, X64Ext (goE ir env pc cu len tk b).cb cb →
          Laid frag ir env cb pc b.bytes.size pcEnd
            (goE ir env pc cu len tk b).cb.bytes.size len) := by
  induction hr with
  | nil pc cu =>
    intro fuel tk b
    exact ⟨rfl, Nat.le_refl _, fun _ hw => ⟨X64Ext.refl b, hw, fun cb _ => .nil _ _⟩⟩
  | @cons pc cu pcEnd cuEnd len hlt hnum hfrag _ ih =>
    intro fuel tk b
    obtain ⟨hsz1, hcond1⟩ := hg ir env pc cu tk b hfrag hlt
    have hP : goE ir env pc cu (len + 1) tk b =
        goE ir env (pc + (ir.getSlot pc).slotSpan) (cu + opCuMax (ir.getSlot pc)) len
          (sliceOp ir env pc cu tk b).toEmitTasks (sliceOp ir env pc cu tk b).cb := by
      rw [go_succ ir env pc cu len tk b hlt, opSlotAdvance_eq_slotSpan]
    obtain ⟨heq, hsz, hcond⟩ :=
      ih fuel (sliceOp ir env pc cu tk b).toEmitTasks (sliceOp ir env pc cu tk b).cb
    rw [hP]
    refine ⟨?_, by omega, fun h32 hw => ?_⟩
    · rw [show fuel + (len + 1) = (fuel + len) + 1 from by omega,
        go_succ ir env pc cu (fuel + len) tk b hlt, opSlotAdvance_eq_slotSpan]
      exact heq
    · obtain ⟨hext1, hw1⟩ := hcond1 (by omega) hw
      obtain ⟨hext, hw', hlaid⟩ := hcond h32 hw1
      exact ⟨hext1.trans hext, hw',
        fun cb hcb => .cons hfrag hnum hlt hw (hext.trans hcb) (hlaid cb hcb)⟩

/-- In a quiet fragment the run leaves the tasks alone. -/
theorem run_quiet {frag : Frag} (hq : FragQuiet frag) {ir : PackedIrProg} {env : SliceEnv}
    {pc cu pcEnd cuEnd len : Nat} (hr : Run frag ir env pc cu pcEnd cuEnd len) :
    ∀ (tk : EmitTasks) (b : CodeBuf), (goE ir env pc cu len tk b).toEmitTasks = tk := by
  induction hr with
  | nil pc cu => intro tk b; rfl
  | @cons pc cu pcEnd cuEnd len hlt hnum hfrag _ ih =>
    intro tk b
    rw [go_succ ir env pc cu len tk b hlt, opSlotAdvance_eq_slotSpan, ih,
      hq ir env pc cu tk b hfrag hlt]

/-! ## The emitter state around a block header -/

theorem markTargetHere_cb (st : EmitState) (tid : UInt32) : (st.markTargetHere tid).cb = st.cb := by
  cases st with
  | mk tasks cb =>
    cases tasks
    simp only [EmitState.markTargetHere, EmitState.setTargetOff]
    split <;> rfl

theorem markTargetHere_targets (st : EmitState) (tid : UInt32) :
    (st.markTargetHere tid).targets = st.targets := by
  cases st with
  | mk tasks cb =>
    cases tasks
    simp only [EmitState.markTargetHere, EmitState.setTargetOff]
    split <;> rfl

theorem withCb_cb (st : EmitState) (f : CodeBuf → CodeBuf) : (st.withCb f).cb = f st.cb := by
  cases st; rfl

theorem withCb_tasks (st : EmitState) (f : CodeBuf → CodeBuf) :
    (st.withCb f).toEmitTasks = st.toEmitTasks := by
  cases st; rfl

theorem withTargets_cb (st : EmitState) (f : CodeBuf → FixedTargets → CodeBuf) :
    (st.withTargets f).cb = f st.cb st.targets := by
  cases st; rfl

theorem withTargets_tasks (st : EmitState) (f : CodeBuf → FixedTargets → CodeBuf) :
    (st.withTargets f).toEmitTasks = st.toEmitTasks := by
  cases st; rfl

theorem alloc_cb (st : EmitState) : st.allocTarget.1.cb = st.cb := by
  cases st with
  | mk tasks cb =>
    cases tasks; rfl

theorem allocTarget_targets (st : EmitState) : st.allocTarget.1.targets = st.targets := by
  cases st with
  | mk tasks cb =>
    cases tasks; rfl

theorem pushDeopt_cb (st : EmitState) (t : ColdDeoptTask) :
    (st.pushColdDeopt t).cb = st.cb := by
  cases st with
  | mk tasks cb =>
    cases tasks; rfl

theorem pushColdDeopt_targets (st : EmitState) (t : ColdDeoptTask) :
    (st.pushColdDeopt t).targets = st.targets := by
  cases st with
  | mk tasks cb =>
    cases tasks; rfl

theorem markPc_bytes (b : CodeBuf) (pc : Nat) : (b.markPc pc).bytes = b.bytes := by
  cases b; rfl

theorem markPc_fixups (b : CodeBuf) (pc : Nat) : (b.markPc pc).fixups = b.fixups := by
  cases b; rfl

/-- The header mark binds the block's start pc to the cursor's end, when the id has a slot in
    the target table and the cursor is below 4 GiB. -/
theorem boundOffset_markTargetHere (st : EmitState) (tid : UInt32)
    (hidx : targetIndex st.targets tid.toNat < st.targetOffs.size)
    (hsize : st.cb.bytes.size < 2 ^ 32) :
    (boundOffset (st.markTargetHere tid) tid).toNat = st.cb.bytes.size := by
  cases st with
  | mk tasks cb =>
    cases tasks with
    | mk targets targetOffs faultDescs faultStubs exitStubs coldDeopts sharedStubs coldRawPool
        hasWinExtLoad hasWinExtStore =>
      have hm : EmitState.markTargetHere ⟨⟨targets, targetOffs, faultDescs, faultStubs, exitStubs,
          coldDeopts, sharedStubs, coldRawPool, hasWinExtLoad, hasWinExtStore⟩, cb⟩ tid =
          ⟨⟨targets, targetOffs.set! (targetIndex targets tid.toNat) cb.bytes.size.toUInt32,
            faultDescs, faultStubs, exitStubs, coldDeopts, sharedStubs, coldRawPool, hasWinExtLoad,
            hasWinExtStore⟩, cb⟩ := by
        simp only [EmitState.markTargetHere, EmitState.setTargetOff]
        exact ite_eq_left hidx
      rw [hm]
      have hidx' : targetIndex targets tid.toNat <
          (targetOffs.set! (targetIndex targets tid.toNat) cb.bytes.size.toUInt32).size := by
        rw [Array.set!_eq_setIfInBounds, Array.size_setIfInBounds]
        exact hidx
      have hget : (targetOffs.set! (targetIndex targets tid.toNat) cb.bytes.size.toUInt32)[
          targetIndex targets tid.toNat]'hidx' = cb.bytes.size.toUInt32 := by
        simp [Array.set!_eq_setIfInBounds]
      simp only [boundOffset, hidx', ↓reduceDIte, hget]
      exact toUInt32_toNat_of_lt hsize

/-! ## `Meter.emit` layout properties -/

theorem meter_emit_targets (st : EmitState) (m : Meter.At) :
    (Meter.emit st m).targets = st.targets := by
  unfold Meter.emit
  dsimp only
  have h1 : (if m.charge == 0 then st else st.withCb fun b => emitAlu64ri32 b .sub x64Cu (Int32.ofInt m.charge)).targets = st.targets := by
    split <;> simp [withCb_tasks]
  generalize hs1 : (if m.charge == 0 then st else st.withCb fun b => emitAlu64ri32 b .sub x64Cu (Int32.ofInt m.charge)) = s1 at h1 ⊢
  by_cases ht : (!m.test) = true
  · simp only [ht, ↓reduceIte, h1]
  · simp only [ht, Bool.false_eq_true, ↓reduceIte]
    have h2 : (if m.charge == 0 then s1.withCb fun b => emitTest64rr b x64Cu x64Cu else s1).targets = st.targets := by
      split <;> simp [withCb_tasks, h1]
    generalize hs2 : (if m.charge == 0 then s1.withCb fun b => emitTest64rr b x64Cu x64Cu else s1) = s2 at h2 ⊢
    by_cases hle : m.paid ≤ (m.sure : Int)
    · simp only [hle, ↓reduceIte, withTargets_tasks, h2]
    · simp only [hle, ↓reduceIte, pushColdDeopt_targets, markTargetHere_targets, withCb_tasks,
        allocTarget_targets, h2]

theorem meter_emit_tasks_noLook (st : EmitState) (m : Meter.At)
    (h : m.test = false ∨ m.paid ≤ (m.sure : Int)) :
    (Meter.emit st m).toEmitTasks = st.toEmitTasks := by
  unfold Meter.emit
  dsimp only
  have h1 : (if m.charge == 0 then st else st.withCb fun b => emitAlu64ri32 b .sub x64Cu (Int32.ofInt m.charge)).toEmitTasks = st.toEmitTasks := by
    split <;> simp [withCb_tasks]
  generalize hs1 : (if m.charge == 0 then st else st.withCb fun b => emitAlu64ri32 b .sub x64Cu (Int32.ofInt m.charge)) = s1 at h1 ⊢
  rcases h with ht | hle
  · simp [ht, h1]
  · by_cases ht : (!m.test) = true
    · simp only [ht, ↓reduceIte, h1]
    · simp only [ht, Bool.false_eq_true, ↓reduceIte, hle, withTargets_tasks]
      split <;> simp [withCb_tasks, h1]

theorem meter_emit_layout (st : EmitState) (m : Meter.At) :
    st.cb.bytes.size ≤ (Meter.emit st m).cb.bytes.size ∧
    ((Meter.emit st m).cb.bytes.size < 2 ^ 32 → CodeBufFixupsWf st.cb →
      X64Ext st.cb (Meter.emit st m).cb ∧ CodeBufFixupsWf (Meter.emit st m).cb) := by
  unfold Meter.emit
  dsimp only
  have h1 : st.cb.bytes.size ≤ (if m.charge == 0 then st else st.withCb fun b => emitAlu64ri32 b .sub x64Cu (Int32.ofInt m.charge)).cb.bytes.size ∧
      ∀ (_ : (if m.charge == 0 then st else st.withCb fun b => emitAlu64ri32 b .sub x64Cu (Int32.ofInt m.charge)).cb.bytes.size < 2 ^ 32),
      CodeBufFixupsWf st.cb →
      X64Ext st.cb (if m.charge == 0 then st else st.withCb fun b => emitAlu64ri32 b .sub x64Cu (Int32.ofInt m.charge)).cb ∧
      CodeBufFixupsWf (if m.charge == 0 then st else st.withCb fun b => emitAlu64ri32 b .sub x64Cu (Int32.ofInt m.charge)).cb := by
    split
    · exact ⟨Nat.le_refl _, fun _ hw => ⟨X64Ext.refl _, hw⟩⟩
    · rw [withCb_cb]
      have hp := pure_alu64ri32 st.cb .sub x64Cu (Int32.ofInt m.charge)
      exact ⟨hp.2, fun _ hw => ⟨X64Ext.of_pure (pfx_alu64ri32 _ _ _ _) hp.1, hw.of_appendBytes hp.1 hp.2⟩⟩
  generalize hs1 : (if m.charge == 0 then st else st.withCb fun b => emitAlu64ri32 b .sub x64Cu (Int32.ofInt m.charge)) = s1 at h1 ⊢
  by_cases ht : (!m.test) = true
  · simp only [ht, ↓reduceIte]; exact h1
  · simp only [ht, Bool.false_eq_true, ↓reduceIte]
    have h2 : s1.cb.bytes.size ≤ (if m.charge == 0 then s1.withCb fun b => emitTest64rr b x64Cu x64Cu else s1).cb.bytes.size ∧
        (CodeBufFixupsWf s1.cb →
          X64Ext s1.cb (if m.charge == 0 then s1.withCb fun b => emitTest64rr b x64Cu x64Cu else s1).cb ∧
          CodeBufFixupsWf (if m.charge == 0 then s1.withCb fun b => emitTest64rr b x64Cu x64Cu else s1).cb) := by
      split
      · rw [withCb_cb]
        have hp := pure_test64rr s1.cb x64Cu x64Cu
        exact ⟨hp.2, fun hw => ⟨X64Ext.of_pure (pfx_test64rr _ _ _) hp.1, hw.of_appendBytes hp.1 hp.2⟩⟩
      · exact ⟨Nat.le_refl _, fun hw => ⟨X64Ext.refl _, hw⟩⟩
    generalize hs2 : (if m.charge == 0 then s1.withCb fun b => emitTest64rr b x64Cu x64Cu else s1) = s2 at h2 ⊢
    by_cases hle : m.paid ≤ (m.sure : Int)
    · simp only [hle, ↓reduceIte, withTargets_cb]
      have hsz := emitJccRelaxFixup_size s2.cb .l s2.targets.oocPureShared
      refine ⟨by omega, fun h32 hw => ?_⟩
      obtain ⟨e1, w1⟩ := h1.2 (by omega) hw
      obtain ⟨e2, w2⟩ := h2.2 w1
      exact ⟨(e1.trans e2).trans (X64Ext.emitJccRelaxFixup s2.cb .l _ (by omega)),
        wf_emitJccRelaxFixup w2 .l _ (by omega)⟩
    · simp only [hle, ↓reduceIte, pushDeopt_cb, markTargetHere_cb, withCb_cb, alloc_cb]
      have hsz := emitJccRelaxFixup_size s2.cb .l s2.allocTarget.2
      refine ⟨by omega, fun h32 hw => ?_⟩
      obtain ⟨e1, w1⟩ := h1.2 (by omega) hw
      obtain ⟨e2, w2⟩ := h2.2 w1
      exact ⟨(e1.trans e2).trans (X64Ext.emitJccRelaxFixup s2.cb .l _ (by omega)),
        wf_emitJccRelaxFixup w2 .l _ (by omega)⟩

/-! ## An ordinary block -/

/-- **`emitX64Block` on the ordinary path.** With no incoming vector state to clear and no
    direct-callee prologue, the block is the header mark, `emitOrdinaryBlock`, and a jump to
    the lexical successor unless the successor follows or the block ends in `ja` or `exit`. -/
theorem emitX64Block_ordinary (ir : PackedIrProg) (plan : MachPlan) (st : EmitState) (i : Nat)
    (blk : MachBlock) (next? : Option Nat) (m : Meter.At) (kind : SliceKind)
    (body : Option UInt32) (route : Option (UInt32 × Meter.At))
    (xmm : X64Xmm.Plan)
    (hin : (X64Xmm.hint xmm blk.startPc.toNat).incoming = 0) :
    emitX64Block ir plan st i blk next? m kind body route xmm =
      (if (next? == some blk.endPc.toNat || blockEndsUnconditional ir blk) = true then
        emitOrdinaryBlock ir plan
          ((st.markTargetHere blk.startPc).withCb fun b => b.markPc blk.startPc.toNat)
          blk m kind body route xmm
       else
        (emitOrdinaryBlock ir plan
          ((st.markTargetHere blk.startPc).withCb fun b => b.markPc blk.startPc.toNat)
          blk m kind body route xmm).withCb fun b =>
          emitLocalBranch b none
            (resolveJumpTarget (emitOrdinaryBlock ir plan
              ((st.markTargetHere blk.startPc).withCb fun b => b.markPc blk.startPc.toNat)
              blk m kind body route xmm).targets blk.endPc.toNat)
            (boundOffset (emitOrdinaryBlock ir plan
              ((st.markTargetHere blk.startPc).withCb fun b => b.markPc blk.startPc.toNat)
              blk m kind body route xmm)
              (resolveJumpTarget (emitOrdinaryBlock ir plan
                ((st.markTargetHere blk.startPc).withCb fun b => b.markPc blk.startPc.toNat)
                blk m kind body route xmm).targets blk.endPc.toNat))) := by
  simp only [emitX64Block, hin, beq_self_eq_true, ↓reduceIte]

/-- **`emitOrdinaryBlock` on a block with no explicit slices**: what the meter has at its head, then
    one slice body over the whole block. -/
theorem emitOrdinaryBlock_empty (ir : PackedIrProg) (plan : MachPlan) (st : EmitState)
    (blk : MachBlock) (m : Meter.At) (kind : SliceKind) (body : Option UInt32)
    (route : Option (UInt32 × Meter.At)) (xmm : X64Xmm.Plan)
    (hs : blk.slices.isEmpty = true) :
    emitOrdinaryBlock ir plan st blk m kind body route xmm =
      goE ir ⟨plan, blk.endPc.toNat, m.paid, false, false, false, xmm, some blk.startPc.toNat⟩
        blk.startPc.toNat 0 (blk.endPc.toNat - blk.startPc.toNat + 1) (Meter.emit st m).toEmitTasks
        (Meter.emit st m).cb := by
  unfold emitOrdinaryBlock
  simp only [hs, ↓reduceIte, emitX64SliceBody_eq]

/-- A `ja` slot ends its emission unit in every plan. -/
theorem endsUnit_ja {ir : PackedIrProg} (plan : MachPlan) {pc : Nat} {off : Int16}
    (hop : ir.getSlot pc = .ja off) : machPlanEndsUnit ir plan pc = true := by
  unfold machPlanEndsUnit
  split
  · rfl
  · simp [hop, isUnitTerminator]

/-! ## A block of fragment slots ending in `ja` -/

/-- The slice parameters of the single body of a block without explicit slices. -/
abbrev blockEnv (plan : MachPlan) (blk : MachBlock) (paid : Int) (xmm : X64Xmm.Plan) : SliceEnv :=
  ⟨plan, blk.endPc.toNat, paid, false, false, false, xmm, some blk.startPc.toNat⟩

/-- The emitter state after the header mark and the meter head of `blk`. -/
abbrev meterState (st : EmitState) (blk : MachBlock) (m : Meter.At) : EmitState :=
  Meter.emit ((st.markTargetHere blk.startPc).withCb fun b => b.markPc blk.startPc.toNat) m

/-- The emitter state in front of the block's final slot: the slice loop run for exactly the
    `len` slots before it, from the header mark and the meter head. -/
abbrev jaState (ir : PackedIrProg) (plan : MachPlan) (st : EmitState) (blk : MachBlock)
    (m : Meter.At) (xmm : X64Xmm.Plan) (len : Nat) : EmitState :=
  goE ir (blockEnv plan blk m.paid xmm) blk.startPc.toNat 0 len
    (meterState st blk m).toEmitTasks (meterState st blk m).cb

/-- **Layout of an ordinary block.** For a block with no explicit slices, no incoming vector
    state, and no callee prologue, whose slots are `len` slots of a cursor-extending fragment
    followed by a final `ja`: `emitX64Block` only appends to the cursor, and when its result
    stays below 4 GiB and the cursor was well formed, the result extends the cursor and is well
    formed, the header cursor and the cursor in front of the `ja` are well formed, the result
    extends the meter head and the `ja`'s emission, and every buffer extending the result
    carries the `Laid` chain of the body from the end of the meter head. -/
theorem block_layout {frag : Frag} (hg : FragGrows frag) (ir : PackedIrProg) (plan : MachPlan)
    (st : EmitState) (i : Nat) (blk : MachBlock) (next? : Option Nat) (m : Meter.At)
    (kind : SliceKind) (body : Option UInt32) (route : Option (UInt32 × Meter.At))
    (xmm : X64Xmm.Plan)
    {pcJ cuJ len : Nat} {off : Int16}
    (hin : (X64Xmm.hint xmm blk.startPc.toNat).incoming = 0)
    (hs : blk.slices.isEmpty = true)
    (hrun : Run frag ir (blockEnv plan blk m.paid xmm) blk.startPc.toNat 0 pcJ cuJ len)
    (hja : ir.getSlot pcJ = .ja off) (hpcJ : pcJ < blk.endPc.toNat)
    (hend : blk.endPc.toNat ≤ pcJ + 1) (hw : CodeBufFixupsWf st.cb) :
    st.cb.bytes.size ≤
      (emitX64Block ir plan st i blk next? m kind body route xmm).cb.bytes.size ∧
    ((emitX64Block ir plan st i blk next? m kind body route xmm).cb.bytes.size < 2 ^ 32 →
      X64Ext st.cb (emitX64Block ir plan st i blk next? m kind body route xmm).cb ∧
      CodeBufFixupsWf (emitX64Block ir plan st i blk next? m kind body route xmm).cb ∧
      CodeBufFixupsWf (st.cb.markPc blk.startPc.toNat) ∧
      CodeBufFixupsWf (jaState ir plan st blk m xmm len).cb ∧
      X64Ext (meterState st blk m).cb (emitX64Block ir plan st i blk next? m kind body
        route xmm).cb ∧
      X64Ext (sliceOp ir (blockEnv plan blk m.paid xmm) pcJ cuJ
          (jaState ir plan st blk m xmm len).toEmitTasks
          (jaState ir plan st blk m xmm len).cb).cb
        (emitX64Block ir plan st i blk next? m kind body route xmm).cb ∧
      ∀ cb, X64Ext (emitX64Block ir plan st i blk next? m kind body route xmm).cb cb →
        Laid frag ir (blockEnv plan blk m.paid xmm) cb blk.startPc.toNat
          (meterState st blk m).cb.bytes.size pcJ (jaState ir plan st blk m xmm len).cb.bytes.size
          len) := by
  have hlen := hrun.len_le
  have hfuel : blk.endPc.toNat - blk.startPc.toNat + 1 =
      ((blk.endPc.toNat - blk.startPc.toNat + 1 - len - 1) + 1) + len := by omega
  obtain ⟨hgo, hszJ, hcondJ⟩ := laid_run hg hrun
    ((blk.endPc.toNat - blk.startPc.toNat + 1 - len - 1) + 1)
    (meterState st blk m).toEmitTasks (meterState st blk m).cb
  have hszJ' : (meterState st blk m).cb.bytes.size ≤
      (jaState ir plan st blk m xmm len).cb.bytes.size := hszJ
  have hcondJ' : (jaState ir plan st blk m xmm len).cb.bytes.size < 2 ^ 32 →
      CodeBufFixupsWf (meterState st blk m).cb →
      X64Ext (meterState st blk m).cb (jaState ir plan st blk m xmm len).cb ∧
      CodeBufFixupsWf (jaState ir plan st blk m xmm len).cb ∧
      ∀ cb, X64Ext (jaState ir plan st blk m xmm len).cb cb →
        Laid frag ir (blockEnv plan blk m.paid xmm) cb blk.startPc.toNat
          (meterState st blk m).cb.bytes.size pcJ
          (jaState ir plan st blk m xmm len).cb.bytes.size len := hcondJ
  clear hszJ hcondJ
  have hfragJ : jaFrag ir (blockEnv plan blk m.paid xmm) pcJ (ir.getSlot pcJ) := ⟨off, hja⟩
  obtain ⟨hszR, hcondR⟩ := fragGrows_ja ir (blockEnv plan blk m.paid xmm) pcJ cuJ
    (jaState ir plan st blk m xmm len).toEmitTasks (jaState ir plan st blk m xmm len).cb
    hfragJ hpcJ
  have hS : emitOrdinaryBlock ir plan
      ((st.markTargetHere blk.startPc).withCb fun b => b.markPc blk.startPc.toNat)
      blk m kind body route xmm =
      sliceOp ir (blockEnv plan blk m.paid xmm) pcJ cuJ
        (jaState ir plan st blk m xmm len).toEmitTasks
        (jaState ir plan st blk m xmm len).cb := by
    rw [emitOrdinaryBlock_empty ir plan _ blk m kind body route xmm hs, hfuel, hgo]
    exact go_last ir (blockEnv plan blk m.paid xmm) pcJ cuJ _ _ _ hpcJ (by rw [hja]; exact hend)
  have hR := emitX64Block_ordinary ir plan st i blk next? m kind body route xmm hin
  rw [hS] at hR
  generalize emitX64Block ir plan st i blk next? m kind body route xmm = R at hR ⊢
  generalize hrJ : sliceOp ir (blockEnv plan blk m.paid xmm) pcJ cuJ
    (jaState ir plan st blk m xmm len).toEmitTasks (jaState ir plan st blk m xmm len).cb = rJ
    at hR hszR hcondR ⊢
  have hRcb : R.cb = rJ.cb ∨ ∃ tid tgt, R.cb = emitLocalBranch rJ.cb none tid tgt := by
    rw [hR]
    split
    · exact Or.inl rfl
    · exact Or.inr ⟨_, _, withCb_cb _ _⟩
  have hszL : ∀ tid tgt, rJ.cb.bytes.size + 2 ≤ (emitLocalBranch rJ.cb none tid tgt).bytes.size := by
    intro tid tgt
    rw [emitLocalBranch_none]
    split
    · rw [emitBackEdge_size]; exact Nat.le_refl _
    · rw [emitJmpRelaxFixup_size]; omega
  have hszRR : rJ.cb.bytes.size ≤ R.cb.bytes.size := by
    rcases hRcb with h | ⟨tid, tgt, h⟩
    · rw [h]; exact Nat.le_refl _
    · rw [h]; have := hszL tid tgt; omega
  have hHcb : ((st.markTargetHere blk.startPc).withCb fun b => b.markPc blk.startPc.toNat).cb =
      st.cb.markPc blk.startPc.toNat := by
    rw [withCb_cb, markTargetHere_cb]
  obtain ⟨hszM, hcondM⟩ := meter_emit_layout
    ((st.markTargetHere blk.startPc).withCb fun b => b.markPc blk.startPc.toNat) m
  change ((st.markTargetHere blk.startPc).withCb fun b => b.markPc blk.startPc.toNat).cb.bytes.size ≤
      (meterState st blk m).cb.bytes.size at hszM
  rw [hHcb] at hszM hcondM

  have hszH : (st.cb.markPc blk.startPc.toNat).bytes.size = st.cb.bytes.size := by
    rw [markPc_bytes]
  refine ⟨by omega, fun h32 => ?_⟩
  have hwH : CodeBufFixupsWf (st.cb.markPc blk.startPc.toNat) := hw.markPc _
  have hextH : X64Ext st.cb (st.cb.markPc blk.startPc.toNat) :=
    X64Ext.of_pure (CodeBuf.isPrefix_markPc _ _) (markPc_fixups _ _)
  obtain ⟨hextM, hwM⟩ : X64Ext _ (meterState st blk m).cb ∧ CodeBufFixupsWf (meterState st blk m).cb :=
    hcondM (by change (meterState st blk m).cb.bytes.size < _; omega) hwH
  obtain ⟨hextJ, hwJ, hlaid⟩ := hcondJ' (by omega) hwM
  obtain ⟨hextR, hwR⟩ := hcondR (by omega) hwJ
  have hextRR : X64Ext rJ.cb R.cb ∧ CodeBufFixupsWf R.cb := by
    rcases hRcb with h | ⟨tid, tgt, h⟩
    · rw [h]; exact ⟨X64Ext.refl _, hwR⟩
    · rw [h]
      have := hszL tid tgt
      exact ⟨ext_emitLocalBranch rJ.cb none tid tgt (by rw [h] at h32; omega),
        wf_emitLocalBranch hwR none tid tgt (by rw [h] at h32; omega)⟩
  exact ⟨(hextH.trans hextM).trans ((hextJ.trans hextR).trans hextRR.1),
    hextRR.2, hwH, hwJ, (hextJ.trans hextR).trans hextRR.1, hextRR.1,
    fun cb hcb => hlaid cb ((hextR.trans hextRR.1).trans hcb)⟩

/-! ## Shifted boundary traces -/

/-- The boundary relation shifted by a constant `δ : Int`: at the end of a block whose
    meter leaves `-δ` deferred units for its successor, `BndOff δ ms st n` is
    `X64Boundary ms.1 st (n + δ)`. -/
def BndOff (δ : Int) : X64Arch.MachineState → PackedIrState → Nat → Prop :=
  fun ms st n => X64Boundary ms.1 st ((n : Int) + δ)

/-- **Interior of a block as a shifted trace.** A laid-out slice of slots that do not end an
    emission unit is a run of `step_cont` constructors in front of whatever trace the state
    after the slice has, under the shifted boundary `BndOff δ`. -/
theorem trace_run_off (a : X64Arch) {E : Effect} {I : PackedIrState → ZellicX86.State → Prop}
    (hE : ∀ st s st' t, E st s st' t → I st s → I st' t)
    {base : Addr} {frag : Frag} (hsim : SlotSim a E base frag)
    {ir : PackedIrProg} {plan : MachPlan} {env : SliceEnv} {cb : CodeBuf} (offs : Array UInt32)
    (tid : UInt32) (wf : X64RelaxFixupsWf cb) (sys : SyscallHandler) (δ : Int)
    {entry : PackedIrState → X64Arch.MachineState → Prop}
    {halt : ExitCode → VmState → X64Arch.MachineState → Prop}
    (hmid : ∀ q, frag ir env q (ir.getSlot q) → machPlanEndsUnit ir plan q = false)
    {pc off pcEnd offEnd len : Nat} (lay : Laid frag ir env cb pc off pcEnd offEnd len) :
    ∀ (n : Nat) (st : PackedIrState) (ms : X64Arch.MachineState),
      st.vm.pc = pc → st.coldMidBlock = false →
      (len : Int) ≤ st.vm.cu.toInt →
      X64Boundary ms.1 st (((n + len : Nat) : Int) + δ) →
      X64At a.profile.feat base (finalizeX64CodeBuf cb offs tid).1 (x64RemapOff cb offs off) ms.1 →
      I st ms.1 →
      (∀ (st' : PackedIrState) (mt : X64Arch.MachineState), st'.vm.pc = pcEnd →
        st'.coldMidBlock = false → st'.vm.cu.toInt = st.vm.cu.toInt - len →
        X64Boundary mt.1 st' ((n : Int) + δ) →
        X64At a.profile.feat base (finalizeX64CodeBuf cb offs tid).1
          (x64RemapOff cb offs offEnd) mt.1 → I st' mt.1 →
        CfgTrace a.machine (BndOff δ) ir plan sys entry halt n st' mt) →
      CfgTrace a.machine (BndOff δ) ir plan sys entry halt (n + len) st ms := by
  induction lay with
  | nil pc off =>
    intro n st ms hpc hcold _ hrel hat hI kont
    exact kont st ms hpc hcold (by simp) hrel hat hI
  | @cons b tk cuCur pc pcEnd offEnd len hfrag hlt hend hw ext _ ih =>
    intro n st ms hpc hcold hfund hrel hat hI kont
    subst hpc
    have hcu : ¬ st.vm.cu ≤ 0 := Arm64SliceSim.cu_pos_of_funded (m := len) hfund
    have hrel' : X64Boundary ms.1 st ((((n + len : Nat) : Int) + δ) + 1) := by
      rw [show ((((n + len : Nat) : Int) + δ) + 1) = (((n + (len + 1) : Nat) : Int) + δ) by omega]
      exact hrel
    obtain ⟨st1, m1, k1, hstep, hpc1, hcu1, _, hcold1, hrun1, hrel1, hat1, heff⟩ :=
      hsim b cb offs tid env tk cuCur (((n + len : Nat) : Int) + δ) ir sys st ms hfrag hcu hlt
        hend hcold hrel' hw wf ext hat
    have hcuInt : st1.vm.cu.toInt = st.vm.cu.toInt - 1 := by
      rw [hcu1]; exact Arm64SliceSim.cu_pred_toInt (by omega)
    exact .step_cont (B := BndOff δ) hrel (hmid _ hfrag) hstep hrun1
      (ih n st1 m1 hpc1 hcold1 (by omega) hrel1 hat1 (hE _ _ _ _ heff hI)
        (fun st' mt h1 h2 h3 h4 h5 h6 => kont st' mt h1 h2 (by omega) h4 h5 h6))

/-- **A terminator as the end of a shifted trace.** A slot that ends its emission unit and
    leaves debit `δ` hands over to the entry relation. -/
theorem trace_exit_off (a : X64Arch) {E : Effect} {I : PackedIrState → ZellicX86.State → Prop}
    (hE : ∀ st s st' t, E st s st' t → I st s → I st' t)
    {base : Addr} {img : ByteArray} {ir : PackedIrProg} {plan : MachPlan}
    {sys : SyscallHandler} {δ : Int}
    {entry : PackedIrState → X64Arch.MachineState → Prop}
    {halt : ExitCode → VmState → X64Arch.MachineState → Prop}
    {st : PackedIrState} {ms : X64Arch.MachineState} {n next j : Nat}
    (hrel : X64Boundary ms.1 st ((n : Int) + δ)) (hend : machPlanEndsUnit ir plan st.vm.pc = true)
    (hI : I st ms.1) (hstep : SlotStep a E base img ir sys st ms δ next j)
    (hentry : ∀ (st' : PackedIrState) (mt : X64Arch.MachineState), st'.vm.pc = next →
      st'.vm.cu = st.vm.cu - 1 → st'.vm.regs.size = st.vm.regs.size →
      st'.coldMidBlock = false → X64Boundary mt.1 st' δ →
      X64At a.profile.feat base img j mt.1 → I st' mt.1 → entry st' mt) :
    CfgTrace a.machine (BndOff δ) ir plan sys entry halt n st ms := by
  obtain ⟨st', mt, k, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hstep
  exact .exit_cont (B := BndOff δ) hrel hend h1 h6 (hentry st' mt h2 h3 h4 h5 h7 h8 (hE _ _ _ _ h9 hI))

/-- **A funded entry into an ordinary block, from the production calls.** The block is the
    one `block_layout` places; its `len` body slots are in a fragment with a slot simulation
    and none of them ends an emission unit of the plan the trace is taken over. In the relaxed
    image of any buffer extending the block's emission, from the block-entry boundary
    `X64Boundary ms.1 st (-m.phi)` at the header with enough units to stay in the block and run
    all `len + 1` slots, the host runs `Meter.emit` and the guest is on the shifted trace of
    the whole block: `len` interior steps and the final jump, landing on the remapped offset
    the final target table binds to the jump's target id with debit `m.paid - (len + 1)`. -/
theorem block_trace (a : X64Arch) {E : Effect} {I : PackedIrState → ZellicX86.State → Prop}
    (hE : ∀ st s st' t, E st s st' t → I st s → I st' t)
    (hQuiet : ∀ st s st' t, Quiet a.profile.feat st s st' t → I st s → I st' t)
    (hQ : ∀ st s t, X64Frame a.profile.feat defaultZoneMap hotMask 0 s t → I st s → I st t)
    {base : Addr} {frag : Frag} (hsim : SlotSim a E base frag) (hg : FragGrows frag)
    (hq : FragQuiet frag)
    (ir : PackedIrProg) (plan planC : MachPlan) (est : EmitState) (i : Nat) (blk : MachBlock)
    (next? : Option Nat) (m : Meter.At) (kind : SliceKind) (body : Option UInt32)
    (route : Option (UInt32 × Meter.At)) (xmm : X64Xmm.Plan) {pcJ cuJ len : Nat} {off : Int16}
    {cb : CodeBuf} {offs : Array UInt32} {ptid : UInt32} (sys : SyscallHandler)
    {entry : PackedIrState → X64Arch.MachineState → Prop}
    {halt : ExitCode → VmState → X64Arch.MachineState → Prop}
    (hin : (X64Xmm.hint xmm blk.startPc.toNat).incoming = 0)
    (hs : blk.slices.isEmpty = true)
    (hrun : Run frag ir (blockEnv plan blk m.paid xmm) blk.startPc.toNat 0 pcJ cuJ len)
    (hmid : ∀ q, frag ir (blockEnv plan blk m.paid xmm) q (ir.getSlot q) →
      machPlanEndsUnit ir planC q = false)
    (hja : ir.getSlot pcJ = .ja off) (hpcJ : pcJ < blk.endPc.toNat)
    (hend : blk.endPc.toNat ≤ pcJ + 1) (hnumJ : pcJ < ir.numSlots)
    (hchgLo : -(2 ^ 31 : Int) ≤ m.charge) (hchgHi : m.charge < 2 ^ 31)
    (hmarkLo : -(2 ^ 31 : Int) ≤ (m.sure : Int) - m.paid)
    (hmarkHi : (m.sure : Int) - m.paid < 2 ^ 31)
    (hw : CodeBufFixupsWf est.cb) (wf : X64RelaxFixupsWf cb)
    (ext : X64Ext (emitX64Block ir plan est i blk next? m kind body route xmm).cb cb)
    (hsize : cb.bytes.size < 2 ^ 31)
    (himg : (finalizeX64CodeBuf cb offs ptid).1.size < 2 ^ 31)
    (hooc : est.targets.oocPureShared.toNat < offs.size)
    (hvooc : ValidX64TargetOff cb offs[est.targets.oocPureShared.toNat]!.toNat)
    (hjooc : x64RemapOff cb offs offs[est.targets.oocPureShared.toNat]!.toNat <
      (finalizeX64CodeBuf cb offs ptid).1.size)
    (hlook : m.test = true → ¬ m.paid ≤ (m.sure : Int) →
      let es0 := (est.markTargetHere blk.startPc).withCb fun b => b.markPc blk.startPc.toNat
      let es1 := if m.charge == 0 then es0 else es0.withCb fun b => emitAlu64ri32 b .sub x64Cu (Int32.ofInt m.charge)
      let es2 := if m.charge == 0 then es1.withCb fun b => emitTest64rr b x64Cu x64Cu else es1
      let lookId := es2.allocTarget.2
      let backId := es2.allocTarget.1.allocTarget.2
      lookId.toNat < offs.size ∧ ValidX64TargetOff cb offs[lookId.toNat]!.toNat ∧
      x64RemapOff cb offs offs[lookId.toNat]!.toNat < (finalizeX64CodeBuf cb offs ptid).1.size ∧
      backId.toNat < offs.size ∧ ValidX64TargetOff cb offs[backId.toNat]!.toNat ∧
      x64RemapOff cb offs offs[backId.toNat]!.toNat = x64RemapOff cb offs (meterState est blk m).cb.bytes.size ∧
      x64RemapOff cb offs offs[backId.toNat]!.toNat < (finalizeX64CodeBuf cb offs ptid).1.size ∧
      ∃ bLook : CodeBuf, CodeBufFixupsWf bLook ∧ bLook.bytes.size = offs[lookId.toNat]!.toNat ∧
        X64Ext (emitJmpRelaxFixup (emitJccRelaxFixup
          (emitAlu64ri32 bLook .cmp x64Cu (Int32.ofInt ((m.sure : Int) - m.paid))) .l es0.targets.oocPureShared) backId) cb)
    (htid : (resolveJumpTarget est.targets (jumpTargetPc pcJ off)).toNat < offs.size)
    (hv : ValidX64TargetOff cb offs[(resolveJumpTarget est.targets (jumpTargetPc pcJ off)).toNat]!.toNat)
    (hbound : boundOffset (meterState est blk m)
        (resolveJumpTarget est.targets (jumpTargetPc pcJ off)) ≠ 0 →
      offs[(resolveJumpTarget est.targets (jumpTargetPc pcJ off)).toNat]! =
        boundOffset (meterState est blk m)
          (resolveJumpTarget est.targets (jumpTargetPc pcJ off)))
    (hj : x64RemapOff cb offs
        offs[(resolveJumpTarget est.targets (jumpTargetPc pcJ off)).toNat]!.toNat <
      (finalizeX64CodeBuf cb offs ptid).1.size)
    {st : PackedIrState} {ms : X64Arch.MachineState}
    (hpc : st.vm.pc = blk.startPc.toNat) (hcold : st.coldMidBlock = false)
    (hfund : ((len + 1 : Nat) : Int) ≤ st.vm.cu.toInt)
    (hstay : ¬ (m.test = true ∧ st.vm.cu.toInt < m.paid ∧ st.vm.cu.toInt < (m.sure : Int)))
    (hphiLo : -(2 ^ 63 : Int) ≤ st.vm.cu.toInt + m.phi)
    (hphiHi : st.vm.cu.toInt + m.phi < 2 ^ 63)
    (hpaidLo : -(2 ^ 63 : Int) ≤ st.vm.cu.toInt - m.paid)
    (hpaidHi : st.vm.cu.toInt - m.paid < 2 ^ 63)
    (hrel : X64Boundary ms.1 st (-m.phi))
    (hat : X64At a.profile.feat base (finalizeX64CodeBuf cb offs ptid).1
      (x64RemapOff cb offs est.cb.bytes.size) ms.1)
    (hI : I st ms.1)
    (hentry : ∀ (st' : PackedIrState) (mt : X64Arch.MachineState),
      st'.vm.pc = jumpTargetPc pcJ off → st'.coldMidBlock = false →
      X64Boundary mt.1 st' (m.paid - ((len + 1 : Nat) : Int)) →
      X64At a.profile.feat base (finalizeX64CodeBuf cb offs ptid).1
        (x64RemapOff cb offs
          offs[(resolveJumpTarget est.targets (jumpTargetPc pcJ off)).toNat]!.toNat) mt.1 →
      I st' mt.1 → entry st' mt) :
    ∃ (k : Nat) (mt : X64Arch.MachineState), StepN a.machine k ms mt ∧
      CfgTrace a.machine (BndOff (m.paid - ((len + 1 : Nat) : Int))) ir planC sys entry halt
        (len + 1) st mt := by
  obtain ⟨_, hcondR⟩ := block_layout hg ir plan est i blk next? m kind body route xmm hin hs hrun hja hpcJ hend hw
  obtain ⟨_, _, hwH, hwJ, hextM, hextJ, hlaid⟩ := hcondR (by have := ext.bytes.1; omega)
  have hJt := run_quiet hq hrun (meterState est blk m).toEmitTasks (meterState est blk m).cb
  rw [hJt] at hextJ
  let es0 : EmitState := (est.markTargetHere blk.startPc).withCb fun b => b.markPc blk.startPc.toNat
  have hes0_cb : es0.cb = est.cb.markPc blk.startPc.toNat := by
    change ((est.markTargetHere blk.startPc).withCb fun b => b.markPc blk.startPc.toNat).cb = _
    rw [withCb_cb, markTargetHere_cb]
  have hes0_tgts : es0.targets = est.targets := by
    change ((est.markTargetHere blk.startPc).withCb fun b => b.markPc blk.startPc.toNat).targets = _
    rw [withCb_tasks, markTargetHere_targets]
  have hm_tgts : (meterState est blk m).targets = est.targets := by
    change (Meter.emit es0 m).targets = est.targets
    rw [meter_emit_targets, hes0_tgts]
  have hat' : X64At a.profile.feat base (finalizeX64CodeBuf cb offs ptid).1
      (x64RemapOff cb offs es0.cb.bytes.size) ms.1 := by
    rw [hes0_cb, markPc_bytes]; exact hat
  obtain ⟨k0, m0, hrun0, hrel0, hat0, ⟨hq0, _⟩⟩ :=
    sim_meter_emit a base (es := es0) (st := st) (β := 0) hchgLo hchgHi hmarkLo hmarkHi
      (by omega) (by omega) (by omega) (by omega)
      (by rw [hes0_cb]; exact hwH) wf (hextM.trans ext) hsize
      (by rw [hes0_tgts]; exact hooc) (by rw [hes0_tgts]; exact hvooc)
      (by rw [hes0_tgts]; exact hjooc) himg hlook
      (by simpa using hrel) hat'
  rw [if_neg (by simpa using hstay)] at hat0
  have hrel0' : X64Boundary m0.1 st ((((1 + len : Nat) : Int) + (m.paid - ((len + 1 : Nat) : Int)))) := by
    rw [show (((1 + len : Nat) : Int) + (m.paid - ((len + 1 : Nat) : Int))) = m.paid + 0 by omega]
    exact hrel0
  have T := trace_run_off a hE hsim offs ptid wf sys (m.paid - ((len + 1 : Nat) : Int))
    (entry := entry) (halt := halt) hmid (hlaid cb ext) 1 st m0 hpc hcold (by omega) hrel0'
    hat0 (hQ _ _ _ hq0 hI)
    (fun st' mt hpc' hcold' hcu' hrel' hat1 hI' => by
      have hop' : ir.getSlot st'.vm.pc = .ja off := by rw [hpc']; exact hja
      have hrelJ : X64Boundary mt.1 st' ((m.paid - ((len + 1 : Nat) : Int)) + 1) := by
        rw [show (m.paid - ((len + 1 : Nat) : Int)) + 1 = ((1 : Nat) : Int) + (m.paid - ((len + 1 : Nat) : Int)) by omega]
        exact hrel'
      have hstep := sim_ja_emitted a base (b := (jaState ir plan est blk m xmm len).cb)
        (cb := cb) (offs := offs) (ptid := ptid) (sys := sys) (env := blockEnv plan blk m.paid xmm)
        (tk := (meterState est blk m).toEmitTasks) (cuCur := cuJ)
        (n := m.paid - ((len + 1 : Nat) : Int))
        (Arm64SliceSim.cu_pos_of_funded (m := 0) (by omega))
        (by rw [hpc']; exact hnumJ) (by rw [hpc']; exact hpcJ) hcold' hop' hrelJ hwJ wf
        (by rw [hpc']; exact hextJ.trans ext) hsize
        (by rw [hpc', hm_tgts]; exact htid) (by rw [hpc', hm_tgts]; exact hv)
        (by rw [hpc', hm_tgts]; exact hbound) (by rw [hpc', hm_tgts]; exact hj) himg hat1
      exact trace_exit_off a hQuiet hrel' (endsUnit_ja planC hop') hI' hstep
        (fun st'' mt'' h1 _ _ h4 h5 h6 h7 =>
          hentry st'' mt'' (by rw [h1, hpc']) h4 h5 (by rw [hpc', hm_tgts] at h6; exact h6) h7))
  rw [Nat.add_comm 1 len] at T
  exact ⟨k0, m0, hrun0, T⟩

/-- The covered slots that do not end an emission unit of the plan `planC`. -/
def coveredIn (planC : MachPlan) : Frag :=
  fun ir env q op => Covered ir env op ∧ machPlanEndsUnit ir planC q = false

/-- **A funded entry into a block of covered slots ending in `ja`**, with the host invariant
    of `X64Rel`: `block_trace` at the covered fragment, whose slots are quiet. -/
theorem coveredBlock_trace (a : X64Arch) (base : Addr) (L : X64Site)
    (ir : PackedIrProg) (plan planC : MachPlan) (est : EmitState) (i : Nat) (blk : MachBlock)
    (next? : Option Nat) (m : Meter.At) (kind : SliceKind) (body : Option UInt32)
    (route : Option (UInt32 × Meter.At)) (xmm : X64Xmm.Plan) {pcJ cuJ len : Nat} {off : Int16}
    {cb : CodeBuf} {offs : Array UInt32} {ptid : UInt32} (sys : SyscallHandler)
    {entry : PackedIrState → X64Arch.MachineState → Prop}
    {halt : ExitCode → VmState → X64Arch.MachineState → Prop}
    (hin : (X64Xmm.hint xmm blk.startPc.toNat).incoming = 0)
    (hs : blk.slices.isEmpty = true)
    (hrun : Run (coveredIn planC) ir (blockEnv plan blk m.paid xmm) blk.startPc.toNat 0 pcJ cuJ len)
    (hja : ir.getSlot pcJ = .ja off) (hpcJ : pcJ < blk.endPc.toNat)
    (hend : blk.endPc.toNat ≤ pcJ + 1) (hnumJ : pcJ < ir.numSlots)
    (hchgLo : -(2 ^ 31 : Int) ≤ m.charge) (hchgHi : m.charge < 2 ^ 31)
    (hmarkLo : -(2 ^ 31 : Int) ≤ (m.sure : Int) - m.paid)
    (hmarkHi : (m.sure : Int) - m.paid < 2 ^ 31)
    (hw : CodeBufFixupsWf est.cb) (wf : X64RelaxFixupsWf cb)
    (ext : X64Ext (emitX64Block ir plan est i blk next? m kind body route xmm).cb cb)
    (hsize : cb.bytes.size < 2 ^ 31)
    (himg : (finalizeX64CodeBuf cb offs ptid).1.size < 2 ^ 31)
    (hooc : est.targets.oocPureShared.toNat < offs.size)
    (hvooc : ValidX64TargetOff cb offs[est.targets.oocPureShared.toNat]!.toNat)
    (hjooc : x64RemapOff cb offs offs[est.targets.oocPureShared.toNat]!.toNat <
      (finalizeX64CodeBuf cb offs ptid).1.size)
    (hlook : m.test = true → ¬ m.paid ≤ (m.sure : Int) →
      let es0 := (est.markTargetHere blk.startPc).withCb fun b => b.markPc blk.startPc.toNat
      let es1 := if m.charge == 0 then es0 else es0.withCb fun b => emitAlu64ri32 b .sub x64Cu (Int32.ofInt m.charge)
      let es2 := if m.charge == 0 then es1.withCb fun b => emitTest64rr b x64Cu x64Cu else es1
      let lookId := es2.allocTarget.2
      let backId := es2.allocTarget.1.allocTarget.2
      lookId.toNat < offs.size ∧ ValidX64TargetOff cb offs[lookId.toNat]!.toNat ∧
      x64RemapOff cb offs offs[lookId.toNat]!.toNat < (finalizeX64CodeBuf cb offs ptid).1.size ∧
      backId.toNat < offs.size ∧ ValidX64TargetOff cb offs[backId.toNat]!.toNat ∧
      x64RemapOff cb offs offs[backId.toNat]!.toNat = x64RemapOff cb offs (meterState est blk m).cb.bytes.size ∧
      x64RemapOff cb offs offs[backId.toNat]!.toNat < (finalizeX64CodeBuf cb offs ptid).1.size ∧
      ∃ bLook : CodeBuf, CodeBufFixupsWf bLook ∧ bLook.bytes.size = offs[lookId.toNat]!.toNat ∧
        X64Ext (emitJmpRelaxFixup (emitJccRelaxFixup
          (emitAlu64ri32 bLook .cmp x64Cu (Int32.ofInt ((m.sure : Int) - m.paid))) .l es0.targets.oocPureShared) backId) cb)
    (htid : (resolveJumpTarget est.targets (jumpTargetPc pcJ off)).toNat < offs.size)
    (hv : ValidX64TargetOff cb offs[(resolveJumpTarget est.targets (jumpTargetPc pcJ off)).toNat]!.toNat)
    (hbound : boundOffset (meterState est blk m)
        (resolveJumpTarget est.targets (jumpTargetPc pcJ off)) ≠ 0 →
      offs[(resolveJumpTarget est.targets (jumpTargetPc pcJ off)).toNat]! =
        boundOffset (meterState est blk m)
          (resolveJumpTarget est.targets (jumpTargetPc pcJ off)))
    (hj : x64RemapOff cb offs
        offs[(resolveJumpTarget est.targets (jumpTargetPc pcJ off)).toNat]!.toNat <
      (finalizeX64CodeBuf cb offs ptid).1.size)
    {st : PackedIrState} {ms : X64Arch.MachineState}
    (hpc : st.vm.pc = blk.startPc.toNat) (hcold : st.coldMidBlock = false)
    (hfund : ((len + 1 : Nat) : Int) ≤ st.vm.cu.toInt)
    (hstay : ¬ (m.test = true ∧ st.vm.cu.toInt < m.paid ∧ st.vm.cu.toInt < (m.sure : Int)))
    (hphiLo : -(2 ^ 63 : Int) ≤ st.vm.cu.toInt + m.phi)
    (hphiHi : st.vm.cu.toInt + m.phi < 2 ^ 63)
    (hpaidLo : -(2 ^ 63 : Int) ≤ st.vm.cu.toInt - m.paid)
    (hpaidHi : st.vm.cu.toInt - m.paid < 2 ^ 63)
    (hrel : X64Boundary ms.1 st (-m.phi))
    (hat : X64At a.profile.feat base (finalizeX64CodeBuf cb offs ptid).1
      (x64RemapOff cb offs est.cb.bytes.size) ms.1)
    (hI : Inv a.profile.feat L st ms.1)
    (hentry : ∀ (st' : PackedIrState) (mt : X64Arch.MachineState),
      st'.vm.pc = jumpTargetPc pcJ off → st'.coldMidBlock = false →
      X64Boundary mt.1 st' (m.paid - ((len + 1 : Nat) : Int)) →
      X64At a.profile.feat base (finalizeX64CodeBuf cb offs ptid).1
        (x64RemapOff cb offs
          offs[(resolveJumpTarget est.targets (jumpTargetPc pcJ off)).toNat]!.toNat) mt.1 →
      Inv a.profile.feat L st' mt.1 → entry st' mt) :
    ∃ (k : Nat) (mt : X64Arch.MachineState), StepN a.machine k ms mt ∧
      CfgTrace a.machine (BndOff (m.paid - ((len + 1 : Nat) : Int))) ir planC sys entry halt
        (len + 1) st mt :=
  block_trace a (E := Quiet a.profile.feat) (I := Inv a.profile.feat L)
    (inv_quiet a.profile.feat L) (inv_quiet a.profile.feat L)
    (fun _ _ _ hf hI => inv_of_frame hf rfl rfl rfl hI)
    ((slotSim_covered a base).mono (fun _ _ _ _ h => h.1))
    (fragGrows_covered.mono (fun _ _ _ _ h => h.1))
    (fragQuiet_covered.mono (fun _ _ _ _ h => h.1))
    ir plan planC est i blk next? m kind body route xmm sys hin hs hrun
    (fun _ h => h.2) hja hpcJ hend hnumJ hchgLo hchgHi hmarkLo hmarkHi hw wf ext hsize himg
    hooc hvooc hjooc hlook htid hv hbound hj hpc hcold hfund hstay hphiLo hphiHi hpaidLo hpaidHi
    hrel hat hI hentry

/-! ## The compiled image and the sequential driver -/

/-- The code of the compiled artifact is the relaxed image of the pass-one buffer under the
    pass-one target table. -/
theorem compileX64_code (ir : PackedIrProg) (plan : MachPlan) :
    (compileX64 ir plan).code =
      (finalizeX64CodeBuf (compileX64CodeBuf ir plan).1 (compileX64CodeBuf ir plan).2
        (mkFixedTargets ir.numSlots).pcTable).1 := rfl

/-- `compileX64` lays out with one worker: its pass-one bytes, fixups and target table are
    those of the sequential `layout`. -/
theorem compileX64CodeBuf_bytes (ir : PackedIrProg) (plan : MachPlan) :
    (compileX64CodeBuf ir plan).1.bytes = (layout 1 ir (X64Stream.ofPlan plan)).1.1.bytes := rfl

theorem compileX64CodeBuf_fixups (ir : PackedIrProg) (plan : MachPlan) :
    (compileX64CodeBuf ir plan).1.fixups = (layout 1 ir (X64Stream.ofPlan plan)).1.1.fixups := rfl

theorem compileX64CodeBuf_offs (ir : PackedIrProg) (plan : MachPlan) :
    (compileX64CodeBuf ir plan).2 = (layout 1 ir (X64Stream.ofPlan plan)).1.2 := rfl

/-- `X64Ext` and `X64RelaxFixupsWf` read only the bytes and the fixups of the final buffer. -/
theorem ext_of_same {b cb cb' : CodeBuf} (hb : cb'.bytes = cb.bytes) (hf : cb'.fixups = cb.fixups)
    (h : X64Ext b cb) : X64Ext b cb' :=
  ⟨by rw [hb]; exact h.bytes, by rw [hf]; exact h.count, fun i hi => by rw [hf]; exact h.same i hi,
    fun i h1 h2 => by rw [hf] at h2 ⊢; exact h.later i h1 h2⟩

theorem relaxWf_of_same {cb cb' : CodeBuf} (hb : cb'.bytes = cb.bytes)
    (hf : cb'.fixups = cb.fixups) (h : X64RelaxFixupsWf cb) : X64RelaxFixupsWf cb' :=
  ⟨by rw [hb]; exact h.sizeLt,
    fun i hi => by
      have hi' : i < cb.fixups.size := by rw [← hf]; exact hi
      have := h.inBounds i hi'
      have he : cb'.fixups[i] = cb.fixups[i] := by simp [hf]
      rw [he, hb]; exact this,
    fun i hi => by rw [hf] at hi ⊢; exact h.ordered i hi⟩

/-- **A funded entry into a covered block of a compiled program.** `coveredBlock_trace` in the
    image `(compileX64 ir planC).code`: `est` is the emitter state in front of the block and
    `planE` the plan the emitter is run with. -/
theorem coveredBlock_trace_compiled (a : X64Arch) (base : Addr) (L : X64Site)
    (ir : PackedIrProg) (planE planC : MachPlan) (est : EmitState) (i : Nat) (blk : MachBlock)
    (next? : Option Nat) (m : Meter.At) (kind : SliceKind) (body : Option UInt32)
    (route : Option (UInt32 × Meter.At)) (xmm : X64Xmm.Plan) {pcJ cuJ len : Nat} {off : Int16}
    (sys : SyscallHandler)
    {entry : PackedIrState → X64Arch.MachineState → Prop}
    {halt : ExitCode → VmState → X64Arch.MachineState → Prop}
    (hin : (X64Xmm.hint xmm blk.startPc.toNat).incoming = 0)
    (hs : blk.slices.isEmpty = true)
    (hrun : Run (coveredIn planC) ir (blockEnv planE blk m.paid xmm) blk.startPc.toNat 0 pcJ cuJ len)
    (hja : ir.getSlot pcJ = .ja off) (hpcJ : pcJ < blk.endPc.toNat)
    (hend : blk.endPc.toNat ≤ pcJ + 1) (hnumJ : pcJ < ir.numSlots)
    (hchgLo : -(2 ^ 31 : Int) ≤ m.charge) (hchgHi : m.charge < 2 ^ 31)
    (hmarkLo : -(2 ^ 31 : Int) ≤ (m.sure : Int) - m.paid)
    (hmarkHi : (m.sure : Int) - m.paid < 2 ^ 31)
    (hw : CodeBufFixupsWf est.cb) (wf : X64RelaxFixupsWf (compileX64CodeBuf ir planC).1)
    (ext : X64Ext (emitX64Block ir planE est i blk next? m kind body route xmm).cb (compileX64CodeBuf ir planC).1)
    (hsize : (compileX64CodeBuf ir planC).1.bytes.size < 2 ^ 31)
    (himg : (compileX64 ir planC).code.size < 2 ^ 31)
    (hooc : est.targets.oocPureShared.toNat < (compileX64CodeBuf ir planC).2.size)
    (hvooc : ValidX64TargetOff (compileX64CodeBuf ir planC).1
      (compileX64CodeBuf ir planC).2[est.targets.oocPureShared.toNat]!.toNat)
    (hjooc : x64RemapOff (compileX64CodeBuf ir planC).1 (compileX64CodeBuf ir planC).2
      (compileX64CodeBuf ir planC).2[est.targets.oocPureShared.toNat]!.toNat < (compileX64 ir planC).code.size)
    (hlook : m.test = true → ¬ m.paid ≤ (m.sure : Int) →
      let es0 := (est.markTargetHere blk.startPc).withCb fun b => b.markPc blk.startPc.toNat
      let es1 := if m.charge == 0 then es0 else es0.withCb fun b => emitAlu64ri32 b .sub x64Cu (Int32.ofInt m.charge)
      let es2 := if m.charge == 0 then es1.withCb fun b => emitTest64rr b x64Cu x64Cu else es1
      let lookId := es2.allocTarget.2
      let backId := es2.allocTarget.1.allocTarget.2
      lookId.toNat < (compileX64CodeBuf ir planC).2.size ∧
      ValidX64TargetOff (compileX64CodeBuf ir planC).1 (compileX64CodeBuf ir planC).2[lookId.toNat]!.toNat ∧
      x64RemapOff (compileX64CodeBuf ir planC).1 (compileX64CodeBuf ir planC).2
        (compileX64CodeBuf ir planC).2[lookId.toNat]!.toNat < (compileX64 ir planC).code.size ∧
      backId.toNat < (compileX64CodeBuf ir planC).2.size ∧
      ValidX64TargetOff (compileX64CodeBuf ir planC).1 (compileX64CodeBuf ir planC).2[backId.toNat]!.toNat ∧
      x64RemapOff (compileX64CodeBuf ir planC).1 (compileX64CodeBuf ir planC).2
        (compileX64CodeBuf ir planC).2[backId.toNat]!.toNat =
        x64RemapOff (compileX64CodeBuf ir planC).1 (compileX64CodeBuf ir planC).2 (meterState est blk m).cb.bytes.size ∧
      x64RemapOff (compileX64CodeBuf ir planC).1 (compileX64CodeBuf ir planC).2
        (compileX64CodeBuf ir planC).2[backId.toNat]!.toNat < (compileX64 ir planC).code.size ∧
      ∃ bLook : CodeBuf, CodeBufFixupsWf bLook ∧
        bLook.bytes.size = (compileX64CodeBuf ir planC).2[lookId.toNat]!.toNat ∧
        X64Ext (emitJmpRelaxFixup (emitJccRelaxFixup
          (emitAlu64ri32 bLook .cmp x64Cu (Int32.ofInt ((m.sure : Int) - m.paid))) .l es0.targets.oocPureShared) backId)
          (compileX64CodeBuf ir planC).1)
    (htid : (resolveJumpTarget est.targets (jumpTargetPc pcJ off)).toNat < (compileX64CodeBuf ir planC).2.size)
    (hv : ValidX64TargetOff (compileX64CodeBuf ir planC).1
      (compileX64CodeBuf ir planC).2[(resolveJumpTarget est.targets (jumpTargetPc pcJ off)).toNat]!.toNat)
    (hbound : boundOffset (meterState est blk m)
        (resolveJumpTarget est.targets (jumpTargetPc pcJ off)) ≠ 0 →
      (compileX64CodeBuf ir planC).2[(resolveJumpTarget est.targets (jumpTargetPc pcJ off)).toNat]! =
        boundOffset (meterState est blk m)
          (resolveJumpTarget est.targets (jumpTargetPc pcJ off)))
    (hj : x64RemapOff (compileX64CodeBuf ir planC).1 (compileX64CodeBuf ir planC).2
        (compileX64CodeBuf ir planC).2[(resolveJumpTarget est.targets (jumpTargetPc pcJ off)).toNat]!.toNat <
      (compileX64 ir planC).code.size)
    {st : PackedIrState} {ms : X64Arch.MachineState}
    (hpc : st.vm.pc = blk.startPc.toNat) (hcold : st.coldMidBlock = false)
    (hfund : ((len + 1 : Nat) : Int) ≤ st.vm.cu.toInt)
    (hstay : ¬ (m.test = true ∧ st.vm.cu.toInt < m.paid ∧ st.vm.cu.toInt < (m.sure : Int)))
    (hphiLo : -(2 ^ 63 : Int) ≤ st.vm.cu.toInt + m.phi)
    (hphiHi : st.vm.cu.toInt + m.phi < 2 ^ 63)
    (hpaidLo : -(2 ^ 63 : Int) ≤ st.vm.cu.toInt - m.paid)
    (hpaidHi : st.vm.cu.toInt - m.paid < 2 ^ 63)
    (hrel : X64Boundary ms.1 st (-m.phi))
    (hat : X64At a.profile.feat base (compileX64 ir planC).code
      (x64RemapOff (compileX64CodeBuf ir planC).1 (compileX64CodeBuf ir planC).2
        est.cb.bytes.size) ms.1)
    (hI : Inv a.profile.feat L st ms.1)
    (hentry : ∀ (st' : PackedIrState) (mt : X64Arch.MachineState),
      st'.vm.pc = jumpTargetPc pcJ off → st'.coldMidBlock = false →
      X64Boundary mt.1 st' (m.paid - ((len + 1 : Nat) : Int)) →
      X64At a.profile.feat base (compileX64 ir planC).code
        (x64RemapOff (compileX64CodeBuf ir planC).1 (compileX64CodeBuf ir planC).2
          (compileX64CodeBuf ir planC).2[(resolveJumpTarget est.targets (jumpTargetPc pcJ off)).toNat]!.toNat) mt.1 →
      Inv a.profile.feat L st' mt.1 → entry st' mt) :
    ∃ (k : Nat) (mt : X64Arch.MachineState), StepN a.machine k ms mt ∧
      CfgTrace a.machine (BndOff (m.paid - ((len + 1 : Nat) : Int))) ir planC sys entry halt
        (len + 1) st mt :=
  coveredBlock_trace a base L ir planE planC est i blk next? m kind body route xmm
    (cb := (compileX64CodeBuf ir planC).1) (offs := (compileX64CodeBuf ir planC).2)
    (ptid := (mkFixedTargets ir.numSlots).pcTable) sys hin hs hrun hja hpcJ hend hnumJ
    hchgLo hchgHi hmarkLo hmarkHi hw wf ext hsize himg hooc hvooc hjooc hlook htid hv hbound hj
    hpc hcold hfund hstay hphiLo hphiHi hpaidLo hpaidHi hrel hat hI hentry

/-! ## `X64RelaxFixupsWf` along the emission

`finalizeX64CodeBuf` is specified for buffers satisfying `X64RelaxFixupsWf`. The steps below
keep it: bytes without a fixup, one recorded fixup, a short back edge with its pinning, a
meter head, a run of fragment slots, and the whole ordinary block of `block_layout`. -/

theorem push_get!_lt {α : Type} [Inhabited α] (a : Array α) (x : α) {i : Nat} (hi : i < a.size) :
    (a.push x)[i]! = a[i]! := by
  rw [getElem!_pos _ i (by rw [Array.size_push]; omega), Array.getElem_push_lt hi,
    getElem!_pos _ i hi]

theorem push_get!_eq {α : Type} [Inhabited α] (a : Array α) (x : α) : (a.push x)[a.size]! = x := by
  rw [getElem!_pos _ _ (by rw [Array.size_push]; omega), Array.getElem_push_eq]

/-- An extension that records no new fixup keeps a buffer well formed for relaxation, whether
    or not it pinned earlier fixups. -/
theorem relaxWf_of_ext_count {b b' : CodeBuf} (h : X64RelaxFixupsWf b) (ext : X64Ext b b')
    (hcount : b'.fixups.size = b.fixups.size) (hsize : b'.bytes.size < 2 ^ 32) :
    X64RelaxFixupsWf b' := by
  refine ⟨hsize, fun i hi => ?_, fun i hi => ?_⟩
  · have hi' : i < b.fixups.size := by omega
    obtain ⟨p1, _, p3⟩ := ext.same i hi'
    have hb := h.inBounds i hi'
    rw [← getElem!_pos _ i hi'] at hb
    dsimp only at hb
    have hle := ext.bytes.1
    rw [← getElem!_pos _ i hi]
    dsimp only
    refine ⟨by rw [p1]; omega, fun hk => ?_, fun hk => ?_⟩
    · rw [p1]
      rcases p3 with e | ⟨_, e⟩
      · exact hb.2.1 (e.symm.trans hk)
      · rw [e] at hk; exact absurd hk (by decide)
    · rw [p1]
      rcases p3 with e | ⟨_, e⟩
      · exact hb.2.2 (e.symm.trans hk)
      · rw [e] at hk; exact absurd hk (by decide)
  · have h1 := h.ordered i (by omega)
    have hp := (ext.same i (by omega)).1
    have hs := (ext.same (i + 1) (by omega)).spanStart_le
    rw [hp]
    omega

theorem relaxWf_of_pure {b b' : CodeBuf} (h : X64RelaxFixupsWf b)
    (hpre : CodeBuf.IsPrefix b.bytes b'.bytes) (hfix : b'.fixups = b.fixups)
    (hsize : b'.bytes.size < 2 ^ 32) : X64RelaxFixupsWf b' :=
  relaxWf_of_ext_count h (X64Ext.of_pure hpre hfix) (by rw [hfix]) hsize

/-- Opcode bytes `b → b1` followed by one recorded fixup keep the buffer well formed for
    relaxation, when a relaxable kind has its opcode bytes in front of it. -/
theorem relaxWf_push {b b1 : CodeBuf} {tid : UInt32} {kind : UInt8} (h : X64RelaxFixupsWf b)
    (hfix1 : b1.fixups = b.fixups) (hle : b.bytes.size ≤ b1.bytes.size)
    (hsize : (b1.emitRel32Fixup tid kind).bytes.size < 2 ^ 32)
    (hj : kind = fixupKindJmpRelax → b.bytes.size + 1 ≤ b1.bytes.size)
    (hc : kind = fixupKindJccRelax → b.bytes.size + 2 ≤ b1.bytes.size) :
    X64RelaxFixupsWf (b1.emitRel32Fixup tid kind) := by
  have hfx : (b1.emitRel32Fixup tid kind).fixups =
      b.fixups.push (b1.bytes.size.toUInt32, tid, kind) := by
    rw [emitRel32Fixup_fixups, hfix1]
  have hsz := emitRel32Fixup_size b1 tid kind
  have hat : (b1.bytes.size.toUInt32).toNat = b1.bytes.size := toUInt32_toNat_of_lt (by omega)
  have hspan : b.bytes.size ≤ x64FixupSpanStart (b1.bytes.size.toUInt32, tid, kind) := by
    unfold x64FixupSpanStart
    dsimp only
    split
    · rename_i hk
      have := hj (beq_iff_eq.mp hk)
      omega
    · split
      · rename_i hk
        have := hc (beq_iff_eq.mp hk)
        omega
      · omega
  refine ⟨hsize, fun i hi => ?_, fun i hi => ?_⟩
  · rw [← getElem!_pos _ i hi]
    dsimp only
    rw [hfx, Array.size_push] at hi
    rw [hfx]
    by_cases hlt : i < b.fixups.size
    · rw [push_get!_lt _ _ hlt]
      have hb := h.inBounds i hlt
      rw [← getElem!_pos _ i hlt] at hb
      dsimp only at hb
      exact ⟨by omega, hb.2.1, hb.2.2⟩
    · have hi' : i = b.fixups.size := by omega
      subst hi'
      rw [push_get!_eq]
      dsimp only
      refine ⟨by omega, fun hk => ?_, fun hk => ?_⟩
      · have := hj hk; omega
      · have := hc hk; omega
  · rw [hfx, Array.size_push] at hi
    rw [hfx, push_get!_lt _ _ (by omega : i < b.fixups.size)]
    by_cases hlt : i + 1 < b.fixups.size
    · rw [push_get!_lt _ _ hlt]
      exact h.ordered i hlt
    · have hi' : i + 1 = b.fixups.size := by omega
      rw [hi', push_get!_eq]
      have hb := h.inBounds i (by omega)
      rw [← getElem!_pos _ i (by omega)] at hb
      dsimp only at hb
      omega

theorem relaxWf_emitJmpRelaxFixup {b : CodeBuf} (h : X64RelaxFixupsWf b) (tid : UInt32)
    (hsize : (emitJmpRelaxFixup b tid).bytes.size < 2 ^ 32) :
    X64RelaxFixupsWf (emitJmpRelaxFixup b tid) := by
  have h1 : (b.emitU8 0xE9).bytes.size = b.bytes.size + 1 := ByteArray.size_push
  exact relaxWf_push (b1 := b.emitU8 0xE9) h rfl (by omega) hsize (fun _ => by omega)
    (fun hk => absurd hk (by decide))

theorem relaxWf_emitJccRelaxFixup {b : CodeBuf} (h : X64RelaxFixupsWf b) (cc : X64Cond)
    (tid : UInt32) (hsize : (emitJccRelaxFixup b cc tid).bytes.size < 2 ^ 32) :
    X64RelaxFixupsWf (emitJccRelaxFixup b cc tid) := by
  have h1 : ((b.emitU8 0x0F).emitU8 ((0x80 + cc.code).toUInt8)).bytes.size = b.bytes.size + 2 := by
    change ((b.bytes.push 0x0F).push _).size = _
    rw [ByteArray.size_push, ByteArray.size_push]
  exact relaxWf_push (b1 := (b.emitU8 0x0F).emitU8 ((0x80 + cc.code).toUInt8)) h rfl (by omega)
    hsize (fun hk => absurd hk (by decide)) (fun _ => by omega)

theorem relaxWf_emitBackEdge {b : CodeBuf} (h : X64RelaxFixupsWf b) (cc : Option X64Cond)
    (target : UInt32) (hsize : (emitBackEdge b cc target).bytes.size < 2 ^ 32) :
    X64RelaxFixupsWf (emitBackEdge b cc target) :=
  relaxWf_of_ext_count h (ext_emitBackEdge b cc target) (emitBackEdge_count b cc target) hsize

theorem relaxWf_emitLocalBranch {b : CodeBuf} (h : X64RelaxFixupsWf b) (cc : Option X64Cond)
    (tid target : UInt32) (hsize : (emitLocalBranch b cc tid target).bytes.size < 2 ^ 32) :
    X64RelaxFixupsWf (emitLocalBranch b cc tid target) := by
  by_cases hs : shortBackEdge target b.bytes.size = true
  · cases cc with
    | none =>
      rw [emitLocalBranch_none, ite_eq_left hs] at hsize ⊢
      exact relaxWf_emitBackEdge h none target hsize
    | some c =>
      rw [emitLocalBranch_some, ite_eq_left hs] at hsize ⊢
      exact relaxWf_emitBackEdge h (some c) target hsize
  · cases cc with
    | none =>
      rw [emitLocalBranch_none, ite_eq_right hs] at hsize ⊢
      exact relaxWf_emitJmpRelaxFixup h tid hsize
    | some c =>
      rw [emitLocalBranch_some, ite_eq_right hs] at hsize ⊢
      exact relaxWf_emitJccRelaxFixup h c tid hsize

theorem meter_emit_relaxWf (st : EmitState) (m : Meter.At) (h : X64RelaxFixupsWf st.cb)
    (hsize : (Meter.emit st m).cb.bytes.size < 2 ^ 32) :
    X64RelaxFixupsWf (Meter.emit st m).cb := by
  unfold Meter.emit at hsize ⊢
  dsimp only at hsize ⊢
  have h1 : st.cb.bytes.size ≤ (if m.charge == 0 then st else st.withCb fun b => emitAlu64ri32 b .sub x64Cu (Int32.ofInt m.charge)).cb.bytes.size ∧
      ((if m.charge == 0 then st else st.withCb fun b => emitAlu64ri32 b .sub x64Cu (Int32.ofInt m.charge)).cb.bytes.size < 2 ^ 32 →
       X64RelaxFixupsWf (if m.charge == 0 then st else st.withCb fun b => emitAlu64ri32 b .sub x64Cu (Int32.ofInt m.charge)).cb) := by
    split
    · exact ⟨Nat.le_refl _, fun _ => h⟩
    · rw [withCb_cb]
      have hp := pure_alu64ri32 st.cb .sub x64Cu (Int32.ofInt m.charge)
      exact ⟨hp.2, fun hs => relaxWf_of_pure h (pfx_alu64ri32 _ _ _ _) hp.1 hs⟩
  generalize hs1 : (if m.charge == 0 then st else st.withCb fun b => emitAlu64ri32 b .sub x64Cu (Int32.ofInt m.charge)) = s1 at h1 hsize ⊢
  by_cases ht : (!m.test) = true
  · simp only [ht, ↓reduceIte] at hsize ⊢; exact h1.2 hsize
  · simp only [ht, Bool.false_eq_true, ↓reduceIte] at hsize ⊢
    have h2 : s1.cb.bytes.size ≤ (if m.charge == 0 then s1.withCb fun b => emitTest64rr b x64Cu x64Cu else s1).cb.bytes.size ∧
        ((if m.charge == 0 then s1.withCb fun b => emitTest64rr b x64Cu x64Cu else s1).cb.bytes.size < 2 ^ 32 →
         X64RelaxFixupsWf s1.cb →
         X64RelaxFixupsWf (if m.charge == 0 then s1.withCb fun b => emitTest64rr b x64Cu x64Cu else s1).cb) := by
      split
      · rw [withCb_cb]
        have hp := pure_test64rr s1.cb x64Cu x64Cu
        exact ⟨hp.2, fun hs hw => relaxWf_of_pure hw (pfx_test64rr _ _ _) hp.1 hs⟩
      · exact ⟨Nat.le_refl _, fun _ hw => hw⟩
    generalize hs2 : (if m.charge == 0 then s1.withCb fun b => emitTest64rr b x64Cu x64Cu else s1) = s2 at h2 hsize ⊢
    by_cases hle : m.paid ≤ (m.sure : Int)
    · simp only [hle, ↓reduceIte, withTargets_cb] at hsize ⊢
      have hsz := emitJccRelaxFixup_size s2.cb .l s2.targets.oocPureShared
      exact relaxWf_emitJccRelaxFixup (h2.2 (by omega) (h1.2 (by omega))) .l _ hsize
    · simp only [hle, ↓reduceIte, pushDeopt_cb, markTargetHere_cb, withCb_cb, alloc_cb] at hsize ⊢
      have hsz := emitJccRelaxFixup_size s2.cb .l s2.allocTarget.2
      exact relaxWf_emitJccRelaxFixup (h2.2 (by omega) (h1.2 (by omega))) .l _ hsize

/-- Every slot of the fragment keeps the cursor well formed for relaxation. -/
def FragRelax (frag : Frag) : Prop :=
  ∀ (ir : PackedIrProg) (env : SliceEnv) (pc cu : Nat) (tk : EmitTasks) (b : CodeBuf),
    frag ir env pc (ir.getSlot pc) → pc < env.endPc →
    (sliceOp ir env pc cu tk b).cb.bytes.size < 2 ^ 32 → X64RelaxFixupsWf b →
    X64RelaxFixupsWf (sliceOp ir env pc cu tk b).cb

theorem FragRelax.mono {f g : Frag} (h : FragRelax f)
    (hfg : ∀ ir env pc op, g ir env pc op → f ir env pc op) : FragRelax g :=
  fun ir env pc cu tk b hg => h ir env pc cu tk b (hfg _ _ _ _ hg)

theorem fragRelax_covered : FragRelax covered := by
  intro ir env pc cu tk b hc hend hsize h
  obtain ⟨_, hfix, hpre⟩ := covered_pure (cu := cu) (tk := tk) (b := b) hend hc
  exact relaxWf_of_pure h hpre hfix hsize

theorem fragRelax_ja : FragRelax jaFrag := by
  intro ir env pc cu tk b hc hend
  obtain ⟨off, hop⟩ := hc
  rw [sliceOp_ja_bound hend hop]
  dsimp only
  intro hsize h
  exact relaxWf_emitLocalBranch h none _ _ hsize

/-- A run of slots keeps the cursor well formed for relaxation. -/
theorem run_relaxWf {frag : Frag} (hg : FragGrows frag) (hf : FragRelax frag)
    {ir : PackedIrProg} {env : SliceEnv} {pc cu pcEnd cuEnd len : Nat}
    (hr : Run frag ir env pc cu pcEnd cuEnd len) :
    ∀ (tk : EmitTasks) (b : CodeBuf), (goE ir env pc cu len tk b).cb.bytes.size < 2 ^ 32 →
      X64RelaxFixupsWf b → X64RelaxFixupsWf (goE ir env pc cu len tk b).cb := by
  induction hr with
  | nil pc cu => intro tk b _ h; exact h
  | @cons pc cu pcEnd cuEnd len hlt hnum hfrag htail ih =>
    intro tk b
    rw [go_succ ir env pc cu len tk b hlt, opSlotAdvance_eq_slotSpan]
    intro hsize h
    have hmono := (laid_run hg htail 0 (sliceOp ir env pc cu tk b).toEmitTasks
      (sliceOp ir env pc cu tk b).cb).2.1
    exact ih _ _ hsize (hf ir env pc cu tk b hfrag hlt (by omega) h)

/-- **An ordinary block keeps the buffer well formed for relaxation.** For the block of
    `block_layout`, `emitX64Block` takes a cursor satisfying `X64RelaxFixupsWf` to one
    satisfying it, as long as the result stays below 4 GiB. -/
theorem block_relaxWf {frag : Frag} (hg : FragGrows frag) (hf : FragRelax frag)
    (ir : PackedIrProg) (plan : MachPlan) (st : EmitState) (i : Nat) (blk : MachBlock)
    (next? : Option Nat) (m : Meter.At) (kind : SliceKind) (body : Option UInt32)
    (route : Option (UInt32 × Meter.At)) (xmm : X64Xmm.Plan) {pcJ cuJ len : Nat} {off : Int16}
    (hin : (X64Xmm.hint xmm blk.startPc.toNat).incoming = 0)
    (hs : blk.slices.isEmpty = true)
    (hrun : Run frag ir (blockEnv plan blk m.paid xmm) blk.startPc.toNat 0 pcJ cuJ len)
    (hja : ir.getSlot pcJ = .ja off) (hpcJ : pcJ < blk.endPc.toNat)
    (hend : blk.endPc.toNat ≤ pcJ + 1) (h : X64RelaxFixupsWf st.cb)
    (hsize : (emitX64Block ir plan st i blk next? m kind body route xmm).cb.bytes.size < 2 ^ 32) :
    X64RelaxFixupsWf (emitX64Block ir plan st i blk next? m kind body route xmm).cb := by
  have hlen := hrun.len_le
  have hfuel : blk.endPc.toNat - blk.startPc.toNat + 1 =
      ((blk.endPc.toNat - blk.startPc.toNat + 1 - len - 1) + 1) + len := by omega
  obtain ⟨hgo, hszJ, _⟩ := laid_run hg hrun
    ((blk.endPc.toNat - blk.startPc.toNat + 1 - len - 1) + 1)
    (meterState st blk m).toEmitTasks (meterState st blk m).cb
  have hszJ' : (meterState st blk m).cb.bytes.size ≤
      (jaState ir plan st blk m xmm len).cb.bytes.size := hszJ
  have hrunJ : (jaState ir plan st blk m xmm len).cb.bytes.size < 2 ^ 32 →
      X64RelaxFixupsWf (meterState st blk m).cb →
      X64RelaxFixupsWf (jaState ir plan st blk m xmm len).cb :=
    run_relaxWf hg hf hrun (meterState st blk m).toEmitTasks (meterState st blk m).cb
  have hfragJ : jaFrag ir (blockEnv plan blk m.paid xmm) pcJ (ir.getSlot pcJ) := ⟨off, hja⟩
  have hszR := (fragGrows_ja ir (blockEnv plan blk m.paid xmm) pcJ cuJ
    (jaState ir plan st blk m xmm len).toEmitTasks (jaState ir plan st blk m xmm len).cb
    hfragJ hpcJ).1
  have hrelR := fragRelax_ja ir (blockEnv plan blk m.paid xmm) pcJ cuJ
    (jaState ir plan st blk m xmm len).toEmitTasks (jaState ir plan st blk m xmm len).cb
    hfragJ hpcJ
  have hS : emitOrdinaryBlock ir plan
      ((st.markTargetHere blk.startPc).withCb fun b => b.markPc blk.startPc.toNat)
      blk m kind body route xmm =
      sliceOp ir (blockEnv plan blk m.paid xmm) pcJ cuJ
        (jaState ir plan st blk m xmm len).toEmitTasks
        (jaState ir plan st blk m xmm len).cb := by
    rw [emitOrdinaryBlock_empty ir plan _ blk m kind body route xmm hs, hfuel, hgo]
    exact go_last ir (blockEnv plan blk m.paid xmm) pcJ cuJ _ _ _ hpcJ (by rw [hja]; exact hend)
  have hR := emitX64Block_ordinary ir plan st i blk next? m kind body route xmm hin
  rw [hS] at hR
  generalize emitX64Block ir plan st i blk next? m kind body route xmm = R at hR hsize ⊢
  generalize sliceOp ir (blockEnv plan blk m.paid xmm) pcJ cuJ
    (jaState ir plan st blk m xmm len).toEmitTasks (jaState ir plan st blk m xmm len).cb = rJ
    at hR hszR hrelR
  have hRcb : R.cb = rJ.cb ∨ ∃ tid tgt, R.cb = emitLocalBranch rJ.cb none tid tgt := by
    rw [hR]
    split
    · exact Or.inl rfl
    · exact Or.inr ⟨_, _, withCb_cb _ _⟩
  have hszL : ∀ tid tgt, rJ.cb.bytes.size + 2 ≤ (emitLocalBranch rJ.cb none tid tgt).bytes.size := by
    intro tid tgt
    rw [emitLocalBranch_none]
    split
    · rw [emitBackEdge_size]; exact Nat.le_refl _
    · rw [emitJmpRelaxFixup_size]; omega
  have hszRR : rJ.cb.bytes.size ≤ R.cb.bytes.size := by
    rcases hRcb with e | ⟨tid, tgt, e⟩
    · rw [e]; exact Nat.le_refl _
    · rw [e]; have := hszL tid tgt; omega
  have hHcb : ((st.markTargetHere blk.startPc).withCb fun b => b.markPc blk.startPc.toNat).cb =
      st.cb.markPc blk.startPc.toNat := by
    rw [withCb_cb, markTargetHere_cb]
  have hszM : ((st.markTargetHere blk.startPc).withCb fun b => b.markPc blk.startPc.toNat).cb.bytes.size ≤
      (meterState st blk m).cb.bytes.size :=
    (meter_emit_layout ((st.markTargetHere blk.startPc).withCb fun b => b.markPc blk.startPc.toNat) m).1
  rw [hHcb] at hszM
  have hszH : (st.cb.markPc blk.startPc.toNat).bytes.size = st.cb.bytes.size := by
    rw [markPc_bytes]
  have hH : X64RelaxFixupsWf (st.cb.markPc blk.startPc.toNat) :=
    relaxWf_of_pure h (CodeBuf.isPrefix_markPc _ _) (markPc_fixups _ _) (by omega)
  have hM : X64RelaxFixupsWf (meterState st blk m).cb :=
    meter_emit_relaxWf _ m (by rw [hHcb]; exact hH)
      (by change (meterState st blk m).cb.bytes.size < _; omega)
  have hJ := hrunJ (by omega) hM
  have hrJ := hrelR (by omega) hJ
  rcases hRcb with e | ⟨tid, tgt, e⟩
  · rw [e]; exact hrJ
  · rw [e] at hsize ⊢
    exact relaxWf_emitLocalBranch hrJ none tid tgt hsize

#trjitt_verify_axioms go_succ
#trjitt_verify_axioms go_done
#trjitt_verify_axioms go_last
#trjitt_verify_axioms covered_pure
#trjitt_verify_axioms fragGrows_covered
#trjitt_verify_axioms fragQuiet_covered
#trjitt_verify_axioms fragUnit_covered
#trjitt_verify_axioms fragGrows_ja
#trjitt_verify_axioms Run.len_le
#trjitt_verify_axioms Run.cu_eq
#trjitt_verify_axioms laid_run
#trjitt_verify_axioms run_quiet
#trjitt_verify_axioms boundOffset_markTargetHere
#trjitt_verify_axioms meter_emit_targets
#trjitt_verify_axioms meter_emit_tasks_noLook
#trjitt_verify_axioms meter_emit_layout
#trjitt_verify_axioms emitX64Block_ordinary
#trjitt_verify_axioms emitOrdinaryBlock_empty
#trjitt_verify_axioms endsUnit_ja
#trjitt_verify_axioms block_layout
#trjitt_verify_axioms trace_run_off
#trjitt_verify_axioms trace_exit_off
#trjitt_verify_axioms block_trace
#trjitt_verify_axioms coveredBlock_trace
#trjitt_verify_axioms coveredBlock_trace_compiled
#trjitt_verify_axioms relaxWf_of_ext_count
#trjitt_verify_axioms relaxWf_push
#trjitt_verify_axioms relaxWf_emitBackEdge
#trjitt_verify_axioms relaxWf_emitLocalBranch
#trjitt_verify_axioms meter_emit_relaxWf
#trjitt_verify_axioms fragRelax_covered
#trjitt_verify_axioms fragRelax_ja
#trjitt_verify_axioms run_relaxWf
#trjitt_verify_axioms block_relaxWf
#trjitt_verify_axioms compileX64_code
#trjitt_verify_axioms compileX64CodeBuf_fixups
#trjitt_verify_axioms ext_of_same
#trjitt_verify_axioms relaxWf_of_same

end Trjitt.Backend.X64LayoutProofs
