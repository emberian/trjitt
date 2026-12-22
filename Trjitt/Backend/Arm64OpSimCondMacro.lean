import Trjitt.Backend.Arm64OpSimMacro

/-!
# ARM64 simulation of the selecting macros

`condSlot` lists the macros whose price depends on the data: `csel64`, `boolCset64`, `satSub64`, `uMin64` and
`uMax64`. The block header debits the larger price, and the macro's last words give the difference back.
`sim_condMacro` runs each of them from its place in the relocated image.

`Appends.rebase` takes a specification of an emitter over an unpatched buffer to the relocated image: such an
emitter appends the same bytes to every buffer, so it may as well have started from a prefix of the image.
-/

namespace Trjitt.Backend.Arm64OpSimMacro

open BitVec
open Trjitt.Sbpf
open Trjitt.Ir
open Trjitt.Tactics
open Trjitt.Tactics.LnsymSim
open Trjitt.Tactics.FrameSpec
open Trjitt.Emit.Arm64Encoder
open Trjitt.Emit.Arm64Stepper
open Trjitt.Emit.Arm64BranchFrames
open Trjitt.Emit
open Trjitt.Backend.BitVecBridges hiding uint64_toUInt32_toBitVec
open Trjitt.Backend.Arm64Emit
open Trjitt.Backend.Arm64ProofBase
open Trjitt.Backend.Arm64CoreSpecs
open Trjitt.Backend.Arm64MacroProofs
open Trjitt.Backend.Arm64MemCallProofs
open Trjitt.Backend.TargetCfgSim
open Trjitt.Backend.Arm64OpSim
open Trjitt.Backend.Arm64SliceSim
open Trjitt.Backend.Arm64OpSimAlu
open Trjitt.Backend.X64OpSim (wroteSpan decodeMacroCu_pos)
open Trjitt.Backend.X64OpSimMacro (MacroCond guest_macroCond cselTaken csetTaken macroCost_le macroCost_pos cu_refund_span)
open Trjitt.Backend.Arm64ExtStepper
open Trjitt.Backend.Arm64IsaLemmas (sbpfGpr xCu xTmp1 xTmp2 sbpfGpr_ne_31 sbpfGpr_ne_xTmp1 sbpfGpr_ne_xTmp2 sbpfGpr_ne_xCu sbpfGpr_inj)

/-! ## 1. Emitters that only append -/

/-- `f` appends the same bytes to every buffer and records no fixup. -/
def Appends (f : CodeBuf → CodeBuf) : Prop :=
  ∃ ws : List UInt8, ∀ b, (f b).bytes = CodeBuf.pushBytes b.bytes ws ∧ (f b).fixups = b.fixups

theorem Appends.id : Appends fun b => b := ⟨[], fun _ => ⟨rfl, rfl⟩⟩

theorem Appends.word {f : CodeBuf → CodeBuf} (h : Appends f) (w : BitVec 32) : Appends fun b => (f b).emitArm64Word w := by
  obtain ⟨ws, h⟩ := h
  refine ⟨ws ++ CodeBuf.u32LEBytes (UInt32.ofBitVec w), fun b => ⟨?_, (h b).2⟩⟩
  rw [CodeBuf.pushBytes_append, ← (h b).1]
  show CodeBuf.appendWord _ _ = _
  rw [CodeBuf.appendWord_eq_pushWord]
  rfl

theorem Appends.ite {f g : CodeBuf → CodeBuf} {p : Prop} [Decidable p] (hf : Appends f) (hg : Appends g) : Appends fun b => if p then f b else g b := by
  by_cases h : p
  · simpa only [h, ↓reduceIte] using hf
  · simpa only [h, ↓reduceIte] using hg

theorem Appends.comp {f g : CodeBuf → CodeBuf} (hf : Appends f) (hg : Appends g) : Appends fun b => g (f b) := by
  obtain ⟨u, hu⟩ := hf
  obtain ⟨v, hv⟩ := hg
  exact ⟨u ++ v, fun b => ⟨by rw [(hv _).1, (hu b).1, CodeBuf.pushBytes_append], (hv _).2.trans (hu b).2⟩⟩

theorem appends_mov (rd : BitVec 5) (u : UInt64) : Appends fun b => emitMovImm64ToBuf b rd u := by
  unfold emitMovImm64ToBuf
  dsimp only
  repeat' first
    | exact .id
    | refine Appends.ite ?_ ?_
    | refine Appends.word ?_ _

theorem appends_cmp (cond : JmpCond) (lhs : BitVec 5) (isImm : Bool) (rhs : BitVec 5) (imm : Int32) :
    Appends fun b => (emitCmp64FlagsToBuf b cond lhs isImm rhs imm).1 := by
  unfold emitCmp64FlagsToBuf
  dsimp only
  cases isImm <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · by_cases h : (cond == .set) = true
    · simp only [h, ↓reduceIte]; exact Appends.id.word _
    · simp only [h, ↓reduceIte, Bool.false_eq_true]; exact Appends.id.word _
  · by_cases h : (cond == .set) = true
    · simp only [h, ↓reduceIte]; exact (appends_mov _ _).word _
    · simp only [h, ↓reduceIte, Bool.false_eq_true]
      by_cases h2 : (decide (0 ≤ imm.toInt) && decide (imm.toInt < 4096)) = true
      · simp only [h2, ↓reduceIte]; exact Appends.id.word _
      · simp only [h2, ↓reduceIte, Bool.false_eq_true]; exact (appends_mov _ _).word _

theorem appends_cu (c : BitVec 4) (cT cA : UInt8) : Appends fun b => emitCuDeltaToBuf b c cT cA := by
  unfold emitCuDeltaToBuf
  dsimp only
  repeat' first
    | exact .id
    | refine Appends.ite ?_ ?_
    | refine Appends.word ?_ _

/-- **The words of such an emitter in the relocated image** follow a prefix of the image. -/
theorem Appends.rebase {f : CodeBuf → CodeBuf} (hf : Appends f) {b cb : CodeBuf} {offs : Array UInt32} {i : Nat} (hw : CodeBufFixupsWf b)
    (hs : b.bytes.size = 4 * i) (ext : CodeBufExtends (f b) cb) :
    ∃ b0 : CodeBuf, b0.bytes.size = 4 * i ∧ CodeBuf.IsPrefix (f b0).bytes (applyArm64Fixups cb offs) := by
  obtain ⟨ws, h⟩ := hf
  have hsz : (f b).bytes.size = b.bytes.size + ws.length := by rw [(h b).1, CodeBuf.pushBytes_size]
  obtain ⟨-, e2, e3⟩ := emittedAt_final (offs := offs) hw hs (h b).2 (by omega) ext
  have hle : 4 * i + ws.length ≤ (applyArm64Fixups cb offs).size := by omega
  generalize applyArm64Fixups cb offs = img at *
  let p : ByteArray := ⟨img.data.extract 0 (4 * i)⟩
  have hsi : 4 * i ≤ img.data.size := by have : img.data.size = img.size := rfl; omega
  have hp : p.size = 4 * i := by show (img.data.extract 0 (4 * i)).size = _; rw [Array.size_extract, Nat.min_eq_left hsi, Nat.sub_zero]
  have hget : ∀ k, k < 4 * i → p.get! k = img.get! k := by
    intro k hk
    have h1 : k < (img.data.extract 0 (4 * i)).size := by show k < p.size; omega
    show (img.data.extract 0 (4 * i))[k]! = img.data[k]!
    rw [getElem!_pos _ k h1, getElem!_pos _ k (by omega), Array.getElem_extract]
    simp
  refine ⟨{ bytes := p, pcOffs := #[] }, hp, ?_⟩
  rw [(h _).1]
  refine ⟨by rw [CodeBuf.pushBytes_size]; show p.size + _ ≤ _; omega, fun k hk => ?_⟩
  rw [CodeBuf.pushBytes_size] at hk
  have hk : k < 4 * i + ws.length := by have : k < p.size + ws.length := hk; omega
  by_cases hlt : k < 4 * i
  · rw [(CodeBuf.isPrefix_pushBytes p ws).2 k (by omega)]
    exact (hget k hlt).symm
  · have q1 := (CodeBuf.sliceAt_pushBytes p ws).2 (k - 4 * i) (by omega)
    have q2 := (CodeBuf.sliceAt_pushBytes b.bytes ws).2 (k - 4 * i) (by omega)
    have q3 := e3 (k - 4 * i) (by omega)
    rw [(h b).1] at q3
    rw [hp, show 4 * i + (k - 4 * i) = k by omega] at q1
    rw [show 4 * i + (k - 4 * i) = k by omega] at q3
    exact q3.trans (q2.trans q1.symm)

/-! ## 2. The operations -/

/-- The selecting macros. A price of 16 is encoded as 0, which the words that settle the price do not read. -/
def condSlot : IrOpView → Bool
  | .macroOp .csel64 _ cT cA _ _ _ _ a0 _ => cT != 0 && cA != 0 && decide (((a0 >>> 16) &&& 0xFF).toUInt8.toNat < 11)
  | .macroOp .boolCset64 _ cT cA _ _ r2 _ _ _ => cT != 0 && cA != 0 && decide (r2.toNat < 11)
  | .macroOp .satSub64 _ cT cA _ _ _ _ _ _ | .macroOp .uMin64 _ cT cA _ _ _ _ _ _ | .macroOp .uMax64 _ cT cA _ _ _ _ _ _ => cT != 0 && cA != 0
  | _ => false

theorem condSlot_meta {op : IrOpView} (h : condSlot op = true) : opSlotStride op = op.slotSpan ∧ op.slotStride = op.slotSpan ∧ 1 ≤ op.maxCu := by
  cases op <;> simp only [condSlot, Bool.false_eq_true] at h
  rename_i span cT cA _ _ _ _ _ _
  have e : (span.toNat == 0) = (span == 0) := by
    by_cases hs : span = 0
    · subst hs; rfl
    · have : span.toNat ≠ 0 := fun e => hs (UInt8.toNat_inj.mp e)
      rw [beq_eq_false_iff_ne.mpr this, beq_eq_false_iff_ne.mpr hs]
  refine ⟨?_, ?_, Nat.le_trans (decodeMacroCu_pos cT) (Nat.le_max_left _ _)⟩
  · show (if span.toNat == 0 then 1 else span.toNat) = if span == 0 then 1 else span.toNat
    rw [e]
  · show (if span.toNat == 0 then 1 else span.toNat) = if span == 0 then 1 else span.toNat
    rw [e]

/-- What the last words give back is the debit less the price of the outcome. -/
theorem refund_eq {cT cA : UInt8} (h1 : cT ≠ 0) (h2 : cA ≠ 0) (t : Bool) :
    expectedCuRefund t cT cA = BitVec.ofNat 64 (max (decodeMacroCu cT) (decodeMacroCu cA) - (if t then decodeMacroCu cT else decodeMacroCu cA)) := by
  have d1 : decodeMacroCu cT = cT.toNat := by unfold decodeMacroCu; rw [if_neg (by simpa using h1)]
  have d2 : decodeMacroCu cA = cA.toNat := by unfold decodeMacroCu; rw [if_neg (by simpa using h2)]
  rw [d1, d2]
  unfold expectedCuRefund
  by_cases he : cT = cA
  · subst he; cases t <;> simp
  · rw [if_neg (by simpa using he)]
    by_cases hl : cT < cA
    · have hl' : cT.toNat < cA.toNat := UInt8.lt_iff_toNat_lt.mp hl
      rw [if_pos hl, UInt8.toNat_sub_of_le _ _ (UInt8.le_iff_toNat_le.mpr (by omega)), Nat.max_eq_right (by omega)]
      cases t <;> simp
    · have hl' : ¬ cT.toNat < cA.toNat := fun h => hl (UInt8.lt_iff_toNat_lt.mpr h)
      rw [if_neg hl, UInt8.toNat_sub_of_le _ _ (UInt8.le_iff_toNat_le.mpr (by omega)), Nat.max_eq_left (by omega)]
      cases t <;> simp

/-! ## 3. A slot -/

/-- One guest step whose price is at most the debit the block holds for it. -/
def ShortStep (base : BitVec 64) (img : ByteArray) (ir : PackedIrProg) (sys : SyscallHandler) (st : PackedIrState) (s : ArmState) (M n next j : Nat) : Prop :=
  ∃ c, c ≤ M ∧ SpanStep Quiet base img ir sys st s c n next j

/-- **Every macro of the list**, wherever its words sit in the relocated image. -/
theorem sim_condMacro (base : BitVec 64) {b cb : CodeBuf} {offs : Array UInt32} {env : EmitEnv} {i n : Nat} {ir : PackedIrProg} {sys : SyscallHandler}
    {st : PackedIrState} {s : ArmState} (hwf : OperandWf ir) (hm : condSlot (ir.getSlot st.vm.pc) = true) (hsize : st.vm.regs.size = 11)
    (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hfund : (((ir.getSlot st.vm.pc).maxCu : Nat) : Int) ≤ st.vm.cu.toInt) (hrel : Boundary s st (n + (ir.getSlot st.vm.pc).maxCu))
    (hw : CodeBufFixupsWf b) (hsz : b.bytes.size = 4 * i) (ext : CodeBufExtends (emitOpToBuf b env st.vm.pc (ir.getSlot st.vm.pc)) cb)
    (hat : AtWord base (applyArm64Fixups cb offs) i s) :
    ShortStep base (applyArm64Fixups cb offs) ir sys st s (ir.getSlot st.vm.pc).maxCu n (st.vm.pc + (ir.getSlot st.vm.pc).slotSpan)
      (i + measureOpWords env st.vm.pc (ir.getSlot st.vm.pc)) := by
  have hok := hwf _ hpc
  generalize hop : ir.getSlot st.vm.pc = op at hm hok hfund hrel ext ⊢
  have hcu : ¬ st.vm.cu ≤ 0 := by
    have := (condSlot_meta hm).2.2
    rw [Int64.le_iff_toInt_le]
    show ¬ st.vm.cu.toInt ≤ 0
    omega
  cases op with
  | macroOp kind span cT cA r0 r1 r2 r3 a0 a1 =>
    simp only [IrOpView.operandOk, Bool.and_eq_true] at hok
    obtain ⟨⟨hok, -⟩, -⟩ := hok
    -- from the host's result to the slot
    have finish : ∀ {v : UInt64} {taken : Bool} {m : UInt32} {W : Nat}, r0.toNat < 10 → cT ≠ 0 → cA ≠ 0 → MacroCond st.vm kind r1 r2 r3 a0 a1 v taken →
        Scratch m → (∀ j, j < 11 → j ≠ r0.toNat → Spares m (sbpfGpr j)) →
        (∃ t, StepN arm64HostMachine W s t ∧ Arm64Frame defaultZoneMap m 0 s t ∧ AtWord base (applyArm64Fixups cb offs) (i + W) t ∧
          r (.GPR (gprOf r0)) t = v.toBitVec ∧ r (.GPR xCu) t = r (.GPR xCu) s + expectedCuRefund taken cT cA) →
        ShortStep base (applyArm64Fixups cb offs) ir sys st s (IrOpView.macroOp kind span cT cA r0 r1 r2 r3 a0 a1).maxCu n
          (st.vm.pc + (IrOpView.macroOp kind span cT cA r0 r1 r2 r3 a0 a1).slotSpan) (i + W) := by
      intro v taken m W h0 n1 n2 hmc hsc hsp ⟨t, run, hf, ht, hv, hc⟩
      have hle := macroCost_le cT cA taken
      have hfund : ((max (decodeMacroCu cT) (decodeMacroCu cA) : Nat) : Int) ≤ st.vm.cu.toInt := hfund
      have hrel : Boundary s st (n + max (decodeMacroCu cT) (decodeMacroCu cA)) := hrel
      refine ⟨_, hle, wroteSpan st r0 v (st.vm.pc + (if span == 0 then 1 else span.toNat)) (if taken then decodeMacroCu cT else decodeMacroCu cA), t, W,
        guest_macroCond hmc hcu hpc hcold hop (by omega), rfl, rfl, by simp [wroteSpan, PackedIrState.setReg, VmState.setReg], rfl, run, ?_, ht, quietFrame hf hsc rfl, rfl, rfl,
        vmState_getReg_setReg_ne _ r0 10 v (fun h => by rw [← h] at h0; exact absurd h0 (by decide))⟩
      refine ⟨hf.err, ?_, fun k => ?_⟩
      · rw [hc, hrel.2.1, refund_eq n1 n2 taken]
        exact cu_refund_span st.vm.cu n _ _ hle
      · by_cases hk : k.val = r0.toNat
        · have hreg : k.val.toUInt8 = r0 := by
            apply UInt8.toNat_inj.mp
            show (UInt8.ofNat k.val).toNat = r0.toNat
            rw [UInt8.toNat_ofNat', hk]
            exact Nat.mod_eq_of_lt (by omega)
          have e : (wroteSpan st r0 v (st.vm.pc + (if span == 0 then 1 else span.toNat)) (if taken then decodeMacroCu cT else decodeMacroCu cA)).vm.getReg k.val.toUInt8 = v := by
            rw [hreg]; exact vmState_getReg_setReg_self _ r0 v (by show r0.toNat < st.vm.regs.size; omega)
          rw [e, hk]; exact hv
        · have hne : k.val.toUInt8 ≠ r0 := fun h => hk (by
            rw [← h]
            show k.val = (UInt8.ofNat k.val).toNat
            rw [UInt8.toNat_ofNat']
            exact (Nat.mod_eq_of_lt (by omega)).symm)
          have e : (wroteSpan st r0 v (st.vm.pc + (if span == 0 then 1 else span.toNat)) (if taken then decodeMacroCu cT else decodeMacroCu cA)).vm.getReg k.val.toUInt8 =
              st.vm.getReg k.val.toUInt8 := vmState_getReg_setReg_ne _ r0 _ v hne
          rw [e, hf.gpr _ (hsp k.val k.isLt hk)]
          exact hrel.2.2 k
    have run : ∀ {W : Nat} {m : UInt32} {P : ArmState → ArmState → Prop},
        Arm64StepSpec stepi_arm64_ext defaultZoneMap W m 0 (fun s => CodeBuf.LoadedArm64 s base (applyArm64Fixups cb offs) ∧ r .PC s = wordAddr base i) P →
        ∃ t, StepN arm64HostMachine W s t ∧ Arm64Frame defaultZoneMap m 0 s t ∧ P s t := fun h => by
      obtain ⟨hf, hp⟩ := h.sound s hrel.1 hat
      exact ⟨_, stepN_arm64HostMachine_of_runSteps _ s, hf, hp⟩
    have base_mask : ∀ {x : UInt32}, r0.toNat < 10 → Scratch x → (∀ j, j < 11 → Spares x (sbpfGpr j)) →
        Scratch ((x ||| regBit (gprOf r0).toNat) ||| (regBit xCu.toNat ||| regBit xTmp2.toNat)) ∧
          ∀ j, j < 11 → j ≠ r0.toNat → Spares ((x ||| regBit (gprOf r0).toNat) ||| (regBit xCu.toNat ||| regBit xTmp2.toNat)) (sbpfGpr j) := by
      intro x h0 hx hj
      refine ⟨scratch_or (scratch_or hx (scratch_dst (by omega) (by omega))) (scratch_or scratch_cu (by unfold Scratch; decide)), fun j h1 h2 => ?_⟩
      exact spares_or (spares_or (hj j h1) (spares_regBit fun h => h2 (sbpfGpr_inj h1 (by omega) h.symm)))
        (spares_or (spares_regBit (Ne.symm (sbpfGpr_ne_xCu h1))) (spares_regBit (Ne.symm (sbpfGpr_ne_xTmp2 h1))))
    have flags : ∀ j, j < 11 → Spares flagsBit (sbpfGpr j) := fun j hj => spares_flags (sbpfGpr_ne_31 hj)
    have tmp : Scratch (regBit xTmp1.toNat ||| flagsBit) ∧ ∀ j, j < 11 → Spares (regBit xTmp1.toNat ||| flagsBit) (sbpfGpr j) :=
      ⟨scratch_or scratch_tmp1 scratch_flags, fun j hj => spares_or (spares_regBit (Ne.symm (sbpfGpr_ne_xTmp1 hj))) (flags j hj)⟩
    have val : ∀ {q : Reg}, q.toNat < 11 → UInt64.ofBitVec (r (.GPR (gprOf q)) s) = st.vm.getReg q := fun hq => by rw [boundaryReg hrel hq]
    have imm : (((a0 >>> 8) &&& 1) != 0) = (((a0 >>> 8) &&& 1) == 1) := by
      have h : ∀ x : UInt32, ((x &&& 1) != 0) = ((x &&& 1) == 1) := by
        intro x
        have h2 : (x &&& 1).toNat = x.toNat % 2 := by rw [UInt32.toNat_and]; exact Nat.and_one_is_mod _
        rcases Nat.mod_two_eq_zero_or_one x.toNat with h | h <;> rw [h] at h2
        · rw [show x &&& 1 = 0 from UInt32.toNat_inj.mp h2]; rfl
        · rw [show x &&& 1 = 1 from UInt32.toNat_inj.mp h2]; rfl
      exact h _
    cases kind <;> simp only [condSlot, Bool.false_eq_true] at hm <;>
      simp only [macroOperandOk, wregOk, rregOk, Bool.and_eq_true, decide_eq_true_eq] at hok
    case csel64 =>
      simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hm
      have ap : Appends fun b => emitMacroToBuf b .csel64 cT cA r0 r1 r2 r3 a0 a1 0 true := by
        unfold emitMacroToBuf
        have e : ∀ b b' : CodeBuf, (emitCmp64FlagsToBuf b (jmpCondOfU8 (a0 &&& 0xFF).toUInt8) (gprOf r1) (((a0 >>> 8) &&& 1) != 0) (gprOf ((a0 >>> 16) &&& 0xFF).toUInt8) (Int32.ofUInt32 a1)).2 =
            (emitCmp64FlagsToBuf b' (jmpCondOfU8 (a0 &&& 0xFF).toUInt8) (gprOf r1) (((a0 >>> 8) &&& 1) != 0) (gprOf ((a0 >>> 16) &&& 0xFF).toUInt8) (Int32.ofUInt32 a1)).2 := by
          intro b b'; unfold emitCmp64FlagsToBuf; dsimp only; repeat' split
          all_goals rfl
        have q := ((appends_cmp (jmpCondOfU8 (a0 &&& 0xFF).toUInt8) (gprOf r1) (((a0 >>> 8) &&& 1) != 0) (gprOf ((a0 >>> 16) &&& 0xFF).toUInt8) (Int32.ofUInt32 a1)).word
          (encodeCsel64 (gprOf r0) (gprOf r2) (gprOf r3) (emitCmp64FlagsToBuf b (jmpCondOfU8 (a0 &&& 0xFF).toUInt8) (gprOf r1) (((a0 >>> 8) &&& 1) != 0) (gprOf ((a0 >>> 16) &&& 0xFF).toUInt8) (Int32.ofUInt32 a1)).2)).comp
          (appends_cu (emitCmp64FlagsToBuf b (jmpCondOfU8 (a0 &&& 0xFF).toUInt8) (gprOf r1) (((a0 >>> 8) &&& 1) != 0) (gprOf ((a0 >>> 16) &&& 0xFF).toUInt8) (Int32.ofUInt32 a1)).2 cT cA)
        obtain ⟨ws, q⟩ := q
        refine ⟨ws, fun b2 => ?_⟩
        dsimp only at q ⊢
        rw [e b2 b]
        exact q b2
      obtain ⟨b0, h1, h2⟩ := ap.rebase (offs := offs) hw hsz ext
      obtain ⟨t, h3, h4, h5, h6, h7, h8⟩ := run (emitMacroToBuf_csel64_spec defaultZoneMap base _ b0 i cT cA r0 r1 r2 r3 a0 a1 0 true (by omega) hok.1.1.1.2 hok.1.1.2 hok.1.2 hm.2 h1 h2)
      obtain ⟨m1, m2⟩ := base_mask hok.1.1.1.1 tmp.1 tmp.2
      refine finish hok.1.1.1.1 hm.1.1 hm.1.2 (.csel64 _ _ _ _ _) m1 m2 ⟨t, h3, h4, ⟨h5, h6⟩, ?_, ?_⟩
      · rw [h7, val hok.1.1.1.2, val hm.2, imm, boundaryReg hrel hok.1.1.2, boundaryReg hrel hok.1.2]
        unfold cselTaken
        split <;> (split <;> rfl)
      · rw [h8, val hok.1.1.1.2, val hm.2, imm]
        rfl
    case boolCset64 =>
      simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hm
      have ap : Appends fun b => emitMacroToBuf b .boolCset64 cT cA r0 r1 r2 r3 a0 a1 0 true := by
        unfold emitMacroToBuf
        have e : ∀ b b' : CodeBuf, (emitCmp64FlagsToBuf b (jmpCondOfU8 (a0 &&& 0xFF).toUInt8) (gprOf r1) (((a0 >>> 8) &&& 1) != 0) (gprOf r2) (Int32.ofUInt32 a1)).2 =
            (emitCmp64FlagsToBuf b' (jmpCondOfU8 (a0 &&& 0xFF).toUInt8) (gprOf r1) (((a0 >>> 8) &&& 1) != 0) (gprOf r2) (Int32.ofUInt32 a1)).2 := by
          intro b b'; unfold emitCmp64FlagsToBuf; dsimp only; repeat' split
          all_goals rfl
        generalize hc : (emitCmp64FlagsToBuf b (jmpCondOfU8 (a0 &&& 0xFF).toUInt8) (gprOf r1) (((a0 >>> 8) &&& 1) != 0) (gprOf r2) (Int32.ofUInt32 a1)).2 = c
        have q := ((appends_cmp (jmpCondOfU8 (a0 &&& 0xFF).toUInt8) (gprOf r1) (((a0 >>> 8) &&& 1) != 0) (gprOf r2) (Int32.ofUInt32 a1)).word
          (encodeCset64 (gprOf r0) (if (((a0 >>> 16) &&& 1) == 1) = true then c ^^^ 1#4 else c))).comp (appends_cu c cT cA)
        obtain ⟨ws, q⟩ := q
        refine ⟨ws, fun b2 => ?_⟩
        dsimp only at q ⊢
        rw [(e b2 b).trans hc]
        exact q b2
      obtain ⟨b0, h1, h2⟩ := ap.rebase (offs := offs) hw hsz ext
      obtain ⟨t, h3, h4, h5, h6, h7, h8⟩ := run (emitMacroToBuf_boolCset64_spec defaultZoneMap base _ b0 i cT cA r0 r1 r2 r3 a0 a1 0 true (by omega) hok.1.2 hm.2 h1 h2)
      obtain ⟨m1, m2⟩ := base_mask hok.1.1 tmp.1 tmp.2
      refine finish hok.1.1 hm.1.1 hm.1.2 (.boolCset64 _ _ _ _ _) m1 m2 ⟨t, h3, h4, ⟨h5, h6⟩, ?_, ?_⟩
      · rw [h7, val hok.1.2, val hm.2, imm]
        unfold csetTaken
        split <;> (split <;> rfl)
      · rw [h8, val hok.1.2, val hm.2, imm]
        rfl
    case satSub64 =>
      simp only [Bool.and_eq_true, bne_iff_ne] at hm
      have ap : Appends fun b => emitMacroToBuf b .satSub64 cT cA r0 r1 r2 r3 a0 a1 0 true :=
        ((Appends.id.word (encodeSubsReg64 (gprOf r0) (gprOf r1) (gprOf r2))).word (encodeCsel64 (gprOf r0) (gprOf r0) 31#5 Cond.cs)).comp (appends_cu Cond.cs cT cA)
      obtain ⟨b0, h1, h2⟩ := ap.rebase (offs := offs) hw hsz ext
      obtain ⟨t, h3, h4, h5, h6, h7, h8⟩ := run (emitMacroToBuf_satSub64_spec defaultZoneMap base _ b0 i cT cA r0 r1 r2 r3 a0 a1 0 true (by omega) hok.1.2 hok.2 h1 h2)
      have m1 : Scratch (((regBit (gprOf r0).toNat ||| flagsBit) ||| regBit (gprOf r0).toNat) ||| (regBit xCu.toNat ||| regBit xTmp2.toNat)) :=
        scratch_or (scratch_or (scratch_or (scratch_dst (by omega) (by omega)) scratch_flags) (scratch_dst (by omega) (by omega))) (scratch_or scratch_cu (by unfold Scratch; decide))
      refine finish hok.1.1 hm.1 hm.2 (.satSub64 _ _ _ _ _) m1 (fun j j1 j2 => ?_) ⟨t, h3, h4, ⟨h5, h6⟩, ?_, ?_⟩
      · have q : Spares (regBit (gprOf r0).toNat) (sbpfGpr j) := spares_regBit fun h => j2 (sbpfGpr_inj j1 (by omega) h.symm)
        exact spares_or (spares_or (spares_or q (flags j j1)) q) (spares_or (spares_regBit (Ne.symm (sbpfGpr_ne_xCu j1))) (spares_regBit (Ne.symm (sbpfGpr_ne_xTmp2 j1))))
      · rw [h7, boundaryReg hrel hok.1.2, boundaryReg hrel hok.2]
        unfold satSub64 evalSatSub64
        by_cases h : st.vm.getReg r1 ≥ st.vm.getReg r2
        · rw [if_pos h, if_pos (show (st.vm.getReg r2).toBitVec ≤ (st.vm.getReg r1).toBitVec from h)]; rfl
        · rw [if_neg h, if_neg (show ¬ (st.vm.getReg r2).toBitVec ≤ (st.vm.getReg r1).toBitVec from h)]; rfl
      · rw [h8, boundaryReg hrel hok.1.2, boundaryReg hrel hok.2]
        rfl
    case uMin64 =>
      simp only [Bool.and_eq_true, bne_iff_ne] at hm
      have ap : Appends fun b => emitMacroToBuf b .uMin64 cT cA r0 r1 r2 r3 a0 a1 0 true :=
        ((Appends.id.word (encodeCmpReg64 (gprOf r1) (gprOf r2))).word (encodeCsel64 (gprOf r0) (gprOf r1) (gprOf r2) Cond.cc)).comp (appends_cu Cond.cc cT cA)
      obtain ⟨b0, h1, h2⟩ := ap.rebase (offs := offs) hw hsz ext
      obtain ⟨t, h3, h4, h5, h6, h7, h8⟩ := run (emitMacroToBuf_uMin64_spec defaultZoneMap base _ b0 i cT cA r0 r1 r2 r3 a0 a1 0 true (by omega) hok.1.2 hok.2 h1 h2)
      obtain ⟨m1, m2⟩ := base_mask hok.1.1 scratch_flags flags
      refine finish hok.1.1 hm.1 hm.2 (.uMin64 _ _ _ _ _) m1 m2 ⟨t, h3, h4, ⟨h5, h6⟩, ?_, ?_⟩
      · rw [h7, boundaryReg hrel hok.1.2, boundaryReg hrel hok.2]
        unfold uMin64
        by_cases h : st.vm.getReg r1 < st.vm.getReg r2
        · rw [if_pos h, if_pos (show (st.vm.getReg r1).toBitVec < (st.vm.getReg r2).toBitVec from h)]
        · rw [if_neg h, if_neg (show ¬ (st.vm.getReg r1).toBitVec < (st.vm.getReg r2).toBitVec from h)]
      · rw [h8, boundaryReg hrel hok.1.2, boundaryReg hrel hok.2]
        rfl
    case uMax64 =>
      simp only [Bool.and_eq_true, bne_iff_ne] at hm
      have ap : Appends fun b => emitMacroToBuf b .uMax64 cT cA r0 r1 r2 r3 a0 a1 0 true :=
        ((Appends.id.word (encodeCmpReg64 (gprOf r1) (gprOf r2))).word (encodeCsel64 (gprOf r0) (gprOf r1) (gprOf r2) Cond.hi)).comp (appends_cu Cond.hi cT cA)
      obtain ⟨b0, h1, h2⟩ := ap.rebase (offs := offs) hw hsz ext
      obtain ⟨t, h3, h4, h5, h6, h7, h8⟩ := run (emitMacroToBuf_uMax64_spec defaultZoneMap base _ b0 i cT cA r0 r1 r2 r3 a0 a1 0 true (by omega) hok.1.2 hok.2 h1 h2)
      obtain ⟨m1, m2⟩ := base_mask hok.1.1 scratch_flags flags
      refine finish hok.1.1 hm.1 hm.2 (.uMax64 _ _ _ _ _) m1 m2 ⟨t, h3, h4, ⟨h5, h6⟩, ?_, ?_⟩
      · rw [h7, boundaryReg hrel hok.1.2, boundaryReg hrel hok.2]
        unfold uMax64
        by_cases h : st.vm.getReg r1 > st.vm.getReg r2
        · rw [if_pos h, if_pos (show (st.vm.getReg r2).toBitVec < (st.vm.getReg r1).toBitVec from h)]
        · rw [if_neg h, if_neg (show ¬ (st.vm.getReg r2).toBitVec < (st.vm.getReg r1).toBitVec from h)]
      · rw [h8, boundaryReg hrel hok.1.2, boundaryReg hrel hok.2]
        rfl
  | _ => simp only [condSlot, Bool.false_eq_true] at hm

#trjitt_verify_axioms Appends.rebase
#trjitt_verify_axioms sim_condMacro

end Trjitt.Backend.Arm64OpSimMacro
