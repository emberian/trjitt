import Trjitt.Backend.Arm64ColdBroke
import Trjitt.Backend.Arm64ColdCalls
import Trjitt.Backend.X64ColdMidTable

/-!
# The slot-to-slot stepper of a compiled ARM64 program

`Setting.mid` is that part of the stepper in the image, `Setting.look` the lookup of a slot, `Setting.push` the frame its call sequence pushes.
`Setting.word` reads the word of a slot of the program's own text through the pc table, `Setting.leader` the code of a block.
-/

namespace Trjitt.Backend.Arm64Cold
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

open BitVec
open Trjitt.Sbpf Trjitt.Ir Trjitt.Tactics.FrameSpec Trjitt.Tactics.LnsymSim
open Trjitt.Emit.Arm64Encoder Trjitt.Emit.MemAndCallSim Trjitt.Emit.Arm64Stepper Trjitt.Emit.Arm64BranchFrames
open Trjitt.Backend.Arm64Emit Trjitt.Backend.Arm64ColdStepper Trjitt.Backend.ColdOp Trjitt.Backend.TargetCfgSim Trjitt.Backend.Arm64Relocation
open Trjitt.Backend.Arm64HostOracle Trjitt.Backend.Arm64SlowMem Trjitt.Backend.Arm64ProgramSim Trjitt.Backend.Arm64Call
open Trjitt.Backend.Arm64MemCallProofs (AtWord Boundary)
open Trjitt.Backend.Arm64ProofBase Trjitt.Backend.Arm64OpSimAlu
open Trjitt.Backend.Arm64Driver hiding set_size set_get set_get_ne
open Trjitt.Backend.X64HostOracle (HostLayout HostSide)
open Trjitt.Backend.X64ColdSim (Sits Sits.slice TokAt tokAt_of_slice)
open Trjitt.Backend.Arm64IsaLemmas (xTmp1 xTmp2 xTmp3 xCtx xCu xWin0 xWin1 xCallDepth xFrameTop sbpfGpr)

open_private Trjitt.Backend.Arm64ColdStepper.emitArm64MidCallPush from Trjitt.Backend.Arm64ColdStepper

set_option maxHeartbeats 400000
set_option maxRecDepth 16384
set_option autoImplicit false

variable {ir : PackedIrProg} {plan : MachPlan} {env : HostEnv} {sys : SyscallHandler} {base sp ra fb : BitVec 64} {H : HostCallContract ir.version env sys}

/-! ## A segment of a listed emission -/

theorem grew_emitL (n : Nat) (is : List L) : ∀ p : Out, Grew p.1 (emitL n is p).1 := by
  induction is with
  | nil => intro p; exact .refl _
  | cons x is ih =>
    intro p
    refine Grew.trans ?_ (ih _)
    cases x with
    | w op => exact inferInstanceAs (Grew p.1 (p.1.emitArm64Word op))
    | fx op tgt kind => exact inferInstanceAs (Grew p.1 (emitFixupWord p.1 op tgt kind))
    | mv rd u => exact inferInstanceAs (Grew p.1 (emitMovImm64ToBuf p.1 rd u))
    | lab k => exact .refl _
    | al => exact .refl _

/-- The buffer in front of a plain segment. -/
theorem seg_host {n k0 : Nat} {A S B : List L} (hS : plain S = true) {b : CodeBuf} {o : Array UInt32} {cb : CodeBuf} (hw : CodeBufFixupsWf b) (hz : b.bytes.size = 4 * k0) (hs : cb.bytes.size < 2 ^ 32)
    (ext : CodeBufExtends (emitL n (A ++ (S ++ B)) (b, o)).1 cb) : ∃ b', CodeBufFixupsWf b' ∧ b'.bytes.size = 4 * (k0 + len A) ∧ CodeBufExtends (codeOf S b') cb := by
  rw [emitL_append, emitL_append] at ext
  have g2 := grew_emitL n B (emitL n S (emitL n A (b, o)))
  have e2 := (g2.ext (Nat.lt_of_le_of_lt ext.bytesPrefix.1 hs)).trans ext
  have g1 := grew_emitL n S (emitL n A (b, o))
  have g0 := grew_emitL n A (b, o)
  refine ⟨(emitL n A (b, o)).1, g0.wf (Nat.lt_of_le_of_lt (Nat.le_trans g1.le e2.bytesPrefix.1) hs) hw, by rw [emitL_size]; show b.bytes.size + _ = _; omega, ?_⟩
  have := codeOf_eq hS n (emitL n A (b, o)).1 (emitL n A (b, o)).2
  rw [show emitL n S (emitL n A (b, o)) = _ from this] at e2
  exact e2

/-! ## The configuration -/

/-- What the stepper knows of the program. -/
abbrev theMc (ir : PackedIrProg) (plan : MachPlan) : Arm64ColdMidConfig :=
  { ver := plan.version, cfg := plan.cfg, numSlots := ir.numSlots, hasSyscalls := plan.hasSyscalls, helperResolvePc := fid plan 28, helperCalleeRet := fid plan 11, helperSyscall := fid plan 10
    epOk := fid plan 0, epCallDepth := fid plan 4, epInvalidCall := fid plan 5, epOverrun := fid plan 6, epSyscallAbort := fid plan 7 }

theorem mid_some (hcr : plan.hasCallReg = true) : (drvPar ir plan).mid = some (theMc ir plan) := by
  show midCfg ir plan = _
  unfold midCfg
  exact ite_eq_left hcr

theorem stepper_of (hcr : plan.hasCallReg = true) : HasStepper ir plan := by unfold HasStepper; rw [hcr, Bool.or_true]

/-- The table's word for a slot. -/
abbrev entOf (ir : PackedIrProg) (plan : MachPlan) (pc : Nat) : BitVec 32 := (tableWord ir plan pc).toBitVec

/-- Where the targets land. -/
abbrev Tf (ir : PackedIrProg) (plan : MachPlan) : UInt32 → Nat := wordOf (fin ir plan).2

theorem Setting.mid (X : Setting ir plan H base fb) (hcr : CallxLive ir plan) : MidAt base (image ir plan) (Tf ir plan) (coreN ir plan) (drvPar ir plan) (theMc ir plan) :=
  midAt_of (mid_some hcr.1) (Fits.stepper X.cov.fits X.cov.reloc (stepper_of hcr.1) base).1

/-- **The lookup of a slot.** -/
theorem Setting.look (X : Setting ir plan H base fb) (hcr : CallxLive ir plan) :
    Look env base (image ir plan) (Tf ir plan) (theMc ir plan).helperResolvePc (theMc ir plan).numSlots (entOf ir plan) (fidWord ir plan 27) := by
  obtain ⟨-, -, -, br, off, w, z, x, hoff⟩ := X.cov.fits.callx X.cov.reloc hcr.1
  have P := X.cov.fits.pcTable X.cov.reloc hcr.1 X.img X.wf
  exact ⟨fid plan 13, fid plan 27, off, _, hoff, rfl, placed_plain X.cov.reloc X.cov.fits.ids rfl w z (by rw [← resolve_code]; exact x), fun M hM => P.at X.wf hM⟩

/-- The stepper pushes the frame compiled code pushes. -/
theorem push_words (ver : Version) (cfg : AgaveConfig) (b : CodeBuf) : codeOf (callPushL ver cfg) b = bumpWords (frameWords b) (callStackBumpBytes ver cfg) :=
  (callPush_code ver cfg b).symm.trans rfl

/-- **The frame the call sequence pushes.** -/
theorem Setting.push (X : Setting ir plan H base fb) (hcr : CallxLive ir plan) {s : ArmState} (he : r .ERR s = .None)
    (hat : AtWord base (image ir plan) (Tf ir plan (lid (coreN ir plan) 18) + 3) s) (hsp : CheckSPAlignment s) (room : 64 ≤ (r (.GPR 31#5) s).toNat) :
    ∃ k t, StepN arm64HostMachine k s t ∧ AtWord base (image ir plan) (Tf ir plan (lid (coreN ir plan) 18) + 3 + len (callPushL plan.version plan.cfg)) t ∧
      Entered (callStackBumpBytes plan.version plan.cfg) s t := by
  obtain ⟨C, -, -, b, o, hw, hz, ext⟩ := Fits.stepper X.cov.fits X.cov.reloc (stepper_of hcr.1) base
  have code := X.cov.fits.code
  generalize hn : coreN ir plan = n at *
  have hP : (drvPar ir plan).mid = some (theMc ir plan) := mid_some hcr.1
  generalize hp : drvPar ir plan = P at *
  generalize hm : theMc ir plan = mc at *
  have hv : mc.ver = plan.version := by rw [← hm]
  have hc : mc.cfg = plan.cfg := by rw [← hm]
  -- the listing around the push
  obtain ⟨A0, B, eL⟩ : ∃ A0 B, coreL n P = (A0 ++ callA mc) ++ (callPushL mc.ver mc.cfg ++ B) := by
    refine ⟨headL (lid n) P ++ (casesL n 28 (alu64 (lid n 7) (lid n 11) (lid n 12)) ++ (casesL n 49 (alu32 (lid n 6) (lid n 11) (lid n 12)) ++
      (casesL n 65 (memL (lid n 27) (lid n 7) (lid n 8) (lid n 14) P.tl P.ts) ++ (midL n 81 mc (lid n) ++ (tailL (lid n) P ++ (takenL (lid n) ++ jumpL (lid n) P mc (81 + midCount mc (lid n)))))))),
      callB ++ (dispL (lid n) P mc (81 + midCount mc (lid n) + 2) ++ haltsL mc), ?_⟩
    unfold coreL
    rw [hP]
    unfold callL
    simp only [List.append_assoc]
  rw [eL] at C ext
  have hA : len (callA mc) = 3 := rfl
  have e18 : Tf ir plan (lid n 18) + 3 = fidWord ir plan 25 + len (A0 ++ callA mc) := by
    have := (lat_append.mp (lat_append.mp C).1).2
    unfold callA at this
    have h18 : wordOf (fin ir plan).2 (lid n 18) = fidWord ir plan 25 + len A0 := this.1
    rw [len_append, hA, show Tf ir plan (lid n 18) = _ from h18]; omega
  obtain ⟨b', w', z', x'⟩ := seg_host (callPush_plain mc.ver mc.cfg) hw hz code ext
  rw [hv, hc, push_words] at x'
  have z2 : (codeOf (callPushL plan.version plan.cfg) b').bytes.size = b'.bytes.size + 4 * len (callPushL plan.version plan.cfg) := emitL_size 0 _ (b', #[])
  rw [push_words] at z2
  rw [e18] at hat ⊢
  have h0 : Arm64OpSimAlu.Here base (image ir plan) b' (fidWord ir plan 25 + len (A0 ++ callA mc)) s := ⟨he, w', z', hat⟩
  have gb : Grew (frameWords b') (bumpWords (frameWords b') (callStackBumpBytes plan.version plan.cfg)) := by unfold bumpWords; grow
  have x1 := (gb.ext (Nat.lt_of_le_of_lt x'.bytesPrefix.1 code)).trans x'
  have hw := X.cov.wf
  have hbump : callStackBumpBytes plan.version plan.cfg < 2 ^ 64 := by
    have := hw.frameSize_lt
    rw [(vers X).1, (vers X).2]
    unfold callStackBumpBytes
    (repeat' split) <;> omega
  obtain ⟨k2, t2, st2, h2, P2, sp2, dp2, o2⟩ := frame_host h0 x1 hsp room
  obtain ⟨m3, t3, h3, x3, y3, o3⟩ := bump_host hbump h2 x'
  obtain ⟨k3, rn3⟩ := h3.run
  have hz3 := h3.here.pos
  refine ⟨_, t3, st2.trans rn3, ?_, h3.here.err, P2.congr rfl h3.frame.mem_eq_of_pure (fun _ _ => rfl), h3.frame.sp.trans sp2, ?_, ?_, ?_, fun rn a1 a2 a3 a4 a5 => ?_⟩
  · have e : fidWord ir plan 25 + len (A0 ++ callA mc) + 5 + bumpLen (callStackBumpBytes plan.version plan.cfg) = fidWord ir plan 25 + len (A0 ++ callA mc) + len (callPushL plan.version plan.cfg) := by omega
    exact e ▸ h3.here.at'
  · rw [o3 _ (by decide) (by decide) (by decide), dp2]
  · rw [x3, o2 _ (by decide) (by decide)]
  · rw [y3, o2 _ (by decide) (by decide)]
  · rw [o3 rn a3 a4 a5, o2 rn a1 a2]

/-! ## The way in -/

/-- The cold entry of an indirect call. -/
def midEntryL (core : UInt32) : List L := ws [movR 13#5 16#5, movR 14#5 17#5, movz 15#5 2#16 0#2, movz 17#5 0#16 0#2] ++ [bTo core]

theorem midEntry_code (b : CodeBuf) (core : UInt32) : emitArm64ColdMidEntry b core = codeOf (midEntryL core) b := rfl

theorem Setting.midEntry (X : Setting ir plan H base fb) (hcr : CallxLive ir plan) : LAt base (image ir plan) (Tf ir plan) (fin ir plan).2.size (fidWord ir plan 27) (midEntryL (fid plan 25)) := by
  obtain ⟨-, -, ⟨be, w, z, x⟩, -⟩ := X.cov.fits.callx X.cov.reloc hcr.1
  exact placed_plain X.cov.reloc X.cov.fits.ids rfl w z (by rw [← midEntry_code]; exact x)

/-! ## The text -/

/-- The word of a slot of the program's text. -/
def textTok (ir : PackedIrProg) (pc : Nat) : Token :=
  if (ir.getSlot pc == .empty) = true then emptyWord else match decodeAtWithMode ir.version ir.rawText pc ir.version.staticSyscalls with
    | .ok i => midWord ir i
    | .error _ => emptyWord

/-- What the planner's table says of the slots in the middle of a block. -/
structure TableText (ir : PackedIrProg) (plan : MachPlan) : Prop where
  size  : plan.callxTable.size = ir.numSlots
  small : ir.numSlots < 2 ^ 30
  empty : ∀ pc, pc < ir.numSlots → ir.isLeader pc = false → (ir.getSlot pc == .empty) = true → plan.callxTable[pc]! = .invalidTarget
  mid   : ∀ pc, pc < ir.numSlots → ir.isLeader pc = false → (ir.getSlot pc == .empty) = false → ∃ q c, plan.callxTable[pc]! = .coldMidBlock q c ∧ q.toNat = pc

theorem cold_tag {i : UInt32} (h : i.toNat < 2 ^ 29) : (0x80000000 ||| i : UInt32).toBitVec.msb = true ∧ ((0x80000000 ||| i : UInt32).toBitVec &&& 0x7FFFFFFF#32).toNat = i.toNat := by
  have hn : (0x80000000 ||| i : UInt32).toBitVec.toNat = 2 ^ 31 + i.toNat := by
    show (0x80000000 ||| i : UInt32).toNat = _
    rw [UInt32.toNat_or, show (0x80000000 : UInt32).toNat = 2 ^ 31 * 1 from rfl, ← Nat.two_pow_add_eq_or_of_lt (by omega)]
  refine ⟨by rw [BitVec.msb_eq_decide, hn]; exact decide_eq_true (by omega), ?_⟩
  rw [BitVec.toNat_and, hn, show (0x7FFFFFFF#32 : BitVec 32).toNat = 2 ^ 31 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

/-- **The word of a slot in the middle of a block**, through the table. -/
theorem Setting.word (X : Setting ir plan H base fb) (hcr : CallxLive ir plan) (TT : TableText ir plan) {pc : Nat} (hpc : pc < ir.numSlots) (hl : ir.isLeader pc = false) :
    (entOf ir plan pc).msb = true ∧ TokAt (image ir plan) (4 * fidWord ir plan 26 + 8 * (entOf ir plan pc &&& 0x7FFFFFFF#32).toNat) (textTok ir pc) := by
  have F := X.cov.fits
  have code := F.code
  obtain ⟨-, sw, -, -⟩ := Fits.stepper F X.cov.reloc (stepper_of hcr.1) base
  have hsz : (image ir plan).size < 2 ^ 32 := by rw [show (image ir plan).size = (fin ir plan).1.bytes.size from applyArm64Fixups_size _ _]; exact code
  have hw : (thePool ir plan).words.size < 2 ^ 32 := by have := sw.1; omega
  have em : midPool ir plan (cold ir plan).pool = (cold ir plan).pool.addMidEntries ir plan.callxTable := by unfold midPool; exact ite_eq_left hcr.1
  have hle := (midPool_le ir plan).words.1
  have D : Dict (cold ir plan).pool := F.coldGood.dict (by omega)
  have hw' : ((cold ir plan).pool.addMidEntries ir plan.callxTable).1.words.size < 2 ^ 32 := by rw [← em]; exact hw
  obtain ⟨hO, hE, hZ⟩ := midEntries_spec ir plan.callxTable.size (fun pc => match plan.callxTable[pc]! with | .coldMidBlock .. => true | _ => false) D hw'
  have eO : ((cold ir plan).pool.addMidEntriesBy ir plan.callxTable.size (fun pc => match plan.callxTable[pc]! with | .coldMidBlock .. => true | _ => false)) = midPool ir plan (cold ir plan).pool := em.symm
  rw [eO] at hO hE hZ
  have fin' : ∀ {i : UInt32} {tok : Token}, tableWord ir plan pc = 0x80000000 ||| i → i.toNat < 2 ^ 29 → CodeBuf.SliceAt (thePool ir plan).words (8 * i.toNat) (tokBytes tok) → tok = textTok ir pc →
      (entOf ir plan pc).msb = true ∧ TokAt (image ir plan) (4 * fidWord ir plan 26 + 8 * (entOf ir plan pc &&& 0x7FFFFFFF#32).toNat) (textTok ir pc) := by
    rintro i tok e hi hs rfl
    obtain ⟨t1, t2⟩ := cold_tag hi
    unfold entOf
    rw [e, t2]
    exact ⟨t1, tokAt_of_slice (sw.slice hs)⟩
  have hlt : pc < plan.callxTable.size := by rw [TT.size]; exact hpc
  cases he : ir.getSlot pc == .empty with
  | true =>
    refine fin' (tok := emptyWord) ?_ hE hZ (by unfold textTok; rw [he]; rfl)
    unfold tableWord pcWord
    rw [ite_eq_left hlt, TT.empty pc hpc hl he]
  | false =>
    obtain ⟨q, c, hq, hqn⟩ := TT.mid pc hpc hl he
    have hsize : pc < (midPool ir plan (cold ir plan).pool).2.2.size := by rw [hO.size]; exact hlt
    have ev : tableWord ir plan pc = 0x80000000 ||| (midPool ir plan (cold ir plan).pool).2.2[pc]! := by
      unfold tableWord pcWord
      rw [ite_eq_left hlt, hq]
      dsimp only
      rw [hqn, ite_eq_left hsize]
    have hm : (match plan.callxTable[pc]! with | .coldMidBlock .. => true | _ => false) = true := by rw [hq]
    cases hd : decodeAtWithMode ir.version ir.rawText pc ir.version.staticSyscalls with
    | ok i => exact fin' (tok := midWord ir i) ev (hO.lt pc hlt) (hO.ok pc hlt hm i hd) (by unfold textTok; rw [he, hd]; rfl)
    | error e => exact fin' (tok := emptyWord) ev (hO.lt pc hlt) (hO.none pc hlt hm (fun i h => by unfold decodesTo at h; rw [hd] at h; cases h)) (by unfold textTok; rw [he, hd]; rfl)

/-- **The code of the block that starts at a slot**, through the table. -/
theorem Setting.leader (X : Setting ir plan H base fb) (hcr : CallxLive ir plan) {pc : Nat} (hpc : pc < ir.numSlots) (hl : ir.isLeader pc = true) :
    ∃ i, i < plan.blocks.size ∧ plan.blocks[i]!.startPc.toNat = pc ∧ (entOf ir plan pc).toNat = 4 * blockWord ir plan i ∧ (entOf ir plan pc).msb = false := by
  have T := X.cov.table hcr
  obtain ⟨hts, bid, hbid, hbl, hst⟩ := T.leader pc hpc hl
  have B := Arm64ProgramSim.Fits.pick X.cov.fits hbl
  have hB := X.cov.fits.base
  have hids : bid.toNat < (fin ir plan).2.size := by
    have := (cold_goes ir plan (by omega)).keeps.offs.size
    have e0 : (cur (start ir plan)).2.size = plan.blocks.size + 29 + plan.blocks.size + plan.blocks.size := Array.size_replicate
    have : (cur (start ir plan)).2.size ≤ (cur (cold ir plan)).2.size := by assumption
    have h5 : (cur (cold ir plan)).2.size ≤ (fin ir plan).2.size := (finish_le ir plan (cold ir plan)).2
    omega
  have ew : tableWord ir plan pc = (fin ir plan).2[bid.toNat]! := by
    unfold tableWord pcWord
    rw [ite_eq_left hts, hbid]
    exact ite_eq_left hids
  have hbz : (pickAt ir plan bid.toNat).2.buf.bytes.size ≤ (fin ir plan).1.bytes.size := by
    have k := keeps_block ir plan (X := 2 ^ 32) (pickAt ir plan bid.toNat).1.islandId (pickAt ir plan bid.toNat).1.endBlk bid.toNat (pickAt ir plan bid.toNat).2 (apart_max plan hB hbl)
    exact Nat.le_trans k.buf.le B.ext.bytesPrefix.1
  have hsm := T.small
  have hal := B.al
  have eb : bid.toNat.toUInt32 = bid := UInt32.ofNat_toNat ..
  have eK : (entOf ir plan pc).toNat = 4 * blockWord ir plan bid.toNat := by
    unfold entOf blockWord
    rw [ew, eb]
    unfold wordOf
    rw [B.here]
    show (pickAt ir plan bid.toNat).2.buf.bytes.size.toUInt32.toNat = _
    rw [Arm64Driver.small_id (by omega)]; omega
  refine ⟨bid.toNat, hbl, hst, eK, ?_⟩
  rw [BitVec.msb_eq_decide]
  refine decide_eq_false ?_
  unfold entOf
  rw [ew, B.here]
  show ¬ 2 ^ 31 ≤ (pickAt ir plan bid.toNat).2.buf.bytes.size.toUInt32.toNat
  rw [Arm64Driver.small_id (by omega)]; omega

#trjitt_verify_axioms Setting.mid
#trjitt_verify_axioms Setting.look
#trjitt_verify_axioms Setting.push
#trjitt_verify_axioms Setting.word
#trjitt_verify_axioms Setting.leader

end Trjitt.Backend.Arm64Cold
