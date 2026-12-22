import Trjitt.Backend.Arm64WinSlot
import Trjitt.Backend.Arm64ColdBroke

/-!
# One window check of a compiled ARM64 program

`check_run`: in front of the inline check of a window the host runs it, and stands behind it with the window held, or at the check's miss stub with the
window's guest address in the window register. `miss_run`: the stub asks the resolver, and goes back behind the check with the window held, or on to the
cold replay of the slice. The guest does not move, and the other window stays held.
-/

namespace Trjitt.Backend.Arm64ProgramSim

open BitVec
open Trjitt.Sbpf Trjitt.Ir Trjitt.Tactics.FrameSpec Trjitt.Tactics.LnsymSim
open Trjitt.Emit.Arm64Encoder Trjitt.Emit.Arm64Stepper Trjitt.Emit.Arm64BranchFrames Trjitt.Emit.MemAndCallSim
open Trjitt.Backend.Arm64Emit Trjitt.Backend.TargetCfgSim Trjitt.Backend.Arm64MemCallProofs
open Trjitt.Backend.Arm64ExtStepper Trjitt.Backend.Arm64ProofBase Trjitt.Backend.Arm64SliceSim Trjitt.Backend.Arm64SlowMem Trjitt.Backend.Arm64HostOracle
open Trjitt.Backend.Arm64Relocation Trjitt.Backend.Arm64Walk Trjitt.Backend.IndexedWinGuard Trjitt.Backend.Arm64Cold
open Trjitt.Backend.Arm64Driver hiding set_size set_get set_get_ne
open Trjitt.Backend.X64HostOracle (HostLayout HostSide)
open Trjitt.Backend.X64OpSimMem (WinPtr)
open Trjitt.Backend.Arm64IsaLemmas (xTmp1 xTmp2 xTmp3 xCtx xCu xWin0 xWin1 sbpfGpr)
open Trjitt.Backend.X64Proofs (EmittedAt)

set_option autoImplicit false

/-! ## The check in the image -/

section Placed
variable {cb : CodeBuf} {offs : Array UInt32}

theorem delta_fixups (b : CodeBuf) (rd rn : BitVec 5) (d : Int32) : (emitAddImm64DeltaToBuf b rd rn d).fixups = b.fixups := by
  unfold emitAddImm64DeltaToBuf
  dsimp only
  repeat' split
  all_goals first | rfl | exact mov_fixups _ _ _

theorem span_fixups (b : CodeBuf) (n : UInt32) : (emitArm64SubSpanFlagsToBuf b n).fixups = b.fixups := by
  unfold emitArm64SubSpanFlagsToBuf
  dsimp only
  repeat' split
  all_goals first | rfl | exact mov_fixups _ _ _

instance (a b : CodeBuf) [Grew a b] (n : UInt32) : Grew a (emitArm64SubSpanFlagsToBuf b n) := by unfold emitArm64SubSpanFlagsToBuf; grow

/-- A resolved conditional branch. -/
theorem bcond_placed (R : relocOk cb offs = true) {b : CodeBuf} {q : Nat} (hz : b.bytes.size = 4 * q) (c : BitVec 4) (t : UInt32)
    (ext : CodeBufExtends (emitBcondToTarget b c t true) cb) : Arm64PatchedBcondAt (applyArm64Fixups cb offs) q (wordOf offs t) c true := by
  have ext' : CodeBufExtends (emitFixupWord b (encodeBcond c 0#19) t fixupBcond19) cb := ext
  have L := relocOk_link R (i := q) (len := 1) ext' rfl hz (Nat.le_refl _) (by omega) (by decide)
  have hr := L.reach q (Nat.le_refl _) (by omega)
  have hm : (b.bytes.size.toUInt32, t, fixupBcond19) ∈ cb.fixups.toList := ext'.mem_fixups (by simp [emitFixupWord, CodeBuf.emitArm64Word, CodeBuf.emitU32LE])
  have hsm := relocOk_small R
  have hle := ext'.bytesPrefix.1
  rw [emitFixupWord_size] at hle
  have ha : b.bytes.size.toUInt32.toNat = 4 * q := by rw [Arm64Driver.small_id (by omega), hz]
  have h := applyArm64Fixups_sliceAt_hit L.wf hm L.bound
  rw [ha, L.dest] at h
  have hrd : Sbpf.readU32LE cb.bytes (4 * q) = UInt32.ofBitVec (encodeBcond c 0#19) := by
    rw [ext'.readU32LE_eq (by rw [emitFixupWord_size, hz]; omega), ← hz]
    exact CodeBuf.readU32LE_of_sliceAt (CodeBuf.sliceAt_emitU32LE b _)
  rw [hrd] at h
  unfold Arm64PatchedBcondAt
  rw [ite_eq_left rfl]
  refine ⟨?_, hr.1, hr.2⟩
  simpa only [CodeBuf.wordsToLEBytes, List.append_nil, UInt32.ofBitVec_toBitVec] using h

/-- A point of the check: `x` was reached from `b` by whole words, and what follows it is in the image. -/
structure Point (cb b x : CodeBuf) (q : Nat) : Prop where
  grew : Grew b x
  size : x.bytes.size = 4 * q
  ext  : CodeBufExtends x cb

theorem Point.part (hsm : cb.bytes.size < 2 ^ 32) {b x y : CodeBuf} {q : Nat} (hw : CodeBufFixupsWf b) (h : Point cb b x q) (gy : Grew x y) (hf : y.fixups = x.fixups) (ext : CodeBufExtends y cb) :
    EmittedAt x y (applyArm64Fixups cb offs) (4 * q) :=
  emittedAt_final (h.grew.wf (Nat.lt_of_le_of_lt h.ext.bytesPrefix.1 hsm) hw) h.size hf gy.le ext

theorem Point.word {b x : CodeBuf} {q : Nat} {op : BitVec 32} (h : Point cb b x q) (ext : CodeBufExtends (x.emitArm64Word op) cb) : Point cb b (x.emitArm64Word op) (q + 1) :=
  ⟨h.grew.trans (grew_word _ _), by rw [emitArm64Word_size, h.size]; omega, ext⟩

theorem Point.back {b x y : CodeBuf} {q : Nat} (hsm : cb.bytes.size < 2 ^ 32) (h : Point cb b y q) (g : Grew x y) : CodeBufExtends x cb :=
  (g.ext (Nat.lt_of_le_of_lt h.ext.bytesPrefix.1 hsm)).trans h.ext

/-- **The check sits in the image where the driver put it.** -/
theorem check_placed (R : relocOk cb offs = true) {b : CodeBuf} {i : Nat} (hw : CodeBufFixupsWf b) (hz : b.bytes.size = 4 * i) (g : WindowGuardPlan) (tbl : Nat) (miss : UInt32)
    (ext : CodeBufExtends (emitArm64IndexedWinGuard b g tbl miss true) cb) : Arm64IndexedWinGuardLoaded (applyArm64Fixups cb offs) b i (wordOf offs miss) g tbl miss true := by
  have hsm := relocOk_small R
  unfold emitArm64IndexedWinGuard at ext
  dsimp only at ext
  have gb : ∀ (x : CodeBuf) (c : BitVec 4), Grew x (emitBcondToTarget x c miss true) := fun x c => inferInstance
  have gd : ∀ x : CodeBuf, Grew x (emitArm64SubSpanFlagsToBuf x g.span) := fun x => inferInstance
  have back : ∀ {x y : CodeBuf}, Grew x y → CodeBufExtends y cb → CodeBufExtends x cb := fun g h => (g.ext (Nat.lt_of_le_of_lt h.bytesPrefix.1 hsm)).trans h
  have fx : ∀ (x : CodeBuf) (op : BitVec 32), (x.emitArm64Word op).fixups = x.fixups := fun _ _ => rfl
  have sb : ∀ (x : CodeBuf) (c : BitVec 4) (q : Nat), x.bytes.size = 4 * q → (emitBcondToTarget x c miss true).bytes.size = 4 * (q + 1) := fun x c q h => by
    rw [emitBcondToTarget_size, h]; show _ + 4 * 1 = _; omega
  have e10 := ext
  have e9 := back (grew_word _ _) e10
  have e8 := back (gb _ _) e9
  have e7 := back (grew_word _ _) e8
  have e6 := back (gd _) e7
  have e5 := back (grew_word _ _) e6
  have e4 := back (grew_word _ _) e5
  have e3 := back (gb _ _) e4
  have e2 := back (grew_word _ _) e3
  have e1 := back (grew_word _ _) e2
  have p0 : Point cb b b i := ⟨.refl _, hz, back (inferInstanceAs (Grew b (emitAddImm64DeltaToBuf b _ _ _))) e1⟩
  have p1 : Point cb b (emitAddImm64DeltaToBuf b (winRegOf g.winSlot) (gprOf g.baseReg) g.minOff) (i + measureAddImm64DeltaWords (winRegOf g.winSlot) (gprOf g.baseReg) g.minOff) :=
    ⟨inferInstance, by rw [emitAddImm64DeltaToBuf_size, hz]; omega, e1⟩
  have p2 := p1.word e2
  have p3 := p2.word e3
  have p4 : Point cb b _ _ := ⟨p3.grew.trans (gb _ _), sb _ _ _ p3.size, e4⟩
  have p5 := p4.word e5
  have p6 := p5.word e6
  have p7 : Point cb b _ (i + measureAddImm64DeltaWords (winRegOf g.winSlot) (gprOf g.baseReg) g.minOff + 1 + 1 + 1 + 1 + 1 + measureArm64SubSpanWords g.span) :=
    ⟨p6.grew.trans (gd _), by rw [emitArm64SubSpanFlagsToBuf_size, p6.size]; omega, e7⟩
  have p8 := p7.word e8
  have p9 : Point cb b _ _ := ⟨p8.grew.trans (gb _ _), sb _ _ _ p8.size, e9⟩
  have m1 : measureBcondWords true = 1 := rfl
  have c1 := p0.part (offs := offs) hsm hw inferInstance (delta_fixups _ (winRegOf g.winSlot) (gprOf g.baseReg) g.minOff) e1
  have c2 := p1.part (offs := offs) hsm hw (grew_word _ _) (fx _ _) e2
  have c3 := p2.part (offs := offs) hsm hw (grew_word _ _) (fx _ _) e3
  have c4 := bcond_placed R p3.size _ _ e4
  have c5 := p4.part (offs := offs) hsm hw (grew_word _ _) (fx _ _) e5
  have c6 := p5.part (offs := offs) hsm hw (grew_word _ _) (fx _ _) e6
  have c7 := p6.part (offs := offs) hsm hw (gd _) (span_fixups _ _) e7
  have c8 := p7.part (offs := offs) hsm hw (grew_word _ _) (fx _ _) e8
  have c9 := bcond_placed R p8.size _ _ e9
  have c10 := p9.part (offs := offs) hsm hw (grew_word _ _) (fx _ _) e10
  refine ⟨c1, c2, c3, c4, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [m1]; exact c5
  · rw [m1, show i + measureAddImm64DeltaWords (winRegOf g.winSlot) (gprOf g.baseReg) g.minOff + 3 + 1 = i + measureAddImm64DeltaWords (winRegOf g.winSlot) (gprOf g.baseReg) g.minOff + 1 + 1 + 1 + 1 by omega]; exact c6
  · rw [m1]; exact c7
  · rw [m1]; exact c8
  · rw [m1, show i + measureAddImm64DeltaWords (winRegOf g.winSlot) (gprOf g.baseReg) g.minOff + 5 + 1 + measureArm64SubSpanWords g.span =
      i + measureAddImm64DeltaWords (winRegOf g.winSlot) (gprOf g.baseReg) g.minOff + 1 + 1 + 1 + 1 + 1 + measureArm64SubSpanWords g.span + 1 by omega]; exact c9
  · rw [m1, show i + measureAddImm64DeltaWords (winRegOf g.winSlot) (gprOf g.baseReg) g.minOff + 5 + 2 * 1 + measureArm64SubSpanWords g.span =
      i + measureAddImm64DeltaWords (winRegOf g.winSlot) (gprOf g.baseReg) g.minOff + 1 + 1 + 1 + 1 + 1 + measureArm64SubSpanWords g.span + 1 + 1 by omega]; exact c10

end Placed

/-! ## The check from a live host -/

section
variable {ir : PackedIrProg} {plan : MachPlan} {env : HostEnv} {sys : SyscallHandler} {base sp ra fb : BitVec 64} {H : HostCallContract ir.version env sys}
  {st : PackedIrState} {n q : Nat} {s : ArmState} {g : WindowGuardPlan} {gs : List WindowGuardPlan}

/-- What a guard of the plan satisfies. -/
structure GuardWf (g : WindowGuardPlan) : Prop where
  base : g.baseReg.toNat < 11
  span : 0 < g.span.toNat

/-- The window's first guest address. -/
abbrev winStart (st : PackedIrState) (g : WindowGuardPlan) : UInt64 := st.vm.getReg g.baseReg + sextInt64 g.minOff.toInt

/-- The other window stays held while this one is looked up. -/
theorem Held.low {t : ArmState} (h : Held ir.version env gs st s) (hd : ∀ g' ∈ gs, winRegOf g'.winSlot ≠ winRegOf g.winSlot)
    (hr : ∀ g' ∈ gs, r (.GPR (winRegOf g'.winSlot)) t = r (.GPR (winRegOf g'.winSlot)) s) (hm : ∀ L, GuestMapped ir.version env L st.vm.mem s → GuestMapped ir.version env L st.vm.mem t) :
    Held ir.version env gs st t := fun g' hg => by
  obtain ⟨L, h1, h2⟩ := h g' hg
  exact ⟨L, hm L h1, h2.keep (hr g' hg) rfl (extMemLayoutEq_refl _)⟩

/-- **The inline check of a window.** -/
theorem check_run (X : Setting ir plan H base fb) (L : Live ir plan env base sp ra fb st n q s) (W : GuardWf g) {b : CodeBuf} {miss : UInt32} (hw : CodeBufFixupsWf b) (hz : b.bytes.size = 4 * q)
    (ext : CodeBufExtends (emitArm64IndexedWinGuard b g (if g.writable then arm64WrWinTblOff else arm64RoWinTblOff) miss true) (fin ir plan).1)
    (hgs : Held ir.version env gs st s) (hd : ∀ g' ∈ gs, winRegOf g'.winSlot ≠ winRegOf g.winSlot) :
    ∃ k t, StepN arm64HostMachine k s t ∧ Held ir.version env gs st t ∧
      ((Live ir plan env base sp ra fb st n (q + measureArm64IndexedWinGuardWords g true) t ∧ Held ir.version env [g] st t) ∨
        (Live ir plan env base sp ra fb st n (wordOf (fin ir plan).2 miss) t ∧ r (.GPR (winRegOf g.winSlot)) t = (winStart st g).toBitVec)) := by
  obtain ⟨a, o, I, F⟩ := L.inv
  obtain ⟨HL, hp, hM⟩ := I.mapped
  have hg := X.cov.wf.noGaps
  have hfp : r (.GPR 29#5) s = fb := L.fp
  have T := tables_loaded (cfg := ir.cfg) hM.mapped (by rw [hfp]; exact hM.tables) hp hg g.writable
  have hrel : Arm64IsaLemmas.Arm64RegRel st.vm s := ⟨L.rel.1, L.size, fun i => (L.rel.2.2 i).trans (by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat]; exact (Nat.mod_eq_of_lt (UInt64.toNat_lt _)).symm)⟩
  obtain ⟨k, hf, hl, -, -, -, -, -, -, hh, hm⟩ := emitArm64IndexedWinGuard_spec defaultZoneMap ir.version ir.cfg a st.vm base (image ir plan) b q (wordOf (fin ir plan).2 miss) g
    (if g.writable then 80 else 0) miss true s W.base W.span (by split <;> decide) (bands_of_mapped hM.mapped) hrel I.inv.gmem T (check_placed X.cov.reloc hw hz g _ miss ext) L.at'.1 L.at'.2
  have run := stepN_arm64HostMachine_of_runSteps k s
  generalize runSteps stepi_arm64_ext k s = t at hf hl hh hm run
  have hme : t.mem = s.mem := hf.mem_eq_of_pure
  have key : ∀ f : Fin 32, BitVec.ofFin f ∉ ([xTmp1, xTmp2, xTmp3, xWin0, xWin1, 31#5] : List (BitVec 5)) → ((arm64IndexedWinGuardMask g.winSlot &&& regBit f.val) == 0) = true := by
    unfold arm64IndexedWinGuardMask
    rcases winRegOf_cases g.winSlot with e | e <;> simp only [e] <;> decide
  have regs : ∀ rn, rn ∉ ([xTmp1, xTmp2, xTmp3, xWin0, xWin1] : List (BitVec 5)) → r (.GPR rn) t = r (.GPR rn) s := fun rn hn => by
    by_cases h31 : rn = 31#5
    · subst h31; exact hf.sp
    · exact hf.gpr rn (key rn.toFin (fun h => by
        rcases List.mem_append.mp (show rn ∈ [xTmp1, xTmp2, xTmp3, xWin0, xWin1] ++ [31#5] from h) with h | h
        · exact hn h
        · exact h31 (List.mem_singleton.mp h)))
  have live : ∀ {j : Nat}, r .PC t = wordAddr base j → Live ir plan env base sp ra fb st n j t := fun hj => L.low hf.err ⟨hl, hj⟩ regs fun x _ _ => congrFun hme x
  have map : ∀ L', GuestMapped ir.version env L' st.vm.mem s → GuestMapped ir.version env L' st.vm.mem t := fun _ h => h.frame (fun _ _ x _ _ => congrFun hme x) (fun _ _ => congrFun hme _)
  have hmask : ∀ ws : UInt8, winRegOf ws ≠ winRegOf g.winSlot → ((arm64IndexedWinGuardMask g.winSlot &&& regBit (winRegOf ws).toNat) == 0) = true := by
    intro ws hne
    unfold arm64IndexedWinGuardMask
    rcases winRegOf_cases g.winSlot with e | e <;> rcases winRegOf_cases ws with e' | e' <;> rw [e, e'] at hne ⊢ <;> first | exact absurd rfl hne | decide
  refine ⟨k, t, run, Held.low hgs hd (fun g' hg' => hf.gpr _ (hmask _ (hd g' hg'))) map, ?_⟩
  by_cases hit : indexedWinHits ir.version ir.cfg a st.vm.mem g (st.vm.getReg g.baseReg + sext32To64 g.minOff)
  · obtain ⟨p, v⟩ := hh hit
    obtain ⟨w1, w2⟩ := winPtr_checked hp v
    refine .inl ⟨live p, fun g' hg' => ?_⟩
    obtain rfl := List.mem_singleton.mp hg'
    exact ⟨HL, map _ hM.mapped, w1, w2⟩
  · obtain ⟨p, v⟩ := hm hit
    exact .inr ⟨live p, by rw [v, sext32To64_eq_sextInt64]⟩

/-! ## The miss stub -/

/-- `missNext` as a list: no mapped account and no pointer lead to `deopt`, a pointer goes to the window register `w` and on to `resume`. -/
def missL (w : BitVec 5) (hw : w ≠ 31#5) (helper deopt resume : UInt32) (span : UInt64) : List L :=
  ws [ldr 14#5 0#5 .b8 34#12] ++ (cz 14#5 deopt :: (ws [movR 13#5 w ⟨by decide, hw⟩] ++ (.mv 14#5 span :: (ws [pushZ 30#5] ++ (blTo helper :: (ws [popZ 30#5] ++
    (cz 13#5 deopt :: (ws [movR w 13#5 ⟨hw, by decide⟩] ++ [bTo resume]))))))))

theorem miss_code (t : ColdSt) (x : QueuedWinMiss) : (missNext plan t x).buf =
    codeOf (missL (winRegOf x.guard.winSlot) (winRegOf_facts _).1 (if x.guard.writable then fid plan 16 else fid plan 15) x.deoptTarget x.resumeAfterGuard x.guard.span.toUInt64) t.buf := rfl

theorem miss_plain (w : BitVec 5) (hw : w ≠ 31#5) (helper deopt resume : UInt32) (span : UInt64) : plain (missL w hw helper deopt resume span) = true := rfl

/-- **The resolver is where the miss stubs call it**, if the program checks a window of the kind. -/
theorem resolver_words (F : Fits ir plan) (wr : Bool) (h : (if wr then (cold ir plan).wr else (cold ir plan).ld) = true) {t : ArmState} (hl : CodeBuf.LoadedArm64 t base (image ir plan)) :
    HasWords base (wordOf (fin ir plan).2 (if wr then fid plan 16 else fid plan 15)) t (fastWords wr ++ resolveWords wr) := by
  have go : ∀ {k : UInt32}, AtWordOf ir plan (fidWord ir plan k) (fun b => Arm64ColdStepper.emitArm64ResolveWindowExtHelper (Arm64ColdStepper.emitArm64ExtFast b wr) wr) →
      HasWords base (fidWord ir plan k) t (fastWords wr ++ resolveWords wr) := by
    rintro k ⟨b, w, z, x⟩
    refine Arm64Call.hasWords_emitted hl _ w z ?_
    have e : ∀ (a c : List (BitVec 32)) (b : CodeBuf), b.emitArm64Words (a ++ c) = (b.emitArm64Words a).emitArm64Words c := by
      intro a
      induction a with
      | nil => intro c b; rfl
      | cons y a ih => intro c b; exact ih c _
    rw [e, fastWords_emitted, resolveWords_emitted]
    exact x
  cases wr
  · exact go (Placed.word F (F.winLoad h))
  · exact go (Placed.word F (F.winStore h))

/-- A window does not wrap. -/
theorem winPtr_nowrap {L : HostLayout} {m : GuestMem} {t : ArmState} {va span : Nat} {wr : Bool} {p : BitVec 64} (h : WinPtr L m va span wr p) (hm : GuestMapped ir.version env L m t) (h0 : 0 < span) : va + span ≤ 2 ^ 64 := by
  cases h with
  | flat rid lo hi hwr hp =>
    by_cases hr : rid = .rodata
    · subst hr
      have := hm.rodata_nowrap
      have lo : m.rodata.vaddr.toNat ≤ va := lo
      have hi : va - m.rodata.vaddr.toNat + span ≤ m.rodata.data.size := hi
      omega
    · have h1 := hm.flat_size rid hr
      have h2 : (getRegion m rid).vaddr.toNat ≤ 4 * 2 ^ 32 := by rw [hm.flat_vaddr rid hr]; cases rid <;> first | exact absurd rfl hr | decide
      omega
  | ext i hi lo hb hwr hp =>
    have hr := hm.ext_rel i hi
    have hv : (L.ext i).vmAddr.toNat = (m.extRegions[i]!).vaddr.toNat := by rw [hr.vaddr_eq]; rfl
    have := hr.len_le
    have := hm.ext_nowrap i hi
    omega

set_option maxHeartbeats 400000 in
/-- **The miss stub**: behind the check with the window held, or at the cold replay of the slice. -/
theorem miss_run (X : Setting ir plan H base fb) (L : Live ir plan env base sp ra fb st n q s) (W : GuardWf g) {deopt resume : UInt32} {w : BitVec 5} (hw : winRegOf g.winSlot = w) (h31 : w ≠ 31#5)
    (C : LAt base (image ir plan) (wordOf (fin ir plan).2) (fin ir plan).2.size q
      (missL w h31 (if g.writable then fid plan 16 else fid plan 15) deopt resume g.span.toUInt64))
    (hh : (if g.writable then (cold ir plan).wr else (cold ir plan).ld) = true) (hv : r (.GPR w) s = (winStart st g).toBitVec)
    (hgs : Held ir.version env gs st s) (hd : ∀ g' ∈ gs, winRegOf g'.winSlot ≠ winRegOf g.winSlot) :
    ∃ k t, StepN arm64HostMachine k s t ∧ Held ir.version env gs st t ∧
      ((Live ir plan env base sp ra fb st n (wordOf (fin ir plan).2 resume) t ∧ Held ir.version env [g] st t) ∨ Live ir plan env base sp ra fb st n (wordOf (fin ir plan).2 deopt) t) := by
  obtain ⟨a, o, I, F⟩ := L.inv
  obtain ⟨HL, hp, hM⟩ := I.mapped
  have G := Live.ground X L
  have g1 := G.lo
  have g2 := G.le
  have g3 := G.hi
  have hwf := X.wf
  have hsc := hwf.stack_canon
  unfold HostSpan.canonicalLa48 la48UserLimit at hsc
  obtain ⟨w1, w2, w3, w4⟩ := winRegOf_facts g.winSlot
  have w5 : winRegOf g.winSlot ≠ 30#5 ∧ winRegOf g.winSlot ≠ 0#5 := by rcases winRegOf_cases g.winSlot with e | e <;> rw [e] <;> decide
  rw [hw] at hd w1 w2 w3 w4 w5
  -- what holds at every point outside the call
  let Out : ArmState → Prop := fun t => r .ERR t = .None ∧ (∀ rn, rn ∉ ([13#5, 14#5, 15#5, w] : List (BitVec 5)) → r (.GPR rn) t = r (.GPR rn) s) ∧
    ∀ x, ¬ Below48 (r (.GPR 31#5) s) x → ¬ Hint env.ctx x → t.mem x = s.mem x
  have fin' : ∀ {t : ArmState} {j : Nat}, Out t → AtWord base (image ir plan) j t → Live ir plan env base sp ra fb st n j t ∧ Held ir.version env gs st t ∧ GuestMapped ir.version env HL st.vm.mem t := by
    intro t j ⟨h1, h2, h3⟩ ha
    have hm : ∀ L', GuestMapped ir.version env L' st.vm.mem s → GuestMapped ir.version env L' st.vm.mem t := fun L' h => mapped_below48 h hwf ⟨by omega, by omega⟩ h3
    refine ⟨L.low h1 ha (fun rn hn => h2 rn fun h => hn ?_) h3, Held.low hgs (by rw [hw]; exact hd) (fun g' hg' => h2 _ fun h => ?_) hm, hm _ hM.mapped⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢
      rcases h with h | h | h | h
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr (.inl h))
      · rcases winRegOf_cases g.winSlot with e | e
        · exact .inr (.inr (.inr (.inl (h.trans (hw.symm.trans e)))))
        · exact .inr (.inr (.inr (.inr (h.trans (hw.symm.trans e)))))
    · have := hd g' hg'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases winRegOf_cases g'.winSlot with e | e <;> rw [e] at h this <;> rcases h with h | h | h | h <;> first | exact this h | exact absurd h (by decide)
  suffices h : Go s (fun t => Out t ∧ ((AtWord base (image ir plan) (wordOf (fin ir plan).2 resume) t ∧ WinPtr HL st.vm.mem (winStart st g).toNat g.span.toNat g.writable (r (.GPR w) t)) ∨
      AtWord base (image ir plan) (wordOf (fin ir plan).2 deopt) t)) by
    obtain ⟨k, t, run, ho, h | h⟩ := h
    · obtain ⟨l1, l2, l3⟩ := fin' ho h.1
      refine ⟨k, t, run, l2, .inl ⟨l1, fun g' hg' => ?_⟩⟩
      obtain rfl := List.mem_singleton.mp hg'
      exact ⟨HL, l3, winPtr_nowrap h.2 l3 W.span, by rw [hw]; exact h.2⟩
    · obtain ⟨l1, l2, -⟩ := fin' ho h
      exact ⟨k, t, run, l2, .inr l1⟩
  have o0 := On.start L.rel.1 L.at'
  unfold missL at C
  obtain ⟨c1, C⟩ := lat_append.mp C
  obtain ⟨c2, C⟩ := C
  obtain ⟨c3, C⟩ := lat_append.mp C
  obtain ⟨c4, C⟩ := C
  obtain ⟨c5, C⟩ := lat_append.mp C
  obtain ⟨c6, C⟩ := C
  obtain ⟨c7, C⟩ := lat_append.mp C
  obtain ⟨c8, C⟩ := C
  obtain ⟨c9, C⟩ := lat_append.mp C
  obtain ⟨c10, -⟩ := C
  simp only [ws_len, List.length_cons, List.length_nil, Nat.zero_add] at c2 c3 c4 c5 c6 c7 c8 c9 c10
  -- leaving from a point that only wrote scratch registers
  have leave : ∀ {j : Nat} {z : Sy} {t : ArmState}, On base (image ir plan) j z t → (∀ rn, rn ∉ ([13#5, 14#5, 15#5, w] : List (BitVec 5)) → z.G rn = r (.GPR rn) s) → z.M = s.mem → Out t :=
    fun h h1 h2 => ⟨h.err, fun rn hn => (h.gpr rn).trans (h1 rn hn), fun x _ _ => by rw [h.mem, h2]⟩
  have ne14 : ∀ rn, rn ∉ ([13#5, 14#5, 15#5, w] : List (BitVec 5)) → rn ≠ 13#5 ∧ rn ≠ 14#5 ∧ rn ≠ 15#5 ∧ rn ≠ w := fun rn h => by simpa only [List.mem_cons, List.not_mem_nil, or_false, _root_.not_or] using h
  refine Go.trans (o0.run _ c1 ⟨trivial, trivial⟩) fun t1 h1 => ?_
  by_cases hz : (exec [ldr 14#5 0#5 .b8 34#12] (here s)).G 14#5 = 0#64
  · refine (h1.zero c2 hz).mono fun t2 h2 => ⟨leave h2 (fun rn hn => up_ne _ _ (ne14 rn hn).2.1) rfl, .inr h2.at'⟩
  refine Go.trans (h1.nonzero c2 hz) fun t2 h2 => ?_
  refine Go.trans (h2.run _ c3 ⟨trivial, trivial⟩) fun t3 h3 => ?_
  refine Go.trans (h3.mov (by decide) c4) fun t4 h4 => ?_
  refine Go.trans (h4.run _ c5 ⟨G.align, trivial⟩) fun t5 h5 => ?_
  refine Go.trans (h5.bl c6) fun t6 h6 => ?_
  -- the call
  have n16 : (r (.GPR 31#5) s - 16#64).toNat = (r (.GPR 31#5) s).toNat - 16 := by rw [BitVec.toNat_sub, show (16#64 : BitVec 64).toNat = 16 from rfl]; omega
  have m6 : ∀ x, (x.toNat < (r (.GPR 31#5) s).toNat - 16 ∨ (r (.GPR 31#5) s).toNat ≤ x.toNat) → t6.mem x = s.mem x := fun x hx => by
    rw [h6.mem]
    show Memory.write_bytes 16 (r (.GPR 31#5) s - 16#64) _ s.mem x = _
    rcases hx with hx | hx
    · exact Memory.write_bytes_eq_of_le (by omega) (by omega)
    · exact Memory.write_bytes_eq_of_ge (by omega) (by omega)
  have s6 : r (.GPR 31#5) t6 = r (.GPR 31#5) s - 16#64 := h6.gpr _
  have hm6 : GuestMapped ir.version env HL st.vm.mem t6 := mapped_below48 hM.mapped hwf (sp := r (.GPR 31#5) s) ⟨by omega, by omega⟩ (fun x hx _ => m6 x (by unfold Below48 at hx; omega))
  have al6 : Aligned (r (.GPR 31#5) t6) 4 := by
    rw [s6, BitVec.sub_eq_add_neg, show (-16#64 : BitVec 64) = BitVec.ofInt 64 (16 * (-1)) by decide]; exact aligned4_add_mul16 _ _ G.align
  have v6 : r (.GPR xTmp1) t6 = (winStart st g).toBitVec := by
    refine (h6.gpr _).trans ?_
    show (up (fun rn => r (.GPR rn) s) 14#5 _ : Regs) w = _
    rw [up_ne _ _ (by rintro rfl; exact w3 rfl)]; exact hv
  have sp6 : r (.GPR xTmp2) t6 = g.span.toUInt64.toBitVec := h6.gpr _
  obtain ⟨k7, t7, r7, p7, e7, pr7, gp7, q7, res⟩ := resolves (wr := g.writable) (j := wordOf (fin ir plan).2 (if g.writable then fid plan 16 else fid plan 15)) (v := winStart st g)
    (resolver_words X.cov.fits g.writable hh h6.at'.1) h6.at'.2 h6.err (align_of h6 (by rw [← h6.gpr]; exact al6)) hm6 hwf ((h6.gpr _).trans L.ctx) (by rw [s6, n16]; omega) v6
  refine Go.trans ⟨k7, t7, r7, rfl⟩ fun x7 e => ?_
  subst e
  rw [sp6, show (g.span.toUInt64.toBitVec).toNat = g.span.toNat from UInt32.toNat_toUInt64 _] at res
  have p7' := p7.trans (h6.gpr 30#5)
  have o7 := On.start e7 (atWord_next h6.at' pr7 p7')
  have s7 : r (.GPR 31#5) t7 = r (.GPR 31#5) s - 16#64 := (gp7 _ (by decide) (by decide) (by decide)).trans s6
  refine Go.trans (o7.run _ c7 ⟨by show Aligned (r (.GPR 31#5) t7) 4; rw [s7, ← s6]; exact al6, trivial⟩) fun t8 h8 => ?_
  -- the link comes back
  have rd : Memory.read_bytes 16 (r (.GPR 31#5) t7) t7.mem = two (r (.GPR 30#5) s) 0#64 := by
    rw [← read_state, read_congr (s := t6) (by decide) (fun i hi => q7 _ (by rw [s7, s6]; unfold Below; rw [add_toNat (by omega)]; omega) (by
      have hcs := hwf.ctx_stack
      unfold HostSpan.disjoint HostEnv.ctxSpan at hcs
      dsimp only at hcs
      rw [s7]; unfold Hint; rw [add_toNat (by omega)]; omega)), s7, read_state, h6.mem]
    exact read_same (by rw [n16]; omega) (by decide)
  have g8 : ∀ rn, rn ≠ 13#5 → rn ≠ 14#5 → rn ≠ 15#5 → r (.GPR rn) t8 = r (.GPR rn) s := by
    intro rn a b c
    refine (h8.gpr rn).trans ?_
    show (up (up (fun rn => r (.GPR rn) t7) 30#5 (extractLsb' 0 64 (Memory.read_bytes 16 (r (.GPR 31#5) t7) t7.mem))) 31#5 (r (.GPR 31#5) t7 + 16#64) : Regs) rn = _
    by_cases e1 : rn = 31#5
    · subst e1; rw [up_self, s7, BitVec.sub_add_cancel]
    rw [up_ne _ _ e1]
    by_cases e2 : rn = 30#5
    · subst e2; rw [up_self, rd]; exact pair_lo _ _
    rw [up_ne _ _ e2]
    refine (gp7 rn a b c).trans ((h6.gpr rn).trans ?_)
    show (up (up (up (up (up (fun rn => r (.GPR rn) s) 14#5 _) 13#5 _) 14#5 _) 31#5 _) 30#5 _ : Regs) rn = _
    rw [up_ne _ _ e2, up_ne _ _ e1, up_ne _ _ b, up_ne _ _ a, up_ne _ _ b]
  have m8 : ∀ x, ¬ Below48 (r (.GPR 31#5) s) x → ¬ Hint env.ctx x → t8.mem x = s.mem x := by
    intro x h1 h2
    have e8 : t8.mem = t7.mem := h8.mem
    rw [e8]
    unfold Below48 at h1
    refine (q7 x (by rw [s6]; unfold Below; omega) h2).trans (m6 x (by omega))
  have t13 : r (.GPR 13#5) t8 = r (.GPR xTmp1) t7 := h8.gpr _
  by_cases hz2 : r (.GPR xTmp1) t7 = 0#64
  · refine (h8.zero c8 hz2).mono fun t9 h9 => ⟨⟨h9.err, fun rn hn => ?_, fun x a b => ?_⟩, .inr h9.at'⟩
    · obtain ⟨a, b, c, -⟩ := ne14 rn hn
      exact ((h9.gpr rn).trans (h8.gpr rn).symm).trans (g8 rn a b c)
    · exact (congrFun (h9.mem.trans h8.mem.symm) x).trans (m8 x a b)
  refine Go.trans (h8.nonzero c8 hz2) fun t9 h9 => ?_
  refine Go.trans (h9.run _ c9 ⟨trivial, trivial⟩) fun t10 h10 => ?_
  refine (h10.b c10).mono fun t11 h11 => ⟨⟨h11.err, fun rn hn => ?_, fun x a b => ?_⟩, .inl ⟨h11.at', ?_⟩⟩
  · obtain ⟨a, b, c, d⟩ := ne14 rn hn
    exact ((h11.gpr rn).trans ((up_ne _ _ d).trans (h8.gpr rn).symm)).trans (g8 rn a b c)
  · exact (congrFun (h11.mem.trans h8.mem.symm) x).trans (m8 x a b)
  · have e : r (.GPR w) t11 = r (.GPR xTmp1) t7 := (h11.gpr w).trans (up_self _ _ _)
    rw [e]
    exact res.resolve_left hz2

end

#trjitt_verify_axioms check_placed
#trjitt_verify_axioms check_run
#trjitt_verify_axioms miss_run

end Trjitt.Backend.Arm64ProgramSim
