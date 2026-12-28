-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Backend.Arm64MemRoutine
import Trjitt.Backend.Arm64Sym
import Trjitt.Backend.Arm64ExtFastSim
import Trjitt.Backend.Arm64Reload
import Trjitt.Backend.Arm64LoadLazy

/-!
# Running the memory routine symbolically

A `Site` is an image with the routine in it. `Sub k ws` says that `ws` are the routine's prefix words from word `k` on, which
evaluation decides; `On.code` runs a straight piece and the branch lemmas take a run to a word.
-/

namespace Trjitt.Backend.Arm64MemRoutine
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

open BitVec
open Trjitt.Sbpf Trjitt.Tactics.FrameSpec Trjitt.Tactics.LnsymSim
open Trjitt.Emit.Arm64Encoder Trjitt.Emit.Arm64Stepper Trjitt.Emit.Arm64BranchFrames Trjitt.Emit.MemAndCallSim
open Trjitt.Backend Trjitt.Backend.Arm64IsaLemmas Trjitt.Backend.Arm64ProofBase Trjitt.Backend.Arm64MemCallProofs
open Trjitt.Backend.Arm64ExtStepper Trjitt.Backend.Arm64OpSimAlu Trjitt.Backend.Arm64BranchHost Trjitt.Backend.Arm64SliceSim
open Trjitt.Backend.Arm64SlowMem Trjitt.Backend.Arm64Cold
open Trjitt.Backend.Arm64HostOracle (add_toNat)

set_option maxRecDepth 20000

/-! ## The image -/

/-- Version-independent prefix (`0..496`) of the routine. -/
def memPrefix (fixed : Bool) : List (BitVec 32) :=
  words0 ++ topWord fixed :: (words1 ++ (fastWords false ++ (words2 ++ (fastWords true ++ words3))))

theorem memPrefix_length (fixed : Bool) : (memPrefix fixed).length = 497 := by cases fixed <;> decide +kernel

/-- Every word of the routine (`0 .. memEnd ver - 1`). -/
def memWords (ver : Version) (fixed : Bool) : List (BitVec 32) :=
  memPrefix fixed ++ (outWord ver :: lazyLoadHelperWords ver)

/-- Total word length of `memWords ver fixed`. -/
def memEnd (ver : Version) : Nat := 498 + (lazyLoadHelperWords ver).length

theorem memWords_length (ver : Version) (fixed : Bool) : (memWords ver fixed).length = memEnd ver := by
  unfold memWords memEnd
  rw [List.length_append, memPrefix_length, List.length_cons]
  omega

theorem words_append (b : CodeBuf) (l l' : List (BitVec 32)) :
    b.emitArm64Words (l ++ l') = (b.emitArm64Words l).emitArm64Words l' := by
  induction l generalizing b with
  | nil => rfl
  | cons x l ih => exact ih _

theorem words_cons (b : CodeBuf) (w : BitVec 32) (l : List (BitVec 32)) : b.emitArm64Words (w :: l) = (b.emitArm64Word w).emitArm64Words l := rfl

theorem noGap_tableFill_emitted (b : CodeBuf) (ver : Version) :
    Arm64Emit.emitArm64InitRegionTables b ver noGapCfg Arm64Emit.arm64RoWinTblOff Arm64Emit.arm64WrWinTblOff =
      b.emitArm64Words (tableFillWords ver) := by
  unfold Arm64Emit.emitArm64InitRegionTables noGapCfg
  simp only [Bool.false_eq_true, ↓reduceIte]
  cases ver <;> rfl

theorem noGap_loadWords_emitted (b : CodeBuf) (ver : Version) :
    Arm64Emit.emitSlowMemHelperToBuf b ver noGapCfg false = b.emitArm64Words (lazyLoadHelperWords ver) := by
  have hg : noGapCfg.enableStackFrameGaps = false := rfl
  unfold Arm64Emit.emitSlowMemHelperToBuf lazyLoadHelperWords storeEnterWords guardWords loadLookupWords probeWords rodataWords
    loadTableWords storeSearchWords loadEntryWords missWords storeLeaveWords lazyWords cowHeadWords loadSaveWords
    restoreWords loadTailWords
  cases hro : ver.lowerRodataVaddr <;>
    simp only [hg, hro, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Bool.not_false, List.cons_append,
      List.nil_append, List.append_assoc, CodeBuf.emitArm64Words, words_append, noGap_tableFill_emitted _ ver] <;>
    (generalize tableFillWords ver = ws;
     simp only [Arm64Emit.emitArm64Word_size, Arm64Emit.emitArm64Words_size, Nat.add_assoc, Nat.add_sub_add_left, Nat.reduceAdd,
       Nat.reduceSub, Nat.reduceDiv];
     rw [show (472 + (4 * ws.length + 8) - 36) / 4 = 111 + ws.length by omega];
     rfl)

theorem measureSlowLoad_eq (ver : Version) :
    Arm64Emit.measureSlowMemHelperWords ver noGapCfg false = (lazyLoadHelperWords ver).length := by
  cases ver <;> decide +kernel

/-- **The emitter writes these words.** -/
theorem emitMemFront_eq (b : CodeBuf) (ver : Version) (fixed : Bool) :
    emitMemFront b ver fixed = b.emitArm64Words (memWords ver fixed) := by
  unfold emitMemFront memWords memPrefix
  dsimp only
  rw [noGap_loadWords_emitted, ← fastWords_emitted, ← fastWords_emitted, words_append, words_cons,
    words_append, words_cons, words_append, words_append, words_append, words_append]

/-- The words from word `k` on in the prefix are `ws`. -/
def Sub (k : Nat) (ws : List (BitVec 32)) : Prop := ∀ fixed, ((memPrefix fixed).drop k).take ws.length = ws

instance (k : Nat) (ws : List (BitVec 32)) : Decidable (Sub k ws) := inferInstanceAs (Decidable (∀ fixed : Bool, _ = _))

theorem Sub.at {k : Nat} {ws : List (BitVec 32)} (h : Sub k ws) (ver : Version) (fixed : Bool) {i : Nat} (hi : i < ws.length) :
    (memWords ver fixed)[k + i]? = some ws[i] := by
  have e : (((memPrefix fixed).drop k).take ws.length)[i]? = ws[i]? := by rw [h fixed]
  rw [List.getElem?_take_of_lt hi, List.getElem?_drop, List.getElem?_eq_getElem hi] at e
  obtain ⟨hlt, hget⟩ := List.getElem?_eq_some_iff.mp e
  unfold memWords
  rw [List.getElem?_append_left hlt, List.getElem?_eq_getElem hlt, hget]

theorem Sub.tail {k : Nat} {w : BitVec 32} {ws : List (BitVec 32)} (h : Sub k (w :: ws)) : Sub (k + 1) ws := fun fixed => by
  have h : ((memPrefix fixed).drop k).take (ws.length + 1) = w :: ws := h fixed
  rw [← List.drop_drop, List.take_drop, Nat.add_comm 1, h]
  rfl

theorem Sub.app {ws ws' : List (BitVec 32)} : ∀ {k : Nat}, Sub k (ws ++ ws') → Sub k ws ∧ Sub (k + ws.length) ws' := by
  induction ws with
  | nil => intro k h; exact ⟨fun _ => by simp, h⟩
  | cons w ws ih =>
    intro k h
    obtain ⟨h1, h2⟩ := ih (Sub.tail h)
    refine ⟨fun fixed => ?_, by rwa [List.length_cons, show k + (ws.length + 1) = k + 1 + ws.length by omega]⟩
    have e : ((memPrefix fixed).drop k).take ((ws ++ ws').length + 1) = w :: (ws ++ ws') := h fixed
    have e' := congrArg (List.take (ws.length + 1)) e
    rw [List.take_take, List.take_succ_cons, List.take_left, Nat.min_eq_left (by simp)] at e'
    exact e'

theorem Sub.head {k : Nat} {w : BitVec 32} {ws : List (BitVec 32)} (h : Sub k (w :: ws)) : Sub k [w] := (Sub.app (ws := [w]) h).1

theorem Sub.one {k : Nat} {w : BitVec 32} (h : Sub k [w]) (ver : Version) (fixed : Bool) : (memWords ver fixed)[k]? = some w :=
  h.at ver fixed (i := 0) (by simp)

/-- The word the frame decides. -/
theorem top_at (ver : Version) (fixed : Bool) : (memWords ver fixed)[235]? = some (topWord fixed) := by
  have hp : (memPrefix fixed)[235]? = some (topWord fixed) := by cases fixed <;> decide +kernel
  unfold memWords
  rw [List.getElem?_append_left (by rw [memPrefix_length]; decide)]
  exact hp

/-- The trampoline jump at `lOut` (`497`). -/
theorem out_at (ver : Version) (fixed : Bool) : (memWords ver fixed)[497]? = some (outWord ver) := by
  unfold memWords
  rw [List.getElem?_append_right (by rw [memPrefix_length]; exact Nat.le_refl _), memPrefix_length, Nat.sub_self]
  rfl

/-- The embedded `lazyLoadHelperWords` at `lLoadSlow` (`498`). -/
theorem slow_at (ver : Version) (fixed : Bool) {i : Nat} (hi : i < (lazyLoadHelperWords ver).length) :
    (memWords ver fixed)[498 + i]? = some (lazyLoadHelperWords ver)[i] := by
  unfold memWords
  rw [List.getElem?_append_right (by rw [memPrefix_length]; omega), memPrefix_length,
    show 498 + i - 497 = i + 1 by omega]
  simp [List.getElem?_eq_getElem hi]

-- the kernel evaluates them where a `Sub` is decided; nothing else should
attribute [irreducible] memPrefix memWords

/-- An image with the routine from word `J` on. -/
structure Site where
  B     : BitVec 64
  img   : ByteArray
  J     : Nat
  ver   : Version
  fixed : Bool
  code  : ∀ s : ArmState, CodeBuf.LoadedArm64 s B img → HasWords B J s (memWords ver fixed)

/-- The address of word `k` of the routine. -/
abbrev Site.at (S : Site) (k : Nat) : BitVec 64 := wordAddr S.B (S.J + k)

/-- Word `k` of the routine, fetched. -/
theorem fetch_mem {base : Site} {t : ArmState} (h : CodeBuf.LoadedArm64 t base.B base.img) {k : Nat} {w : BitVec 32}
    (hk : (memWords base.ver base.fixed)[k]? = some w) :
    fetch_inst (base.at k) t = some w := by
  obtain ⟨hl, e⟩ := List.getElem?_eq_some_iff.mp hk
  rw [← e]; exact base.code t h k hl

theorem Site.slowWords (base : Site) {s : ArmState} (hl : CodeBuf.LoadedArm64 s base.B base.img) :
    HasWords base.B (base.J + 498) s (lazyLoadHelperWords base.ver) := by
  intro i hi
  rw [show wordAddr base.B (base.J + 498 + i) = base.at (498 + i) by unfold Site.at; rw [Nat.add_assoc]]
  exact fetch_mem hl (slow_at base.ver base.fixed hi)

/-! ## Runs -/

variable {base : Site} {k : Nat} {z : Sy} {t : ArmState}

/-- The host is at word `k` of the routine and holds `z`. -/
abbrev At (base : Site) (k : Nat) (z : Sy) (t : ArmState) : Prop := On base.B base.img (base.J + k) z t

theorem At.cast {k' : Nat} {z' : Sy} (h : At base k z t) (hk : k = k') (hz : z = z') : At base k' z' t := hk ▸ hz ▸ h

/-- **A straight run.** -/
theorem At.code (l : List I) : ∀ {k : Nat} {z : Sy} {t : ArmState}, At base k z t → Sub k (l.map I.op) → pre l z →
    Go t (At base (k + l.length) (exec l z)) := by
  induction l with
  | nil => intro k z t h _ _; exact .refl h
  | cons x l ih =>
    intro k z t h hs hp
    refine Go.trans (.one (x.ok h (fetch_mem h.at'.1 (hs.head.one _ _)) hp.1)) fun u hu => ?_
    have := ih hu hs.tail hp.2
    rwa [show k + 1 + l.length = k + (x :: l).length by simp only [List.length_cons]; omega] at this

/-- One instruction. -/
theorem At.one (o : At base k z t) (x : I) (h : (memWords base.ver base.fixed)[k]? = some x.op) (hp : x.P z) : Go t (At base (k + 1) (x.f z)) :=
  .one (x.ok o (fetch_mem o.at'.1 h) hp)

theorem dist19 {k j : Nat} (h : k < 498 ∧ j ≤ 498) : base.at k + BitVec.signExtend 64 (dist 19 k j ++ 0b00#2) = base.at j := by
  have := Arm64CoreSpecs.wordAddr_add_imm19 base.B (base.J + k) (base.J + j) (by omega) (by omega)
  rwa [show ((base.J + j : Nat) : Int) - ((base.J + k : Nat) : Int) = (j : Int) - k by omega] at this

theorem dist26 {k j : Nat} (h : k < 498 ∧ j ≤ 498) : base.at k + BitVec.signExtend 64 (dist 26 k j ++ 0b00#2) = base.at j := by
  have := Arm64CoreSpecs.wordAddr_add_imm26 base.B (base.J + k) (base.J + j) (by omega) (by omega)
  rwa [show ((base.J + j : Nat) : Int) - ((base.J + k : Nat) : Int) = (j : Int) - k by omega] at this

/-- A conditional branch. -/
theorem At.bc (o : At base k z t) {j : Nat} {c : BitVec 4} (h : Sub k [encodeBcond c (dist 19 k j)]) {b : Bool} (hb : z.F c = some b)
    (hj : k < 498 ∧ j ≤ 498 := by decide) : Go t (At base (if b then j else k + 1) z) :=
  o.jump (f := fun s => if ConditionHolds c s then base.J + j else base.J + k + 1) (stepSpec_bcond defaultZoneMap (base.at k) c (dist 19 k j) |>.conseq (fun _ h => h)
    (fun s t _ _ _ h => by rw [h]; split <;> first | exact dist19 hj | exact wordAddr_succ _ _)) rfl
    ⟨o.at'.2, fetch_mem o.at'.1 (h.one _ _)⟩ (by rw [o.flg c b hb]; cases b <;> rfl)

theorem At.bz (o : At base k z t) {j : Nat} {d : BitVec 5} (h : Sub k [encodeCbz64 d (dist 19 k j)]) (hd : d ≠ 31#5 := by decide)
    (hj : k < 498 ∧ j ≤ 498 := by decide) : Go t (At base (if z.G d = 0#64 then j else k + 1) z) :=
  o.jump (f := fun s => if r (.GPR d) s = 0#64 then base.J + j else base.J + k + 1) (stepSpec_cbz64 defaultZoneMap (base.at k) d (dist 19 k j) hd |>.conseq (fun _ h => h)
    (fun s t _ _ _ h => by rw [h]; split <;> first | exact dist19 hj | exact wordAddr_succ _ _)) rfl
    ⟨o.at'.2, fetch_mem o.at'.1 (h.one _ _)⟩ (by rw [o.gpr]; split <;> rfl)

theorem At.bnz (o : At base k z t) {j : Nat} {d : BitVec 5} (h : Sub k [encodeCbnz64 d (dist 19 k j)]) (hd : d ≠ 31#5 := by decide)
    (hj : k < 498 ∧ j ≤ 498 := by decide) : Go t (At base (if z.G d ≠ 0#64 then j else k + 1) z) :=
  o.jump (f := fun s => if r (.GPR d) s ≠ 0#64 then base.J + j else base.J + k + 1) (stepSpec_cbnz64 defaultZoneMap (base.at k) d (dist 19 k j) hd |>.conseq (fun _ h => h)
    (fun s t _ _ _ h => by rw [h]; split <;> first | exact dist19 hj | exact wordAddr_succ _ _)) rfl
    ⟨o.at'.2, fetch_mem o.at'.1 (h.one _ _)⟩ (by rw [o.gpr]; split <;> rfl)

theorem At.b (o : At base k z t) {j : Nat} (h : Sub k [encodeB (dist 26 k j)]) (hj : k < 498 ∧ j ≤ 498 := by decide) : Go t (At base j z) :=
  o.jump (f := fun _ => base.J + j) (stepSpec_b defaultZoneMap (base.at k) (dist 26 k j) |>.conseq (fun _ h => h)
    (fun s t _ _ _ h => by rw [h]; exact dist26 hj)) rfl ⟨o.at'.2, fetch_mem o.at'.1 (h.one _ _)⟩ rfl

/-- Jump from `lOut` (`497`) over `lLoadSlow` to `memEnd base.ver`. -/
theorem At.out (o : At base 497 z t) : Go t (At base (memEnd base.ver) z) := by
  have hbnd : (lazyLoadHelperWords base.ver).length ≤ 300 := by
    rw [← measureSlowLoad_eq]; cases base.ver <;> decide
  have hw := fetch_mem o.at'.1 (out_at base.ver base.fixed)
  unfold outWord at hw
  rw [measureSlowLoad_eq] at hw
  exact o.jump (f := fun _ => base.J + memEnd base.ver)
    (stepSpec_b defaultZoneMap (base.at 497)
      (BitVec.ofInt 26 (Int.ofNat (1 + (lazyLoadHelperWords base.ver).length))) |>.conseq (fun _ h => h)
      (fun _ _ _ _ _ h => by
        rw [h]
        have := branch26 base.B (base.J + 497) (1 + (lazyLoadHelperWords base.ver).length) (by omega)
        rwa [show base.J + 497 + (1 + (lazyLoadHelperWords base.ver).length) = base.J + memEnd base.ver by
          unfold memEnd; omega] at this))
    rfl ⟨o.at'.2, hw⟩ rfl

theorem At.bl (o : At base k z t) {j : Nat} (h : Sub k [encodeBl (dist 26 k j)]) (hj : k < 498 ∧ j ≤ 498 := by decide) :
    Go t (At base j ⟨up z.G 30#5 (base.at (k + 1)), z.F, z.M⟩) := by
  obtain ⟨a, p, v⟩ := (stepSpec_bl defaultZoneMap (base.at k) (dist 26 k j)).sound t o.err ⟨o.at'.2, fetch_mem o.at'.1 (h.one _ _)⟩
  have run := stepN_arm64HostMachine_of_runSteps 1 t
  generalize runSteps stepi_arm64_ext 1 t = u at a p v run
  have a : Arm64Frame defaultZoneMap (regBit (30#5 : BitVec 5).toNat) 0 t u := a
  rw [dist26 hj] at p
  rw [wordAddr_succ] at v
  refine ⟨1, u, run, a.err, atWord_next o.at' a.prog p, fun rn => ?_, fun c b hc => (Arm64ProgramSim.flags_word (by decide) a c).trans (o.flg c b hc), a.mem_eq_of_pure.trans o.mem⟩
  show _ = up z.G 30#5 _ rn
  by_cases e : rn = 30#5
  · subst e; rw [up_self]; exact v
  · rw [up_ne _ _ e]; exact (a.gpr rn (regBit_disj_of_ne (Ne.symm e))).trans (o.gpr rn)

/-- `RET`: the address in `x30` is the next one. -/
theorem At.ret (o : At base k z t) (h : Sub k [encodeRet 30#5]) :
    Go t (fun u => r .PC u = z.G 30#5 ∧ r .ERR u = .None ∧ u.program = t.program ∧ (∀ rn, r (.GPR rn) u = z.G rn) ∧ u.mem = z.M) := by
  obtain ⟨a, p⟩ := (stepSpec_ret defaultZoneMap (base.at k) 30#5).sound t o.err ⟨o.at'.2, fetch_mem o.at'.1 (h.one _ _)⟩
  exact ⟨1, _, stepN_arm64HostMachine_of_runSteps 1 t, p.trans (o.gpr _), a.err, a.prog, fun rn => (a.gpr rn (by simp)).trans (o.gpr rn), a.mem_eq_of_pure.trans o.mem⟩

/-! ## Three more instructions -/

/-- `MOVK d, imm, LSL #16`. -/
def movk (d : BitVec 5) (imm : BitVec 16) (h : d ≠ 31#5 := by decide) : I :=
  .reg (encodeMovk64 d imm 1#2) d (fun G => BitVec.partInstall 16 16 imm (G d)) h (.of_step fun a => stepSpec_movk64 _ a d imm 1#2 h)

/-- `topWord`. -/
def topI (fixed : Bool) : I :=
  .reg (topWord fixed) 20#5 (fun G => G 20#5 - (if fixed then 4096#64 else 0#64)) (by decide) (by
    have h := word_subShift (rd := 20#5) (by decide) (if fixed then 1#12 else 0#12)
    cases fixed <;> exact h)

theorem movz_zero (z : Sy) (d : BitVec 5) (h : d ≠ 31#5) : (exec [movz d 0#16 0#2 h] z).G d = 0#64 :=
  have e : BitVec.partInstall ((0#2 : BitVec 2) ++ 0b0000#4).toNat 16 0#16 0#64 = 0#64 := by decide
  (up_self z.G d _).trans e

/-- `CMN n, #2`: `NE` afterwards says `n` was not `2 ^ 64 - 2`. -/
def cmn2 (n : BitVec 5) : I where
  op := encodeAddsImm64 31#5 n 2#12
  f z := ⟨z.G, fun c => if c = Cond.ne then some (!decide (z.G n = 0xFFFFFFFFFFFFFFFE#64)) else none, z.M⟩
  P _ := True
  ok o hw _ := ok_ne (ev := fun G => !decide (G n = 0xFFFFFFFFFFFFFFFE#64)) (.of_pstate (fun s => (AddWithCarry (r (.GPR n) s) 2#64 0#1).2)
    (fun addr s he hp hf => by
      rw [stepi_arm64_ext_eq_of_fetch_decode s addr _ _ he hp hf (decode_encodeAddsImm64 31#5 n 2#12 0#1)]
      simp [exec_inst_arm64_ext, exec_inst_arm64_full, exec_inst_arm64, exec_inst,
        DPI.exec_add_sub_imm, read_gpr, write_gpr_zr, read_pc, hp, write_pc])
    (fun s u => by
      rw [Arm64OpSimDiv.condNe_add]
      congr 1
      refine decide_eq_decide.mpr ⟨fun h => ?_, fun h => by have h : r (.GPR n) s = 0xFFFFFFFFFFFFFFFE#64 := h; rw [h]; decide⟩
      rw [show (0xFFFFFFFFFFFFFFFE#64 : BitVec 64) = 0#64 - 2#64 by decide, ← h, BitVec.add_sub_cancel])) o hw

/-- `STR` of width `w`. -/
def strw (w : MemWidth) (d n : BitVec 5) (h : R1 d n := by decide) : I where
  op := Arm64Emit.encodeStoreWidth w d n 0#12
  f z := ⟨z.G, noF, Memory.write_bytes w.bytes.toNat (z.G n) (setWidth (w.bytes.toNat * 8) (z.G d)) z.M⟩
  P _ := True
  ok {base img i z t} o hw _ := by
    obtain ⟨_, _, e⟩ := (stepSpec_storeWidth (fun _ => 1) 1 (wordAddr base i) w d n 0#12 h.1 h.2).sound t o.err
      ⟨o.at'.2, hw, fun _ h => absurd h (by decide)⟩
    have hs : ∀ x : Nat, (BitVec.zeroExtend 64 0#12 <<< x : BitVec 64) = 0#64 := fun x => by simp
    rw [hs, BitVec.add_zero] at e
    rw [← o.gpr, ← o.gpr]
    exact ok_store o (Wrote.of_eq o.err e)

/-! ## Comparisons -/

theorem cc_of (x y : BitVec 64) : flagsOf (fun c => evalJcc64 c (.ofBitVec x) (.ofBitVec y)) Cond.cc = some (decide (x.toNat < y.toNat)) := rfl
theorem cs_of (x y : BitVec 64) : flagsOf (fun c => evalJcc64 c (.ofBitVec x) (.ofBitVec y)) Cond.cs = some (decide (y.toNat ≤ x.toNat)) := rfl
theorem hi_of (x y : BitVec 64) : flagsOf (fun c => evalJcc64 c (.ofBitVec x) (.ofBitVec y)) Cond.hi = some (decide (y.toNat < x.toNat)) := rfl

theorem imm_toNat (w : BitVec 12) : (BitVec.zeroExtend 64 w).toNat = w.toNat := by
  rw [BitVec.zeroExtend, BitVec.toNat_setWidth]; have := w.isLt; omega

theorem nat64 {r : Nat} (h : r < 4096) : (BitVec.ofNat 64 r).toNat = r := by rw [BitVec.toNat_ofNat]; omega

#trjitt_verify_axioms emitMemFront_eq
#trjitt_verify_axioms At.code
#trjitt_verify_axioms At.out
#trjitt_verify_axioms strw
#trjitt_verify_axioms cmn2

end Trjitt.Backend.Arm64MemRoutine
