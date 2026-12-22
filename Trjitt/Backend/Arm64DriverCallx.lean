import Trjitt.Backend.Arm64DriverTables

/-!
# Indirect calls in the ARM64 image

`Fits.callx`: in a program with a `callx`, the resolver stands where its id is bound, it knows how far the pc
table is from the start of the image, and the table holds `pcWord` for every slot.
-/

namespace Trjitt.Backend.Arm64Driver

open Trjitt.Sbpf Trjitt.Ir Trjitt.Tactics.FrameSpec
open Trjitt.Emit.Arm64BranchFrames Trjitt.Emit.Arm64Encoder
open Trjitt.Backend.Arm64Emit Trjitt.Backend.Arm64ColdStepper Trjitt.Backend.TargetCfgSim
open Trjitt.Backend.Arm64HostOracle Trjitt.Backend.Arm64Relocation Trjitt.Backend.Arm64Call
open Trjitt.Backend.Arm64ProofBase Trjitt.Backend.Arm64BranchHost
open_private Trjitt.Backend.Arm64Emit.pushTableU32LE from Trjitt.Backend.Arm64Emit

variable {ir : PackedIrProg} {plan : MachPlan}

/-- A word with a fixup that `relocOk` accepted is aligned. -/
theorem fixup_aligned {b cb : CodeBuf} {offs : Array UInt32} {op : BitVec 32} {tgt : UInt32} {kind : UInt8} (R : relocOk cb offs = true)
    (ext : CodeBufExtends (emitFixupWord b op tgt kind) cb) : b.bytes.size % 4 = 0 := by
  have hle := ext.bytesPrefix.1
  rw [emitFixupWord_size] at hle
  have hsm := relocOk_small R
  have hm : (b.bytes.size.toUInt32, tgt, kind) ∈ cb.fixups.toList :=
    ext.mem_fixups (by simp [emitFixupWord, CodeBuf.emitArm64Word, CodeBuf.emitU32LE])
  have ha : b.bytes.size.toUInt32.toNat = b.bytes.size := small_id (by omega)
  have hr := R
  simp only [relocOk, Bool.and_eq_true] at hr
  have hf := List.all_eq_true.mp hr.2 _ hm
  simp only [reaches, Bool.and_eq_true, beq_iff_eq, ha] at hf
  exact hf.1.1.1

/-- In front of the resolvers. -/
abbrev tPool (ir : PackedIrProg) (plan : MachPlan) : Cur := stepper ir plan (cold ir plan).stepN (midPool ir plan (cold ir plan).pool).1 (tStep ir plan)

theorem stepper_wf {n : UInt32} {pool : ColdOp.ColdPool} {p : Cur} (h : CodeBufFixupsWf p.1) (hs : (stepper ir plan n pool p).1.bytes.size < 2 ^ 32) :
    CodeBufFixupsWf (stepper ir plan n pool p).1 := by
  unfold stepper at hs ⊢
  split
  · rename_i hc
    rw [ite_eq_left hc] at hs
    dsimp only at hs ⊢
    have k := (keeps_core_any (2 ^ 32) p.1 (p.2.set! (fid plan 25).toNat p.1.bytes.size.toUInt32) (fid plan 26) (fid plan 8) (fid plan 9) (fid plan 1) (fid plan 2)
      (fid plan 3) (midCfg ir plan) pool.words.size (fixedFrame4K ir.version plan.cfg)).buf
    generalize emitArm64ColdStepperCore _ _ _ _ _ _ _ _ _ _ _ = q at hs k ⊢
    have app : ∀ (b : CodeBuf) (t : ByteArray), b.bytes.size ≤ (b.emitByteArray t).bytes.size := fun b t => (isPrefix_byteArray_append _ _).1
    split
    · rename_i h2
      rw [ite_eq_left h2] at hs
      have hs : (((q.1.emitByteArray pool.words).emitByteArray pool.refs).emitU16LE 0).bytes.size < 2 ^ 32 := hs
      have h16 := (CodeBuf.isPrefix_emitU16LE ((q.1.emitByteArray pool.words).emitByteArray pool.refs) 0).1
      exact (((k.wf (by have := app q.1 pool.words; have := app (q.1.emitByteArray pool.words) pool.refs; omega) h).emitByteArray _).emitByteArray _).emitU16LE _
    · rename_i h2
      rw [ite_eq_right h2] at hs
      have hs : ((q.1.emitByteArray pool.words).emitByteArray pool.refs).bytes.size < 2 ^ 32 := hs
      exact ((k.wf (by have := app q.1 pool.words; have := app (q.1.emitByteArray pool.words) pool.refs; omega) h).emitByteArray _).emitByteArray _
  · exact h

/-! ## The table's bytes -/

/-- `f 0, …, f (n - 1)`, four bytes each. -/
def wordTable (f : Nat → UInt32) : Nat → ByteArray
  | 0 => .empty
  | n + 1 => pushTableU32LE (wordTable f n) (f n)

theorem wordTable_size (f : Nat → UInt32) : ∀ n, (wordTable f n).size = 4 * n
  | 0 => rfl
  | n + 1 => by rw [wordTable, word_size, wordTable_size f n]; omega

theorem wordTable_prefix (f : Nat → UInt32) {k n : Nat} (h : k < n) : CodeBuf.IsPrefix (pushTableU32LE (wordTable f k) (f k)) (wordTable f n) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases e : k = n
    · subst e; exact .refl _
    · exact (ih (by omega)).trans (word_prefix _ _)

theorem low_byte (v : UInt32) : (v &&& 0xFF).toUInt8 = v.toUInt8 := by
  apply UInt8.toNat_inj.mp
  show (v &&& 0xFF).toNat % 256 = v.toNat % 256
  rw [UInt32.toNat_and]
  show (v.toNat &&& (2 ^ 8 - 1)) % 256 = _
  rw [Nat.and_two_pow_sub_one_eq_mod]; omega

theorem append_push (a t : ByteArray) (x : UInt8) : (a ++ t).push x = a ++ t.push x := by
  apply ByteArray.ext
  simp [ByteArray.push, ByteArray.data_append]

theorem emit_word (b : CodeBuf) (t : ByteArray) (v : UInt32) : (b.emitByteArray t).emitU32LE v = b.emitByteArray (pushTableU32LE t v) := by
  show CodeBuf.mk (CodeBuf.appendWord (b.bytes ++ t) v) b.pcOffs b.fixupData = CodeBuf.mk (b.bytes ++ pushTableU32LE t v) b.pcOffs b.fixupData
  rw [CodeBuf.appendWord_eq_pushWord]
  unfold CodeBuf.pushWord pushTableU32LE
  simp only [low_byte, append_push]

theorem loop_words (f : Nat → UInt32) (b : CodeBuf) : ∀ n, loop (fun pc b => b.emitU32LE (f pc)) 0 n b = b.emitByteArray (wordTable f n)
  | 0 => by
    show b = CodeBuf.mk (b.bytes ++ ByteArray.empty) b.pcOffs b.fixupData
    rw [ByteArray.append_empty]
  | n + 1 => by
    rw [loop_split _ n 1, loop_words f b n]
    show (b.emitByteArray (wordTable f n)).emitU32LE (f (0 + n)) = _
    rw [Nat.zero_add, emit_word]; rfl

/-! ## The resolver and the table -/

/-- The words of the pc table. -/
def tableWord (ir : PackedIrProg) (plan : MachPlan) (pc : Nat) : UInt32 :=
  pcWord plan (fin ir plan).2 (midPool ir plan (cold ir plan).pool).2.1 (midPool ir plan (cold ir plan).pool).2.2 pc

/-- **The resolver and the pc table in the final buffer.** -/
theorem Fits.callx (F : Fits ir plan) (R : relocOk (fin ir plan).1 (fin ir plan).2 = true) (hcr : plan.hasCallReg = true) :
    (∃ bh off, CodeBufFixupsWf bh ∧ bh.bytes.size = 4 * fidWord ir plan 12 ∧
      CodeBufExtends (emitCallxHelperToBuf bh plan.cfg ir.numSlots (fid plan 13) (fid plan 27) off) (fin ir plan).1 ∧ off.toNat = 4 * fidWord ir plan 13) ∧
    (∃ bt, CodeBufFixupsWf bt ∧ bt.bytes.size = 4 * fidWord ir plan 13 ∧
      CodeBufExtends (bt.emitByteArray (wordTable (tableWord ir plan) ir.numSlots)) (fin ir plan).1) ∧
    -- the entry of the cold stepper, and the resolver it uses itself
    (∃ be, CodeBufFixupsWf be ∧ be.bytes.size = 4 * fidWord ir plan 27 ∧ CodeBufExtends (emitArm64ColdMidEntry be (fid plan 25)) (fin ir plan).1) ∧
    ∃ br off, CodeBufFixupsWf br ∧ br.bytes.size = 4 * fidWord ir plan 28 ∧
      CodeBufExtends (emitResolvePcHelperToBuf br (fid plan 13) (fid plan 27) off) (fin ir plan).1 ∧ off.toNat = 4 * fidWord ir plan 13 := by
  have hB := F.blocks
  have code := F.code
  have ids := F.ids
  -- the state in front of the resolvers
  have w0 : CodeBufFixupsWf (tStep ir plan).1 := by
    have T := F.tailFault
    have k := (keeps_pureTable plan (free_big _) (cold ir plan).pureN (cold ir plan).pure (by rw [F.coldGood.pure]; omega) (tFault ir plan)).trans
      (keeps_stepTable plan (free_big _) (cold ir plan).stepN (cold ir plan).step F.coldGood.step _)
    exact k.buf.wf (Nat.lt_of_le_of_lt (F.fromStep (free_big _)).le code) T.wf
  have eT := (keeps_callxTail ir plan (free_big _) (midPool ir plan (cold ir plan).pool).2.1 (midPool ir plan (cold ir plan).pool).2.2 (tPool ir plan)).ends
  have wP : CodeBufFixupsWf (tPool ir plan).1 := stepper_wf w0 (Nat.lt_of_le_of_lt eT.le code)
  have hz : plan.blocks.size + 29 ≤ (tPool ir plan).2.size := by
    have T := F.tailFault.sz
    have k := ((keeps_pureTable plan (free_big _) (cold ir plan).pureN (cold ir plan).pure (by rw [F.coldGood.pure]; omega) (tFault ir plan)).trans
      (keeps_stepTable plan (free_big _) (cold ir plan).stepN (cold ir plan).step F.coldGood.step _)).ends.trans (ends_stepper ir plan (free_big _) (cold ir plan).stepN
        (midPool ir plan (cold ir plan).pool).1 _)
    exact Nat.le_trans T k.offs.size
  have e : fin ir plan = callxTail ir plan (midPool ir plan (cold ir plan).pool).2.1 (midPool ir plan (cold ir plan).pool).2.2 (tPool ir plan) := rfl
  have idk : ∀ k : UInt32, k.toNat < 29 → (fid plan k).toNat = plan.blocks.size + k.toNat := fun k hk => fid_toNat plan (by omega)
  generalize hP : tPool ir plan = P at wP hz e
  -- the four pieces
  let q := Arm64Driver.put (fid plan 27) (emitArm64ColdMidEntry · (fid plan 25)) P
  let off := (q.1.bytes.size + 4 * measureCallxHelperWords plan.cfg ir.numSlots + 4 * measureResolvePcHelperWords).toUInt64
  let h := Arm64Driver.put (fid plan 12) (emitCallxHelperToBuf · plan.cfg ir.numSlots (fid plan 13) (fid plan 27) off) q
  let r := Arm64Driver.put (fid plan 28) (emitResolvePcHelperToBuf · (fid plan 13) (fid plan 27) off) h
  let o := r.2.set! (fid plan 13).toNat r.1.bytes.size.toUInt32
  have eF : fin ir plan = (r.1.emitByteArray (wordTable (pcWord plan o (midPool ir plan (cold ir plan).pool).2.1 (midPool ir plan (cold ir plan).pool).2.2) ir.numSlots), o) := by
    rw [e]
    unfold callxTail
    rw [ite_eq_left hcr]
    dsimp only
    rw [Nat.sub_zero, loop_words]
  have eO : (fin ir plan).2 = o := by rw [eF]
  have eT : tableWord ir plan = pcWord plan o (midPool ir plan (cold ir plan).pool).2.1 (midPool ir plan (cold ir plan).pool).2.2 := by
    funext pc; unfold tableWord; rw [eO]
  have x3 : CodeBufExtends (r.1.emitByteArray (wordTable (tableWord ir plan) ir.numSlots)) (fin ir plan).1 := by rw [eT, eF]; exact .refl _
  have x2 : CodeBufExtends r.1 (fin ir plan).1 := (show CodeBufExtends r.1 (r.1.emitByteArray (wordTable (tableWord ir plan) ir.numSlots)) from .of_appendBytes (isPrefix_byteArray_append _ _) rfl).trans x3
  have l2 := x2.bytesPrefix.1
  have gr : Grew h.1 r.1 := inferInstanceAs (Grew h.1 (emitResolvePcHelperToBuf h.1 _ _ _))
  have gh : Grew q.1 h.1 := inferInstanceAs (Grew q.1 (emitCallxHelperToBuf q.1 _ _ _ _ _))
  have gq : Grew P.1 q.1 := inferInstanceAs (Grew P.1 (emitArm64ColdMidEntry P.1 _))
  have x1 := (gr.ext (Nat.lt_of_le_of_lt l2 code)).trans x2
  have l1 := x1.bytesPrefix.1
  have x0 := (gh.ext (Nat.lt_of_le_of_lt l1 code)).trans x1
  have l0 := x0.bytesPrefix.1
  -- its branch says that the pool ended on a word
  have al : P.1.bytes.size % 4 = 0 := by
    have x : CodeBufExtends (emitArm64ColdMidEntry P.1 (fid plan 25)) (fin ir plan).1 := x0
    unfold emitArm64ColdMidEntry emitBToTarget at x
    have := fixup_aligned R x
    simp only [emitArm64Word_size] at this
    omega
  have wq := gq.wf (Nat.lt_of_le_of_lt l0 code) wP
  have wr := gr.wf (Nat.lt_of_le_of_lt l2 code) (gh.wf (Nat.lt_of_le_of_lt l1 code) wq)
  have zr : r.1.bytes.size = q.1.bytes.size + 4 * measureCallxHelperWords plan.cfg ir.numSlots + 4 * measureResolvePcHelperWords := by
    show (emitResolvePcHelperToBuf (emitCallxHelperToBuf q.1 _ _ _ _ _) _ _ _).bytes.size = _
    rw [emitResolvePcHelperToBuf_size, emitCallxHelperToBuf_size]
  have sz : ∀ (a : Array UInt32) (i : Nat) (v : UInt32), (a.set! i v).size = a.size := fun a i v => set_size a i v
  have b12 : (fin ir plan).2[(fid plan 12).toNat]! = q.1.bytes.size.toUInt32 := by
    rw [eO]
    show (((((P.2.set! _ _).set! (fid plan 12).toNat _).set! (fid plan 28).toNat _).set! (fid plan 13).toNat _))[(fid plan 12).toNat]! = _
    rw [set_get_ne _ (by rw [idk 13 (by decide), idk 12 (by decide)]; simp), set_get_ne _ (by rw [idk 28 (by decide), idk 12 (by decide)]; simp),
      set_get _ (by rw [sz, idk 12 (by decide)]; have : (12 : UInt32).toNat = 12 := rfl; omega)]
  have b13 : (fin ir plan).2[(fid plan 13).toNat]! = r.1.bytes.size.toUInt32 := by
    rw [eO]
    show ((((P.2.set! _ _).set! _ _).set! _ _).set! (fid plan 13).toNat _)[(fid plan 13).toNat]! = _
    rw [set_get _ (by rw [sz, sz, sz, idk 13 (by decide)]; have : (13 : UInt32).toNat = 13 := rfl; omega)]
  have z12 : q.1.bytes.size = 4 * fidWord ir plan 12 := word_of_offset (gq.al al) b12 l0 code
  have z13 : r.1.bytes.size = 4 * fidWord ir plan 13 := word_of_offset (gr.al (gh.al (gq.al al))) b13 l2 code
  have b27 : (fin ir plan).2[(fid plan 27).toNat]! = P.1.bytes.size.toUInt32 := by
    rw [eO]
    show (((((P.2.set! (fid plan 27).toNat _).set! (fid plan 12).toNat _).set! (fid plan 28).toNat _).set! (fid plan 13).toNat _))[(fid plan 27).toNat]! = _
    rw [set_get_ne _ (by rw [idk 13 (by decide), idk 27 (by decide)]; simp), set_get_ne _ (by rw [idk 28 (by decide), idk 27 (by decide)]; simp),
      set_get_ne _ (by rw [idk 12 (by decide), idk 27 (by decide)]; simp), set_get _ (by rw [idk 27 (by decide)]; have : (27 : UInt32).toNat = 27 := rfl; omega)]
  have b28 : (fin ir plan).2[(fid plan 28).toNat]! = h.1.bytes.size.toUInt32 := by
    rw [eO]
    show (((((P.2.set! _ _).set! _ _).set! (fid plan 28).toNat _).set! (fid plan 13).toNat _))[(fid plan 28).toNat]! = _
    rw [set_get_ne _ (by rw [idk 13 (by decide), idk 28 (by decide)]; simp), set_get _ (by rw [sz, sz, idk 28 (by decide)]; have : (28 : UInt32).toNat = 28 := rfl; omega)]
  have z27 : P.1.bytes.size = 4 * fidWord ir plan 27 := word_of_offset al b27 (Nat.le_trans gq.le l0) code
  have z28 : h.1.bytes.size = 4 * fidWord ir plan 28 := word_of_offset (gh.al (gq.al al)) b28 (Nat.le_trans gr.le l2) code
  have hoff : off.toNat = 4 * fidWord ir plan 13 := by
    rw [← z13, zr]
    show (UInt64.ofNat _).toNat = _
    rw [UInt64.toNat_ofNat']
    exact Nat.mod_eq_of_lt (by omega)
  exact ⟨⟨q.1, off, wq, z12, x1, hoff⟩, ⟨r.1, wr, z13, x3⟩, ⟨P.1, wP, z27, x0⟩, h.1, off, gh.wf (Nat.lt_of_le_of_lt l1 code) wq, z28, x2, hoff⟩

/-- **The pc table, as the resolver reads it from the image.** -/
theorem Fits.pcTable (F : Fits ir plan) (R : relocOk (fin ir plan).1 (fin ir plan).2 = true) (hcr : plan.hasCallReg = true) {env : HostEnv} {base : BitVec 64}
    (I : ImageAt env base (image ir plan)) (hwf : EnvWf env) : PcHere env base (fidWord ir plan 13) ir.numSlots (fun pc => (tableWord ir plan pc).toBitVec) := by
  obtain ⟨-, ⟨bt, w, z, x⟩, -⟩ := F.callx R hcr
  have S := table_slice (offs := (fin ir plan).2) w x
  have hz := wordTable_size (tableWord ir plan) ir.numSlots
  have hsz := S.1
  have hl : (wordTable (tableWord ir plan) ir.numSlots).data.toList.length = (wordTable (tableWord ir plan) ir.numSlots).size := by simp
  rw [hl, hz] at hsz
  have hsz : bt.bytes.size + 4 * ir.numSlots ≤ (image ir plan).size := hsz
  have hf := I.fits hwf
  intro tgt ht
  have pf := wordTable_prefix (tableWord ir plan) ht
  have hk := wordTable_size (tableWord ir plan) tgt
  have ws := word_size (wordTable (tableWord ir plan) tgt) (tableWord ir plan tgt)
  have eA : wordAddr base (fidWord ir plan 13) + BitVec.ofNat 64 (4 * tgt) = base + BitVec.ofNat 64 (bt.bytes.size + (wordTable (tableWord ir plan) tgt).size) := by
    unfold wordAddr
    rw [z, hk, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hA : (base + BitVec.ofNat 64 (bt.bytes.size + (wordTable (tableWord ir plan) tgt).size)).toNat = base.toNat + (bt.bytes.size + 4 * tgt) := by
    rw [hk]; exact add_toNat (by omega)
  refine ⟨?_, by rw [eA, hA, I.code]; dsimp only; omega, by rw [eA, hA, I.code]; dsimp only; omega⟩
  unfold PcEntry
  rw [eA]
  exact I.word S (t0 := wordTable (tableWord ir plan) tgt) (by rw [hk, hz]; omega) (fun j hj => pf.2 _ (by rw [ws]; omega))

#trjitt_verify_axioms Fits.callx
#trjitt_verify_axioms Fits.pcTable

end Trjitt.Backend.Arm64Driver
