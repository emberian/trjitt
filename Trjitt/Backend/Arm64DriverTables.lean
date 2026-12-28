import Trjitt.Backend.Arm64DriverHelpers
import Trjitt.Backend.Arm64CallLinks
import Trjitt.Backend.Arm64ImageData

/-!
# Fault stubs of a compiled ARM64 program

`fault_here`: the stub `block_at` finds for a queued fault, the dispatcher, its table and the common epilogue
together are a `StubHere`, the fact the trap theorems ask for. The table's bytes are read in the relocated
image (`table_slice`): no branch lies inside a table, so the relocation pass leaves it alone.
-/

namespace Trjitt.Backend.Arm64Driver
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

open Trjitt.Sbpf Trjitt.Ir Trjitt.Tactics.FrameSpec
open Trjitt.Emit.Arm64BranchFrames Trjitt.Emit.Arm64Encoder
open Trjitt.Backend.Arm64Emit Trjitt.Backend.Arm64ColdStepper Trjitt.Backend.TargetCfgSim
open Trjitt.Backend.Arm64HostOracle Trjitt.Backend.Arm64Relocation Trjitt.Backend.Arm64Call
open Trjitt.Backend.Arm64ProofBase Trjitt.Backend.Arm64BranchHost Trjitt.Backend.Arm64FaultPath
open Trjitt.Backend.Arm64SliceSim
open_private Trjitt.Backend.Arm64Emit.pushFaultTableEntry Trjitt.Backend.Arm64Emit.pushTableU32LE from Trjitt.Backend.Arm64Emit

variable {ir : PackedIrProg} {plan : MachPlan}

/-- The final image. -/
abbrev image (ir : PackedIrProg) (plan : MachPlan) : ByteArray := applyArm64Fixups (fin ir plan).1 (fin ir plan).2

/-- The word the `k`-th fixed id is bound to. -/
abbrev fidWord (ir : PackedIrProg) (plan : MachPlan) (k : UInt32) : Nat := wordOf (fin ir plan).2 (fid plan k)

/-! ## Placement in words -/

/-- `f`'s code starts at word `i` of the final buffer. -/
def AtWordOf (ir : PackedIrProg) (plan : MachPlan) (i : Nat) (f : CodeBuf → CodeBuf) : Prop :=
  ∃ b, CodeBufFixupsWf b ∧ b.bytes.size = 4 * i ∧ CodeBufExtends (f b) (fin ir plan).1

theorem word_of_offset {b cb : CodeBuf} {o : Array UInt32} {id : UInt32} (al : b.bytes.size % 4 = 0) (h : o[id.toNat]! = b.bytes.size.toUInt32)
    (hs : b.bytes.size ≤ cb.bytes.size) (hc : cb.bytes.size < 2 ^ 32) : b.bytes.size = 4 * wordOf o id := by
  unfold wordOf
  rw [h, small_id (by omega)]
  omega

theorem Placed.word (F : Fits ir plan) {k : UInt32} {f : CodeBuf → CodeBuf} [hf : ∀ b, Grew b (f b)] (h : Placed ir plan k f) :
    AtWordOf ir plan (fidWord ir plan k) f := by
  obtain ⟨b, w, al, e, ext⟩ := h
  exact ⟨b, w, word_of_offset al e (Nat.le_trans (hf b).le ext.bytesPrefix.1) F.code, ext⟩

/-! ## Tables -/

/-- **A table in the relocated image.** -/
theorem table_slice {b : CodeBuf} {t : ByteArray} {offs : Array UInt32} {cb : CodeBuf} (w : CodeBufFixupsWf b)
    (ext : CodeBufExtends (b.emitByteArray t) cb) : CodeBuf.SliceAt (applyArm64Fixups cb offs) b.bytes.size t.data.toList :=
  applyArm64Fixups_sliceAt_of_pure_span (b₁ := b.emitByteArray t) offs w rfl ext (Nat.le_refl _) (sliceAt_byteArray_append_right _ _)

/-- `env.image` is the image `img` at `base`. -/
structure ImageAt (env : HostEnv) (base : BitVec 64) (img : ByteArray) : Prop where
  code  : env.code = ⟨base, img.size⟩
  bytes : ∀ k, k < img.size → env.image (base + BitVec.ofNat 64 k) = (img.get! k).toBitVec

theorem read_succ (n : Nat) (a : BitVec 64) (M : Memory) :
    (Memory.read_bytes (n + 1) a M).toNat = (M a).toNat + 256 * (Memory.read_bytes n (a + 1#64) M).toNat := by
  rw [Memory.read_bytes]
  simp only [BitVec.toNat_cast, BitVec.toNat_append]
  have h : (M.read a).toNat < 2 ^ 8 := (M.read a).isLt
  rw [← Nat.shiftLeft_add_eq_or_of_lt h, Nat.shiftLeft_eq]
  show _ + (M a).toNat = _
  omega

/-- The bytes of a table entry at image offset `p`. -/
theorem ImageAt.byte {env : HostEnv} {base : BitVec 64} {img : ByteArray} (I : ImageAt env base img) {t : ByteArray} {o : Nat}
    (S : CodeBuf.SliceAt img o t.data.toList) {j : Nat} (hj : j < t.size) :
    env.image (base + BitVec.ofNat 64 (o + j)) = (t.get! j).toBitVec := by
  have hj' : j < t.data.toList.length := by simpa using hj
  rw [I.bytes _ (by have := S.1; omega), S.2 j hj']
  congr 1
  show _ = t.data[j]!
  rw [getElem!_pos t.data j hj, Array.getElem_toList]

theorem get_prefix {a b : ByteArray} (h : CodeBuf.IsPrefix a b) {j : Nat} (hj : j < a.size) : b.get! j = a.get! j := h.2 j hj

theorem push_at (t : ByteArray) (v : UInt8) {i : Nat} (h : i = t.size) : (t.push v).get! i = v := by
  subst h; exact CodeBuf.byteArray_get!_push_self t v

/-- The four bytes of a word appended to a table. -/
theorem word_bytes (t : ByteArray) (v : UInt32) : (pushTableU32LE t v).get! t.size = (v &&& 0xFF).toUInt8 ∧
    (pushTableU32LE t v).get! (t.size + 1) = ((v >>> 8) &&& 0xFF).toUInt8 ∧ (pushTableU32LE t v).get! (t.size + 2) = ((v >>> 16) &&& 0xFF).toUInt8 ∧
    (pushTableU32LE t v).get! (t.size + 3) = ((v >>> 24) &&& 0xFF).toUInt8 := by
  unfold pushTableU32LE
  refine ⟨?_, ?_, ?_, push_at _ _ (by simp only [ByteArray.size_push])⟩
  · rw [CodeBuf.byteArray_get!_push_lt _ _ (by simp only [ByteArray.size_push]; omega), CodeBuf.byteArray_get!_push_lt _ _ (by simp only [ByteArray.size_push]; omega),
      CodeBuf.byteArray_get!_push_lt _ _ (by simp only [ByteArray.size_push]; omega)]
    exact push_at _ _ rfl
  · rw [CodeBuf.byteArray_get!_push_lt _ _ (by simp only [ByteArray.size_push]; omega), CodeBuf.byteArray_get!_push_lt _ _ (by simp only [ByteArray.size_push]; omega)]
    exact push_at _ _ (by simp only [ByteArray.size_push])
  · rw [CodeBuf.byteArray_get!_push_lt _ _ (by simp only [ByteArray.size_push]; omega)]
    exact push_at _ _ (by simp only [ByteArray.size_push])

/-- The byte `(kind, length)` of an entry. -/
def auxOf (kind len : UInt32) : UInt8 := ((len &&& (0xF : UInt32)) ||| ((kind &&& (0xF : UInt32)) <<< (4 : UInt32))).toUInt8

theorem entry_bytes (t : ByteArray) (pc refund : Nat) (code : ExitCode) (kind len : UInt32) :
    let e := entryOf t pc refund code kind len
    (∀ j, j < 4 → e.get! (t.size + j) = (pushTableU32LE t (UInt32.ofNat pc)).get! (t.size + j)) ∧
    e.get! (t.size + 4) = UInt8.ofNat (refund % 256) ∧ e.get! (t.size + 5) = UInt8.ofNat ((refund / 256) % 256) ∧
    e.get! (t.size + 6) = code.toUInt32.toUInt8 ∧ e.get! (t.size + 7) = auxOf kind len := by
  have hz := word_size t (UInt32.ofNat pc)
  dsimp only
  unfold entryOf pushFaultTableEntry
  dsimp only
  refine ⟨fun j hj => ?_, ?_, ?_, ?_, push_at _ _ (by simp only [ByteArray.size_push, hz])⟩
  · rw [CodeBuf.byteArray_get!_push_lt _ _ (by simp only [ByteArray.size_push]; omega), CodeBuf.byteArray_get!_push_lt _ _ (by simp only [ByteArray.size_push]; omega),
      CodeBuf.byteArray_get!_push_lt _ _ (by simp only [ByteArray.size_push]; omega), CodeBuf.byteArray_get!_push_lt _ _ (by omega)]
  · rw [CodeBuf.byteArray_get!_push_lt _ _ (by simp only [ByteArray.size_push]; omega), CodeBuf.byteArray_get!_push_lt _ _ (by simp only [ByteArray.size_push]; omega),
      CodeBuf.byteArray_get!_push_lt _ _ (by simp only [ByteArray.size_push]; omega)]
    exact push_at _ _ hz.symm
  · rw [CodeBuf.byteArray_get!_push_lt _ _ (by simp only [ByteArray.size_push]; omega), CodeBuf.byteArray_get!_push_lt _ _ (by simp only [ByteArray.size_push]; omega)]
    exact push_at _ _ (by simp only [ByteArray.size_push, hz])
  · rw [CodeBuf.byteArray_get!_push_lt _ _ (by simp only [ByteArray.size_push]; omega)]
    exact push_at _ _ (by simp only [ByteArray.size_push, hz])

theorem byte_nat (v : UInt32) (k : Fin 4) : ((v >>> (8 * k.val.toUInt32)) &&& 0xFF).toUInt8.toNat = v.toNat / 2 ^ (8 * k.val) % 256 := by
  have key : ∀ x : UInt32, (x &&& 0xFF).toUInt8.toNat = x.toNat % 256 := fun x => by
    show (x &&& 0xFF).toNat % 256 = _
    rw [UInt32.toNat_and]
    show (x.toNat &&& (2 ^ 8 - 1)) % 256 = _
    rw [Nat.and_two_pow_sub_one_eq_mod]; omega
  rw [key, UInt32.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
  congr 2
  revert k; decide

/-- **A table word**, read back from the image. -/
theorem ImageAt.word {env : HostEnv} {base : BitVec 64} {img : ByteArray} (I : ImageAt env base img) {t t0 : ByteArray} {v : UInt32} {o : Nat}
    (S : CodeBuf.SliceAt img o t.data.toList) (p : t0.size + 4 ≤ t.size)
    (h : ∀ j, j < 4 → t.get! (t0.size + j) = (pushTableU32LE t0 v).get! (t0.size + j)) :
    Memory.read_bytes 4 (base + BitVec.ofNat 64 (o + t0.size)) env.image = v.toBitVec := by
  have e : ∀ j, base + BitVec.ofNat 64 (o + t0.size) + BitVec.ofNat 64 j = base + BitVec.ofNat 64 (o + (t0.size + j)) := fun j => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_assoc]
  have b := fun j (hj : j < 4) => (I.byte S (j := t0.size + j) (by omega)).trans (congrArg UInt8.toBitVec (h j hj))
  obtain ⟨w0, w1, w2, w3⟩ := word_bytes t0 v
  have n0 : (v &&& 0xFF).toUInt8.toNat = v.toNat / 2 ^ 0 % 256 := by have := byte_nat v 0; simpa using this
  have n1 : ((v >>> 8) &&& 0xFF).toUInt8.toNat = v.toNat / 2 ^ 8 % 256 := byte_nat v 1
  have n2 : ((v >>> 16) &&& 0xFF).toUInt8.toNat = v.toNat / 2 ^ 16 % 256 := byte_nat v 2
  have n3 : ((v >>> 24) &&& 0xFF).toUInt8.toNat = v.toNat / 2 ^ 24 % 256 := byte_nat v 3
  apply BitVec.eq_of_toNat_eq
  have hv := v.toNat_lt
  rw [read_succ, read_succ, read_succ, read_succ]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [show base + (BitVec.ofNat 64 (o + t0.size) + 1#64) = base + BitVec.ofNat 64 (o + (t0.size + 1)) from by rw [← BitVec.add_assoc]; exact e 1,
    show base + (BitVec.ofNat 64 (o + t0.size) + 2#64) = base + BitVec.ofNat 64 (o + (t0.size + 2)) from by rw [← BitVec.add_assoc]; exact e 2,
    show base + (BitVec.ofNat 64 (o + t0.size) + 3#64) = base + BitVec.ofNat 64 (o + (t0.size + 3)) from by rw [← BitVec.add_assoc]; exact e 3,
    show base + BitVec.ofNat 64 (o + t0.size) = base + BitVec.ofNat 64 (o + (t0.size + 0)) from rfl,
    b 0 (by decide), b 1 (by decide), b 2 (by decide), b 3 (by decide)]
  rw [Nat.add_zero, w0, w1, w2, w3]
  show (v &&& 0xFF).toUInt8.toNat + 256 * (((v >>> 8) &&& 0xFF).toUInt8.toNat + 256 * (((v >>> 16) &&& 0xFF).toUInt8.toNat +
    256 * (((v >>> 24) &&& 0xFF).toUInt8.toNat + 256 * 0))) = v.toNat
  rw [n0, n1, n2, n3]
  omega

theorem ImageAt.fits {env : HostEnv} {base : BitVec 64} {img : ByteArray} (I : ImageAt env base img) (h : EnvWf env) : base.toNat + img.size ≤ 2 ^ 64 := by
  have := EnvWf.code_fits h
  rw [I.code] at this
  exact this

/-- **One entry of the fault table**, as the dispatcher reads it from the image. -/
theorem ImageAt.entry {env : HostEnv} {base : BitVec 64} {img : ByteArray} (I : ImageAt env base img) {t t0 : ByteArray} {o pc refund : Nat}
    {code : ExitCode} {kind len : UInt32} (S : CodeBuf.SliceAt img o t.data.toList) (hr : refund < 65536)
    (p : CodeBuf.IsPrefix (entryOf t0 pc refund code kind len) t) :
    EntryAt env.image (base + BitVec.ofNat 64 (o + t0.size)) (BitVec.ofNat 32 pc) (BitVec.ofNat 16 refund) (BitVec.ofNat 8 code.toUInt32.toNat)
      (auxOf kind len).toBitVec := by
  obtain ⟨e0, e4, e5, e6, e7⟩ := entry_bytes t0 pc refund code kind len
  have hz := entry_size t0 pc refund code kind len
  have hp := p.1
  have at' : ∀ j k, base + BitVec.ofNat 64 (o + t0.size) + BitVec.ofNat 64 j + BitVec.ofNat 64 k = base + BitVec.ofNat 64 (o + (t0.size + (j + k))) := fun j k => by
    rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add, Nat.add_assoc]
  have b : ∀ j, j < 8 → env.image (base + BitVec.ofNat 64 (o + (t0.size + j))) = ((entryOf t0 pc refund code kind len).get! (t0.size + j)).toBitVec :=
    fun j hj => (I.byte S (by omega)).trans (congrArg _ (p.2 _ (by omega)))
  have one : ∀ j, j < 8 → Memory.read_bytes 1 (base + BitVec.ofNat 64 (o + t0.size) + BitVec.ofNat 64 j) env.image =
      ((entryOf t0 pc refund code kind len).get! (t0.size + j)).toBitVec := fun j hj => by
    apply BitVec.eq_of_toNat_eq
    rw [read_succ, ← BitVec.add_zero (base + BitVec.ofNat 64 (o + t0.size) + BitVec.ofNat 64 j)]
    rw [show (0#64 : BitVec 64) = BitVec.ofNat 64 0 from rfl, at' j 0, b (j + 0) (by omega)]
    rfl
  refine ⟨?_, ?_, (one 6 (by decide)).trans ?_, (one 7 (by decide)).trans (congrArg _ e7)⟩
  · refine (I.word S (v := UInt32.ofNat pc) (by omega) (fun j hj => (p.2 _ (by omega)).trans (e0 j hj))).trans ?_
    rfl
  · apply BitVec.eq_of_toNat_eq
    rw [read_succ, read_succ]
    have h4 := b 4 (by decide)
    have h5 := b 5 (by decide)
    rw [show base + BitVec.ofNat 64 (o + t0.size) + 4#64 = base + BitVec.ofNat 64 (o + (t0.size + 4)) from by have := at' 4 0; simpa using this, h4,
      show base + BitVec.ofNat 64 (o + (t0.size + 4)) + 1#64 = base + BitVec.ofNat 64 (o + (t0.size + 5)) from by
        rw [BitVec.add_assoc, show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]; rfl, h5, e4, e5]
    show (UInt8.ofNat (refund % 256)).toNat + 256 * ((UInt8.ofNat (refund / 256 % 256)).toNat + 256 * 0) = refund % 65536
    show refund % 256 % 256 + 256 * (refund / 256 % 256 % 256 + 256 * 0) = _
    omega
  · rw [e6]; rfl

/-! ## The fault stubs -/

/-- **A stub with an entry of the fault table is a `StubHere`.** -/
theorem Fits.stub_here (F : Fits ir plan) (R : relocOk (fin ir plan).1 (fin ir plan).2 = true) {env : HostEnv} {base : BitVec 64}
    (I : ImageAt env base (image ir plan)) (hwf : EnvWf env) {g : ColdSt → ColdSt} {tid : UInt32} {pc refund : Nat} {code : ExitCode} {kind len : UInt32}
    (h : Thru ir plan g tid.toNat) (hb : ∀ s, (g s).buf = emitArm64CompactIdxJump s.buf s.count (fid plan 17))
    (ht : ∀ s, (g s).table = entryOf s.table pc refund code kind len) (hr : refund < 65536) :
    StubHere base (fin ir plan).1 (fin ir plan).2 env (wordOf (fin ir plan).2 tid) (fidWord ir plan 14) pc refund code (auxOf kind len).toBitVec := by
  obtain ⟨s, g, e, ext, pt, -⟩ := h
  rw [hb] at ext
  rw [ht] at pt
  have hz := entry_size s.table pc refund code kind len
  have hp := pt.1
  have hc : (cold ir plan).count > 0 := by
    have := F.coldGood.table
    rcases Nat.eq_zero_or_pos (cold ir plan).count.toNat with h0 | h0
    · omega
    · exact UInt32.lt_iff_toNat_lt.mpr h0
  obtain ⟨P17, P18⟩ := F.faults hc
  obtain ⟨bh, w1, z1, x1⟩ := P17.word F
  obtain ⟨bt, w2, al2, o2, x2⟩ := P18
  have z2 : bt.bytes.size = 4 * fidWord ir plan 18 := word_of_offset al2 o2 (Nat.le_trans (Nat.le_trans (by omega) (isPrefix_byteArray_append bt.bytes _).1) x2.bytesPrefix.1) F.code
  have S := table_slice (offs := (fin ir plan).2) w2 x2
  have hsz := S.1
  have hq : s.buf.bytes.size = 4 * wordOf (fin ir plan).2 tid :=
    word_of_offset g.al e (Nat.le_trans (idxJump_grows _ _ _).1.le ext.bytesPrefix.1) F.code
  have hm : measureMovImm64Words s.count.toUInt64 ≤ 4 := by unfold measureMovImm64Words; dsimp only; (repeat' split) <;> omega
  have hA : wordAddr base (fidWord ir plan 18) + BitVec.ofNat 64 (8 * s.count.toNat) = base + BitVec.ofNat 64 (bt.bytes.size + s.table.size) := by
    rw [z2, g.table, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hf : base.toNat + (image ir plan).size ≤ 2 ^ 64 := I.fits hwf
  have hl : (cold ir plan).table.data.toList.length = (cold ir plan).table.size := by simp
  rw [hl] at hsz
  have hsz : bt.bytes.size + (cold ir plan).table.size ≤ (image ir plan).size := hsz
  have hA' : (base + BitVec.ofNat 64 (bt.bytes.size + s.table.size)).toNat = base.toNat + (bt.bytes.size + s.table.size) := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  refine ⟨s.buf, bh, s.count, fid plan 17, fid plan 18, fid plan 14, fidWord ir plan 17, fidWord ir plan 18, g.wf, hq, ext, ?_, w1, z1, x1,
    ?_, ?_, ?_, ?_, ?_⟩
  · unfold emitArm64CompactIdxJump at ext
    exact relocOk_link (op := encodeB 0#26) (kind := fixupB26) (q := wordOf (fin ir plan).2 tid + measureMovImm64Words s.count.toUInt64) R ext rfl
      (by rw [emitMovImm64ToBuf_size, hq]; omega) (by omega) (by omega) (by unfold slack; omega)
  · have gh : Grew (emitFixupWord bh (encodeAdr Arm64IsaLemmas.xWin0 0#21) (fid plan 18) fixupAdr21) (emitArm64FaultTableHelper bh (fid plan 18) (fid plan 14)) := by
      unfold emitArm64FaultTableHelper; dsimp only; infer_instance
    exact relocOk_adr R ((gh.ext (Nat.lt_of_le_of_lt x1.bytesPrefix.1 F.code)).trans x1) z1 bh z1
  · unfold emitArm64FaultTableHelper at x1
    refine relocOk_link (op := encodeB 0#26) (kind := fixupB26) (q := fidWord ir plan 17 + 21) R x1 rfl ?_ (by omega) (by omega) (by decide)
    simp only [emitArm64Word_size, emitFixupWord_size, emitBToTarget_size, z1]; omega
  · rw [hA]
    exact I.entry S hr pt
  · rw [hA, hA', I.code]; dsimp only; omega
  · rw [hA, hA', I.code]; dsimp only; omega

/-- **The stub of a queued fault is a `StubHere`.** -/
theorem Fits.fault_here (F : Fits ir plan) (R : relocOk (fin ir plan).1 (fin ir plan).2 = true) {env : HostEnv} {base : BitVec 64}
    (I : ImageAt env base (image ir plan)) (hwf : EnvWf env) {isl : UInt32} {x : QueuedFaultStub} (h : FaultAt ir plan isl x) (hr : x.cuRefund < 65536) :
    StubHere base (fin ir plan).1 (fin ir plan).2 env (wordOf (fin ir plan).2 x.targetId) (fidWord ir plan 14) x.haltPc x.cuRefund x.exitCode
      (auxOf x.faultKind x.faultLen).toBitVec :=
  F.stub_here R I hwf h (fun s => by unfold faultStep faultNext; rw [ite_eq_left hr]) (fun s => by unfold faultStep faultNext; rw [ite_eq_left hr]) hr

#trjitt_verify_axioms Fits.fault_here

end Trjitt.Backend.Arm64Driver
