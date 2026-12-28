import Trjitt.Backend.Arm64ColdRun

/-!
# Decode of the ARM64 cold stepper

`decode_run` splits a word into its fields and reads the operands from the context.
-/

namespace Trjitt.Backend.Arm64Cold
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

open BitVec
open Trjitt.Sbpf Trjitt.Ir Trjitt.Tactics.FrameSpec Trjitt.Tactics.LnsymSim
open Trjitt.Emit.Arm64Encoder Trjitt.Emit.MemAndCallSim Trjitt.Emit.Arm64Stepper Trjitt.Emit.Arm64BranchFrames
open Trjitt.Backend.Arm64Emit Trjitt.Backend.ColdOp Trjitt.Backend.Arm64IsaLemmas Trjitt.Backend.Arm64ProofBase
open Trjitt.Backend.Arm64HostOracle (HostEnv EnvWf add_toNat)
open Trjitt.Backend.Arm64Driver (ImageAt)
open Trjitt.Backend.Arm64Call (ImageIn)
open Trjitt.Backend.X64ColdSim (RefAt WordAt TokAt upd rhsOf)
open Trjitt.Emit.X64Encoder (byteToU8)
open ZellicX86 (toBytesLE)
open Trjitt.Backend.BitVecBridges

set_option maxHeartbeats 400000
set_option autoImplicit false

/-! ## Fields -/

/-- A byte in a register. -/
abbrev byteR (b : UInt8) : BitVec 64 := b.toBitVec.setWidth 64

theorem nibbles : ∀ d s : Fin 16, evalUbfx64 (.ofBitVec (byteR (UInt8.ofNat d.val ||| UInt8.ofNat s.val <<< 4))) 0 4 = UInt64.ofNat d.val ∧
    evalUbfx64 (.ofBitVec (byteR (UInt8.ofNat d.val ||| UInt8.ofNat s.val <<< 4))) 4 4 = UInt64.ofNat s.val := by decide +kernel

theorem nibbles' {d s : UInt8} (hd : d.toNat < 16) (hs : s.toNat < 16) :
    (evalUbfx64 (.ofBitVec (byteR (d ||| s <<< 4))) 0 4).toBitVec = BitVec.ofNat 64 d.toNat ∧ (evalUbfx64 (.ofBitVec (byteR (d ||| s <<< 4))) 4 4).toBitVec = BitVec.ofNat 64 s.toNat := by
  have h := nibbles ⟨d.toNat, hd⟩ ⟨s.toNat, hs⟩
  dsimp only at h
  rw [UInt8.ofNat_toNat, UInt8.ofNat_toNat] at h
  exact ⟨congrArg UInt64.toBitVec h.1, congrArg UInt64.toBitVec h.2⟩

theorem byte_all {p : UInt8 → Prop} (h : ∀ i : Fin 256, p (UInt8.ofNat i.val)) (b : UInt8) : p b := by
  have := h ⟨b.toNat, b.toNat_lt⟩
  dsimp only at this
  rwa [UInt8.ofNat_toNat] at this

theorem bit7 (b : UInt8) : (evalUbfx64 (.ofBitVec (byteR b)) 7 1).toBitVec = if (b &&& coldFlagReg) == 0 then 0#64 else 1#64 :=
  byte_all (p := fun b => (evalUbfx64 (.ofBitVec (byteR b)) 7 1).toBitVec = if (b &&& coldFlagReg) == 0 then 0#64 else 1#64) (by decide +kernel) b

theorem bit6 (b : UInt8) : (evalUbfx64 (.ofBitVec (byteR b)) 6 1).toBitVec = if (b &&& coldFlagSext) == 0 then 0#64 else 1#64 :=
  byte_all (p := fun b => (evalUbfx64 (.ofBitVec (byteR b)) 6 1).toBitVec = if (b &&& coldFlagSext) == 0 then 0#64 else 1#64) (by decide +kernel) b

theorem tag6 (b : UInt8) : (evalUbfx64 (.ofBitVec (byteR b)) 0 6).toBitVec = byteR (b &&& coldOpcMask) :=
  byte_all (p := fun b => (evalUbfx64 (.ofBitVec (byteR b)) 0 6).toBitVec = byteR (b &&& coldOpcMask)) (by decide +kernel) b

theorem sext_off (o : Int16) : signExtend 64 (setWidth 16 (setWidth 64 o.toBitVec)) = (sextInt64 o.toInt).toBitVec := by
  rw [show setWidth 16 (setWidth 64 o.toBitVec) = o.toBitVec by apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth]; have := o.toBitVec.isLt; omega]
  rfl

theorem sext_imm (i : UInt32) : signExtend 64 (setWidth 32 (setWidth 64 i.toBitVec)) = (sext32To64 (Int32.ofUInt32 i)).toBitVec := by
  rw [show setWidth 32 (setWidth 64 i.toBitVec) = i.toBitVec by apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth]; have := i.toBitVec.isLt; omega]
  rfl

/-- The guest registers in the context. -/
def RegsAt (ctx : BitVec 64) (R : Nat → UInt64) (M : Memory) : Prop := ∀ i, i < 11 → Memory.read_bytes 8 (ctx + BitVec.ofNat 64 (8 * i)) M = (R i).toBitVec

theorem reg_addr (ctx : BitVec 64) (i : Nat) : ctx + (BitVec.ofNat 64 i <<< (3#6 : BitVec 6).toNat) = ctx + BitVec.ofNat 64 (8 * i) := by
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.reducePow, Nat.reduceMod]; omega

theorem add0 (a : BitVec 64) (k : Nat) : a + zeroExtend 64 0#12 <<< k = a := by
  rw [show (zeroExtend 64 0#12 : BitVec 64) = 0#64 by decide, BitVec.zero_shiftLeft, BitVec.add_zero]

section
variable {env : HostEnv} {base : BitVec 64} {img : ByteArray} {T : UInt32 → Nat} {n : Nat} {P : Par} {z : Sy} {s t : ArmState}

/-- What the decoder leaves for a word `f`. -/
structure Decoded (R : Nat → UInt64) (f : Fields) (G G' : Regs) : Prop where
  tag : G' 14#5 = byteR (f.opc &&& coldOpcMask)
  dst : G' 6#5 = BitVec.ofNat 64 f.dst.toNat
  src : G' 7#5 = BitVec.ofNat 64 f.src.toNat
  off : G' 8#5 = (sextInt64 f.off.toInt).toBitVec
  imm : G' 9#5 = f.imm.toBitVec.setWidth 64
  x   : G' 10#5 = (R f.dst.toNat).toBitVec
  y   : G' 11#5 = (rhsOf R f).toBitVec
  rest : Same [6#5, 7#5, 8#5, 9#5, 10#5, 11#5, 13#5, 14#5] G G'

theorem decode_run {k : Nat} (I : ImageAt env base img) (hwf : EnvWf env) (hM : ImageIn env z.M) (C : LAt base img T n k (decodeL (lid n))) (h : On base img k z t)
    {q : Nat} {f : Fields} {R : Nat → UInt64} (hW : WordAt img q f) (h15 : z.G 15#5 = base + BitVec.ofNat 64 q) (h5 : z.G 5#5 = byteR f.opc) (hR : RegsAt (z.G 0#5) R z.M)
    (hd : f.dst.toNat < 11) (hs : ((f.opc &&& coldFlagReg) == 0) = false → f.src.toNat < 11) :
    Go t (fun t' => ∃ G', On base img (T (lid n 5) + 1) ⟨G', noF, z.M⟩ t' ∧ Decoded R f z.G G') := by
  pieces [decodeL] at C
  obtain ⟨-, c1, c2, c3, c4, c5, c6, c7⟩ := C
  have at' : ∀ {n : Nat} {imm : BitVec 12} {sh d : Nat} {v : BitVec (n * 8)}, n ≤ 8 → (zeroExtend 64 imm <<< sh : BitVec 64) = BitVec.ofNat 64 d →
      CodeBuf.SliceAt img (q + d) ((toBytesLE v n).map byteToU8) → Memory.read_bytes n (z.G 15#5 + zeroExtend 64 imm <<< sh) z.M = v := by
    intro n imm sh d v hn he hsl
    rw [h15, he, BitVec.add_assoc, ← BitVec.ofNat_add]; exact read_image I hwf hM hn hsl
  have r1 : Memory.read_bytes 1 (z.G 15#5 + zeroExtend 64 1#12 <<< 0) z.M = (f.dst ||| f.src <<< 4).toBitVec := at' (d := 1) (by decide) (by decide) (by
    rw [show (toBytesLE (f.dst ||| f.src <<< 4).toBitVec 1).map byteToU8 = [f.dst ||| f.src <<< 4] from congrArg (fun x => [x]) (UInt8.eq_of_toBitVec_eq (by
      show ((f.dst ||| f.src <<< 4).toBitVec >>> (8 * 0)).setWidth 8 = _
      simp))]
    exact hW.regs)
  have r2 : Memory.read_bytes 2 (z.G 15#5 + zeroExtend 64 1#12 <<< 1) z.M = f.off.toBitVec := at' (n := 2) (d := 2) (by decide) (by decide) hW.off
  have r4 : Memory.read_bytes 4 (z.G 15#5 + zeroExtend 64 1#12 <<< 2) z.M = f.imm.toBitVec := at' (n := 4) (d := 4) (by decide) (by decide) hW.imm
  obtain ⟨nd, ns⟩ := nibbles' hW.dst hW.src
  refine Go.trans (h.run _ c1 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩) fun u hu => ?_
  have e6 : hu.sy.G 6#5 = BitVec.ofNat 64 f.dst.toNat := by
    show (evalUbfx64 (.ofBitVec (setWidth 64 (Memory.read_bytes 1 (z.G 15#5 + zeroExtend 64 1#12 <<< 0) z.M))) 0 4).toBitVec = _
    rw [r1]; exact nd
  have e7 : hu.sy.G 7#5 = BitVec.ofNat 64 f.src.toNat := by
    show (evalUbfx64 (.ofBitVec (setWidth 64 (Memory.read_bytes 1 (z.G 15#5 + zeroExtend 64 1#12 <<< 0) z.M))) 4 4).toBitVec = _
    rw [r1]; exact ns
  have e8 : hu.sy.G 8#5 = (sextInt64 f.off.toInt).toBitVec := by
    show signExtend 64 (setWidth 16 (setWidth 64 (Memory.read_bytes 2 (z.G 15#5 + zeroExtend 64 1#12 <<< 1) z.M))) = _
    rw [r2]; exact sext_off _
  have e9 : hu.sy.G 9#5 = f.imm.toBitVec.setWidth 64 := by
    show setWidth 64 (Memory.read_bytes 4 (z.G 15#5 + zeroExtend 64 1#12 <<< 2) z.M) = _
    rw [r4]
  have e10 : hu.sy.G 10#5 = (R f.dst.toNat).toBitVec := by
    show setWidth 64 (Memory.read_bytes 8 (z.G 0#5 + (hu.sy.G 6#5 <<< (3#6 : BitVec 6).toNat) + zeroExtend 64 0#12 <<< 3) z.M) = _
    rw [add0, e6, reg_addr, hR _ hd]; exact BitVec.setWidth_eq _
  have e13 : hu.sy.G 13#5 = if (f.opc &&& coldFlagReg) == 0 then 0#64 else 1#64 := by
    show (evalUbfx64 (.ofBitVec (z.G 5#5)) 7 1).toBitVec = _
    rw [h5]; exact bit7 _
  have rest : Same [6#5, 7#5, 8#5, 9#5, 10#5, 11#5, 13#5, 14#5] z.G hu.sy.G := by same
  have hu : On base img (k + 9) ⟨hu.sy.G, noF, z.M⟩ u := hu.forget
  revert hu
  generalize hu.sy.G = G1 at e6 e7 e8 e9 e10 e13 rest
  intro hu
  have g0 : G1 0#5 = z.G 0#5 := rest _ (by decide)
  have g5 : G1 5#5 = byteR f.opc := (rest _ (by decide)).trans h5
  -- the shared last word
  have fin : ∀ {G : Regs} {F : BitVec 4 → Option Bool} {u : ArmState}, On base img (T (lid n 5)) ⟨G, F, z.M⟩ u → Same [11#5, 13#5] G1 G → G 11#5 = (rhsOf R f).toBitVec →
      Go u (fun t' => ∃ G', On base img (T (lid n 5) + 1) ⟨G', noF, z.M⟩ t' ∧ Decoded R f z.G G') := by
    intro G F u hu hs e11
    rw [c6.1] at hu ⊢
    refine (hu.run _ c7 ⟨trivial, trivial⟩).mono fun u1 hu1 => ⟨hu1.sy.G, hu1.forget, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · show (evalUbfx64 (.ofBitVec (G 5#5)) 0 6).toBitVec = _
      rw [hs 5#5 (by decide), g5]; exact tag6 _
    · exact (hs 6#5 (by decide)).trans e6
    · exact (hs 7#5 (by decide)).trans e7
    · exact (hs 8#5 (by decide)).trans e8
    · exact (hs 9#5 (by decide)).trans e9
    · exact (hs 10#5 (by decide)).trans e10
    · exact e11
    · exact (rest.trans (hs.mono (by decide))).up (by decide) _
  cases hf : (f.opc &&& coldFlagReg) == 0 with
  | true =>
    rw [hf] at e13
    refine Go.trans (hu.zero c2.1 e13) fun u2 hu2 => ?_
    rw [c4.2.1] at hu2
    refine Go.trans (hu2.run _ c5 ⟨trivial, trivial⟩) fun u3 hu3 => ?_
    rw [show k + 13 + [sxtwR 11#5 9#5].length = T (lid n 5) from c6.1.symm] at hu3
    refine fin hu3 (by same) ?_
    show signExtend 64 (setWidth 32 (G1 9#5)) = _
    rw [e9, sext_imm]; unfold rhsOf; rw [hf]; rfl
  | false =>
    rw [hf] at e13
    refine Go.trans (hu.nonzero c2.1 (by rw [show Sy.G _ 13#5 = _ from e13]; decide)) fun u2 hu2 => ?_
    refine Go.trans (hu2.run _ c3 ⟨trivial, trivial, trivial⟩) fun u3 hu3 => ?_
    refine Go.trans (hu3.b c4.1) fun u4 hu4 => ?_
    refine fin hu4 (by same) ?_
    show setWidth 64 (Memory.read_bytes 8 (G1 0#5 + (G1 7#5 <<< (3#6 : BitVec 6).toNat) + zeroExtend 64 0#12 <<< 3) z.M) = _
    rw [add0, e7, g0, reg_addr, hR _ (hs hf)]; unfold rhsOf; rw [hf]; exact BitVec.setWidth_eq _

end

#trjitt_verify_axioms decode_run

end Trjitt.Backend.Arm64Cold
