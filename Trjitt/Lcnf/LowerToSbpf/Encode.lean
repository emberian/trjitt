import Trjitt.Lcnf.LowerToSbpf.Compile
import Trjitt.SbpfEncode

/-!
# Byte encoding of a compiled program

`encodeProgramText` writes each slot of a `VerifiedProgram` as one 8-byte sBPF word.
`encodeProgramText_size`, `readRawWord_encodeProgramText` and `decodeAt_encodeProgramText_v3`
state its length and that the v3 decoder reads back every instruction satisfying
`V3EncodableInsn`.
-/

namespace Trjitt.Lcnf

open Trjitt.Sbpf
open Trjitt.Lcnf.ParallelMoves

/-! ### 10.5. Verified Raw-Bytecode Serializer (`encodeProgramText`) -/

/-- Canonical 8-byte raw word residing at slot `pc` of `prog` (automatically emitting the
    high-32-bit `0x00` second slot immediately following any `lddw` at `pc - 1`). -/
def slotRawWord (prog : VerifiedProgram) (pc : Nat) : RawWord :=
  match prog.insns[pc]? with
  | some (some insn) => (encodeInsnRaw prog.version pc insn).1
  | _ =>
    if pc > 0 then
      match prog.insns[pc - 1]? with
      | some (some (.lddw _ imm64)) =>
        { opc := 0x00, dst := 0, src := 0, off := 0, imm := (imm64 >>> 32).toUInt32 }
      | _ => { opc := 0, dst := 0, src := 0, off := 0, imm := 0 }
    else { opc := 0, dst := 0, src := 0, off := 0, imm := 0 }

/-- Tail-recursive single-buffer serializer loop (`O(N)` time, RC=1 in-place `.push`). -/
def encodeProgramTextLoop (prog : VerifiedProgram) : Nat → Nat → ByteArray → ByteArray
  | 0, _, buf => buf
  | rem + 1, pc, buf =>
    encodeProgramTextLoop prog rem (pc + 1) (pushRawWord buf (slotRawWord prog pc))

/-- **Verified Raw-Bytecode Serializer (`encodeProgramText`):**
    Serializes any `VerifiedProgram` directly to a canonical 8-byte-per-slot little-endian
    sBPF `.text` `ByteArray` in a single pre-sized `O(N)` pass. -/
def encodeProgramText (prog : VerifiedProgram) : ByteArray :=
  encodeProgramTextLoop prog prog.insns.size 0 (ByteArray.emptyWithCapacity (prog.insns.size * 8))

private theorem encodeProgramTextLoop_size (prog : VerifiedProgram) :
    ∀ rem pc buf, (encodeProgramTextLoop prog rem pc buf).size = buf.size + rem * 8
  | 0, _, buf => by simp [encodeProgramTextLoop]
  | rem + 1, pc, buf => by
    unfold encodeProgramTextLoop
    rw [encodeProgramTextLoop_size, pushRawWord_size]
    omega

theorem encodeProgramText_size (prog : VerifiedProgram) :
    (encodeProgramText prog).size = prog.insns.size * 8 := by
  unfold encodeProgramText
  rw [encodeProgramTextLoop_size]
  exact Nat.zero_add _

private theorem encodeProgramTextLoop_get!_lt (prog : VerifiedProgram) :
    ∀ rem pc buf {i : Nat}, i < buf.size →
      (encodeProgramTextLoop prog rem pc buf).get! i = buf.get! i
  | 0, _, _, _, _ => rfl
  | rem + 1, pc, buf, i, hi => by
    unfold encodeProgramTextLoop
    rw [encodeProgramTextLoop_get!_lt prog rem (pc + 1) _ (by rw [pushRawWord_size]; omega),
        pushRawWord_get!_lt _ _ hi]

private theorem readRawWord_encodeProgramTextLoop (prog : VerifiedProgram) :
    ∀ rem startPc buf {pc : Nat},
      buf.size = startPc * 8 →
      startPc ≤ pc → pc < startPc + rem →
      (slotRawWord prog pc).dst < 16 →
      (slotRawWord prog pc).src < 16 →
      readRawWord (encodeProgramTextLoop prog rem startPc buf) pc = some (slotRawWord prog pc)
  | 0, _, _, _, _, _, hlt, _, _ => by omega
  | rem + 1, startPc, buf, pc, hsz, hge, hlt, hd, hs => by
    unfold encodeProgramTextLoop
    by_cases heq : pc = startPc
    · subst heq
      have hsz1 : (pushRawWord buf (slotRawWord prog pc)).size = pc * 8 + 8 := by
        rw [pushRawWord_size, hsz]
      have hpres : ∀ j, j < 8 →
          (encodeProgramTextLoop prog rem (pc + 1) (pushRawWord buf (slotRawWord prog pc))).get! (pc * 8 + j) =
          (pushRawWord buf (slotRawWord prog pc)).get! (pc * 8 + j) :=
        fun j hj => encodeProgramTextLoop_get!_lt prog rem (pc + 1) _ (by omega)
      have hp0 :
          (encodeProgramTextLoop prog rem (pc + 1) (pushRawWord buf (slotRawWord prog pc))).get! (pc * 8) =
          (pushRawWord buf (slotRawWord prog pc)).get! (pc * 8) :=
        encodeProgramTextLoop_get!_lt prog rem (pc + 1) _ (by omega)
      have hle_final : pc * 8 + 8 ≤ (encodeProgramTextLoop prog rem (pc + 1) (pushRawWord buf (slotRawWord prog pc))).size := by
        rw [encodeProgramTextLoop_size, hsz1]; omega
      have hle1 : pc * 8 + 8 ≤ (pushRawWord buf (slotRawWord prog pc)).size := by omega
      have hbase := readRawWord_pushRawWord_at buf (slotRawWord prog pc) hsz hd hs
      unfold readRawWord at hbase ⊢
      simp only [hle_final, hle1, ↓reduceIte, readU16LE, readU32LE] at hbase ⊢
      simpa only [
        show pc * 8 + 2 + 1 = pc * 8 + 3 by omega,
        show pc * 8 + 4 + 1 = pc * 8 + 5 by omega,
        show pc * 8 + 4 + 2 = pc * 8 + 6 by omega,
        show pc * 8 + 4 + 3 = pc * 8 + 7 by omega,
        hp0, hpres 1 (by omega), hpres 2 (by omega), hpres 3 (by omega),
        hpres 4 (by omega), hpres 5 (by omega), hpres 6 (by omega), hpres 7 (by omega)] using hbase
    · exact readRawWord_encodeProgramTextLoop prog rem (startPc + 1)
        (pushRawWord buf (slotRawWord prog startPc))
        (by rw [pushRawWord_size, hsz]; omega) (by omega) (by omega) hd hs

/-- **Universal Slot-Level Raw-Word Round-Trip (`readRawWord_encodeProgramText`):**
    Every slot `pc < prog.insns.size` serialized by `encodeProgramText prog` reads back via
    `Sbpf.readRawWord` to the exact `slotRawWord prog pc` (whenever register nibbles are `< 16`). -/
theorem readRawWord_encodeProgramText (prog : VerifiedProgram) {pc : Nat}
    (hpc : pc < prog.insns.size)
    (hd : (slotRawWord prog pc).dst < 16)
    (hs : (slotRawWord prog pc).src < 16) :
    readRawWord (encodeProgramText prog) pc = some (slotRawWord prog pc) :=
  readRawWord_encodeProgramTextLoop prog prog.insns.size 0
    (ByteArray.emptyWithCapacity (prog.insns.size * 8))
    rfl (Nat.zero_le _) (by omega) hd hs

/-- Predicates characterizing standard sBPF v3 instructions decodable 1:1 by `Sbpf.decodeAt .v3`. -/
def V3EncodableInsn : Insn → Prop
  | .lddw dst _             => dst < 16
  | .ldx _ dst src _        => dst < 16 ∧ src < 16
  | .stx _ dst src _        => dst < 16 ∧ src < 16
  | .stImm _ dst _ _        => dst < 16
  | .alu64Imm op dst imm    =>
      dst < 16 ∧
      (op = .add ∨ op = .sub ∨ op = .mul ∨ op = .div ∨ op = .or ∨ op = .and ∨
       op = .lsh ∨ op = .rsh ∨ (op = .neg ∧ imm = 0) ∨ op = .mod ∨ op = .xor ∨ op = .mov ∨ op = .arsh)
  | .alu64Reg op dst src    =>
      dst < 16 ∧ src < 16 ∧
      (op = .add ∨ op = .sub ∨ op = .mul ∨ op = .div ∨ op = .or ∨ op = .and ∨
       op = .lsh ∨ op = .rsh ∨ op = .mod ∨ op = .xor ∨ op = .mov ∨ op = .arsh)
  | .alu32Imm op dst imm    =>
      dst < 16 ∧
      (op = .add ∨ op = .sub ∨ op = .mul ∨ op = .div ∨ op = .or ∨ op = .and ∨
       op = .lsh ∨ op = .rsh ∨ (op = .neg ∧ imm = 0) ∨ op = .mod ∨ op = .xor ∨ op = .mov ∨ op = .arsh)
  | .alu32Reg op dst src    =>
      dst < 16 ∧ src < 16 ∧
      (op = .add ∨ op = .sub ∨ op = .mul ∨ op = .div ∨ op = .or ∨ op = .and ∨
       op = .lsh ∨ op = .rsh ∨ op = .mod ∨ op = .xor ∨ op = .mov ∨ op = .arsh)
  | .endian _ dst           => dst < 16
  | .ja _                   => True
  | .jcc64Imm _ dst _ _     => dst < 16
  | .jcc64Reg _ dst src _   => dst < 16 ∧ src < 16
  | .jcc32Imm _ dst _ _     => dst < 16
  | .jcc32Reg _ dst src _   => dst < 16 ∧ src < 16
  | .callSyscall _          => True
  | .callReg r              => r < 16
  | .exit                   => True
  | .callImm _              => False

/-- **Universal sBPF v3 Decode Round-Trip (`decodeAt_encodeProgramText_v3`):**
    For every sBPF v3 program `prog` and every `V3EncodableInsn` at `pc < prog.insns.size`
    (with `prog.insns[pc + 1]? = some none` for 2-slot `lddw`), `Sbpf.decodeAt .v3` on
    `encodeProgramText prog` recovers `insn` verbatim! -/
theorem decodeAt_encodeProgramText_v3 (prog : VerifiedProgram) {pc : Nat} {insn : Insn}
    (hver : prog.version = .v3)
    (hpc : pc < prog.insns.size)
    (hat : prog.insns[pc]? = some (some insn))
    (henc : V3EncodableInsn insn)
    (hlddw : ∀ dst imm64, insn = .lddw dst imm64 →
      pc + 1 < prog.insns.size ∧ prog.insns[pc + 1]? = some none) :
    decodeAt .v3 (encodeProgramText prog) pc = .ok insn := by
  have hslot : slotRawWord prog pc = (encodeInsnRaw .v3 pc insn).1 := by
    simp [slotRawWord, hat, hver]
  have h0lt16 : (0 : UInt8) < 16 := by decide
  cases insn with
  | lddw dst imm64 =>
    obtain ⟨hpc1, hnext⟩ := hlddw dst imm64 rfl
    have hslot1 : slotRawWord prog (pc + 1) =
        { opc := 0x00, dst := 0, src := 0, off := 0, imm := (imm64 >>> 32).toUInt32 } := by
      simp [slotRawWord, hnext, hat]
    have hr0 := readRawWord_encodeProgramText prog hpc
      (by rw [hslot]; exact henc) (by rw [hslot]; exact h0lt16)
    have hr1 := readRawWord_encodeProgramText prog hpc1
      (by rw [hslot1]; exact h0lt16) (by rw [hslot1]; exact h0lt16)
    rw [hslot] at hr0; rw [hslot1] at hr1
    have hstep : decodeAt .v3 (encodeProgramText prog) pc =
        .ok (.lddw dst (imm64.toUInt32.toUInt64 ||| ((imm64 >>> 32).toUInt32.toUInt64 <<< 32))) := by
      unfold decodeAt decodeAtWithMode
      rw [hr0, hr1]; rfl
    rw [hstep, u64_lo_hi_roundtrip]
  | ldx w dst src off =>
    have hr0 := readRawWord_encodeProgramText prog hpc
      (by rw [hslot]; exact henc.1) (by rw [hslot]; exact henc.2)
    rw [hslot] at hr0
    unfold decodeAt decodeAtWithMode; rw [hr0]
    cases w <;> rfl
  | stx w dst src off =>
    have hr0 := readRawWord_encodeProgramText prog hpc
      (by rw [hslot]; exact henc.1) (by rw [hslot]; exact henc.2)
    rw [hslot] at hr0
    unfold decodeAt decodeAtWithMode; rw [hr0]
    cases w <;> rfl
  | stImm w dst off imm =>
    have hr0 := readRawWord_encodeProgramText prog hpc
      (by rw [hslot]; exact henc) (by rw [hslot]; exact h0lt16)
    rw [hslot] at hr0
    unfold decodeAt decodeAtWithMode; rw [hr0]
    cases w <;> rfl
  | alu64Imm op dst imm =>
    obtain ⟨hd, hop⟩ := henc
    have hr0 := readRawWord_encodeProgramText prog hpc
      (by rw [hslot]; exact hd) (by rw [hslot]; exact h0lt16)
    rw [hslot] at hr0
    unfold decodeAt decodeAtWithMode; rw [hr0]
    rcases hop with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨rfl, rfl⟩ | rfl | rfl | rfl | rfl <;> rfl
  | alu64Reg op dst src =>
    obtain ⟨hd, hs, hop⟩ := henc
    have hr0 := readRawWord_encodeProgramText prog hpc
      (by rw [hslot]; exact hd) (by rw [hslot]; exact hs)
    rw [hslot] at hr0
    unfold decodeAt decodeAtWithMode; rw [hr0]
    rcases hop with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  | alu32Imm op dst imm =>
    obtain ⟨hd, hop⟩ := henc
    have hr0 := readRawWord_encodeProgramText prog hpc
      (by rw [hslot]; exact hd) (by rw [hslot]; exact h0lt16)
    rw [hslot] at hr0
    unfold decodeAt decodeAtWithMode; rw [hr0]
    rcases hop with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨rfl, rfl⟩ | rfl | rfl | rfl | rfl <;> rfl
  | alu32Reg op dst src =>
    obtain ⟨hd, hs, hop⟩ := henc
    have hr0 := readRawWord_encodeProgramText prog hpc
      (by rw [hslot]; exact hd) (by rw [hslot]; exact hs)
    rw [hslot] at hr0
    unfold decodeAt decodeAtWithMode; rw [hr0]
    rcases hop with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  | endian kind dst =>
    have hr0 := readRawWord_encodeProgramText prog hpc
      (by rw [hslot]; exact henc) (by rw [hslot]; exact h0lt16)
    rw [hslot] at hr0
    unfold decodeAt decodeAtWithMode; rw [hr0]
    cases kind <;> rfl
  | ja off =>
    have hr0 := readRawWord_encodeProgramText prog hpc
      (by rw [hslot]; exact h0lt16) (by rw [hslot]; exact h0lt16)
    rw [hslot] at hr0
    unfold decodeAt decodeAtWithMode; rw [hr0]
    rfl
  | jcc64Imm c dst off imm =>
    have hr0 := readRawWord_encodeProgramText prog hpc
      (by rw [hslot]; exact henc) (by rw [hslot]; exact h0lt16)
    rw [hslot] at hr0
    unfold decodeAt decodeAtWithMode; rw [hr0]
    cases c <;> rfl
  | jcc64Reg c dst src off =>
    have hr0 := readRawWord_encodeProgramText prog hpc
      (by rw [hslot]; exact henc.1) (by rw [hslot]; exact henc.2)
    rw [hslot] at hr0
    unfold decodeAt decodeAtWithMode; rw [hr0]
    cases c <;> rfl
  | jcc32Imm c dst off imm =>
    have hr0 := readRawWord_encodeProgramText prog hpc
      (by rw [hslot]; exact henc) (by rw [hslot]; exact h0lt16)
    rw [hslot] at hr0
    unfold decodeAt decodeAtWithMode; rw [hr0]
    cases c <;> rfl
  | jcc32Reg c dst src off =>
    have hr0 := readRawWord_encodeProgramText prog hpc
      (by rw [hslot]; exact henc.1) (by rw [hslot]; exact henc.2)
    rw [hslot] at hr0
    unfold decodeAt decodeAtWithMode; rw [hr0]
    cases c <;> rfl
  | callSyscall hash =>
    have hr0 := readRawWord_encodeProgramText prog hpc
      (by rw [hslot]; exact h0lt16) (by rw [hslot]; exact h0lt16)
    rw [hslot] at hr0
    unfold decodeAt decodeAtWithMode; rw [hr0]
    rfl
  | callReg r =>
    have hr0 := readRawWord_encodeProgramText prog hpc
      (by rw [hslot]; exact henc) (by rw [hslot]; exact h0lt16)
    rw [hslot] at hr0
    unfold decodeAt decodeAtWithMode; rw [hr0]
    rfl
  | exit =>
    have hr0 := readRawWord_encodeProgramText prog hpc
      (by rw [hslot]; exact h0lt16) (by rw [hslot]; exact h0lt16)
    rw [hslot] at hr0
    unfold decodeAt decodeAtWithMode; rw [hr0]
    rfl
  | callImm _ => exact False.elim henc

#trjitt_verify_axioms Trjitt.Lcnf.encodeProgramText_size
#trjitt_verify_axioms Trjitt.Lcnf.readRawWord_encodeProgramText
#trjitt_verify_axioms Trjitt.Lcnf.decodeAt_encodeProgramText_v3


end Trjitt.Lcnf
