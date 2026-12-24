import Trjitt.Backend.X64DriverItems
import Trjitt.Backend.X64CallHalt
import Trjitt.Backend.X64ColdOoc
import Trjitt.Backend.X64WholeSim
import Trjitt.Backend.X64BlockDoor

/-!
# The pure out-of-compute path, from the block header to the C caller

A block of `isPureFixedSlotOocBlock` entered with too few units: the debit goes negative, the
branch reaches the block's descriptor, the descriptor hands its pc and charge to the shared stub,
and the stub returns the charge, advances the halt pc by the units that were left, and leaves
through the epilogue. `ooc_stub_haltRel` runs all of it on the emitted code. `pure_ooc` joins it
to the guest: the caller sees the exit code, pc and meter of the guest's own halt.
-/

namespace Trjitt.Backend.X64ColdOoc

open BitVec ZellicX86 ZellicX86.Decode Trjitt.Sbpf Trjitt.Ir
open Trjitt.Tactics Trjitt.Tactics.ZellicX86Sim Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Encoder Trjitt.Emit.X64Step Trjitt.Emit.X64Stepper
open Trjitt.Emit.MemAndCallSim
open Trjitt.Backend Trjitt.Backend.BitVecBridges Trjitt.Backend.X64IsaLemmas
open Trjitt.Backend.X64CodeBuf Trjitt.Backend.X64EmitOps Trjitt.Backend.X64Emit
open Trjitt.Backend.X64Proofs
open Trjitt.Backend.X64HostOracle (rd64 rd32 span_add_toNat)
open Trjitt.Backend.X64StoreFault
open Trjitt.Backend.X64Adequacy
open Trjitt.Backend.X64Rel
open Trjitt.Backend.X64CallKit
open Trjitt.Backend.X64OpSimCall
open Trjitt.Backend.X64DriverTotal
open Trjitt.Backend.X64SliceSim (X64Ext X64At emittedAt_final)
open Trjitt.Backend.X64LayoutProofs
open Trjitt.Backend.TargetCfgSim

set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

/-! ## The emitted code as items -/

def unpackItems : List Item :=
  [.ins (mov32rr rcx rdx), .ins (shift32imm .shr rcx 22), .ins (alu32ri32 .and rdx 0x3fffff)]

/-- The shared stub: return the charge, halt pc, and when units are left, spend them. -/
def pureItems (epi : UInt32) : List Item :=
  [.ins (alu64rr .add r15 rcx), .ins (mov32rr rcx rdx),
   .ins (Trjitt.Emit.X64Encoder.test64rr r15 r15), .ins (jccRel8 .le (Int8.ofInt (6 : Nat))),
   .ins (alu64rr .add rcx r15), .ins (alu32rr .xor r15 r15),
   .ins (Trjitt.Emit.X64Encoder.mov32ri rax 1), .rel [0xE9#8] epi]

theorem codeBuf_ext {a b : CodeBuf} (h1 : a.bytes = b.bytes) (h2 : a.pcOffs = b.pcOffs)
    (h3 : a.fixupData = b.fixupData) : a = b := by
  rcases a with ⟨_, _, _⟩; rcases b with ⟨_, _, _⟩; subst h1 h2 h3; rfl

/-- An encoder with known bytes is `emitX64List` of them. -/
theorem as_list {b b' : CodeBuf} {bs : List Byte}
    (h1 : b'.bytes = CodeBuf.pushBytes b.bytes (bs.map byteToU8)) (h2 : b'.pcOffs = b.pcOffs)
    (h3 : b'.fixupData = b.fixupData) : b' = emitX64List b bs :=
  codeBuf_ext (h1.trans (emitX64List_bytes b bs).symm)
    (h2.trans (by rcases b with ⟨_, _, _⟩; rfl)) (h3.trans (by rcases b with ⟨_, _, _⟩; rfl))

section Encoders
variable (b : CodeBuf)

theorem l_mov32rr (d s : X64Reg) : emitMov32rr b d s = emitX64List b (mov32rr d s) := by
  rcases b with ⟨_, _, _⟩; exact as_list (emitMov32rr_bytes _ d s) rfl rfl

theorem l_alu64rr (op : X64AluOp) (d s : X64Reg) :
    emitAlu64rr b op d s = emitX64List b (alu64rr op d s) := by
  rcases b with ⟨_, _, _⟩; exact as_list (emitAlu64rr_bytes _ op d s) rfl rfl

theorem l_alu32rr (op : X64AluOp) (d s : X64Reg) :
    emitAlu32rr b op d s = emitX64List b (alu32rr op d s) := by
  rcases b with ⟨_, _, _⟩; exact as_list (emitAlu32rr_bytes _ op d s) rfl rfl

theorem l_test64rr (d s : X64Reg) :
    emitTest64rr b d s = emitX64List b (Trjitt.Emit.X64Encoder.test64rr d s) := by
  rcases b with ⟨_, _, _⟩; exact as_list (emitTest64rr_bytes _ d s) rfl rfl

theorem l_mov32ri (d : X64Reg) (i : UInt32) :
    emitMov32ri b d i = emitX64List b (Trjitt.Emit.X64Encoder.mov32ri d i) := by
  rcases b with ⟨_, _, _⟩; exact as_list (emitMov32ri_bytes _ d i) rfl rfl

theorem l_jccRel8 (cc : X64Cond) (d : Int8) : emitJccRel8 b cc d = emitX64List b (jccRel8 cc d) := by
  rcases b with ⟨_, _, _⟩; exact as_list (emitJccRel8_bytes _ cc d) rfl rfl

end Encoders

theorem jmp_as_list (b : CodeBuf) (t : UInt32) :
    emitJmpFixup b t = emitItem b (.rel [0xE9#8] t) := by
  change (b.emitU8 0xE9).emitRel32Fixup t fixupKindRel32 = _
  change _ = (emitX64List b [0xE9#8]).emitRel32Fixup t fixupKindRel32
  congr 1

theorem unpack_items (b : CodeBuf) : unpackCode b = emitItems b unpackItems := by
  unfold unpackCode
  rw [as_list (emitMov32rr_bytes b rcx rdx) (by rcases b with ⟨_, _, _⟩; rfl)
      (by rcases b with ⟨_, _, _⟩; rfl),
    as_list (emitShift32imm_bytes _ .shr rcx 22) rfl rfl,
    as_list (emitAlu32ri32_bytes _ .and rdx 0x3fffff) rfl rfl]
  rfl

theorem set!_push_lt (y : ByteArray) (a w : UInt8) {k : Nat} (hk : k < y.size) :
    (y.push a).set! k w = (y.set! k w).push a := by
  have hk' : k < y.data.toList.length := by rw [Array.length_toList]; exact hk
  apply ByteArray.ext
  change (y.data.push a).set! k w = (y.data.set! k w).push a
  apply Array.toList_inj.mp
  simp only [Array.set!_eq_setIfInBounds, Array.toList_setIfInBounds, Array.toList_push]
  rw [List.set_append_left _ _ hk']

theorem set!_push_eq (y : ByteArray) (a w : UInt8) : (y.push a).set! y.size w = y.push w := by
  apply ByteArray.ext
  change (y.data.push a).set! y.data.size w = y.data.push w
  apply Array.toList_inj.mp
  simp only [Array.set!_eq_setIfInBounds, Array.toList_setIfInBounds, Array.toList_push]
  rw [List.set_append_right _ _ (by rw [Array.length_toList]; exact Nat.le_refl _),
    Array.length_toList, Nat.sub_self]
  rfl

theorem set!_pushBytes (l : List UInt8) : ∀ (y : ByteArray) (w : UInt8) {k : Nat}, k < y.size →
    (CodeBuf.pushBytes y l).set! k w = CodeBuf.pushBytes (y.set! k w) l := by
  induction l with
  | nil => exact fun _ _ _ _ => rfl
  | cons a l ih =>
    intro y w k hk
    change (CodeBuf.pushBytes (y.push a) l).set! k w = CodeBuf.pushBytes ((y.set! k w).push a) l
    rw [ih _ w (by rw [ByteArray.size_push]; omega), set!_push_lt y a w hk]

/-- The code behind the stub's short branch. -/
def pureRest (epi : UInt32) : List Item :=
  [.ins (alu64rr .add rcx r15), .ins (alu32rr .xor r15 r15),
   .ins (Trjitt.Emit.X64Encoder.mov32ri rax 1), .rel [0xE9#8] epi]

/-- Items append fixed bytes and fixups that depend on the cursor only through its size. -/
theorem emitItems_set (is : List Item) : ∀ (c c' : CodeBuf) (k : Nat) (w : UInt8), k < c.bytes.size →
    c'.bytes = c.bytes.set! k w → c'.pcOffs = c.pcOffs → c'.fixupData = c.fixupData →
    (emitItems c' is).bytes = (emitItems c is).bytes.set! k w ∧
    (emitItems c' is).pcOffs = (emitItems c is).pcOffs ∧
    (emitItems c' is).fixupData = (emitItems c is).fixupData := by
  have hrel : ∀ (c : CodeBuf) (t : UInt32), (c.emitRel32Fixup t fixupKindRel32).bytes =
      CodeBuf.pushBytes c.bytes [(0 : UInt32).toUInt8, ((0 : UInt32) >>> 8).toUInt8,
        ((0 : UInt32) >>> 16).toUInt8, ((0 : UInt32) >>> 24).toUInt8] ∧
      (c.emitRel32Fixup t fixupKindRel32).pcOffs = c.pcOffs ∧
      (c.emitRel32Fixup t fixupKindRel32).fixupData =
        CodeBuf.pushFixup c.fixupData c.bytes.size.toUInt32 t fixupKindRel32 := by
    intro c t; rcases c with ⟨_, _, _⟩
    refine ⟨?_, rfl, rfl⟩
    change CodeBuf.appendWord _ 0 = _
    rw [CodeBuf.appendWord_eq_pushWord]; rfl
  have hlist : ∀ (c : CodeBuf) (bs : List Byte), (emitX64List c bs).pcOffs = c.pcOffs ∧
      (emitX64List c bs).fixupData = c.fixupData := by
    intro c bs; rcases c with ⟨_, _, _⟩; exact ⟨rfl, rfl⟩
  induction is with
  | nil => exact fun c c' k w _ h1 h2 h3 => ⟨h1, h2, h3⟩
  | cons i is ih =>
    intro c c' k w hk h1 h2 h3
    have hsz : c'.bytes.size = c.bytes.size := by rw [h1, CodeBuf.byteArray_size_set!]
    refine ih (emitItem c i) (emitItem c' i) k w (by rw [emitItem_size]; omega) ?_ ?_ ?_
    · cases i with
      | ins bs =>
        change (emitX64List c' bs).bytes = (emitX64List c bs).bytes.set! k w
        rw [emitX64List_bytes, emitX64List_bytes, set!_pushBytes _ _ _ hk, h1]
      | rel opc t =>
        change ((emitX64List c' opc).emitRel32Fixup t fixupKindRel32).bytes =
          ((emitX64List c opc).emitRel32Fixup t fixupKindRel32).bytes.set! k w
        rw [(hrel _ t).1, (hrel _ t).1, set!_pushBytes _ _ _ (by rw [emitX64List_size]; omega),
          emitX64List_bytes, emitX64List_bytes, set!_pushBytes _ _ _ hk, h1]
    · cases i with
      | ins bs => exact ((hlist c' bs).1.trans h2).trans (hlist c bs).1.symm
      | rel opc t =>
        exact (((hrel _ t).2.1.trans (hlist c' opc).1).trans h2).trans
          ((hrel _ t).2.1.trans (hlist c opc).1).symm
    · cases i with
      | ins bs => exact ((hlist c' bs).2.trans h3).trans (hlist c bs).2.symm
      | rel opc t =>
        change ((emitX64List c' opc).emitRel32Fixup t fixupKindRel32).fixupData =
          ((emitX64List c opc).emitRel32Fixup t fixupKindRel32).fixupData
        rw [(hrel _ t).2.2, (hrel _ t).2.2, (hlist c' opc).2, (hlist c opc).2, h3,
          emitX64List_size, emitX64List_size, hsz]

/-- The emitted stub patches its one short branch; the result is the plain item list. -/
theorem pure_items (b : CodeBuf) (T : FixedTargets) :
    emitX64OocPureShared b T = emitItems b (pureItems T.epilogueCommon) := by
  unfold emitX64OocPureShared
  dsimp only
  rw [l_alu64rr b, l_mov32rr, l_test64rr]
  have hit : emitItems b (pureItems T.epilogueCommon) = emitItems (emitX64List (emitX64List
      (emitX64List (emitX64List b (alu64rr .add r15 rcx)) (mov32rr rcx rdx))
      (Trjitt.Emit.X64Encoder.test64rr r15 r15)) (jccRel8 .le (Int8.ofInt (6 : Nat))))
      (pureRest T.epilogueCommon) := by
    simp only [emitItems, pureItems, pureRest, List.foldl, emitItem]
  rw [hit]
  generalize emitX64List (emitX64List (emitX64List b _) _) _ = c
  rw [l_jccRel8, l_alu64rr, l_alu32rr, l_mov32ri, jmp_as_list]
  have hsz : (emitX64List (emitX64List (emitX64List c (jccRel8 .le 0)) (alu64rr .add rcx r15))
      (alu32rr .xor r15 r15)).bytes.size = c.bytes.size + 8 := by
    simp only [emitX64List_size]; rfl
  rw [hsz, show ((c.bytes.size + 8 : Nat) : Int) - ((c.bytes.size + 2 : Nat) : Int) = 6 by omega]
  have hfold : emitItem (emitX64List (emitX64List (emitX64List (emitX64List c (jccRel8 .le 0))
      (alu64rr .add rcx r15)) (alu32rr .xor r15 r15))
      (Trjitt.Emit.X64Encoder.mov32ri rax ExitCode.outOfCompute.toUInt32))
      (.rel [0xE9#8] T.epilogueCommon) =
      emitItems (emitX64List c (jccRel8 .le 0)) (pureRest T.epilogueCommon) := by
    simp only [emitItems, pureRest, List.foldl, emitItem]
    rfl
  rw [hfold]
  have hj : ∀ d : Int8, (emitX64List c (jccRel8 .le d)).bytes =
      (c.bytes.push 0x7E).push d.toUInt8 := by
    intro d
    rw [emitX64List_bytes]
    have e : (jccRel8 .le d).map byteToU8 = [0x7E, d.toUInt8] := by
      simp [jccRel8, byteToU8]; decide
    rw [e]; rfl
  have h := emitItems_set (pureRest T.epilogueCommon) (emitX64List c (jccRel8 .le 0))
    (emitX64List c (jccRel8 .le (Int8.ofInt (6 : Nat)))) (c.bytes.size + 1) (Int8.ofInt 6).toUInt8
    (by rw [hj, ByteArray.size_push, ByteArray.size_push]; omega)
    (by
      rw [hj, hj]
      have := set!_push_eq (c.bytes.push 0x7E) (0 : Int8).toUInt8 (Int8.ofInt 6).toUInt8
      rw [ByteArray.size_push] at this
      exact this.symm)
    (by rcases c with ⟨_, _, _⟩; rfl) (by rcases c with ⟨_, _, _⟩; rfl)
  generalize emitItems (emitX64List c (jccRel8 .le 0)) (pureRest T.epilogueCommon) = u at h ⊢
  rcases u with ⟨_, _, _⟩
  exact codeBuf_ext h.1.symm h.2.1.symm h.2.2.symm

/-- The descriptor of a pure block. -/
def descItems (pc cu short wide : UInt32) : List Item :=
  if pc < 0x400000 && cu < 1024 then
    [.ins (Trjitt.Emit.X64Encoder.mov32ri rdx (packColdArgs pc cu)), .rel [0xE9#8] short]
  else [.ins (Trjitt.Emit.X64Encoder.mov32ri rdx pc), .ins (Trjitt.Emit.X64Encoder.mov32ri rcx cu),
    .rel [0xE9#8] wide]

theorem desc_items (b : CodeBuf) (pc cu short wide : UInt32) :
    emitColdTransfer b pc cu short wide = emitItems b (descItems pc cu short wide) := by
  unfold emitColdTransfer descItems
  simp only [Bool.false_eq_true, ↓reduceIte]
  split
  · rw [as_list (emitMov32ri_bytes b rdx _) (by rcases b with ⟨_, _, _⟩; rfl)
      (by rcases b with ⟨_, _, _⟩; rfl), jmp_as_list]
    rfl
  · rw [as_list (emitMov32ri_bytes b rdx _) (by rcases b with ⟨_, _, _⟩; rfl)
      (by rcases b with ⟨_, _, _⟩; rfl), as_list (emitMov32ri_bytes _ rcx _) rfl rfl, jmp_as_list]
    rfl

/-! ## `test r, r; jle +n` -/

theorem testJle8 {prof : Profile} {pk : BitVec 32} {df : Bool} {s : State} {e : Addr} {k : Nat}
    {g : Gprs} {mem : ZellicX86.Memory} {vec : VecRegs} {cf zf : Bool}
    (h : Is pk df s ⟨Addr.add e k, g, mem, vec, cf, zf⟩) (r : X64Reg) (off : Int8) (kt : Nat)
    (hc1 : BytesAt prof.feat s (Addr.add e k) (Trjitt.Emit.X64Encoder.test64rr r r))
    (hc2 : ∀ s1 : State, s1.proc.mm.mem = s.proc.mm.mem → s1.cpu.pkru = s.cpu.pkru →
      BytesAt prof.feat s1 (Addr.add e (k + 3)) (jccRel8 .le off))
    (hkt : Addr.add e (k + 3 + 2) + off.toBitVec.signExtend 64 = Addr.add e kt)
    (hcan : Addr.canonical prof.feat.la57 (Addr.add e kt) = true) :
    ExecSteps prof 2 s (fun s' => ∃ cf' zf', Is pk df s'
      ⟨if (g.get r == 0#64) || (g.get r).msb then Addr.add e kt else Addr.add e (k + 3 + 2),
        g, mem, vec, cf', zf'⟩) := by
  have step1 : ExecSteps prof 1 s (fun s' => (∃ cf' zf', Is pk df s'
      ⟨Addr.add e (k + 3), g, mem, vec, cf', zf'⟩) ∧
      s'.cpu.rflags.zf = (g.get r == 0#64) ∧ s'.cpu.rflags.sf = (g.get r).msb ∧
      s'.cpu.rflags.of = false) := by
    kit_open h
    rw [← hrip] at hc1
    refine ExecSteps.one_of_bytesAt htf hc1 (fun f => decode_test64rr prof.feat f r r) ?_
    trjitt_x86_req
    refine ⟨_, rfl, ⟨_, _, rip_step hrip rfl, rfl, rfl, rfl, rfl, rfl, by simp [Rflags.arith, htf],
      by simp [Rflags.arith, hac], by simp [Rflags.arith], rfl, hss⟩, ?_, ?_, ?_⟩
    · simp [Rflags.arith]
    · simp [Rflags.arith]
    · simp [Rflags.arith]
  refine ExecSteps.trans (n1 := 1) (n2 := 1) step1 fun s1 ⟨⟨c1, z1, h1⟩, hzf, hsf, hof⟩ => ?_
  have hc := hc2 s1 (h1.mem.trans h.mem.symm) (h1.pkru.trans h.pkru.symm)
  clear hc1 hc2 h step1
  generalize hb : ((g.get r == 0#64) || (g.get r).msb) = b
  have hcond : ({ s1.cpu.rflags with rf := false } : Rflags).cond X64Cond.le.code = b := by
    change (s1.cpu.rflags.zf || (s1.cpu.rflags.sf != s1.cpu.rflags.of)) = b
    rw [hzf, hsf, hof, ← hb]; simp
  clear hb hzf hsf hof
  kit_open h1
  rw [← hrip] at hc
  refine ExecSteps.one_of_bytesAt htf hc (fun f => decode_jccRel8 prof.feat f .le off) ?_
  have hsext : BitVec.ofNat 64 (Decode.sext 8 64 off.toUInt8.toNat) = off.toBitVec.signExtend 64 :=
    decode_sext8_64_toNat off.toBitVec
  have hnext := rip_step hrip (rfl : k + 3 + 2 = _)
  cases b with
  | false =>
    trjitt_x86_req
    simp only [hcond, Bool.false_eq_true, ↓reduceIte]
    trjitt_x86_req
    exact ⟨_, rfl, _, _, ⟨hnext, rfl, rfl, rfl, rfl, rfl, htf, hac, rfl, rfl, hss⟩⟩
  | true =>
    have hcan' : Addr.canonical prof.feat.la57
        (Addr.add s1.cpu.rip 2 + off.toBitVec.signExtend 64) = true := by
      rw [hnext, hkt]; exact hcan
    trjitt_x86_req
    simp only [hcond, hsext, hcan', ↓reduceIte]
    trjitt_x86_req
    refine ⟨_, rfl, _, _, ⟨?_, rfl, rfl, rfl, rfl, rfl, htf, hac, rfl, rfl, hss⟩⟩
    simp only [hsext]
    rw [← hkt, ← hnext]

section Run

variable {prof : Profile} {a : X64Abi} {img : ByteArray} {lo hi : Nat} {c : Bool} {s0 s : State}
  {k : Nat} {g : Gprs} {F : List Fact}

theorem CS_testJle8 (z : RunIn prof a img hi s0) (h : CS a lo hi c s0 k g F s) (r : X64Reg)
    (n : Nat) (hn : n < 128) (ht : k + 3 + 2 + n < img.size)
    (hc1 : CodeBuf.SliceAt img k ((Trjitt.Emit.X64Encoder.test64rr r r).map byteToU8))
    (hc2 : CodeBuf.SliceAt img (k + 3) ((jccRel8 .le (Int8.ofInt (n : Int))).map byteToU8)) :
    ExecSteps prof 2 s (CS a lo hi c s0
      (if ((g.get r == 0#64) || (g.get r).msb) = true then k + 3 + 2 + n else k + 3 + 2) g F) := by
  have hc1' := h.code z hc1
  have he := (h.env z).loaded
  obtain ⟨mem, vec, cf, zf, is, fr, hF⟩ := h
  refine (testJle8 is r _ _ hc1' (fun s1 hm hp => bytesAt_of_sliceAt_x64
    (loadedX64_of_same_mem_pkru he hm hp) hc2) (rel8_exact _ _ n hn) (code_canon z ht)).mono
      fun s' ⟨c', z', h'⟩ => ⟨mem, vec, c', z', ?_, fr, hF⟩
  cases hb : ((g.get r == 0#64) || (g.get r).msb) <;> rw [hb] at h' <;> exact h'

theorem CS_testJle8_t (z : RunIn prof a img hi s0) (h : CS a lo hi c s0 k g F s) (r : X64Reg)
    (n : Nat) (hn : n < 128) (ht : k + 3 + 2 + n < img.size)
    (hc1 : CodeBuf.SliceAt img k ((Trjitt.Emit.X64Encoder.test64rr r r).map byteToU8))
    (hc2 : CodeBuf.SliceAt img (k + 3) ((jccRel8 .le (Int8.ofInt (n : Int))).map byteToU8))
    (hx : ((g.get r == 0#64) || (g.get r).msb) = true) :
    ExecSteps prof 2 s (CS a lo hi c s0 (k + 3 + 2 + n) g F) := by
  have := CS_testJle8 z h r n hn ht hc1 hc2
  rwa [ite_eq_left hx] at this

theorem CS_testJle8_f (z : RunIn prof a img hi s0) (h : CS a lo hi c s0 k g F s) (r : X64Reg)
    (n : Nat) (hn : n < 128) (ht : k + 3 + 2 + n < img.size)
    (hc1 : CodeBuf.SliceAt img k ((Trjitt.Emit.X64Encoder.test64rr r r).map byteToU8))
    (hc2 : CodeBuf.SliceAt img (k + 3) ((jccRel8 .le (Int8.ofInt (n : Int))).map byteToU8))
    (hx : ¬ ((g.get r == 0#64) || (g.get r).msb) = true) :
    ExecSteps prof 2 s (CS a lo hi c s0 (k + 3 + 2) g F) := by
  have := CS_testJle8 z h r n hn ht hc1 hc2
  rwa [ite_eq_right hx] at this

/-! ## The stub -/

theorem zext32 (pc : UInt32) : (pc.toBitVec.setWidth 64).setWidth 32 = BitVec.ofNat 32 pc.toNat := by
  apply BitVec.eq_of_toNat_eq
  have : pc.toBitVec.toNat < 2 ^ 32 := pc.toBitVec.isLt
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  change _ = pc.toBitVec.toNat % _
  omega

theorem u32_ext (v : UInt32) : v.toBitVec.setWidth 64 = BitVec.ofNat 64 v.toNat := by
  apply BitVec.eq_of_toNat_eq
  have : v.toBitVec.toNat < 2 ^ 32 := v.toBitVec.isLt
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; rfl

theorem i64_nonpos (x : Int64) :
    ((x.toBitVec == 0#64) || x.toBitVec.msb) = true ↔ x ≤ 0 := by
  rw [Int64.le_iff_toInt_le, Int64.toInt_zero]
  have e : x.toInt = x.toBitVec.toInt := rfl
  rw [e, Bool.or_eq_true, beq_iff_eq]
  constructor
  · rintro (h | h)
    · rw [h]; decide
    · have := BitVec.toInt_neg_of_msb_true h; omega
  · intro h
    by_cases h0 : x.toBitVec = 0#64
    · exact Or.inl h0
    · right
      rw [BitVec.msb_eq_toInt]
      have : x.toBitVec.toInt ≠ 0 := fun hz => h0 (BitVec.eq_of_toInt_eq (by rw [hz]; rfl))
      exact decide_eq_true (by omega)

/-- **The stub behind its unpacking entry**: `edx` holds the block's pc, `ecx` its charge and
    `r15` the overdrawn meter. It reaches the epilogue ready to report `oocVm`. -/
theorem pure_run {vm : VmState} {cost pc kW : Nat} {off : UInt32 → Nat} {epi : UInt32}
    (z : RunIn prof a img hi s0) (h : CS a lo hi c s0 kW g F s)
    (hrdx : (g.get rdx).setWidth 32 = BitVec.ofNat 32 pc) (hpc32 : pc < 2 ^ 32)
    (hrcx : g.get rcx = BitVec.ofNat 64 cost)
    (h15 : g.get r15 = vm.cu.toBitVec - BitVec.ofNat 64 cost) (hvpc : vm.pc = pc)
    (hb : ItemsAt img off kW (pureItems epi)) (hepi : off epi < img.size) :
    ExecReach prof s (fun s' => ∃ g', CS a lo hi c s0 (off epi) g' F s' ∧
      (∀ i : Fin 10, g'.get (hostReg i) = g.get (hostReg i)) ∧ g'.get rsp = g.get rsp ∧
      g'.get r15 = (oocVm vm).cu.toBitVec ∧ g'.get rax = 1#64 ∧
      g'.get rcx = BitVec.ofNat 64 (oocVm vm).pc) := by
  simp only [pureItems, ItemsAt] at hb
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, -⟩ := hb
  have l3 : (Trjitt.Emit.X64Encoder.test64rr r15 r15).length = 3 := by decide
  have l2 : (jccRel8 .le (Int8.ofInt (6 : Nat))).length = 2 := rfl
  have e6 : (alu64rr .add rcx r15).length + (alu32rr .xor r15 r15).length = 6 := by decide
  have hland : kW + (alu64rr .add r15 rcx).length + (mov32rr rcx rdx).length + 3 + 2 + 6 <
      img.size := by
    have := b7.1; rw [List.length_map] at this
    have h5 : 0 < (Trjitt.Emit.X64Encoder.mov32ri rax 1).length := by decide
    omega
  have hsum : g.r15 + g.rcx = vm.cu.toBitVec := by
    have h1 : g.r15 = _ := h15
    have h2 : g.rcx = _ := hrcx
    rw [h1, h2, BitVec.sub_add_cancel]
  have hpcv : (g.rdx.setWidth 32).setWidth 64 = BitVec.ofNat 64 pc := by
    have h1 : g.rdx.setWidth 32 = _ := hrdx
    rw [h1]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  krun h.addrr z r15 rcx b1 => s1 h1
  rw [hsum] at h1
  krun h1.mov32rr z rcx rdx b2 => s2 h2
  rw [hpcv] at h2
  -- the common tail: `mov eax, 1; jmp epilogue`
  have fin : ∀ (s4 : State) (g4 : Gprs),
      CS a lo hi c s0 (kW + (alu64rr .add r15 rcx).length + (mov32rr rcx rdx).length + 3 + 2 + 6)
        g4 F s4 → (∀ i : Fin 10, g4.get (hostReg i) = g.get (hostReg i)) → g4.rsp = g.rsp →
      g4.r15 = (oocVm vm).cu.toBitVec → g4.rcx = BitVec.ofNat 64 (oocVm vm).pc →
      ExecReach prof s4 (fun s' => ∃ g', CS a lo hi c s0 (off epi) g' F s' ∧
        (∀ i : Fin 10, g'.get (hostReg i) = g.get (hostReg i)) ∧ g'.get rsp = g.get rsp ∧
        g'.get r15 = (oocVm vm).cu.toBitVec ∧ g'.get rax = 1#64 ∧
        g'.get rcx = BitVec.ofNat 64 (oocVm vm).pc) := by
    intro s4 g4 h4 hr hsp hcu hrc
    rw [show kW + (alu64rr .add r15 rcx).length + (mov32rr rcx rdx).length + 3 + 2 + 6 =
      kW + (alu64rr .add r15 rcx).length + (mov32rr rcx rdx).length +
      (Trjitt.Emit.X64Encoder.test64rr r15 r15).length +
      (jccRel8 .le (Int8.ofInt (6 : Nat))).length + (alu64rr .add rcx r15).length +
      (alu32rr .xor r15 r15).length by omega] at h4
    krun h4.mov32ri z rax 1 b7 => s5 h5
    krun h5.jmp z (off epi) hepi b8 => s6 h6
    refine ExecReach.refl ⟨_, h6, fun i => ?_, hsp, hcu, rfl, hrc⟩
    rw [← hr i]
    match i with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ | ⟨7, _⟩ | ⟨8, _⟩ | ⟨9, _⟩ => rfl
  by_cases hle : vm.cu ≤ 0
  · kruns ExecReach.of_steps (CS_testJle8_t z h2 r15 6 (by decide) hland b3
      (by rw [← l3]; exact b4) ((i64_nonpos vm.cu).mpr hle)) => s3 h3
    have ev : oocVm vm = vm := by unfold oocVm; rw [ite_eq_left hle]
    refine fin s3 _ h3 (fun i => ?_) rfl (by rw [ev]) (by rw [ev, hvpc])
    match i with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ | ⟨7, _⟩ | ⟨8, _⟩ | ⟨9, _⟩ => rfl
  · kruns ExecReach.of_steps (CS_testJle8_f z h2 r15 6 (by decide) hland b3
      (by rw [← l3]; exact b4) (fun h => hle ((i64_nonpos vm.cu).mp h))) => s3 h3
    have ev : oocVm vm = { vm with pc := vm.pc + vm.cu.toInt.toNat, cu := 0 } := by
      unfold oocVm; rw [ite_eq_right hle]
    have hpos : 0 < vm.cu.toInt := by
      rw [Int64.le_iff_toInt_le, Int64.toInt_zero] at hle; omega
    have hadd : BitVec.ofNat 64 pc + vm.cu.toBitVec =
        BitVec.ofNat 64 (vm.pc + vm.cu.toInt.toNat) := by
      have hc : vm.cu.toBitVec = BitVec.ofNat 64 vm.cu.toInt.toNat := by
        have e : vm.cu.toInt = vm.cu.toBitVec.toInt := rfl
        rw [← BitVec.ofInt_natCast, Int.toNat_of_nonneg (by omega), e, BitVec.ofInt_toInt]
      rw [hc, hvpc, BitVec.ofNat_add]
    have h3' := h3
    rw [show kW + (alu64rr .add r15 rcx).length + (mov32rr rcx rdx).length + 3 + 2 =
      kW + (alu64rr .add r15 rcx).length + (mov32rr rcx rdx).length +
      (Trjitt.Emit.X64Encoder.test64rr r15 r15).length +
      (jccRel8 .le (Int8.ofInt (6 : Nat))).length by omega] at h3'
    krun h3'.addrr z rcx r15 b5 => s4 h4
    rw [hadd] at h4
    krun h4.xorSelf z r15 b6 => s5 h5
    refine fin s5 _ (h5.cast ?_ rfl (fun _ hf => hf)) (fun i => ?_) rfl (by rw [ev]; rfl)
      (by rw [ev])
    · omega
    · match i with
      | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ | ⟨7, _⟩ | ⟨8, _⟩ | ⟨9, _⟩ => rfl

theorem setWidth_round (x : BitVec 32) : (x.setWidth 64).setWidth 32 = x := by
  apply BitVec.eq_of_toNat_eq
  have := x.isLt
  simp only [BitVec.toNat_setWidth]
  omega

/-- What the shared stubs need in the image: both entries of the pure stub, back to back. -/
structure StubAt (img : ByteArray) (off : UInt32 → Nat) (short wide epi : UInt32) : Prop where
  code   : ItemsAt img off (off short) (unpackItems ++ pureItems epi)
  wideAt : off wide = off short + itemsLen unpackItems
  shortIn : off short < img.size
  wideIn : off wide < img.size
  epiIn  : off epi < img.size

/-- What the two entries of the stub read: the packed pc and charge in `edx`, or the pc in `edx` and the charge in `rcx`. -/
def EntryArgs (off : UInt32 → Nat) (pc cost short wide : UInt32) (k : Nat) (g : Gprs) : Prop :=
  (k = off short ∧ (pc < 0x400000 ∧ cost < 1024) ∧ (g.get rdx).setWidth 32 = (packColdArgs pc cost).toBitVec) ∨
    (k = off wide ∧ (g.get rdx).setWidth 32 = BitVec.ofNat 32 pc.toNat ∧ g.get rcx = BitVec.ofNat 64 cost.toNat)

/-- **Stub and epilogue.** At either entry of the stub, with `cost` units taken from the meter and maybe more than was there, the host returns to
    the C caller with the exit code, pc and meter of `oocVm`. -/
theorem stub_haltRel {vm : VmState} {pc cost short wide epi : UInt32} {p k : Nat} {g : Gprs}
    {off : UInt32 → Nat} {bE : CodeBuf} (hwf : AbiWf a) (h0 : ExitSite prof a img vm cost.toNat p s0) (hvpc : vm.pc = pc.toNat)
    (hstub : StubAt img off short wide epi)
    (hemE : EmittedAt bE (emitX64EpilogueCommon bE) img (off epi)) (h : CS a p p false s0 k g [] s)
    (q1 : ∀ i : Fin 10, g.get (hostReg i) = s0.cpu.gpr.get (hostReg i)) (q2 : g.get rsp = s0.cpu.gpr.get rsp)
    (q3 : g.get r15 = s0.cpu.gpr.get r15) (hin : EntryArgs off pc cost short wide k g) :
    ExecReach prof s (HaltRel a .outOfCompute (oocVm vm)) := by
  have hfit := h0.spFits
  have z : RunIn prof a img p s0 := ⟨hwf, h0.env, by omega⟩
  obtain ⟨hu, hb⟩ := itemsAt_append.mp hstub.code
  rw [← hstub.wideAt] at hb
  have hpc32 : pc.toNat < 2 ^ 32 := pc.toNat_lt
  have finish : ∀ (s1 : State) (g1 : Gprs), CS a p p false s0 (off wide) g1 [] s1 →
      (g1.get rdx).setWidth 32 = BitVec.ofNat 32 pc.toNat →
      g1.get rcx = BitVec.ofNat 64 cost.toNat →
      (∀ i : Fin 10, g1.get (hostReg i) = s0.cpu.gpr.get (hostReg i)) →
      g1.get rsp = s0.cpu.gpr.get rsp → g1.get r15 = s0.cpu.gpr.get r15 →
      ExecReach prof s1 (HaltRel a .outOfCompute (oocVm vm)) := by
    intro s1 g1 h1 e1 e2 e3 e4 e5
    refine ExecReach.trans (pure_run z h1 e1 hpc32 e2 (e5.trans h0.cu) hvpc hb hstub.epiIn) ?_
    rintro s2 ⟨g2, h2, f1, f2, f3, f4, f5⟩
    refine ExecReach.of_steps (epilogue_haltRel prof a img bE (off epi) .outOfCompute _ p s2 hwf hemE
      h2.rip ?_)
    have hreg : ∀ r, (oocVm vm).getReg r = vm.getReg r := by
      intro r; unfold oocVm; split <;> rfl
    have hw := h2.wrote
    have hg := h2.gpr
    have w : ∀ o, p ≤ o → o + 8 ≤ a.stackDepth + 8 → _ := fun o x1 x2 =>
      zone_stack (o := o) hwf hw x1 x2
    have hD := hwf.stackRoom
    have hsv := h0.saved
    exact {
      env := h2.env z
      regs := fun i => by rw [hg, f1 i, e3 i, hreg]; exact h0.regs i
      cu := by rw [hg]; exact f3
      exit := by
        rw [hg, f4]
        exact ⟨fun _ => by decide, fun he => by cases he⟩
      haltPc := by rw [hg]; exact f5
      sp := by rw [hg]; exact (f2.trans e4).trans h0.sp
      spFits := hfit
      slotCtx := (w _ (by omega) (by omega)).trans h0.slotCtx
      slotR10 := by rw [hreg]; exact (w _ (by omega) (by omega)).trans h0.slotR10
      slotEntry := (w _ (by omega) (by omega)).trans h0.slotEntry
      saved := ⟨(w _ (by omega) (by omega)).trans hsv.r15, (w _ (by omega) (by omega)).trans hsv.r14,
        (w _ (by omega) (by omega)).trans hsv.r13, (w _ (by omega) (by omega)).trans hsv.r12,
        (w _ (by omega) (by omega)).trans hsv.rbp, (w _ (by omega) (by omega)).trans hsv.rbx,
        (w _ (by omega) (by omega)).trans hsv.ret⟩ }
  rcases hin with ⟨rfl, hp, hd⟩ | ⟨rfl, hd, hc⟩
  · -- one packed immediate, unpacked by the shared entry
    simp only [unpackItems, ItemsAt] at hu
    obtain ⟨u1, u2, u3, -⟩ := hu
    obtain ⟨m1, m2⟩ := unpack_packColdArgs pc cost hp.1 hp.2
    krun h.mov32rr z rcx rdx u1 => s3 h3
    krun h3.shr32 z rcx 22 (by decide) (by decide) u2 => s4 h4
    krun h4.and32 z rdx 0x3fffff u3 => s5 h5
    refine finish s5 _ (h5.cast ?_ rfl (fun _ hf => hf)) ?_ ?_ (fun i => ?_) q2 q3
    · rw [hstub.wideAt]
      simp [itemsLen, unpackItems, Item.len, Nat.add_assoc]
    · change BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32 (g.get rdx) &&& (0x3fffff : Int32).toBitVec)) = _
      rw [hd, setWidth_round]
      have e := congrArg UInt32.toBitVec m1
      rw [UInt32.toBitVec_and] at e
      exact e.trans (by rw [← zext32 pc, setWidth_round])
    · change BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32 (g.get rdx))) >>> (22 : UInt8).toNat) = _
      rw [hd, setWidth_round, ← u32_ext cost]
      congr 1
      exact congrArg UInt32.toBitVec m2
    · rw [← q1 i]
      match i with
      | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ | ⟨7, _⟩ | ⟨8, _⟩ | ⟨9, _⟩ => rfl
  · exact finish s g h hd hc q1 q2 q3

/-- **Descriptor, stub and epilogue.** From the descriptor of a pure block, with the block's
    charge taken from the meter and more than was there, the host returns to the C caller with
    the exit code, pc and meter of `oocVm`. -/
theorem desc_haltRel {vm : VmState} {pc cost short wide epi : UInt32} {p kD : Nat}
    {off : UInt32 → Nat} {bE : CodeBuf} (hwf : AbiWf a) (h0 : ExitSite prof a img vm cost.toNat p s0)
    (hrip : s0.cpu.rip = a.codeBase.add kD) (hvpc : vm.pc = pc.toNat)
    (hdesc : ItemsAt img off kD (descItems pc cost short wide))
    (hstub : StubAt img off short wide epi)
    (hemE : EmittedAt bE (emitX64EpilogueCommon bE) img (off epi)) :
    ExecSteps prof 1 s0 (fun s1 => ExecReach prof s1 (HaltRel a .outOfCompute (oocVm vm))) := by
  have hfit := h0.spFits
  have z : RunIn prof a img p s0 := ⟨hwf, h0.env, by omega⟩
  have hs := CS.start (lo := p) (c := false) (F := []) z hrip (fun f hf => by cases hf)
  unfold descItems at hdesc
  split at hdesc
  · rename_i hp
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
    obtain ⟨d1, d2, -⟩ := hdesc
    refine (hs.mov32ri z rdx (packColdArgs pc cost) d1).mono fun s1 h1 => ?_
    refine ExecReach.trans (ExecReach.of_steps (h1.jmp z (off short) hstub.shortIn d2)) ?_
    intro s2 h2
    exact stub_haltRel hwf h0 hvpc hstub hemE h2 (fun i => gprs_get_set_ne _ (Ne.symm (hostReg_ne_rdx i)) _) (gprs_get_set_ne _ (by decide) _)
      (gprs_get_set_ne _ (by decide) _) (.inl ⟨rfl, hp, by rw [gprs_get_set_self]; exact setWidth_round _⟩)
  · obtain ⟨d1, d2, d3, -⟩ := hdesc
    refine (hs.mov32ri z rdx pc d1).mono fun s1 h1 => ?_
    refine ExecReach.trans (ExecReach.of_steps (h1.mov32ri z rcx cost d2)) ?_
    intro s2 h2
    refine ExecReach.trans (ExecReach.of_steps (h2.jmp z (off wide) hstub.wideIn d3)) ?_
    intro s3 h3
    exact stub_haltRel hwf h0 hvpc hstub hemE h3
      (fun i => (gprs_get_set_ne _ (Ne.symm (hostReg_ne_rcx i)) _).trans (gprs_get_set_ne _ (Ne.symm (hostReg_ne_rdx i)) _))
      ((gprs_get_set_ne _ (by decide) _).trans (gprs_get_set_ne _ (by decide) _)) ((gprs_get_set_ne _ (by decide) _).trans (gprs_get_set_ne _ (by decide) _))
      (.inr ⟨rfl, by rw [gprs_get_set_ne _ (by decide), gprs_get_set_self]; exact zext32 pc, by rw [gprs_get_set_self]; exact u32_ext cost⟩)

end Run

/-! ## In a compiled program -/

section Compiled

variable {ir : PackedIrProg} {plan : MachPlan}

theorem emitItems_append (b : CodeBuf) (xs ys : List Item) :
    emitItems b (xs ++ ys) = emitItems (emitItems b xs) ys := by
  simp only [emitItems, List.foldl_append]

abbrev land (ir : PackedIrProg) (plan : MachPlan) : UInt32 → Nat :=
  landing (compileX64CodeBuf ir plan).1 (compileX64CodeBuf ir plan).2

theorem land_fixed (h : DriverFits ir plan) {k : Nat} (hk : k < 20) :
    land ir plan (ir.numSlots + k).toUInt32 = finalAt ir plan (ir.numSlots + k) := by
  unfold land landing finalAt
  rw [fixed_toNat ir (drvInp plan) (fixedIds_lt h) hk]

/-- The shared pure stub of a compiled program. -/
theorem stubAt_compiled (h : DriverFits ir plan) :
    StubAt (compileX64 ir plan).code (land ir plan) (ir.numSlots + 5).toUInt32
      (ir.numSlots + 6).toUInt32 (ir.numSlots + 0).toUInt32 := by
  have hf := fixedIds_lt h
  have L5 := compiled_oocPureShared h
  have L6 := compiled_oocPureWide h
  have L0 := compiled_epilogue h
  have hcode : emitX64OocPureShared (unpackCode (sFaultShared ir (drvInp plan)).cb)
      (drvTargets ir (drvInp plan)) = emitItems (sFaultShared ir (drvInp plan)).cb
        (unpackItems ++ pureItems (ir.numSlots + 0).toUInt32) := by
    rw [emitItems_append, ← unpack_items, pure_items]; rfl
  have hu : X64Ext (emitItems (sFaultShared ir (drvInp plan)).cb unpackItems)
      (compileX64CodeBuf ir plan).1 := by
    rw [← unpack_items]
    have hg : Trjitt.Backend.X64DriverWalk.Grew (unpackCode (sFaultShared ir (drvInp plan)).cb)
        (emitX64OocPureShared (unpackCode (sFaultShared ir (drvInp plan)).cb)
          (drvTargets ir (drvInp plan))) := inferInstance
    exact (hg.ext (Nat.lt_of_le_of_lt L6.ext.bytes.1 (Nat.lt_trans h.bytes (by decide)))
      L6.wf).1.trans L6.ext
  have hw := (items_final (compileX64CodeBuf ir plan).2 (mkFixedTargets ir.numSlots).pcTable
    (wf_compiled h) unpackItems _ L5.wf hu (fun opc t hm => by simp [unpackItems] at hm)).2
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [land_fixed h (by decide)]
    refine items_label h L5 _ hcode fun opc t hm => ?_
    simp only [unpackItems, pureItems, List.cons_append, List.nil_append, List.mem_cons,
      reduceCtorEq, List.not_mem_nil, false_or, or_false, Item.rel.injEq] at hm
    rw [hm.2, fixed_toNat ir (drvInp plan) hf (by decide)]
    exact L0.lt
  · rw [land_fixed h (by decide), land_fixed h (by decide)]
    unfold finalAt
    rw [L5.offset, L6.offset, unpack_items]
    exact hw
  · rw [land_fixed h (by decide)]; exact L5.inside
  · rw [land_fixed h (by decide)]; exact L6.inside
  · rw [land_fixed h (by decide)]; exact L0.inside

theorem epilogue_fixups (b : CodeBuf) : (emitX64EpilogueCommon b).fixups = b.fixups := by
  have f1 : ∀ (b : CodeBuf) d s k, (emitMov64rm b d s k).fixups = b.fixups := by
    intro b _ _ _; rcases b with ⟨_, _, _⟩; rfl
  have f2 : ∀ (b : CodeBuf) d k s, (emitMov64mr b d k s).fixups = b.fixups := by
    intro b _ _ _; rcases b with ⟨_, _, _⟩; rfl
  have f3 : ∀ (b : CodeBuf) d k s, (emitMov32mr b d k s).fixups = b.fixups := by
    intro b _ _ _; rcases b with ⟨_, _, _⟩; rfl
  have f4 : ∀ (b : CodeBuf) o d i, (emitAlu64ri32 b o d i).fixups = b.fixups := by
    intro b _ _ _; rcases b with ⟨_, _, _⟩; rfl
  have f5 : ∀ (b : CodeBuf) r, (emitPop64 b r).fixups = b.fixups := by
    intro b _; rcases b with ⟨_, _, _⟩; rfl
  have f6 : ∀ b : CodeBuf, (emitRet b).fixups = b.fixups := by
    intro b; rcases b with ⟨_, _, _⟩; rfl
  unfold emitX64EpilogueCommon
  dsimp only
  simp only [f1, f2, f3, f4, f5, f6]

theorem epilogueAt_compiled (h : DriverFits ir plan) :
    EmittedAt (sOverrun ir (drvInp plan)).cb
      (emitX64EpilogueCommon (sOverrun ir (drvInp plan)).cb) (compileX64 ir plan).code
      (land ir plan (ir.numSlots + 0).toUInt32) := by
  have L0 := compiled_epilogue h
  rw [land_fixed h (by decide)]
  unfold finalAt
  rw [L0.offset]
  exact (emittedAt_final _ (mkFixedTargets ir.numSlots).pcTable L0.wf (epilogue_fixups _)
    (inferInstance : Trjitt.Backend.X64DriverWalk.Grew _ _).le L0.ext (wf_compiled h)).1

/-- The blocks whose descriptor hands over to the pure stub. -/
def PureDesc (ir : PackedIrProg) (d : ColdOocBlockDesc) : Prop :=
  d.blockMaxCu.toNat ≤ 1 ∨ isPureFixedSlotOocBlock ir d.startPc.toNat d.endPc.toNat = true

theorem sOoc_targets (ir : PackedIrProg) (inp : X64Stream.Input) (i : Nat) :
    (sOoc ir inp i).targets = drvTargets ir inp := by
  have h1 := (oocW ir inp 0 i).targets
  rw [Nat.zero_add] at h1
  have h2 := (hotW ir inp 0 inp.headers.size).targets
  rw [Nat.zero_add] at h2
  exact ((h1.trans (deoptW ir inp).targets).trans h2)

/-- The descriptor of a pure block in the image. -/
theorem descAt_compiled (h : DriverFits ir plan) {j : Nat} (hj : j < plan.coldOocDescs.size)
    (hp : PureDesc ir plan.coldOocDescs[j]!) :
    ItemsAt (compileX64 ir plan).code (land ir plan)
      (finalAt ir plan (oocId ir (drvInp plan) j).toNat)
      (descItems plan.coldOocDescs[j]!.startPc plan.coldOocDescs[j]!.blockMaxCu
        (ir.numSlots + 5).toUInt32 (ir.numSlots + 6).toUInt32) := by
  have L := compiled_ooc h (i := j) hj
  have hf := fixedIds_lt h
  refine items_label h L _ ?_ ?_
  · change (emitX64ColdOocDesc ir (drvInp plan).info (sOoc ir (drvInp plan) j)
      plan.coldOocDescs[j]! (oocId ir (drvInp plan) j)).cb = _
    unfold emitX64ColdOocDesc
    dsimp only
    rw [ite_eq_left (by
      rcases hp with h1 | h1
      · simp [h1]
      · simp [h1]), withCb_cb, markTargetHere_cb, sOoc_targets, desc_items]
    rfl
  · intro opc t hm
    unfold descItems at hm
    split at hm <;>
      simp only [List.mem_cons, reduceCtorEq, List.not_mem_nil, false_or, or_false,
        Item.rel.injEq] at hm <;> rw [hm.2, fixed_toNat ir (drvInp plan) hf (by decide)]
    · exact (compiled_oocPureShared h).lt
    · exact (compiled_oocPureWide h).lt

/-- **The out-of-compute edge of a pure block.** The host stands at the block's descriptor
    with the block's charge taken and the guest short of it, as every debit site of the block
    leaves it. It returns to the C caller in `HaltRel` for `oocVm st.vm`. -/
theorem ooc_edge (h : DriverFits ir plan) {arch : X64Arch} {vmE : VmState} {cfg : AgaveConfig}
    {bias : Nat} {ret : Nat → Addr → Prop} {thunk : CallKind → Addr → Prop} {st : PackedIrState}
    {ms : X64Arch.MachineState} {j : Nat} (hwf : AbiWf a) (hroom : StackRoom a cfg)
    (himg : (compileX64 ir plan).code.size ≤ a.codeLen) (hj : j < plan.coldOocDescs.size)
    (hp : PureDesc ir plan.coldOocDescs[j]!)
    (hpc : st.vm.pc = plan.coldOocDescs[j]!.startPc.toNat)
    (hpos : 0 < plan.coldOocDescs[j]!.blockMaxCu.toNat)
    (hb : Between arch.profile a (compileX64 ir plan).code ir.version cfg vmE bias ret thunk
      (finalAt ir plan (oocId ir (drvInp plan) j).toNat) st
      plan.coldOocDescs[j]!.blockMaxCu.toNat ms.1) :
    ∃ k t, 1 ≤ k ∧ StepN arch.machine k ms t ∧ HaltRel a .outOfCompute (oocVm st.vm) t.1 := by
  obtain ⟨r, hr⟩ : ∃ r, plan.coldOocDescs[j]!.blockMaxCu.toNat = r + 1 :=
    ⟨_, (Nat.succ_pred_eq_of_pos hpos).symm⟩
  have hb' := hb
  rw [hr] at hb'
  obtain ⟨p, _, _, x⟩ := hb'.exitSite hwf hroom himg
  have x' : ExitSite arch.profile a (compileX64 ir plan).code st.vm
      plan.coldOocDescs[j]!.blockMaxCu.toNat p ms.1 :=
    { env := x.env, regs := x.regs, cu := hb.rel.1.2, sp := x.sp, spFits := x.spFits,
      slotCtx := x.slotCtx, slotR10 := x.slotR10, slotEntry := x.slotEntry, saved := x.saved }
  obtain ⟨m, hm, hrest⟩ := arch.of_execSteps (desc_haltRel hwf x' hb.rip hpc
    (descAt_compiled h hj hp) (stubAt_compiled h) (epilogueAt_compiled h)) ms.2
  obtain ⟨k, t, hk, ht⟩ := of_execReach arch hrest m.2
  exact ⟨0 + 1 + k, t, by omega, hm.trans hk, ht⟩

/-- **The stub, entered with nothing to refund.** The host stands at the entry for `pc` with the pc in `edx` and what is left of the meter in its
    register: it returns to the C caller in `HaltRel` for a guest that goes on from `pc` for as long as its units last. -/
theorem spent_edge (h : DriverFits ir plan) {arch : X64Arch} {vm : VmState} {pc : UInt32} {p : Nat} {ms : X64Arch.MachineState} (hwf : AbiWf a)
    (x : ExitSite arch.profile a (compileX64 ir plan).code vm 0 p ms.1) (hvpc : vm.pc = pc.toNat)
    (hrip : ms.1.cpu.rip = a.codeBase.add (finalAt ir plan (spentTarget (drvTargets ir (drvInp plan)) pc).toNat))
    (hd : ms.1.cpu.gpr.get rdx = pc.toBitVec.setWidth 64) (hc : ¬ pc < 0x400000 → ms.1.cpu.gpr.get rcx = 0#64) :
    ∃ k t, StepN arch.machine k ms t ∧ HaltRel a .outOfCompute (oocVm vm) t.1 := by
  have hfit := x.spFits
  have z : RunIn arch.profile a (compileX64 ir plan).code p ms.1 := ⟨hwf, x.env, by omega⟩
  have hs := CS.start (lo := p) (c := false) (F := []) z hrip (fun f hf => by cases hf)
  refine of_execReach arch (stub_haltRel (cost := 0) hwf x hvpc (stubAt_compiled h) (epilogueAt_compiled h) hs (fun _ => rfl) rfl rfl ?_) ms.2
  unfold spentTarget
  by_cases hp : pc < 0x400000
  · refine .inl ⟨?_, ⟨hp, by decide⟩, ?_⟩
    · rw [ite_eq_left hp, land_fixed h (by decide)]
      show finalAt ir plan (ir.numSlots + 5).toUInt32.toNat = _
      rw [fixed_toNat ir (drvInp plan) (fixedIds_lt h) (by decide)]
    · rw [hd, setWidth_round]; unfold packColdArgs; simp
  · refine .inr ⟨?_, by rw [hd]; exact zext32 pc, hc hp⟩
    rw [ite_eq_right hp, land_fixed h (by decide)]
    show finalAt ir plan (ir.numSlots + 6).toUInt32.toNat = _
    rw [fixed_toNat ir (drvInp plan) (fixedIds_lt h) (by decide)]

/-- The caller's view of a halt depends on the exit code, the pc and the meter only. -/
theorem observed_of_same {vm vm' : VmState} {t : State}
    (h : HaltRel a .outOfCompute vm t) (hp : vm'.pc = vm.pc) (hc : vm'.cu = vm.cu) :
    X64WholeSim.Observed a .outOfCompute vm' t := by
  have o := X64WholeSim.Observed.of_haltRel h
  exact ⟨o.clean, o.exit, o.abort, by rw [hc]; exact o.cu, by rw [hp]; exact o.haltPc,
    fun he => by cases he⟩

section Header

open Trjitt.Backend.X64DriverWalk

/-- The debit of a block, behind its door, is in front of the rest of the block. -/
theorem grew_door_debit {plan : MachPlan} {i : Nat} {ooc : UInt32} (hpos : 0 < ((drvInp plan).block i).blockMaxCu.toNat)
    (hooc : oocTgtAt ir (drvInp plan) i = some ooc)
    (hord : LoopSuperblock.select? ir ((drvInp plan).block i) (kindAt ir (drvInp plan) i) = none) :
    Grew (emitJccRelaxFixup (emitAlu64ri32 (doorSt ir (drvInp plan) i).cb .sub x64Cu
      (Int32.ofUInt32 ((drvInp plan).block i).blockMaxCu)) .l ooc) (hot ir (drvInp plan) (i + 1)).1.cb := by
  rw [hot_door hord, hooc]
  generalize doorSt ir (drvInp plan) i = st
  have hO : Grew (emitJccRelaxFixup (emitAlu64ri32 st.cb .sub x64Cu (Int32.ofUInt32 ((drvInp plan).block i).blockMaxCu)) .l ooc)
      (emitOrdinaryBlock ir (hotPlan (drvInp plan)) st ((drvInp plan).block i) (some ooc) (kindAt ir (drvInp plan) i)
        (hot ir (drvInp plan) i).2 (routeAt ir (drvInp plan) i (hot ir (drvInp plan) i).1) (drvXmm ir (drvInp plan))).cb := by
    unfold emitOrdinaryBlock
    dsimp only
    rw [ite_eq_left hpos]
    generalize hD : EmitState.withCb _ _ = D
    have hDg : Grew (emitJccRelaxFixup (emitAlu64ri32 st.cb .sub x64Cu (Int32.ofUInt32 ((drvInp plan).block i).blockMaxCu)) .l ooc) D.cb := by
      rw [← hD, withCb_cb]; exact Grew.refl _
    haveI := hDg
    split
    · infer_instance
    · exact grew_array_foldl _ (fun s a hs => by haveI := hs; infer_instance) _ _ hDg
  haveI := hO
  split
  · exact hO
  · infer_instance

/-- A step that only computes in registers, from between two slots, with the relation re-made. -/
theorem between_of_frame {prof : Profile} {img : ByteArray} {ver : Version} {cfg : AgaveConfig}
    {vmE : VmState} {bias : Nat} {ret : Nat → Addr → Prop} {thunk : CallKind → Addr → Prop}
    {k k' n n' : Nat} {st : PackedIrState} {s t : State}
    (h : Between prof a img ver cfg vmE bias ret thunk k st n s)
    (hf : X64Frame prof.feat defaultZoneMap hotMask 0 s t) (hb : X64Boundary t st n')
    (hat : X64At prof.feat a.codeBase img k' t) :
    Between prof a img ver cfg vmE bias ret thunk k' st n' t := by
  have w : ∀ x, load64 t.proc.mm.mem x = load64 s.proc.mm.mem x := fun x => load64_of_frame hf x
  have hs := h.saved
  exact {
    rel := ⟨hb, inv_of_frame hf rfl rfl rfl h.rel.2⟩
    rip := hat.1
    loaded := hat.2
    saved := ⟨(w _).trans hs.r15, (w _).trans hs.r14, (w _).trans hs.r13, (w _).trans hs.r12,
      (w _).trans hs.rbp, (w _).trans hs.rbx, (w _).trans hs.ret⟩
    tables := ⟨fun tag ht => by rw [w, w]; exact h.tables.ro tag ht,
      fun tag ht => by rw [w, w]; exact h.tables.wr tag ht⟩
    depth := h.depth
    df := hf.df.trans h.df
    codeR := hf.spanPerm h.codeR
    rodata := h.rodata }

/-- **The out-of-compute edge.** An underfunded entry into block `i` takes the debit and stands at the block's cold
    descriptor, whatever that does with it. -/
theorem ooc_debit {arch : X64Arch} (cfgS : CfgSummary) (hir : PackedIrWf ir)
    (h : DriverFits ir (buildMachPlan ir cfgS)) {i : Nat}
    (hi : i < (buildMachPlan ir cfgS).blocks.size)
    (hord : LoopSuperblock.select? ir ((drvInp (buildMachPlan ir cfgS)).block i)
      (kindAt ir (drvInp (buildMachPlan ir cfgS)) i) = none)
    (hpos : 0 < (buildMachPlan ir cfgS).blocks[i]!.blockMaxCu.toNat)
    (hc31 : (buildMachPlan ir cfgS).blocks[i]!.blockMaxCu.toNat < 2 ^ 31)
    {vmE : VmState} {cfg : AgaveConfig} {bias : Nat} {ret : Nat → Addr → Prop}
    {thunk : CallKind → Addr → Prop} {st : PackedIrState}
    {ms : X64Arch.MachineState} (hunder : st.vm.cu.toInt < (buildMachPlan ir cfgS).blocks[i]!.blockMaxCu.toNat)
    (hb : Between arch.profile a (compileX64 ir (buildMachPlan ir cfgS)).code ir.version cfg vmE
      bias ret thunk (doorAt ir (buildMachPlan ir cfgS) i) st 0 ms.1) :
    ∃ (j : Nat) (mt : X64Arch.MachineState), j < (buildMachPlan ir cfgS).coldOocDescs.size ∧
      (buildMachPlan ir cfgS).coldOocDescs[j]! = X64Stream.header (buildMachPlan ir cfgS).blocks[i]! ∧
      StepN arch.machine 2 ms mt ∧ X64Frame arch.profile.feat defaultZoneMap hotMask 0 ms.1 mt.1 ∧
      X64Boundary mt.1 st (buildMachPlan ir cfgS).blocks[i]!.blockMaxCu.toNat ∧
      X64At arch.profile.feat a.codeBase (compileX64 ir (buildMachPlan ir cfgS)).code (finalAt ir (buildMachPlan ir cfgS)
        (oocId ir (drvInp (buildMachPlan ir cfgS)) j).toNat) mt.1 := by
  have hf := fixedIds_lt h
  have hn : ir.numSlots < 2 ^ 32 := by unfold fixedIds at hf; omega
  -- the block's label, its descriptor and the code between
  obtain ⟨j, hj, hooc, hjd⟩ := planned_ooc ir cfgS hir h hi hpos
  have hi' : i < (drvInp (buildMachPlan ir cfgS)).headers.size := by
    rw [MachPlanSliceProofs.ofPlan_headers_size]; exact hi
  have hblk := MachPlanSliceProofs.ofPlan_block (buildMachPlan ir cfgS) i hi
  have eS : ((drvInp (buildMachPlan ir cfgS)).block i).startPc =
      (buildMachPlan ir cfgS).blocks[i]!.startPc := by rw [hblk]; rfl
  have eC : ((drvInp (buildMachPlan ir cfgS)).block i).blockMaxCu =
      (buildMachPlan ir cfgS).blocks[i]!.blockMaxCu := by rw [hblk]; rfl
  have LB := compiled_block h (planned_starts ir cfgS hir hn) hi'
  have LO := compiled_ooc h (i := j) hj
  have hG := grew_door_debit (ir := ir) (plan := buildMachPlan ir cfgS) (i := i) (by rw [eC]; exact hpos) hooc hord
  rw [eC] at hG
  have h32 : (hot ir (drvInp (buildMachPlan ir cfgS)) (i + 1)).1.cb.bytes.size < 2 ^ 32 :=
    Nat.lt_of_le_of_lt LB.ext.bytes.1 (Nat.lt_trans h.bytes (by decide))
  have gD := (walk_door ir (drvInp (buildMachPlan ir cfgS)) i).cb
  rw [markTargetHere_cb] at gD
  have gJ : Grew (doorSt ir (drvInp (buildMachPlan ir cfgS)) i).cb (emitJccRelaxFixup (emitAlu64ri32
      (doorSt ir (drvInp (buildMachPlan ir cfgS)) i).cb .sub x64Cu
      (Int32.ofUInt32 (buildMachPlan ir cfgS).blocks[i]!.blockMaxCu)) .l (oocId ir (drvInp (buildMachPlan ir cfgS)) j)) := inferInstance
  have hwm := (gD.ext (Nat.lt_of_le_of_lt (gJ.trans hG).le h32) LB.wf).2
  have hwd := (gJ.ext (Nat.lt_of_le_of_lt hG.le h32) hwm).2
  have hext := (hG.ext h32 hwd).1.trans LB.ext
  -- the debit takes the out-of-compute edge
  obtain ⟨mt, hsteps, hbd, hat, hfr, -⟩ := X64BranchSites.sim_header_emitted arch a.codeBase
    (ptid := (mkFixedTargets ir.numSlots).pcTable) _ hc31 hwm (wf_compiled h) hext h.bytes LO.lt
    LO.valid LO.inside h.image hb.rel.1 ⟨hb.rip, hb.loaded⟩
  rw [ite_eq_left hunder] at hat
  exact ⟨j, mt, hj, hjd, hsteps, hfr, hbd, hat⟩

/-- **The host half of an underfunded entry** into a block whose cold descriptor goes to the pure stub: the
    debit takes the out-of-compute edge, and the stub reports the guest's remaining meter and pc to the C
    caller. -/
theorem pure_desc_ooc {arch : X64Arch} (cfgS : CfgSummary) (hir : PackedIrWf ir)
    (h : DriverFits ir (buildMachPlan ir cfgS)) {i : Nat}
    (hi : i < (buildMachPlan ir cfgS).blocks.size)
    (hord : LoopSuperblock.select? ir ((drvInp (buildMachPlan ir cfgS)).block i)
      (kindAt ir (drvInp (buildMachPlan ir cfgS)) i) = none)
    (hdesc : PureDesc ir (X64Stream.header (buildMachPlan ir cfgS).blocks[i]!))
    (hpos : 0 < (buildMachPlan ir cfgS).blocks[i]!.blockMaxCu.toNat)
    (hc31 : (buildMachPlan ir cfgS).blocks[i]!.blockMaxCu.toNat < 2 ^ 31)
    {vmE : VmState} {cfg : AgaveConfig} {bias : Nat} {ret : Nat → Addr → Prop}
    {thunk : CallKind → Addr → Prop} {st : PackedIrState}
    {ms : X64Arch.MachineState} (hwf : AbiWf a) (hroom : StackRoom a cfg)
    (himg : (compileX64 ir (buildMachPlan ir cfgS)).code.size ≤ a.codeLen)
    (hpc : st.vm.pc = (buildMachPlan ir cfgS).blocks[i]!.startPc.toNat)
    (hunder : st.vm.cu.toInt < (buildMachPlan ir cfgS).blocks[i]!.blockMaxCu.toNat)
    (hb : Between arch.profile a (compileX64 ir (buildMachPlan ir cfgS)).code ir.version cfg vmE
      bias ret thunk (doorAt ir (buildMachPlan ir cfgS) i) st 0 ms.1) :
    ∃ k t, 1 ≤ k ∧ StepN arch.machine k ms t ∧ HaltRel a .outOfCompute (oocVm st.vm) t.1 := by
  obtain ⟨j, mt, hj, eD, hsteps, hfr, hbd, hat⟩ := ooc_debit cfgS hir h hi hord hpos hc31 hunder hb
  obtain ⟨k, t, hk, hst, hh⟩ := ooc_edge (plan := buildMachPlan ir cfgS) h (arch := arch)
    (st := st) (ms := mt) (j := j) hwf hroom himg hj (by rw [eD]; exact hdesc)
    (by rw [eD]; exact hpc) (by rw [eD]; exact hpos)
    (between_of_frame hb hfr (by rw [eD]; exact hbd) hat)
  exact ⟨2 + k, t, by omega, hsteps.trans hst, hh⟩

/-- **An underfunded entry into a pure block of a planned program.** The host stands at the
    offset bound to the block's pc in the block-boundary relation, at any call depth, and the
    guest has fewer units than the block charges. The guest's run halts out of compute, without
    a fault, in some `vm` (`Doomed`); the host returns to the C caller, in a positive number of
    steps, with that exit code, that pc and that meter. `Doomed.cont` and `Doomed.halt` turn this
    into the clauses of a slot simulation. -/
theorem pure_block_ooc {arch : X64Arch} (cfgS : CfgSummary) (hir : PackedIrWf ir)
    (h : DriverFits ir (buildMachPlan ir cfgS)) {i : Nat}
    (hi : i < (buildMachPlan ir cfgS).blocks.size)
    (hord : LoopSuperblock.select? ir ((drvInp (buildMachPlan ir cfgS)).block i)
      (kindAt ir (drvInp (buildMachPlan ir cfgS)) i) = none)
    (hpure : isPureFixedSlotOocBlock ir (buildMachPlan ir cfgS).blocks[i]!.startPc.toNat
      (buildMachPlan ir cfgS).blocks[i]!.endPc.toNat = true)
    (hcost : (buildMachPlan ir cfgS).blocks[i]!.blockMaxCu.toNat =
      (buildMachPlan ir cfgS).blocks[i]!.endPc.toNat -
        (buildMachPlan ir cfgS).blocks[i]!.startPc.toNat)
    (hinner : ∀ pc, (buildMachPlan ir cfgS).blocks[i]!.startPc.toNat ≤ pc →
      pc + 1 < (buildMachPlan ir cfgS).blocks[i]!.endPc.toNat → Inner (ir.getSlot pc))
    (hc31 : (buildMachPlan ir cfgS).blocks[i]!.blockMaxCu.toNat < 2 ^ 31)
    {vmE : VmState} {cfg : AgaveConfig} {bias : Nat} {ret : Nat → Addr → Prop}
    {thunk : CallKind → Addr → Prop} (sys : SyscallHandler) {st : PackedIrState}
    {ms : X64Arch.MachineState} (hwf : AbiWf a) (hroom : StackRoom a cfg)
    (himg : (compileX64 ir (buildMachPlan ir cfgS)).code.size ≤ a.codeLen)
    (hpc : st.vm.pc = (buildMachPlan ir cfgS).blocks[i]!.startPc.toNat)
    (hcold : st.coldMidBlock = false)
    (hunder : st.vm.cu.toInt < (buildMachPlan ir cfgS).blocks[i]!.blockMaxCu.toNat)
    (hframe : FrameSafe ir st.vm st.vm.pc ((buildMachPlan ir cfgS).blocks[i]!.endPc.toNat - 1))
    (hb : Between arch.profile a (compileX64 ir (buildMachPlan ir cfgS)).code ir.version cfg vmE
      bias ret thunk (doorAt ir (buildMachPlan ir cfgS) i) st 0 ms.1) :
    ∃ vm, Doomed ir sys st vm ∧
      ∃ k t, 1 ≤ k ∧ StepN arch.machine k ms t ∧
        X64WholeSim.Observed a .outOfCompute vm t.1 := by
  have hf := fixedIds_lt h
  have hn : ir.numSlots < 2 ^ 32 := by unfold fixedIds at hf; omega
  have hcov := (buildMachPlan_wf ir cfgS hir hn).blocks_cov _ (Array.getElem_mem_toList hi)
  rw [← getElem!_pos _ i hi] at hcov
  have hpos : 0 < (buildMachPlan ir cfgS).blocks[i]!.blockMaxCu.toNat := by omega
  -- the guest
  obtain ⟨vm, hd, hvp, hvc⟩ := pure_doomed sys hcov.2.1 st.vm.cu.toInt.toNat st rfl hcold
    (by omega) (fun pc h1 h2 => hinner pc (by omega) h2) hframe
  obtain ⟨k, t, hk, hst, hh⟩ := pure_desc_ooc cfgS hir h hi hord (.inr hpure) hpos hc31 hwf hroom himg hpc hunder hb
  exact ⟨vm, hd, k, t, hk, hst, observed_of_same hh hvp hvc⟩

end Header

#trjitt_verify_axioms stubAt_compiled
#trjitt_verify_axioms descAt_compiled
#trjitt_verify_axioms ooc_edge
#trjitt_verify_axioms spent_edge
#trjitt_verify_axioms ooc_debit
#trjitt_verify_axioms pure_desc_ooc
#trjitt_verify_axioms pure_block_ooc

end Compiled

end Trjitt.Backend.X64ColdOoc
