import Trjitt.Backend.X64CallDirect

/-!
# The pieces of an indirect call

The checks of the shared stub (`emitX64CallxStub`), the pc-table lookup and the dispatch. `indirectFrameItems` is the frame of a
call out of the middle of a block, which pushes its own return address.
-/

namespace Trjitt.Backend.X64OpSimCall

open BitVec ZellicX86 ZellicX86.Decode Trjitt.Sbpf Trjitt.Ir
open Trjitt.Tactics Trjitt.Tactics.ZellicX86Sim Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Encoder Trjitt.Emit.X64Step Trjitt.Emit.X64Stepper
open Trjitt.Emit.MemAndCallSim
open Trjitt.Backend Trjitt.Backend.BitVecBridges Trjitt.Backend.X64IsaLemmas
open Trjitt.Backend.X64CodeBuf Trjitt.Backend.X64EmitOps Trjitt.Backend.X64Emit
open Trjitt.Backend.X64ColdStepper
open Trjitt.Backend.X64Proofs
open Trjitt.Backend.X64HostOracle (rd64 rd32 span_add_toNat)
open Trjitt.Backend.X64StoreFault
open Trjitt.Backend.X64Adequacy
open Trjitt.Backend.X64Rel
open Trjitt.Backend.X64CallKit
open Trjitt.Backend.Arm64SliceSim (stepPackedIr_hot)

/-! ## `callReg`: the pc table -/

/-- Bytes the lookup skips when the cell is an entry itself. -/
def tailLoadLen : Nat :=
  (lea64Sib rax r11 rax ⟨2, by decide⟩ (512 - 4 * 0xff00)).length + (mov32rm rax rax 0).length

/-- `lookupCallPc _ pc table`: `eax` becomes the table entry of slot `pc`, `rcx` the table. -/
def lookupItems (table : UInt32) (pc : X64Reg := rdx) : List Item :=
  [.ins (Trjitt.Emit.X64Encoder.push64 r11), .rel [0x48#8, 0x8D#8, 0x0D#8] table,
   .ins (mov32rr rax pc), .ins (shift32imm .shr rax 8),
   .ins (lea64Sib rax rcx rax ⟨2, by decide⟩ 0), .ins (mov32rm r11 rax 0),
   .ins (alu64rr .add r11 rcx), .ins (mov32rr rax pc), .ins (alu32ri32 .and rax 255),
   .ins (lea64Sib rax r11 rax ⟨1, by decide⟩ 0), .ins (movzx16rm rax rax 0),
   .ins (alu32ri32 .cmp rax 0xff00), .ins (jccRel8 .b (Int8.ofInt (tailLoadLen : Int))),
   .ins (lea64Sib rax r11 rax ⟨2, by decide⟩ (512 - 4 * 0xff00)), .ins (mov32rm rax rax 0),
   .ins (Trjitt.Emit.X64Encoder.pop64 r11)]

/-- The entry `e` of slot `pc` in the pc table at image offset `T`: group `pc / 256` starts
    `grp` bytes into the table with 256 cells; a cell below `0xff00` is the entry, any other
    indexes the group's 32-bit tail. -/
structure PcEntry (img : ByteArray) (T pc : Nat) (e : BitVec 32) : Prop where
  ex : ∃ (grp : Nat) (x : BitVec 16), grp < 2 ^ 31 ∧
    CodeBuf.SliceAt img (T + 4 * (pc / 256)) ((toBytesLE (BitVec.ofNat 32 grp) 4).map byteToU8) ∧
    CodeBuf.SliceAt img (T + grp + 2 * (pc % 256)) ((toBytesLE x 2).map byteToU8) ∧
    ((x.toNat < 0xff00 ∧ e = x.setWidth 32) ∨
     (0xff00 ≤ x.toNat ∧ CodeBuf.SliceAt img (T + grp + 512 + 4 * (x.toNat - 0xff00))
        ((toBytesLE e 4).map byteToU8)))

theorem index_shr8 (t : Nat) (h : t < 2 ^ 31) :
    ((((BitVec.ofNat 64 t).setWidth 32).setWidth 64).setWidth 32 >>> (8 : UInt8).toNat).setWidth 64 =
      BitVec.ofNat 64 (t / 256) := by
  apply BitVec.eq_of_toNat_eq
  have h8 : (8 : UInt8).toNat = 8 := rfl
  rw [h8, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_setWidth,
    BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.shiftRight_eq_div_pow]
  omega

theorem index_and255 (t : Nat) (h : t < 2 ^ 31) :
    ((((BitVec.ofNat 64 t).setWidth 32).setWidth 64).setWidth 32 &&& (255 : Int32).toBitVec).setWidth
      64 = BitVec.ofNat 64 (t % 256) := by
  apply BitVec.eq_of_toNat_eq
  have h255 : (255 : Int32).toBitVec.toNat = 2 ^ 8 - 1 := by decide
  rw [BitVec.toNat_setWidth, BitVec.toNat_and, h255, Nat.and_two_pow_sub_one_eq_mod,
    BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat]
  omega

theorem addr_index (b : Addr) (T i sc : Nat) (d : Int32) (h : d.toBitVec.signExtend 64 = 0#64) :
    b.add T + BitVec.ofNat 64 i * BitVec.ofNat 64 sc + d.toBitVec.signExtend 64 =
      b.add (T + sc * i) := by
  rw [h, BitVec.add_zero, ← BitVec.ofNat_mul, Nat.mul_comm]
  exact addr_add_add _ _ _

section

variable {prof : Profile} {a : X64Abi} {img : ByteArray} {ver : Version} {cfg : AgaveConfig}
  {vmE : VmState} {bias : Nat} {ret : Nat → Addr → Prop} {thunk : CallKind → Addr → Prop}
  {lo hi : Nat} {c : Bool} {s0 s : State} {k : Nat} {g : Gprs} {F : List Fact}
  {off : UInt32 → Nat}

/-- **The pc-table lookup.** -/
theorem lookup_run (z : RunIn prof a img hi s0) (hR : X86SpanPerm prof.feat s0 a.codeSpan .read)
    (h : CS a lo hi c s0 k g F s) {table : UInt32} {r : X64Reg} {pc o : Nat} {e : BitVec 32}
    (hr : r = rdx ∨ r = rsi)
    (hcode : ItemsAt img off k (lookupItems table r)) (ht : off table < img.size)
    (hpc : pc < 2 ^ 31) (hrdx : g.get r = BitVec.ofNat 64 pc) (he : PcEntry img (off table) pc e)
    (hsp : g.rsp = a.stackBase.add (o + 8)) (hlo : lo ≤ o) (ho : o + 8 ≤ hi)
    (hcl : Clear 8 (.stk o) F) :
    ExecReach prof s (CS a lo hi c s0 (k + itemsLen (lookupItems table r))
      { g with rax := e.setWidth 64, rcx := a.codeBase.add (off table) } F) := by
  obtain ⟨grp, x, hgrp, hG, hX, hE⟩ := he.ex
  have i8 := index_shr8 pc hpc
  have i255 := index_and255 pc hpc
  have hl0 : (mov32rr rax rsi).length = (mov32rr rax rdx).length := rfl
  obtain ⟨T, hT⟩ : ∃ T, T = lookupItems table r := ⟨_, rfl⟩
  rw [← hT] at hcode ⊢
  rcases hr with rfl | rfl
  all_goals
    first
      | rw [← show g.rdx = BitVec.ofNat 64 pc from hrdx] at i8 i255
      | rw [← show g.rsi = BitVec.ofNat 64 pc from hrdx] at i8 i255
    have hlen : k + itemsLen T ≤ img.size := by
      have hx := hcode
      rw [hT] at hx
      simp only [lookupItems, ItemsAt] at hx
      have hl := hx.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
      rw [List.length_map] at hl
      refine Nat.le_trans (Nat.le_of_eq ?_) hl
      rw [hT]; unfold lookupItems; klen
    rw [hT] at hcode
    simp only [lookupItems, ItemsAt] at hcode
    obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, -⟩ := hcode
    have z0 : (0 : Int32).toBitVec.signExtend 64 = 0#64 := by decide +kernel
    have a0 : ∀ y : Addr, y + (0 : Int32).toBitVec.signExtend 64 = y := fun y => by
      rw [z0, BitVec.add_zero]
    krun h.push z r11 o hsp hlo ho hcl c1 => s1 h1
    krun h1.leaRip z rcx (Or.inr rfl) (off table) ht c2 => s2 h2
    krun h2.mov32rr z rax _ c3 => s3 h3
    krun h3.shr32 z rax 8 (by decide) (by decide) c4 => s4 h4
    rw [i8] at h4
    krun h4.leaSib z rax rcx rax ⟨2, by decide⟩ 0 (by decide) c5 => s5 h5
    rw [addr_index _ _ _ _ _ z0] at h5
    krun h5.loadImg32 z hR r11 rax 0 _ _ hG (a0 _) c6 => s6 h6
    krun h6.addrr z r11 rcx c7 => s7 h7
    have eg : (BitVec.ofNat 32 grp).setWidth 64 + a.codeBase.add (off table) =
        a.codeBase.add (off table + grp) := by
      have e1 : (BitVec.ofNat 32 grp).setWidth 64 = BitVec.ofNat 64 grp := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
      rw [e1, BitVec.add_comm]; exact addr_add_add _ _ _
    rw [eg] at h7
    krun h7.mov32rr z rax _ c8 => s8 h8
    krun h8.and32 z rax 255 c9 => s9 h9
    rw [i255] at h9
    krun h9.leaSib z rax r11 rax ⟨1, by decide⟩ 0 (by decide) c10 => s10 h10
    rw [addr_index _ _ _ _ _ z0] at h10
    krun h10.loadImg16 z hR rax rax 0 _ _ hX (a0 _) c11 => s11 h11
    have hxw : ((x.setWidth 64).setWidth 32).toNat = x.toNat := by
      rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth]
      have := x.isLt
      omega
    have hff : (0xff00 : Int32).toBitVec.toNat = 0xff00 := by decide
    have hskip : (k + itemsLen T) =
        k + (Trjitt.Emit.X64Encoder.push64 r11).length + 3 + 4 + (mov32rr rax rdx).length +
          (shift32imm .shr rax 8).length + (lea64Sib rax rcx rax ⟨2, by decide⟩ 0).length +
          (mov32rm r11 rax 0).length + (alu64rr .add r11 rcx).length + (mov32rr rax rdx).length +
          (alu32ri32 .and rax 255).length + (lea64Sib rax r11 rax ⟨1, by decide⟩ 0).length +
          (movzx16rm rax rax 0).length + (alu32ri32 .cmp rax 0xff00).length + 2 + tailLoadLen +
          (Trjitt.Emit.X64Encoder.pop64 r11).length := by
      have hj : (jccRel8 .b (Int8.ofInt (tailLoadLen : Int))).length = 2 := rfl
      rw [hT]
      unfold lookupItems
      simp only [itemsLen, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Item.len, hj,
        List.length_cons, List.length_nil]
      unfold tailLoadLen
      omega
    have hpop : 0 < (Trjitt.Emit.X64Encoder.pop64 r11).length := by decide
    have fin : ∀ s', CS a lo hi c s0
        (k + (Trjitt.Emit.X64Encoder.push64 r11).length + 3 + 4 + (mov32rr rax rdx).length +
          (shift32imm .shr rax 8).length + (lea64Sib rax rcx rax ⟨2, by decide⟩ 0).length +
          (mov32rm r11 rax 0).length + (alu64rr .add r11 rcx).length + (mov32rr rax rdx).length +
          (alu32ri32 .and rax 255).length + (lea64Sib rax r11 rax ⟨1, by decide⟩ 0).length +
          (movzx16rm rax rax 0).length + (alu32ri32 .cmp rax 0xff00).length + 2 + tailLoadLen)
        { g with rax := e.setWidth 64, rcx := a.codeBase.add (off table), r11 := a.codeBase.add (off table + grp), rsp := a.stackBase.add o }
        (.w64 (.stk o) g.r11 :: F) s' →
        ExecReach prof s' (CS a lo hi c s0 (k + itemsLen T)
          { g with rax := e.setWidth 64, rcx := a.codeBase.add (off table) } F) := by
      intro s' hs
      have c16' := c16
      have hj : (jccRel8 .b (Int8.ofInt (tailLoadLen : Int))).length = 2 := rfl
      rw [hj, Nat.add_assoc _ (lea64Sib rax r11 rax ⟨2, by decide⟩ (512 - 4 * 0xff00)).length] at c16'
      krun hs.pop z r11 o _ (by kmem) rfl c16' => s'' h''
      refine ExecReach.refl (h''.cast hskip.symm ?_ (fun f hf => List.mem_cons_of_mem _ hf))
      rw [← hsp]
    rcases hE with ⟨hlt, rfl⟩ | ⟨hge, hT⟩
    · kruns ExecReach.of_steps (h11.cmpJb8_t z rax 0xff00 tailLoadLen (by decide) (by omega) c12 c13
        (by show ((x.setWidth 64).setWidth 32).toNat < _; rw [hxw, hff]; exact hlt)) => s12 h12
      refine fin s12 (h12.cast rfl ?_ (fun _ hf => hf))
      have : (x.setWidth 32).setWidth 64 = x.setWidth 64 := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_setWidth]
        have := x.isLt
        omega
      rw [this]
    · kruns ExecReach.of_steps (h11.cmpJb8_f z rax 0xff00 tailLoadLen (by decide) (by omega) c12 c13
        (by show ¬ ((x.setWidth 64).setWidth 32).toNat < _; rw [hxw, hff]; omega)) => s12 h12
      krun h12.leaSib z rax r11 rax ⟨2, by decide⟩ (512 - 4 * 0xff00) (by decide) c14 => s13 h13
      have et : a.codeBase.add (off table + grp) + x.setWidth 64 * BitVec.ofNat 64 (2 ^ 2) +
          (512 - 4 * 0xff00 : Int32).toBitVec.signExtend 64 =
          a.codeBase.add (off table + grp + 512 + 4 * (x.toNat - 0xff00)) := by
        have e1 : x.setWidth 64 = BitVec.ofNat 64 x.toNat := by
          apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
        have e2 : (512 - 4 * 0xff00 : Int32).toBitVec.signExtend 64 =
            BitVec.ofNat 64 512 - BitVec.ofNat 64 (4 * 0xff00) := by decide +kernel
        have e3 : x.toNat * 2 ^ 2 = 4 * (x.toNat - 0xff00) + 4 * 0xff00 := by omega
        rw [e1, e2, ← BitVec.ofNat_mul, e3]
        simp only [Addr.add, BitVec.ofNat_add, BitVec.sub_eq_add_neg]
        have : ∀ p q r t u v : BitVec 64, p + (q + r) + (u + v) + (t + -v) = p + (q + r) + t + u + (v + -v) := by
          intros; ac_rfl
        rw [this, BitVec.add_right_neg, BitVec.add_zero]
        simp only [BitVec.add_assoc]
      rw [et] at h13
      krun h13.loadImg32 z hR rax rax 0 _ _ hT (a0 _) c15 => s14 h14
      exact fin s14 (h14.cast (by unfold tailLoadLen; omega) rfl (fun _ hf => hf))

/-! ## `callReg`: dispatch and frame -/

/-- Bytes of the cold half of the dispatch. -/
def coldHalfLen : Nat :=
  (alu32ri32 .and rax 0x3FFFFFFF).length + (shift64imm .shl rax 3).length +
    (mov64mr rsp 16 rax).length + (mov64mr rsp 24 rdx).length + 7

/-- The dispatch on the table entry in `eax`: a negative entry is a leader's displacement from
    the table; any other is a word offset for the shared cold entry, which gets it and the slot
    in the callee header. The return address is in the frame already, so it jumps. -/
def dispatchItems (coldMid : UInt32) : List Item :=
  [.ins (test32rr rax rax), .ins (jccRel8 .ns (Int8.ofInt ((8 : Nat) : Int))),
   .ins (movsxd rdx rax), .ins (alu64rr .add rdx rcx),
   .ins (jmpRel8 (Int8.ofInt (coldHalfLen : Int))), .ins (alu32ri32 .and rax 0x3FFFFFFF),
   .ins (shift64imm .shl rax 3), .ins (mov64mr rsp 16 rax), .ins (mov64mr rsp 24 rdx),
   .rel [0x48#8, 0x8D#8, 0x15#8] coldMid, .ins (Trjitt.Emit.X64Encoder.jmpReg rdx)]

theorem dispatchItems_len (coldMid : UInt32) :
    itemsLen (dispatchItems coldMid) = (test32rr rax rax).length + 2 + 8 + coldHalfLen +
      (Trjitt.Emit.X64Encoder.jmpReg rdx).length := by
  have h1 : (jccRel8 .ns (Int8.ofInt ((8 : Nat) : Int))).length = 2 := rfl
  have h2 : (jmpRel8 (Int8.ofInt (coldHalfLen : Int))).length = 2 := rfl
  have h3 : (movsxd rdx rax).length = 3 := rfl
  have h4 : (alu64rr .add rdx rcx).length = 3 := rfl
  unfold dispatchItems
  simp only [itemsLen, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Item.len, h1, h2, h3,
    h4, List.length_cons, List.length_nil]
  unfold coldHalfLen
  omega

/-- **Dispatch to a leader**: the entry is the leader's displacement from the table. -/
theorem dispatchHot_run (z : RunIn prof a img hi s0) (h : CS a lo hi c s0 k g F s)
    {coldMid : UInt32} {T K : Nat} {e : BitVec 32}
    (hcode : ItemsAt img off k (dispatchItems coldMid)) (hK : K < img.size)
    (hrax : g.rax = e.setWidth 64) (hrcx : g.rcx = a.codeBase.add T)
    (hneg : e.msb = true) (he : e.signExtend 64 + a.codeBase.add T = a.codeBase.add K) :
    ExecReach prof s (CS a lo hi c s0 K { g with rdx := a.codeBase.add K } F) := by
  have hj1 : (jccRel8 .ns (Int8.ofInt ((8 : Nat) : Int))).length = 2 := rfl
  have hj2 : (jmpRel8 (Int8.ofInt (coldHalfLen : Int))).length = 2 := rfl
  simp only [dispatchItems, ItemsAt] at hcode
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, -⟩ := hcode
  have hend := c11.1
  have hjr : 0 < (Trjitt.Emit.X64Encoder.jmpReg rdx).length := by decide
  rw [List.length_map] at hend
  have e32 : (e.setWidth 64).setWidth 32 = e := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth]
    have := e.isLt
    omega
  have hk : k + (test32rr rax rax).length + 2 + 3 + 3 + 2 + coldHalfLen =
      k + (test32rr rax rax).length + (jccRel8 .ns (Int8.ofInt ((8 : Nat) : Int))).length +
        (movsxd rdx rax).length + (alu64rr .add rdx rcx).length +
        (jmpRel8 (Int8.ofInt (coldHalfLen : Int))).length + (alu32ri32 .and rax 0x3FFFFFFF).length +
        (shift64imm .shl rax 3).length + (mov64mr rsp 16 rax).length + (mov64mr rsp 24 rdx).length +
        3 + 4 := by
    have h3 : (movsxd rdx rax).length = 3 := rfl
    have h4 : (alu64rr .add rdx rcx).length = 3 := rfl
    rw [hj1, hj2, h3, h4]; unfold coldHalfLen; omega
  have c11' : CodeBuf.SliceAt img (k + (test32rr rax rax).length + 2 + 3 + 3 + 2 + coldHalfLen)
      ((Trjitt.Emit.X64Encoder.jmpReg rdx).map byteToU8) := by rw [hk]; exact c11
  have hsz : k + (test32rr rax rax).length + 2 + 3 + 3 + 2 + coldHalfLen < img.size := by
    rw [hk]; exact Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right hjr) hend
  kruns ExecReach.of_steps (h.testJns8_neg z rax 8 (by decide) (by omega) c1 c2
    (by show ((g.rax).setWidth 32).msb = true; rw [hrax, e32]; exact hneg)) => s1 h1
  krun h1.movsxd z rdx rax c3 => s2 h2
  krun h2.addrr z rdx rcx c4 => s3 h3
  krun h3.jmp8 z coldHalfLen (by decide) (by exact hsz) c5 => s4 h4
  rw [hrax, e32, hrcx, he] at h4
  krun h4.jmpReg z rdx K rfl hK c11' => s5 h5
  refine ExecReach.refl (h5.cast rfl ?_ (fun _ hf => hf))
  rw [← hrax, ← hrcx]

/-- **Dispatch to the shared cold entry**: the pool byte offset and the slot are in the callee's
    header at `[rsp+16]` and `[rsp+24]`. -/
theorem dispatchCold_run (z : RunIn prof a img hi s0) (h : CS a lo hi c s0 k g F s)
    {coldMid : UInt32} {q : Nat} {e : BitVec 32}
    (hcode : ItemsAt img off k (dispatchItems coldMid)) (hK : off coldMid < img.size)
    (hrax : g.rax = e.setWidth 64) (hpos : ¬ e.msb = true)
    (hsp : g.rsp = a.stackBase.add q) (hlo : lo ≤ q) (ho : q + 32 ≤ hi)
    (hcl1 : Clear 8 (.stk (q + 16)) F) (hcl2 : Clear 8 (.stk (q + 24)) F) :
    ExecReach prof s (CS a lo hi c s0 (off coldMid)
      { g with rax := ((e &&& 0x3FFFFFFF#32).setWidth 64) <<< 3, rdx := a.codeBase.add (off coldMid) }
      (.w64 (.stk (q + 24)) g.rdx ::
        .w64 (.stk (q + 16)) (((e &&& 0x3FFFFFFF#32).setWidth 64) <<< 3) :: F)) := by
  have hz := z.hi
  have hj1 : (jccRel8 .ns (Int8.ofInt ((8 : Nat) : Int))).length = 2 := rfl
  have hj2 : (jmpRel8 (Int8.ofInt (coldHalfLen : Int))).length = 2 := rfl
  have h3 : (movsxd rdx rax).length = 3 := rfl
  have h4 : (alu64rr .add rdx rcx).length = 3 := rfl
  simp only [dispatchItems, ItemsAt] at hcode
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, -⟩ := hcode
  have h6 := c6.1
  have h6' : 0 < (alu32ri32 .and rax 0x3FFFFFFF).length := by decide
  rw [List.length_map] at h6
  have e32 : (e.setWidth 64).setWidth 32 = e := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth]
    have := e.isLt
    omega
  have hk : k + (test32rr rax rax).length + 2 + 8 =
      k + (test32rr rax rax).length + (jccRel8 .ns (Int8.ofInt ((8 : Nat) : Int))).length +
        (movsxd rdx rax).length + (alu64rr .add rdx rcx).length +
        (jmpRel8 (Int8.ofInt (coldHalfLen : Int))).length := by
    rw [hj1, hj2, h3, h4]
  have hsz : k + (test32rr rax rax).length + 2 + 8 < img.size := by
    rw [hk]; exact Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right h6') h6
  kruns ExecReach.of_steps (h.testJns8_pos z rax 8 (by decide) hsz c1 c2
    (by show ¬ ((g.rax).setWidth 32).msb = true; rw [hrax, e32]; exact hpos)) => s1 h1
  replace h1 := h1.cast hk rfl (fun _ hf => hf)
  krun h1.and32 z rax 0x3FFFFFFF c6 => s2 h2
  krun h2.shift64 z .shl rax 3 c7 => s3 h3'
  have em : ((g.rax.setWidth 32 &&& (0x3FFFFFFF : Int32).toBitVec).setWidth 64) =
      (e &&& 0x3FFFFFFF#32).setWidth 64 := by rw [hrax, e32]; rfl
  rw [em] at h3'
  krun h3'.store z rsp 16 rax (.stk (q + 16)) (show q + 16 + 8 ≤ _ by omega) ⟨by omega, by omega⟩
    hcl1 (ea_stk (d := 16) hsp (by decide +kernel) (by omega)) c8 => s4 h4'
  krun h4'.store z rsp 24 rdx (.stk (q + 24)) (show q + 24 + 8 ≤ _ by omega) ⟨by omega, by omega⟩
    (clear_ss hcl2 (by omega)) (ea_stk (d := 24) hsp (by decide +kernel) (by omega)) c9 => s5 h5
  krun h5.leaRip z rdx (Or.inl rfl) (off coldMid) hK c10 => s6 h6''
  krun h6''.jmpReg z rdx (off coldMid) rfl hK c11 => s7 h7
  exact ExecReach.refl h7

/-- The frame an indirect call builds before the lookup. It pushes its own return address, at `[q+104]`. -/
def indirectHead (step : Int32) : List Item :=
  [.ins (leaRipRel rcx (rsbAfterDisp step)), .ins (Trjitt.Emit.X64Encoder.push64 rcx),
   .ins (Trjitt.Emit.X64Encoder.push64 r11), .ins (Trjitt.Emit.X64Encoder.push64 r12),
   .ins (Trjitt.Emit.X64Encoder.push64 r13), .ins (Trjitt.Emit.X64Encoder.push64 r14),
   .ins (Trjitt.Emit.X64Encoder.push64 rbp), .ins (alu64ri32 .sub rsp (calleeHeaderBytes + 16)),
   .ins (mov64rm rcx rsp (112 + frameOffCtx)), .ins (mov64mr rsp frameOffCtx rcx),
   .ins (mov64rm rcx rsp (112 + frameOffEntryRsp)), .ins (mov64mr rsp frameOffEntryRsp rcx),
   .ins (alu64ri32 .add rax 1), .ins (mov64mr rsp frameOffCallDepth rax),
   .ins (mov64rm rcx rsp (112 + frameOffGuestR10))]

def indirectFrameItems (step : Int32) : List Item :=
  indirectHead step ++ (optIns (step == 0) (alu64ri32 .add rcx step) ++
    (.ins (mov64mr rsp frameOffGuestR10 rcx) :: optIns (step == 0) (alu64ri32 .add rbp step)))

/-- The exact natural value of `rsbAfterDisp step`. -/
def rsbAfterDispNat (step : Int32) : Nat :=
  if step == 0 then 159
  else if -128 ≤ step.toInt && step.toInt ≤ 127 then 167
  else 173

theorem rsbAfterDisp_sext (step : Int32) :
    (rsbAfterDisp step).toBitVec.signExtend 64 = BitVec.ofNat 64 (rsbAfterDispNat step) := by
  unfold rsbAfterDisp rsbAfterDispNat
  split
  · decide +kernel
  · split
    · decide +kernel
    · decide +kernel

theorem rsbAfterDisp_eq (step : Int32) (table coldMid : UInt32) :
    7 + rsbAfterDispNat step =
      itemsLen (indirectFrameItems step) + itemsLen (lookupItems table) + itemsLen (dispatchItems coldMid) := by
  have hlk : itemsLen (lookupItems table) = 59 := rfl
  have hdp : itemsLen (dispatchItems coldMid) = 41 := rfl
  have hhd : itemsLen (indirectHead step) = 61 := rfl
  have hadd : ∀ r : X64Reg, r = rcx ∨ r = rbp →
      (alu64ri32 .add r step).length = if -128 ≤ step.toInt && step.toInt ≤ 127 then 4 else 7 := by
    rintro r (rfl | rfl) <;>
      simp only [alu64ri32, fitsInt8, Bool.and_eq_true, decide_eq_true_eq] <;> split <;> rfl
  have hlen : itemsLen (indirectFrameItems step) = 61 + (itemsLen (optIns (step == 0) (alu64ri32 .add rcx step)) +
      (5 + itemsLen (optIns (step == 0) (alu64ri32 .add rbp step)))) := by
    unfold indirectFrameItems
    rw [itemsLen_append, itemsLen_append, itemsLen_cons, hhd]; rfl
  rw [hlen, hlk, hdp]
  unfold rsbAfterDispNat
  by_cases h0 : (step == 0) = true
  · simp only [h0, ↓reduceIte, optIns]; rfl
  · have o : ∀ bs, itemsLen (optIns (step == 0) bs) = bs.length := fun bs => by simp [optIns, h0, itemsLen, Item.len]
    rw [o, o, hadd rcx (.inl rfl), hadd rbp (.inr rfl)]
    simp only [h0, Bool.false_eq_true, ↓reduceIte]
    split <;> omega

/-- The callee's frame, its return address at `[q+104]` included. -/
def indirectFrame (a : X64Abi) (g : Gprs) (q kRet : Nat) (ctx depth r10 entry step : BitVec 64) : List Fact :=
  [.w64 (.stk (q + 8)) ctx, .w64 (.stk (q + 32)) (r10 + step), .w64 (.stk (q + 40)) (depth + 1#64),
   .w64 (.stk (q + 48)) entry, .w64 (.stk (q + 64)) g.rbp, .w64 (.stk (q + 72)) g.r14,
   .w64 (.stk (q + 80)) g.r13, .w64 (.stk (q + 88)) g.r12, .w64 (.stk (q + 96)) g.r11,
   .w64 (.stk (q + 104)) (a.codeBase.add kRet)]

theorem indirectFrame_run {q : Nat} (z : RunIn prof a img (q + 112) s0) {step : Int32}
    {ctx depth r10v entry : BitVec 64} (hlo : lo ≤ q)
    (h : CS a lo (q + 112) c s0 k g (callerHeader (q + 112) ctx depth r10v entry) s)
    (hcode : ItemsAt img off k (indirectFrameItems step))
    (hrax : g.rax = depth) (hsp : g.rsp = a.stackBase.add (q + 112)) :
    ExecReach prof s (CS a lo (q + 112) c s0 (k + itemsLen (indirectFrameItems step))
      { g with
        rax := depth + 1#64, rcx := r10v + step.toBitVec.signExtend 64
        rbp := g.rbp + step.toBitVec.signExtend 64, rsp := a.stackBase.add q }
      (indirectFrame a g q (k + 7 + rsbAfterDispNat step) ctx depth r10v entry (step.toBitVec.signExtend 64))) := by
  have hz := z.hi
  obtain ⟨hhead, htail⟩ := itemsAt_append.mp hcode
  obtain ⟨hstep1, d17, hstep2⟩ := itemsAt_append.mp htail
  simp only [indirectHead, ItemsAt] at hhead
  obtain ⟨t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, -⟩ := hhead
  have hlea : a.codeBase.add (k + 7) + (rsbAfterDisp step).toBitVec.signExtend 64 =
      a.codeBase.add (k + 7 + rsbAfterDispNat step) := by
    rw [rsbAfterDisp_sext]; exact addr_add_add _ _ _
  have hleaLen : (leaRipRel rcx (rsbAfterDisp step)).length = 7 := rfl
  rw [hleaLen] at t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16
  unfold callerHeader at h
  krun h.leaRipDisp z rcx (Or.inr rfl) (rsbAfterDisp step) (k + 7 + rsbAfterDispNat step) hlea t2 => s4 h4
  krun h4.push z rcx (q + 104) hsp (by omega) (by omega) (by kclear) t3 => s5 h5
  krun h5.push z r11 (q + 96) rfl (by omega) (by omega) (by kclear) t4 => s6 h6
  krun h6.push z r12 (q + 88) rfl (by omega) (by omega) (by kclear) t5 => s7 h7
  krun h7.push z r13 (q + 80) rfl (by omega) (by omega) (by kclear) t6 => s8 h8
  krun h8.push z r14 (q + 72) rfl (by omega) (by omega) (by kclear) t7 => s9 h9
  krun h9.push z rbp (q + 64) rfl (by omega) (by omega) (by kclear) t8 => s10 h10
  krun h10.subri z rsp (calleeHeaderBytes + 16) t9 => s11 h11
  have e64 : (calleeHeaderBytes + 16 : Int32).toBitVec.signExtend 64 = BitVec.ofNat 64 64 := by decide +kernel
  have esp : a.stackBase.add (q + 64) - (calleeHeaderBytes + 16 : Int32).toBitVec.signExtend 64 =
      a.stackBase.add q := by
    rw [e64, addr_add_sub _ _ _ (by omega)]
    exact congrArg _ (by omega)
  rw [esp] at h11
  krun h11.load z rcx rsp (112 + frameOffCtx) (.stk (q + 112 + 8)) ctx (by kmem) (eas 120) t10 => s12 h12
  krun h12.store z rsp frameOffCtx rcx (.stk (q + 8)) (show q + 8 + 8 ≤ _ by omega)
    ⟨by omega, by omega⟩ (by kclear) (eas 8) t11 => s13 h13
  krun h13.load z rcx rsp (112 + frameOffEntryRsp) (.stk (q + 112 + 48)) entry (by kmem) (eas 160) t12 => s14 h14
  krun h14.store z rsp frameOffEntryRsp rcx (.stk (q + 48)) (show q + 48 + 8 ≤ _ by omega)
    ⟨by omega, by omega⟩ (by kclear) (eas 48) t13 => s15 h15
  krun h15.addri z rax 1 t14 => s16 h16
  krun h16.store z rsp frameOffCallDepth rax (.stk (q + 40)) (show q + 40 + 8 ≤ _ by omega)
    ⟨by omega, by omega⟩ (by kclear) (eas 40) t15 => s17 h17
  krun h17.load z rcx rsp (112 + frameOffGuestR10) (.stk (q + 112 + 32)) r10v (by kmem) (eas 144) t16 => s18 h18
  replace h18 := h18.cast (k' := k + itemsLen (indirectHead step))
    (by unfold indirectHead; klen) rfl (fun _ hf => hf)
  kruns h18.optAdd z _ rcx step (optStep_zero step) hstep1 => s19 h19
  krun h19.store z rsp frameOffGuestR10 rcx (.stk (q + 32)) (show q + 32 + 8 ≤ _ by omega)
    ⟨by omega, by omega⟩ (by kclear) (eas 32) d17 => s20 h20
  kruns h20.optAdd z _ rbp step (optStep_zero step) hstep2 => s21 h21
  have e1 : (1 : Int32).toBitVec.signExtend 64 = 1#64 := by decide +kernel
  rw [e1, hrax] at h21
  refine ExecReach.refl (h21.cast (by unfold indirectFrameItems; klen) rfl ?_)
  intro f hf
  simp only [indirectFrame, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> kmem

/-! ## `callReg`: checks -/

/-- `rdx := guest register`. -/
def loadGuest (reg : Sbpf.Reg) : List Byte :=
  if reg.toNat < 10 then mov64rr rdx (hostRegOf reg) else mov64rm rdx rsp 32

/-- A check of the target: past `ok` the run goes on, else the return address into the call site comes off
    and the program ends. The pad is 14 bytes long. -/
def targetCheck (bs : List Byte) (ok : X64Cond) (epi : UInt32) : List Item :=
  [.ins bs, .ins (jccRel8 ok (Int8.ofInt ((14 : Nat) : Int))), .ins (alu64ri32 .add rsp 8),
   .ins (mov32ri rax ExitCode.invalidCallTarget.toUInt32), .rel [0xE9#8] epi]

theorem targetCheck_run (z : RunIn prof a img hi s0) (h : CS a lo hi c s0 k g F s) {g' : Gprs}
    (bs : List Byte) (ok : X64Cond) {epi : UInt32} (x y : Bool) (hcc : ccTracked ok = true)
    (hst : CodeBuf.SliceAt img k (bs.map byteToU8) → ∀ mem vec cf zf,
      Is s0.cpu.pkru s0.cpu.rflags.df s ⟨a.codeBase.add k, g, mem, vec, cf, zf⟩ →
      ExecSteps prof 1 s (fun s' => Is s0.cpu.pkru s0.cpu.rflags.df s'
        ⟨a.codeBase.add (k + bs.length), g', mem, vec, x, y⟩))
    (hcode : ItemsAt img off k (targetCheck bs ok epi)) (hend : k + itemsLen (targetCheck bs ok epi) < img.size)
    (hepi : off epi < img.size) :
    ExecReach prof s (if ccVal ok x y = true then CS a lo hi c s0 (k + itemsLen (targetCheck bs ok epi)) g' F
      else CS a lo hi c s0 (off epi) { g' with
        rax := ExitCode.invalidCallTarget.toUInt32.toBitVec.setWidth 64
        rsp := g'.rsp + (8 : Int32).toBitVec.signExtend 64 } F) := by
  have hl : k + itemsLen (targetCheck bs ok epi) = k + bs.length + 2 + 14 := by
    have h1 : (jccRel8 ok (Int8.ofInt ((14 : Nat) : Int))).length = 2 := rfl
    have h2 : (alu64ri32 .add rsp 8).length = 4 := by decide
    have h3 : (mov32ri rax ExitCode.invalidCallTarget.toUInt32).length = 5 := rfl
    simp only [targetCheck, itemsLen, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Item.len, h1, h2, h3,
      List.length_cons, List.length_nil]
    omega
  simp only [targetCheck, ItemsAt] at hcode
  obtain ⟨c1, c2, c3, c4, c5, -⟩ := hcode
  have hsub := h.aluJcc8 z bs ok 14 x y hcc (by decide) (by rw [← hl]; exact hend) (hst c1) c2
  refine ExecReach.trans (ExecReach.of_steps hsub) fun s1 h1 => ?_
  by_cases hv : ccVal ok x y = true
  · rw [ite_eq_left hv] at h1 ⊢
    exact ExecReach.refl (h1.cast hl.symm rfl (fun _ hf => hf))
  · rw [ite_eq_right hv] at h1 ⊢
    krun h1.addri z rsp 8 c3 => s2 h2
    krun h2.mov32ri z rax _ c4 => s3 h3
    krun h3.jmp z (off epi) hepi c5 => s4 h4
    exact ExecReach.refl h4

/-- Call depth, lower bound and upper bound of an indirect call. The target is in `rdx`. -/
def wideChecks (maxD : Int32) (text nslots : UInt64) (depthFault epi : UInt32) : List Item :=
  thunkGuard maxD depthFault ++ (.ins (immInsn rax text) :: (targetCheck (alu64rr .sub rdx rax) .ae epi ++
    (.ins (shift64imm .shr rdx 3) :: .ins (immInsn rax nslots) :: targetCheck (alu64rr .cmp rdx rax) .b epi)))

/-- **The checks**, behind the `call` of the site: to the pad for the depth, to the epilogue with the exit code
    `invalidCallTarget`, or on with the target's slot in `rdx`. -/
theorem wideChecks_run {q : Nat} (z : RunIn prof a img hi s0) (h : CS a lo hi c s0 k g F s)
    {maxD : Int32} {text nslots v : UInt64} {depthFault epi : UInt32} {d : BitVec 64}
    (hsp : g.rsp = a.stackBase.add (q + 104)) (hrdx : g.rdx = v.toBitVec) (hd : Fact.w64 (.stk (q + 112 + 40)) d ∈ F)
    (hdf : off depthFault < img.size) (hepi : off epi < img.size)
    (hend : k + itemsLen (wideChecks maxD text nslots depthFault epi) < img.size)
    (hcode : ItemsAt img off k (wideChecks maxD text nslots depthFault epi)) :
    ExecReach prof s (if (maxD.toBitVec.signExtend 64).toNat ≤ d.toNat then CS a lo hi c s0 (off depthFault) { g with rax := d } F
      else if v < text ∨ nslots.toNat ≤ (v - text).toNat / 8 then fun s' => ∃ y, CS a lo hi c s0 (off epi)
        { g with
          rax := ExitCode.invalidCallTarget.toUInt32.toBitVec.setWidth 64, rdx := y
          rsp := a.stackBase.add (q + 112) } F s'
      else CS a lo hi c s0 (k + itemsLen (wideChecks maxD text nslots depthFault epi))
        { g with rax := nslots.toBitVec, rdx := BitVec.ofNat 64 ((v - text).toNat / 8) } F) := by
  have hl : k + itemsLen (wideChecks maxD text nslots depthFault epi) =
      k + itemsLen (thunkGuard maxD depthFault) + (immInsn rax text).length + itemsLen (targetCheck (alu64rr .sub rdx rax) .ae epi) +
        (shift64imm .shr rdx 3).length + (immInsn rax nslots).length + itemsLen (targetCheck (alu64rr .cmp rdx rax) .b epi) := by
    unfold wideChecks
    simp only [itemsLen_append, itemsLen_cons, Item.len]; omega
  rw [hl] at hend
  obtain ⟨cg, cb⟩ := itemsAt_append.mp hcode
  simp only [thunkGuard, ItemsAt] at cg
  obtain ⟨g1, g2, g3, -⟩ := cg
  obtain ⟨b1, cb⟩ := cb
  obtain ⟨b2, cb⟩ := itemsAt_append.mp cb
  obtain ⟨b3, b4, b5⟩ := cb
  have esp : a.stackBase.add (q + 104) + (8 : Int32).toBitVec.signExtend 64 = a.stackBase.add (q + 112) := by
    rw [show (8 : Int32).toBitVec.signExtend 64 = BitVec.ofNat 64 8 by decide +kernel]; exact addr_add_add _ _ _
  krun h.load z rax rsp 48 (.stk (q + 112 + 40)) d hd (ea_stk (d := 48) hsp (by decide +kernel) (by omega)) g1 => s1 h1
  by_cases hdep : (maxD.toBitVec.signExtend 64).toNat ≤ d.toNat
  · rw [ite_eq_left hdep]
    exact ExecReach.of_steps (h1.cmpJae_t z rax maxD (off depthFault) hdf g2 g3 hdep)
  rw [ite_eq_right hdep]
  kruns ExecReach.of_steps (h1.cmpJae_f z rax maxD (off depthFault) hdf g2 g3 (Nat.not_le.mp hdep)) => s2 h2
  replace h2 := h2.cast (k' := k + itemsLen (thunkGuard maxD depthFault)) (by unfold thunkGuard; klen) rfl (fun _ hf => hf)
  krun h2.imm64 z rax text b1 => s3 h3
  rw [hrdx, hsp] at h3
  refine ExecReach.trans (targetCheck_run z h3 (g' := { g with
      rax := text.toBitVec, rdx := v.toBitVec - text.toBitVec, rsp := a.stackBase.add (q + 104) }) (alu64rr .sub rdx rax) .ae
    (decide (v.toBitVec.toNat < text.toBitVec.toNat)) (v.toBitVec == text.toBitVec) rfl
    (fun hc _ _ _ _ is => K.sub64rr is rdx rax _ (h3.code z hc) rfl) b2 (by omega) hepi) fun s4 h4 => ?_
  by_cases hlt : v < text
  · rw [ite_eq_right (by
      show ¬ (!decide (v.toBitVec.toNat < text.toBitVec.toNat)) = true
      rw [decide_eq_true (show v.toBitVec.toNat < text.toBitVec.toNat from hlt)]; decide)] at h4
    rw [ite_eq_left (Or.inl hlt)]
    dsimp only at h4
    rw [esp] at h4
    exact ExecReach.refl ⟨_, h4⟩
  rw [ite_eq_left (by
    show (!decide (v.toBitVec.toNat < text.toBitVec.toNat)) = true
    rw [decide_eq_false (show ¬ v.toBitVec.toNat < text.toBitVec.toNat from hlt)]; rfl)] at h4
  krun h4.shift64 z .shr rdx 3 b3 => s5 h5
  have e3 : evalX64Shift .shr (v.toBitVec - text.toBitVec) ((3 : UInt8).toNat % 64) = BitVec.ofNat 64 ((v - text).toNat / 8) := by
    show (v.toBitVec - text.toBitVec) >>> 3 = _
    apply BitVec.eq_of_toNat_eq
    have e : (v - text).toNat = (v.toBitVec - text.toBitVec).toNat := rfl
    have := (v.toBitVec - text.toBitVec).isLt
    rw [e, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [e3] at h5
  krun h5.imm64 z rax nslots b4 => s6 h6
  have ht : (BitVec.ofNat 64 ((v - text).toNat / 8)).toNat = (v - text).toNat / 8 := by
    have : (v - text).toNat < 2 ^ 64 := (v - text).toBitVec.isLt
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hn : nslots.toNat = nslots.toBitVec.toNat := rfl
  refine ExecReach.trans (targetCheck_run z h6 (g' := { g with
      rax := nslots.toBitVec, rdx := BitVec.ofNat 64 ((v - text).toNat / 8), rsp := a.stackBase.add (q + 104) })
    (alu64rr .cmp rdx rax) .b
    (decide ((BitVec.ofNat 64 ((v - text).toNat / 8)).toNat < nslots.toBitVec.toNat)) (BitVec.ofNat 64 ((v - text).toNat / 8) == nslots.toBitVec) rfl
    (fun hc _ _ _ _ is => K.cmp64rr is rdx rax _ (h6.code z hc) rfl) b5 (by exact hend) hepi) fun s7 h7 => ?_
  by_cases hge : nslots.toNat ≤ (v - text).toNat / 8
  · rw [ite_eq_right (by
      show ¬ decide ((BitVec.ofNat 64 ((v - text).toNat / 8)).toNat < nslots.toBitVec.toNat) = true
      rw [ht, ← hn, decide_eq_false (Nat.not_lt.mpr hge)]; decide)] at h7
    rw [ite_eq_left (Or.inr hge)]
    dsimp only at h7
    rw [esp] at h7
    exact ExecReach.refl ⟨_, h7⟩
  · rw [ite_eq_left (by
      show decide ((BitVec.ofNat 64 ((v - text).toNat / 8)).toNat < nslots.toBitVec.toNat) = true
      rw [ht, ← hn]; exact decide_eq_true (Nat.not_le.mp hge))] at h7
    rw [ite_eq_right (fun hh => hh.elim hlt hge)]
    refine ExecReach.refl (h7.cast hl.symm ?_ (fun _ hf => hf))
    rw [← hsp]

/-- Normalize the target using unsigned subtraction, then check depth and range. -/
def compactChecks (maxD : Int32) (text nslots : UInt64) (depthFault epi : UInt32) : List Item :=
  [.ins (immInsn rax text), .ins (alu64rr .sub rdx rax), .ins (shift64imm .shr rdx 3)] ++
  (thunkGuard maxD depthFault ++ targetCheck (alu64ri32 .cmp rdx (Int32.ofUInt32 nslots.toUInt32)) .b epi)

def callxChecks (maxD : Int32) (text nslots : UInt64) (depthFault epi : UInt32) : List Item :=
  if compactCallx text nslots then compactChecks maxD text nslots depthFault epi
  else wideChecks maxD text nslots depthFault epi ++ [.ins (mov64rm rax rsp 48)]

/-- An address below a nonwrapping text segment wraps above the slot limit. -/
theorem callx_range (v text nslots : UInt64) (h : text.toNat + 8 * nslots.toNat ≤ 2^64) :
    ((BitVec.ofNat 64 ((v - text).toNat / 8)).toNat < nslots.toBitVec.toNat) ↔
      ¬ (v < text ∨ nslots.toNat ≤ (v - text).toNat / 8) := by
  have hlt : (v - text).toNat < 2 ^ 64 := (v - text).toBitVec.isLt
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  change (v - text).toNat / 8 < nslots.toNat ↔ ¬ _
  have hu : v < text → nslots.toNat ≤ (v - text).toNat / 8 := by
    intro hv
    have hsmall : v.toNat < text.toNat := hv
    rw [UInt64.toNat_sub, Nat.mod_eq_of_lt (by omega)]
    omega
  exact ⟨fun hl hb => Nat.not_le.mpr hl (hb.elim hu id), fun hn => Nat.lt_of_not_le (fun he => hn (.inr he))⟩

/-- **The checks**, behind the `call` of the site: to the pad for the depth, to the epilogue with the exit code
    `invalidCallTarget`, or on with the target's slot in `rdx`. -/
theorem callxChecks_run {q : Nat} (z : RunIn prof a img hi s0) (h : CS a lo hi c s0 k g F s)
    {maxD : Int32} {text nslots v : UInt64} {depthFault epi : UInt32} {d : BitVec 64}
    (hsp : g.rsp = a.stackBase.add (q + 104)) (hrdx : g.rdx = v.toBitVec) (hd : Fact.w64 (.stk (q + 112 + 40)) d ∈ F)
    (hdf : off depthFault < img.size) (hepi : off epi < img.size)
    (hend : k + itemsLen (callxChecks maxD text nslots depthFault epi) < img.size)
    (hcode : ItemsAt img off k (callxChecks maxD text nslots depthFault epi)) :
    ExecReach prof s (if (maxD.toBitVec.signExtend 64).toNat ≤ d.toNat then
        fun s' => ∃ y, CS a lo hi c s0 (off depthFault) { g with rax := d, rdx := y } F s'
      else if v < text ∨ nslots.toNat ≤ (v - text).toNat / 8 then fun s' => ∃ y, CS a lo hi c s0 (off epi)
        { g with
          rax := ExitCode.invalidCallTarget.toUInt32.toBitVec.setWidth 64, rdx := y
          rsp := a.stackBase.add (q + 112) } F s'
      else CS a lo hi c s0 (k + itemsLen (callxChecks maxD text nslots depthFault epi))
        { g with rax := d, rdx := BitVec.ofNat 64 ((v - text).toNat / 8) } F) := by
  unfold callxChecks at hcode hend ⊢
  by_cases hfast : compactCallx text nslots = true
  case neg =>
    rw [ite_eq_right hfast] at hcode hend ⊢
    obtain ⟨cw, cl, -⟩ := itemsAt_append.mp hcode
    rw [itemsLen_append] at hend
    refine ExecReach.trans (wideChecks_run (q := q) (v := v) z h hsp hrdx hd hdf hepi (by omega) cw) fun t ht => ?_
    split at ht
    · rename_i hdep; rw [ite_eq_left hdep]; exact ExecReach.refl ⟨_, ht⟩
    · rename_i hdep; rw [ite_eq_right hdep]
      split at ht
      · rename_i hbad; rw [ite_eq_left hbad]; exact ExecReach.refl ht
      · rename_i hgood; rw [ite_eq_right hgood]
        krun ht.load z rax rsp 48 (.stk (q + 112 + 40)) d hd (ea_stk (d := 48) hsp (by decide +kernel) (by omega)) cl => t' ht'
        exact ExecReach.refl (ht'.cast (by simp [itemsLen, Item.len, Nat.add_assoc]) rfl (fun _ hf => hf))
  rw [ite_eq_left hfast] at hcode hend ⊢
  obtain ⟨hr, hi32⟩ := Bool.and_eq_true_iff.mp hfast
  have himm := beq_iff_eq.mp hi32
  unfold compactChecks at hcode hend ⊢
  obtain ⟨⟨c1, c2, c3, -⟩, rest⟩ := itemsAt_append.mp hcode
  obtain ⟨cg, ct⟩ := itemsAt_append.mp rest
  obtain ⟨g1, g2, g3, -⟩ := cg
  krun h.imm64 z rax text c1 => s1 h1
  have sub := h1.reg (k' := k + (immInsn rax text).length + 3)
    (g' := { g with rax := text.toBitVec, rdx := g.rdx - text.toBitVec }) fun _ _ _ _ is =>
    (K.sub64rr is rdx rax _ (h1.code z c2) rfl).mono fun _ h' => ⟨_, _, _, h'⟩
  krun sub => s2 h2
  rw [hrdx] at h2
  krun h2.shift64 z .shr rdx 3 c3 => s3 h3
  have e3 : evalX64Shift .shr (v.toBitVec - text.toBitVec) ((3 : UInt8).toNat % 64) = BitVec.ofNat 64 ((v - text).toNat / 8) := by
    show (v.toBitVec - text.toBitVec) >>> 3 = _
    apply BitVec.eq_of_toNat_eq
    have e : (v - text).toNat = (v.toBitVec - text.toBitVec).toNat := rfl
    have := (v.toBitVec - text.toBitVec).isLt
    rw [e, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  let slot := BitVec.ofNat 64 ((v - text).toNat / 8)
  let pre := [Item.ins (immInsn rax text), .ins (alu64rr .sub rdx rax), .ins (shift64imm .shr rdx 3)]
  replace h3 := h3.cast (k' := k + itemsLen pre) (g' := { g with rax := text.toBitVec, rdx := slot })
    (by unfold pre; have hlen : (alu64rr .sub rdx rax).length = 3 := rfl; klen) (by change ({ g with rax := text.toBitVec, rdx := evalX64Shift .shr (v.toBitVec - text.toBitVec) ((3 : UInt8).toNat % 64) } : Gprs) = _; rw [e3]) (fun _ hf => hf)
  krun h3.load z rax rsp 48 (.stk (q + 112 + 40)) d hd (ea_stk (d := 48) hsp (by decide +kernel) (by omega)) g1 => s4 h4
  by_cases hdep : (maxD.toBitVec.signExtend 64).toNat ≤ d.toNat
  · rw [ite_eq_left hdep]
    exact ExecReach.of_steps ((h4.cmpJae_t z rax maxD (off depthFault) hdf g2 g3 hdep).mono fun _ h' => ⟨_, h'⟩)
  rw [ite_eq_right hdep]
  kruns ExecReach.of_steps (h4.cmpJae_f z rax maxD (off depthFault) hdf g2 g3 (Nat.not_le.mp hdep)) => s5 h5
  replace h5 := h5.cast (k' := k + itemsLen pre + itemsLen (thunkGuard maxD depthFault))
    (by unfold thunkGuard; klen) rfl (fun _ hf => hf)
  rw [itemsLen_append, itemsLen_append, ← Nat.add_assoc, ← Nat.add_assoc] at hend ⊢
  refine ExecReach.trans (targetCheck_run z h5 (g' := { g with rax := d, rdx := slot })
    (alu64ri32 .cmp rdx (Int32.ofUInt32 nslots.toUInt32)) .b
    (decide (slot.toNat < nslots.toBitVec.toNat)) (slot == nslots.toBitVec) rfl
    (fun hc _ _ _ _ is => by
      have step := K.cmp64ri is rdx (Int32.ofUInt32 nslots.toUInt32) _ (h5.code z hc) rfl
      rw [himm] at step
      exact step) ct hend hepi) fun s6 h6 => ?_
  simp only [ccVal, decide_eq_true_eq, slot, callx_range v text nslots (of_decide_eq_true hr)] at h6
  split
  · rename_i hbad
    rw [ite_eq_right (fun hno => hno hbad)] at h6
    have esp : g.rsp + (8 : Int32).toBitVec.signExtend 64 = a.stackBase.add (q + 112) := by
      rw [hsp, show (8 : Int32).toBitVec.signExtend 64 = BitVec.ofNat 64 8 by decide +kernel]; exact addr_add_add _ _ _
    rw [esp] at h6
    exact ExecReach.refl ⟨_, h6⟩
  · rename_i hgood; rw [ite_eq_left hgood] at h6; exact ExecReach.refl h6

/-! ## The site and the stub of an indirect call -/

/-- The site of an indirect call: target address, slot for the fault path, refund, `call`. -/
def callxSite (reg : Sbpf.Reg) (pc32 : UInt32) (refund : Int) (stub : UInt32) : List Item :=
  [.ins (loadGuest reg), .ins (mov32ri rcx pc32)] ++
    (optIns (refund == 0) (alu64ri32 .add x64Cu (Int32.ofInt refund)) ++ [.rel [0xE8#8] stub])

/-- What all indirect calls of an image share: `emitX64CallxStub`. -/
def callxStub (step maxD : Int32) (text nslots : UInt64) (depthFault table coldMid epi : UInt32) : List Item :=
  callxChecks maxD text nslots depthFault epi ++
    (calleeItems 5 step ++ (lookupItems table ++ dispatchItems coldMid))

/-- From the site to the shared stub, with the return address on the stack. -/
theorem callxSite_run {q : Nat} (z : RunIn prof a img (q + 112) s0) (h : CS a lo (q + 112) c s0 k g F s)
    {reg : Sbpf.Reg} {pc32 stub : UInt32} {refund : Int} {v r10v : UInt64} (hlo : lo ≤ q + 104)
    (hsp : g.rsp = a.stackBase.add (q + 112)) (h10 : Fact.w64 (.stk (q + 112 + 32)) r10v.toBitVec ∈ F)
    (hv : if reg.toNat < 10 then g.get (hostRegOf reg) = v.toBitVec else v = r10v)
    (hcl : Clear 8 (.stk (q + 104)) F) (hstub : off stub < img.size)
    (hcode : ItemsAt img off k (callxSite reg pc32 refund stub)) :
    ExecReach prof s (CS a lo (q + 112) c s0 (off stub)
      { g with
        rdx := v.toBitVec, rcx := pc32.toBitVec.setWidth 64
        r15 := g.r15 + (Int32.ofInt refund).toBitVec.signExtend 64, rsp := a.stackBase.add (q + 104) }
      (.w64 (.stk (q + 104)) (a.codeBase.add (k + itemsLen (callxSite reg pc32 refund stub))) :: F)) := by
  obtain ⟨chead, ctail⟩ := itemsAt_append.mp hcode
  obtain ⟨copt, ccall, -⟩ := itemsAt_append.mp ctail
  simp only [ItemsAt] at chead
  obtain ⟨c1, c2, -⟩ := chead
  have hload : ExecReach prof s (CS a lo (q + 112) c s0 (k + (loadGuest reg).length) { g with rdx := v.toBitVec } F) := by
    unfold loadGuest at c1 ⊢
    by_cases hr : reg.toNat < 10
    · rw [ite_eq_left hr] at c1 ⊢ hv
      krun h.mov64rr z rdx (hostRegOf reg) c1 => s1 h1
      rw [hv] at h1
      exact ExecReach.refl h1
    · rw [ite_eq_right hr] at c1 ⊢ hv
      subst hv
      exact ExecReach.of_steps (h.load z rdx rsp 32 (.stk (q + 112 + 32)) _ h10
        (ea_stk (d := 32) hsp (by decide +kernel) (by omega)) c1)
  refine ExecReach.trans hload fun s1 h1 => ?_
  krun h1.mov32ri z rcx pc32 c2 => s2 h2
  replace h2 := h2.cast (k' := k + itemsLen [Item.ins (loadGuest reg), .ins (mov32ri rcx pc32)]) (by klen) rfl (fun _ hf => hf)
  kruns h2.optAdd z _ x64Cu _ (optRefund_zero refund) copt => s3 h3
  krun h3.call z (off stub) (q + 104) hsp hlo (by omega) hcl hstub ccall => s4 h4
  refine ExecReach.refl (h4.cast rfl rfl ?_)
  have hk : k + itemsLen [Item.ins (loadGuest reg), .ins (mov32ri rcx pc32)] +
      itemsLen (optIns (refund == 0) (alu64ri32 .add x64Cu (Int32.ofInt refund))) + 5 =
      k + itemsLen (callxSite reg pc32 refund stub) := by unfold callxSite; klen
  rw [hk]
  exact fun _ hf => hf

/-- The two ways of listing a callee's frame agree. -/
theorem indirectFrame_sub {q kR : Nat} {ctx depth r10 entry step : BitVec 64} :
    ∀ f ∈ indirectFrame a g q kR ctx depth r10 entry step, f ∈ directFrame 5 a g q kR ctx depth r10 entry step := by
  intro f hf
  have hs : ∀ (i : Nat) (r : X64Reg) (d : Nat), ([r11, r12, r13, r14, rbp] : List X64Reg)[i]? = some r → 104 - 8 * (i + 1) = d → i < 5 →
      Fact.w64 (.stk (q + d)) (g.get r) ∈ directFrame 5 a g q kR ctx depth r10 entry step := fun i r d hi hd h5 => by
    have := savedFacts_mem g.get (heldRegs 5) (q + 104) i r hi
    rw [show q + 104 - 8 * (i + 1) = q + d by omega] at this
    exact List.mem_append_right _ this
  have hh : ∀ f ∈ directHead a q kR ctx depth r10 entry step, f ∈ directFrame 5 a g q kR ctx depth r10 entry step :=
    fun f h => List.mem_append_left _ h
  unfold directHead at hh
  simp only [indirectFrame, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hh _ (by kmem)
  · exact hh _ (by kmem)
  · exact hh _ (by kmem)
  · exact hh _ (by kmem)
  · exact hs 4 rbp 64 rfl rfl (by decide)
  · exact hs 3 r14 72 rfl rfl (by decide)
  · exact hs 2 r13 80 rfl rfl (by decide)
  · exact hs 1 r12 88 rfl rfl (by decide)
  · exact hs 0 r11 96 rfl rfl (by decide)
  · exact hh _ (by kmem)

end

#trjitt_verify_axioms lookup_run
#trjitt_verify_axioms dispatchHot_run
#trjitt_verify_axioms dispatchCold_run
#trjitt_verify_axioms indirectFrame_run
#trjitt_verify_axioms targetCheck_run
#trjitt_verify_axioms callx_range
#trjitt_verify_axioms callxChecks_run
#trjitt_verify_axioms callxSite_run

end Trjitt.Backend.X64OpSimCall
