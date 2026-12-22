import Trjitt.Backend.X64CallDirect

/-!
# The pieces of an indirect call

Checks, callee frame, pc-table lookup and dispatch of `emitX64Op`'s `callReg` arm.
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
open Trjitt.Backend.Arm64OpSim (cu_refund_step)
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
    (mov64mr rsp 8 rax).length + (mov64mr rsp 16 rdx).length + 7

/-- The dispatch on the table entry in `eax`: a negative entry is a leader's displacement from
    the table; any other is a word offset for the shared cold entry, which gets it and the slot
    in the callee header. -/
def dispatchItems (coldMid : UInt32) : List Item :=
  [.ins (test32rr rax rax), .ins (jccRel8 .ns (Int8.ofInt ((8 : Nat) : Int))),
   .ins (movsxd rdx rax), .ins (alu64rr .add rdx rcx),
   .ins (jmpRel8 (Int8.ofInt (coldHalfLen : Int))), .ins (alu32ri32 .and rax 0x3FFFFFFF),
   .ins (shift64imm .shl rax 3), .ins (mov64mr rsp 8 rax), .ins (mov64mr rsp 16 rdx),
   .rel [0x48#8, 0x8D#8, 0x15#8] coldMid, .ins (Trjitt.Emit.X64Encoder.callReg rdx)]

theorem dispatchItems_len (coldMid : UInt32) :
    itemsLen (dispatchItems coldMid) = (test32rr rax rax).length + 2 + 8 + coldHalfLen +
      (Trjitt.Emit.X64Encoder.callReg rdx).length := by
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
    {coldMid : UInt32} {T K q : Nat} {e : BitVec 32}
    (hcode : ItemsAt img off k (dispatchItems coldMid)) (hK : K < img.size)
    (hrax : g.rax = e.setWidth 64) (hrcx : g.rcx = a.codeBase.add T)
    (hneg : e.msb = true) (he : e.signExtend 64 + a.codeBase.add T = a.codeBase.add K)
    (hsp : g.rsp = a.stackBase.add (q + 8)) (hlo : lo ≤ q) (ho : q + 8 ≤ hi)
    (hcl : Clear 8 (.stk q) F) :
    ExecReach prof s (CS a lo hi c s0 K
      { g with rdx := a.codeBase.add K, rsp := a.stackBase.add q }
      (.w64 (.stk q) (a.codeBase.add (k + itemsLen (dispatchItems coldMid))) :: F)) := by
  have hlen := dispatchItems_len coldMid
  have hj1 : (jccRel8 .ns (Int8.ofInt ((8 : Nat) : Int))).length = 2 := rfl
  have hj2 : (jmpRel8 (Int8.ofInt (coldHalfLen : Int))).length = 2 := rfl
  simp only [dispatchItems, ItemsAt] at hcode
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, -⟩ := hcode
  have hend := c11.1
  have hcr : 0 < (Trjitt.Emit.X64Encoder.callReg rdx).length := by decide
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
        (shift64imm .shl rax 3).length + (mov64mr rsp 8 rax).length + (mov64mr rsp 16 rdx).length +
        3 + 4 := by
    have h3 : (movsxd rdx rax).length = 3 := rfl
    have h4 : (alu64rr .add rdx rcx).length = 3 := rfl
    rw [hj1, hj2, h3, h4]; unfold coldHalfLen; omega
  have hk' : k + (test32rr rax rax).length + 2 + 3 + 3 + 2 + coldHalfLen +
      (Trjitt.Emit.X64Encoder.callReg rdx).length = k + itemsLen (dispatchItems coldMid) := by
    rw [hlen]; omega
  have c11' : CodeBuf.SliceAt img (k + (test32rr rax rax).length + 2 + 3 + 3 + 2 + coldHalfLen)
      ((Trjitt.Emit.X64Encoder.callReg rdx).map byteToU8) := by rw [hk]; exact c11
  have hsz : k + (test32rr rax rax).length + 2 + 3 + 3 + 2 + coldHalfLen < img.size := by
    rw [hk]; exact Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right hcr) hend
  kruns ExecReach.of_steps (h.testJns8_neg z rax 8 (by decide) (by omega) c1 c2
    (by show ((g.rax).setWidth 32).msb = true; rw [hrax, e32]; exact hneg)) => s1 h1
  krun h1.movsxd z rdx rax c3 => s2 h2
  krun h2.addrr z rdx rcx c4 => s3 h3
  krun h3.jmp8 z coldHalfLen (by decide) (by exact hsz) c5 => s4 h4
  rw [hrax, e32, hrcx, he] at h4
  krun h4.callReg z rdx K q rfl hsp hlo ho hcl hK c11' => s5 h5
  refine ExecReach.refl (h5.cast rfl ?_ ?_)
  · rw [← hrax, ← hrcx]
  · intro f hf
    rw [← hk'] at hf
    exact hf

/-- **Dispatch to the shared cold entry**: the pool byte offset and the slot are in the callee's
    header at `[rsp+16]` and `[rsp+24]`. -/
theorem dispatchCold_run (z : RunIn prof a img hi s0) (h : CS a lo hi c s0 k g F s)
    {coldMid : UInt32} {q : Nat} {e : BitVec 32}
    (hcode : ItemsAt img off k (dispatchItems coldMid)) (hK : off coldMid < img.size)
    (hrax : g.rax = e.setWidth 64) (hpos : ¬ e.msb = true)
    (hsp : g.rsp = a.stackBase.add (q + 8)) (hlo : lo ≤ q) (ho : q + 32 ≤ hi)
    (hcl : Clear 8 (.stk q) F) (hcl1 : Clear 8 (.stk (q + 16)) F) (hcl2 : Clear 8 (.stk (q + 24)) F) :
    ExecReach prof s (CS a lo hi c s0 (off coldMid)
      { g with rax := ((e &&& 0x3FFFFFFF#32).setWidth 64) <<< 3, rdx := a.codeBase.add (off coldMid),
               rsp := a.stackBase.add q }
      (.w64 (.stk q) (a.codeBase.add (k + itemsLen (dispatchItems coldMid))) ::
        .w64 (.stk (q + 24)) g.rdx ::
        .w64 (.stk (q + 16)) (((e &&& 0x3FFFFFFF#32).setWidth 64) <<< 3) :: F)) := by
  have hlen := dispatchItems_len coldMid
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
  krun h3'.store z rsp 8 rax (.stk (q + 16)) (show q + 16 + 8 ≤ _ by omega) ⟨by omega, by omega⟩
    hcl1 (ea_stk (d := 8) hsp (by decide +kernel) (by omega)) c8 => s4 h4'
  krun h4'.store z rsp 16 rdx (.stk (q + 24)) (show q + 24 + 8 ≤ _ by omega) ⟨by omega, by omega⟩
    (clear_ss hcl2 (by omega)) (ea_stk (d := 16) hsp (by decide +kernel) (by omega)) c9 => s5 h5
  krun h5.leaRip z rdx (Or.inl rfl) (off coldMid) hK c10 => s6 h6''
  krun h6''.callReg z rdx (off coldMid) q rfl hsp hlo (by omega)
    (clear_ss (clear_ss hcl (by omega)) (by omega)) hK c11 => s7 h7
  refine ExecReach.refl (h7.cast rfl rfl ?_)
  have hk' : k + itemsLen (dispatchItems coldMid) =
      k + (test32rr rax rax).length + (jccRel8 .ns (Int8.ofInt ((8 : Nat) : Int))).length +
        (movsxd rdx rax).length + (alu64rr .add rdx rcx).length +
        (jmpRel8 (Int8.ofInt (coldHalfLen : Int))).length + (alu32ri32 .and rax 0x3FFFFFFF).length +
        (shift64imm .shl rax 3).length + (mov64mr rsp 8 rax).length + (mov64mr rsp 16 rdx).length +
        7 + (Trjitt.Emit.X64Encoder.callReg rdx).length := by
    rw [hlen, hj1, hj2, h3, h4]; unfold coldHalfLen; omega
  rw [hk']
  exact fun _ hf => hf

/-- The frame an indirect call builds before the lookup. -/
def indirectHead : List Item :=
  [.ins (Trjitt.Emit.X64Encoder.push64 r11), .ins (Trjitt.Emit.X64Encoder.push64 r12),
   .ins (Trjitt.Emit.X64Encoder.push64 r13), .ins (Trjitt.Emit.X64Encoder.push64 r14),
   .ins (Trjitt.Emit.X64Encoder.push64 rbp), .ins (alu64ri32 .sub rsp 48),
   .ins (mov64rm rcx rsp 96), .ins (mov64mr rsp 0 rcx),
   .ins (mov64rm rcx rsp 136), .ins (mov64mr rsp 40 rcx),
   .ins (alu64ri32 .add rax 1), .ins (mov64mr rsp 32 rax), .ins (mov64rm rcx rsp 120)]

def indirectFrameItems (step : Int32) : List Item :=
  indirectHead ++ (optIns (step == 0) (alu64ri32 .add rcx step) ++
    (.ins (mov64mr rsp 24 rcx) :: optIns (step == 0) (alu64ri32 .add rbp step)))

/-- The callee's frame before its return address is pushed. -/
def indirectFrame (g : Gprs) (q : Nat) (ctx depth r10 entry step : BitVec 64) : List Fact :=
  [.w64 (.stk (q + 8)) ctx, .w64 (.stk (q + 32)) (r10 + step), .w64 (.stk (q + 40)) (depth + 1#64),
   .w64 (.stk (q + 48)) entry, .w64 (.stk (q + 56)) g.rbp, .w64 (.stk (q + 64)) g.r14,
   .w64 (.stk (q + 72)) g.r13, .w64 (.stk (q + 80)) g.r12, .w64 (.stk (q + 88)) g.r11]

theorem indirectFrame_run {q : Nat} (z : RunIn prof a img (q + 96) s0) {step : Int32}
    {ctx depth r10v entry : BitVec 64}
    (h : CS a q (q + 96) c s0 k g (callerHeader (q + 96) ctx depth r10v entry) s)
    (hcode : ItemsAt img off k (indirectFrameItems step))
    (hrax : g.rax = depth) (hsp : g.rsp = a.stackBase.add (q + 96)) :
    ExecReach prof s (CS a q (q + 96) c s0 (k + itemsLen (indirectFrameItems step))
      { g with
        rax := depth + 1#64, rcx := r10v + step.toBitVec.signExtend 64
        rbp := g.rbp + step.toBitVec.signExtend 64, rsp := a.stackBase.add (q + 8) }
      (indirectFrame g q ctx depth r10v entry (step.toBitVec.signExtend 64))) := by
  have hz := z.hi
  obtain ⟨hhead, htail⟩ := itemsAt_append.mp hcode
  obtain ⟨hstep1, d17, hstep2⟩ := itemsAt_append.mp htail
  simp only [indirectHead, ItemsAt] at hhead
  obtain ⟨t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, -⟩ := hhead
  unfold callerHeader at h
  krun h.push z r11 (q + 88) hsp (by omega) (by omega) (by kclear) t4 => s6 h6
  krun h6.push z r12 (q + 80) rfl (by omega) (by omega) (by kclear) t5 => s7 h7
  krun h7.push z r13 (q + 72) rfl (by omega) (by omega) (by kclear) t6 => s8 h8
  krun h8.push z r14 (q + 64) rfl (by omega) (by omega) (by kclear) t7 => s9 h9
  krun h9.push z rbp (q + 56) rfl (by omega) (by omega) (by kclear) t8 => s10 h10
  krun h10.subri z rsp 48 t9 => s11 h11
  have e48 : (48 : Int32).toBitVec.signExtend 64 = BitVec.ofNat 64 48 := by decide +kernel
  have esp : a.stackBase.add (q + 56) - (48 : Int32).toBitVec.signExtend 64 =
      a.stackBase.add (q + 8) := by
    rw [e48, addr_add_sub _ _ _ (by omega)]
    exact congrArg _ (by omega)
  rw [esp] at h11
  krun h11.load z rcx rsp 96 (.stk (q + 96 + 8)) ctx (by kmem) (eas 96) t10 => s12 h12
  krun h12.store z rsp 0 rcx (.stk (q + 8)) (show q + 8 + 8 ≤ _ by omega)
    ⟨by omega, by omega⟩ (by kclear) (eas 0) t11 => s13 h13
  krun h13.load z rcx rsp 136 (.stk (q + 96 + 48)) entry (by kmem) (eas 136) t12 => s14 h14
  krun h14.store z rsp 40 rcx (.stk (q + 48)) (show q + 48 + 8 ≤ _ by omega)
    ⟨by omega, by omega⟩ (by kclear) (eas 40) t13 => s15 h15
  krun h15.addri z rax 1 t14 => s16 h16
  krun h16.store z rsp 32 rax (.stk (q + 40)) (show q + 40 + 8 ≤ _ by omega)
    ⟨by omega, by omega⟩ (by kclear) (eas 32) t15 => s17 h17
  krun h17.load z rcx rsp 120 (.stk (q + 96 + 32)) r10v (by kmem) (eas 120) t16 => s18 h18
  replace h18 := h18.cast (k' := k + itemsLen indirectHead)
    (by unfold indirectHead; klen) rfl (fun _ hf => hf)
  kruns h18.optAdd z _ rcx step (optStep_zero step) hstep1 => s19 h19
  krun h19.store z rsp 24 rcx (.stk (q + 32)) (show q + 32 + 8 ≤ _ by omega)
    ⟨by omega, by omega⟩ (by kclear) (eas 24) d17 => s20 h20
  kruns h20.optAdd z _ rbp step (optStep_zero step) hstep2 => s21 h21
  have e1 : (1 : Int32).toBitVec.signExtend 64 = 1#64 := by decide +kernel
  rw [e1, hrax] at h21
  refine ExecReach.refl (h21.cast (by unfold indirectFrameItems; klen) rfl ?_)
  intro f hf
  simp only [indirectFrame, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> kmem

/-! ## `callReg`: checks -/

/-- `rdx := guest register`. -/
def loadGuest (reg : Sbpf.Reg) : List Byte :=
  if reg.toNat < 10 then mov64rr rdx (hostRegOf reg) else mov64rm rdx rsp 32

/-- Depth, lower bound and upper bound of an indirect call. -/
def callRegChecks (maxD : Int32) (reg : Sbpf.Reg) (text nslots : UInt64) (depth inv : UInt32) :
    List Item :=
  [.ins (mov64rm rax rsp 40), .ins (alu64ri32 .cmp rax maxD), .rel [0x0F#8, 0x83#8] depth,
   .ins (loadGuest reg), .ins (immInsn rcx text), .ins (alu64rr .sub rdx rcx),
   .rel [0x0F#8, 0x82#8] inv, .ins (shift64imm .shr rdx 3), .ins (immInsn rcx nslots),
   .ins (alu64rr .cmp rdx rcx), .rel [0x0F#8, 0x83#8] inv]

/-- The first three pieces: the depth check. -/
theorem callRegDepth_run (z : RunIn prof a img hi s0) (h : CS a lo hi c s0 k g F s) {p : Nat}
    {maxD : Int32} {reg : Sbpf.Reg} {text nslots : UInt64} {depth inv : UInt32} {d : BitVec 64}
    (hcode : ItemsAt img off k (callRegChecks maxD reg text nslots depth inv))
    (hsp : g.rsp = a.stackBase.add p) (hd : Fact.w64 (.stk (p + 40)) d ∈ F)
    (hdt : off depth < img.size) :
    ExecReach prof s (CS a lo hi c s0
      (if (maxD.toBitVec.signExtend 64).toNat ≤ d.toNat then off depth
        else k + (mov64rm rax rsp 40).length + (alu64ri32 .cmp rax maxD).length + 6)
      { g with rax := d } F) := by
  simp only [callRegChecks, ItemsAt] at hcode
  obtain ⟨c1, c2, c3, -⟩ := hcode
  krun h.load z rax rsp 40 (.stk (p + 40)) d hd
    (ea_stk (d := 40) hsp (by decide +kernel) (by omega)) c1 => s1 h1
  by_cases hx : (maxD.toBitVec.signExtend 64).toNat ≤ d.toNat
  · rw [ite_eq_left hx]
    exact ExecReach.of_steps (h1.cmpJae_t z rax maxD (off depth) hdt c2 c3 hx)
  · rw [ite_eq_right hx]
    exact ExecReach.of_steps (h1.cmpJae_f z rax maxD (off depth) hdt c2 c3 (Nat.not_le.mp hx))

/-- The bounds checks, after the depth check passed. -/
theorem callRegBounds_run {maxD : Int32} (z : RunIn prof a img hi s0) (h : CS a lo hi c s0
      (k + (mov64rm rax rsp 40).length + (alu64ri32 .cmp rax maxD).length + 6) g F s) {p : Nat}
    {reg : Sbpf.Reg} {text nslots v : UInt64} {depth inv : UInt32} {r10v : UInt64}
    (hcode : ItemsAt img off k (callRegChecks maxD reg text nslots depth inv))
    (hsp : g.rsp = a.stackBase.add p) (h10 : Fact.w64 (.stk (p + 32)) r10v.toBitVec ∈ F)
    (hv : if reg.toNat < 10 then g.get (hostRegOf reg) = v.toBitVec else v = r10v)
    (hinv : off inv < img.size) :
    ExecReach prof s (fun s' =>
      (if v < text ∨ nslots.toNat ≤ (v - text).toNat / 8 then
        ∃ x y, CS a lo hi c s0 (off inv) { g with rcx := x, rdx := y } F s'
      else CS a lo hi c s0 (k + itemsLen (callRegChecks maxD reg text nslots depth inv))
        { g with rcx := nslots.toBitVec, rdx := BitVec.ofNat 64 ((v - text).toNat / 8) } F s')) := by
  have hk : k + itemsLen (callRegChecks maxD reg text nslots depth inv) =
      k + (mov64rm rax rsp 40).length + (alu64ri32 .cmp rax maxD).length + 6 +
        (loadGuest reg).length + (immInsn rcx text).length + (alu64rr .sub rdx rcx).length + 6 +
        (shift64imm .shr rdx 3).length + (immInsn rcx nslots).length +
        (alu64rr .cmp rdx rcx).length + 6 := by unfold callRegChecks; klen
  simp only [callRegChecks, ItemsAt] at hcode
  obtain ⟨-, -, -, c4, c5, c6, c7, c8, c9, c10, c11, -⟩ := hcode
  have hload : ExecReach prof s (CS a lo hi c s0
      (k + (mov64rm rax rsp 40).length + (alu64ri32 .cmp rax maxD).length + 6 +
        (loadGuest reg).length) { g with rdx := v.toBitVec } F) := by
    unfold loadGuest at c4 ⊢
    by_cases hr : reg.toNat < 10
    · rw [ite_eq_left hr] at c4 ⊢ hv
      krun h.mov64rr z rdx (hostRegOf reg) c4 => s1 h1
      rw [hv] at h1
      exact ExecReach.refl h1
    · rw [ite_eq_right hr] at c4 ⊢ hv
      subst hv
      exact ExecReach.of_steps (h.load z rdx rsp 32 (.stk (p + 32)) _ h10
        (ea_stk (d := 32) hsp (by decide +kernel) (by omega)) c4)
  refine ExecReach.trans hload fun s1 h1 => ?_
  krun h1.imm64 z rcx text c5 => s2 h2
  have hsub := h2.aluJcc z (g' := { g with rcx := text.toBitVec, rdx := v.toBitVec - text.toBitVec })
    (alu64rr .sub rdx rcx) .b (off inv) _ _ rfl hinv
    (fun _ _ _ _ is => K.sub64rr is rdx rcx _ (h2.code z c6) rfl) c7
  have hvt : (v < text) ↔ v.toBitVec.toNat < text.toBitVec.toNat := Iff.rfl
  refine ExecReach.trans (ExecReach.of_steps hsub) fun s3 h3 => ?_
  by_cases hlt : v < text
  · have hx : ccVal .b (decide (v.toBitVec.toNat < text.toBitVec.toNat))
        (v.toBitVec == text.toBitVec) = true := decide_eq_true hlt
    refine ExecReach.refl ?_
    rw [ite_eq_left (Or.inl hlt)]
    exact ⟨_, _, h3.cast (ite_eq_left hx) rfl (fun _ hf => hf)⟩
  · have hx : ¬ ccVal .b (decide (v.toBitVec.toNat < text.toBitVec.toNat))
        (v.toBitVec == text.toBitVec) = true := by
      show ¬ decide (v.toBitVec.toNat < text.toBitVec.toNat) = true
      rw [decide_eq_true_iff]; exact hlt
    replace h3 := h3.cast (ite_eq_right hx) rfl (fun _ hf => hf)
    krun h3.shift64 z .shr rdx 3 c8 => s4 h4
    have e3 : evalX64Shift .shr (v.toBitVec - text.toBitVec) ((3 : UInt8).toNat % 64) =
        BitVec.ofNat 64 ((v - text).toNat / 8) := by
      show (v.toBitVec - text.toBitVec) >>> 3 = _
      apply BitVec.eq_of_toNat_eq
      have e : (v - text).toNat = (v.toBitVec - text.toBitVec).toNat := rfl
      have := (v.toBitVec - text.toBitVec).isLt
      rw [e, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega)]
    rw [e3] at h4
    krun h4.imm64 z rcx nslots c9 => s5 h5
    have hcmp := h5.aluJcc z (g' := { g with
        rcx := nslots.toBitVec, rdx := BitVec.ofNat 64 ((v - text).toNat / 8) })
      (alu64rr .cmp rdx rcx) .ae (off inv) _ _ rfl hinv
      (fun _ _ _ _ is => K.cmp64rr is rdx rcx _ (h5.code z c10) rfl) c11
    refine ExecReach.trans (ExecReach.of_steps hcmp) fun s6 h6 => ExecReach.refl ?_
    have ht : (BitVec.ofNat 64 ((v - text).toNat / 8)).toNat = (v - text).toNat / 8 := by
      have : (v - text).toNat < 2 ^ 64 := (v - text).toBitVec.isLt
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hn : nslots.toNat = nslots.toBitVec.toNat := rfl
    by_cases hge : nslots.toNat ≤ (v - text).toNat / 8
    · rw [ite_eq_left (Or.inr hge)]
      refine ⟨_, _, h6.cast (ite_eq_left ?_) rfl (fun _ hf => hf)⟩
      show (!decide ((BitVec.ofNat 64 ((v - text).toNat / 8)).toNat < nslots.toBitVec.toNat)) = true
      rw [ht, ← hn, decide_eq_false (Nat.not_lt.mpr hge)]; rfl
    · rw [ite_eq_right (fun h => h.elim hlt hge)]
      refine h6.cast ((ite_eq_right ?_).trans hk.symm) rfl (fun _ hf => hf)
      show ¬ (!decide ((BitVec.ofNat 64 ((v - text).toNat / 8)).toNat < nslots.toBitVec.toNat)) = true
      rw [ht, ← hn, decide_eq_true (Nat.not_le.mp hge)]; decide

end

#trjitt_verify_axioms lookup_run
#trjitt_verify_axioms dispatchHot_run
#trjitt_verify_axioms dispatchCold_run
#trjitt_verify_axioms indirectFrame_run
#trjitt_verify_axioms callRegDepth_run
#trjitt_verify_axioms callRegBounds_run

end Trjitt.Backend.X64OpSimCall
