import Trjitt.Backend.X64ColdDeoptSim
import Trjitt.Backend.X64ColdBlockRun
import Trjitt.Backend.X64LazySteps

/-!
# The part of the stepper that runs from slot to slot

A mid-block run holds one word at a time and looks the next one up in the pc table. `MidCode` is that code in an image: the two
branch continuations, the jump to a slot, and its two landings, in the stepper and in compiled code. `midCode_of` reads it off the
listing. `enter_mid` is the entry an indirect call into the middle of a block goes through.
-/

namespace Trjitt.Backend.X64ColdSim

open BitVec ZellicX86 ZellicX86.Decode Trjitt.Sbpf Trjitt.Ir
open Trjitt.Tactics Trjitt.Tactics.ZellicX86Sim Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Encoder Trjitt.Emit.X64Step Trjitt.Emit.X64Stepper
open Trjitt.Emit.MemAndCallSim
open Trjitt.Backend Trjitt.Backend.BitVecBridges Trjitt.Backend.X64IsaLemmas
open Trjitt.Backend.X64CodeBuf Trjitt.Backend.X64EmitOps Trjitt.Backend.X64Emit
open Trjitt.Backend.X64Proofs Trjitt.Backend.X64ColdStepper Trjitt.Backend.ColdOp
open Trjitt.Backend.X64StoreFault Trjitt.Backend.X64Adequacy
open Trjitt.Backend.X64CallKit Trjitt.Backend.X64OpSimCall
open Trjitt.Backend.X64OpSimAlu32 Trjitt.Backend.X64OpSimAlu32.RegInsn Trjitt.Backend.X64RunKit

set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

section
variable {prof : Profile} {a : X64Abi} {img : ByteArray} {lo hi k : Nat} {c : Bool} {s0 s : State} {g : Gprs} {F : List Fact}

/-! ## Flags and an indirect jump -/

/-- `cmp rsi, rax; jb`. -/
theorem flag_slot_b {x y : Nat} (hx : g.get rsi = BitVec.ofNat 64 x) (hy : g.get rax = BitVec.ofNat 64 y) (h1 : x < 2 ^ 64) (h2 : y < 2 ^ 64) :
    FlagInsn prof (alu64rr .cmp rsi rax) g .b (decide (x < y)) := by
  intro s htf hG hb
  refine (step_cmp64rr prof s rsi rax htf hb).mono fun s' h' => ⟨h'.base, ?_⟩
  rw [h'.flags]
  show (Rflags.arith _ _ _ _ _).cond 2 = _
  rw [rflags_cond_b_sub, hG, hx, hy, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2]

/-- `test eax, eax; js`: a table entry with its sign bit set names compiled code. -/
theorem flag_entry_s {e : BitVec 32} (h : g.get rax = e.setWidth 64) : FlagInsn prof (test32rr rax rax) g .s e.msb := by
  intro s htf hG hb
  refine (step_test32rr prof s rax rax htf hb).mono fun s' h' => ⟨h'.base, ?_⟩
  obtain ⟨af, hf⟩ := h'.flags
  rw [hf, BitVec.and_self, hG, h, BitVec.setWidth_setWidth_of_le _ (by decide), BitVec.setWidth_eq]
  simp [Rflags.cond, Rflags.arith, X64Cond.code]

theorem _root_.Trjitt.Backend.X64CallKit.CS.jmpReg (z : RunIn prof a img hi s0) (h : CS a lo hi c s0 k g F s) (r : X64Reg) (tgt : Nat)
    (hr : g.get r = a.codeBase.add tgt) (ht : tgt < img.size)
    (hc : CodeBuf.SliceAt img k ((Trjitt.Emit.X64Encoder.jmpReg r).map byteToU8)) :
    ExecSteps prof 1 s (CS a lo hi c s0 tgt g F) := by
  have hb := h.code z hc
  rw [← h.rip] at hb
  have hg : s.cpu.gpr.get r = a.codeBase.add tgt := by rw [h.gpr, hr]
  have hcan : Addr.canonical prof.feat.la57 (s.cpu.gpr.get r) = true := by rw [hg]; exact code_canon z ht
  have key : ExecSteps prof 1 s (fun s' => StateAt s s' (s.cpu.gpr.get r) s.cpu.gpr) := by
    refine ExecSteps.one_of_bytesAt h.tf hb (fun f => decode_jmpReg prof.feat f r) ?_
    dsimp only [ZellicX86.exec, Sem.jmp, jumpTo]
    trjitt_x86_req
    simp only [BitVec.setWidth_eq, hcan, ↓reduceIte]
    trjitt_x86_req
    exact ⟨_, rfl, ⟨rfl, rfl, rfl, h.tf, rfl, rfl, rfl, rfl⟩⟩
  refine key.mono fun s' hs => h.of_stateAt ?_
  rw [hg, h.gpr] at hs
  exact hs

end

/-! ## The code -/

/-- Go on at slot `rsi`. -/
structure MidCode (img : ByteArray) (off : UInt32 → Nat) (n bias : Nat) (pool : UInt32) (mc : X64ColdMidConfig) (j h : UInt32) : Prop where
  taken  : ItemsAt img off (off (lid n 18)) [.ins (alu64ri32 .add rsi 1), .ins (alu64rr .add rsi rbp), jm (lid n 17)]
  not    : ItemsAt img off (off (lid n 19)) [.ins (alu64ri32 .add rsi 1)]
  l17    : off (lid n 17) = off (lid n 19) + (alu64ri32 .add rsi 1).length
  bound  : ItemsAt img off (off (lid n 17)) ([.ins (immInsn rax mc.numSlots.toUInt64), .ins (alu64rr .cmp rsi rax), jc .b j,
             .ins (test64rr x64Cu x64Cu), jc .le (lid n 10)] ++ (reloadItems bias ++ [.ins (alu64ri32 .add rsp 8), jm mc.overrunStubTgt]))
  look   : ItemsAt img off (off j) (lookupItems mc.pcTableTgt rsi ++ [.ins (test32rr rax rax), jc .s h, .ins (alu32ri32 .and rax 0x3FFFFFFF),
             .ins (shift64imm .shl rax 3), .rel [0x48#8, 0x8D#8, 0x15#8] pool, .ins (alu64rr .add rdx rax), jm (lid n 26)])
  hot    : ItemsAt img off (off h) ([.ins (movsxd rax rax), .ins (alu64rr .add rax rcx)] ++ (reloadItems bias ++
             [.ins (alu64ri32 .add rsp 8), .ins (Trjitt.Emit.X64Encoder.jmpReg rax)]))
  in17   : off (lid n 17) < img.size
  inJ    : off j < img.size
  inH    : off h < img.size

end Trjitt.Backend.X64ColdSim
