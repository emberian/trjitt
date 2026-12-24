import Trjitt.Backend.X64DriverPlan
import Trjitt.Backend.TextImage

/-!
# The driver theorem on a compiled program

A program compiled by the production pipeline whose first block is covered and ends in `ja`,
with every premise of `coveredBlock_compiled` about the program discharged. The part of the
driver that depends on the program is evaluated; the shared helpers behind it are a constant
number of bytes, bounded encoder by encoder (`Costs`).
-/

namespace Trjitt.Backend.X64DriverTotal

open Trjitt.Sbpf
open Trjitt.Ir
open Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Encoder
open Trjitt.Backend
open Trjitt.Backend.X64IsaLemmas
open Trjitt.Backend.X64CodeBuf
open Trjitt.Backend.X64EmitOps
open Trjitt.Backend.X64Emit
open Trjitt.Backend.TargetCfgSim
open Trjitt.Backend.X64BranchSites
open Trjitt.Backend.X64LayoutProofs

set_option synthInstance.maxSize 4000000
set_option synthInstance.maxHeartbeats 2000000
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

/-! ## Byte bounds -/

/-- `b` is at most `n` bytes longer than `b₀`. -/
class Costs (b₀ b : CodeBuf) (n : outParam Nat) : Prop where
  le : b.bytes.size ≤ b₀.bytes.size + n

/-- `y` is at most `n` bytes longer than `x`. -/
class ByteCost (x y : ByteArray) (n : outParam Nat) : Prop where
  le : y.size ≤ x.size + n

instance ByteCost.refl (x : ByteArray) : ByteCost x x 0 := ⟨Nat.le_refl _⟩

instance byteCost_push {x y : ByteArray} {n : Nat} (v : UInt8) [h : ByteCost x y n] :
    ByteCost x (y.push v) (n + 1) := ⟨by rw [ByteArray.size_push]; have := h.le; omega⟩

instance byteCost_pair {x y : ByteArray} {n : Nat} (u v : UInt8) [h : ByteCost x y n] :
    ByteCost x (CodeBuf.pushPair y u v) (n + 2) :=
  ⟨by have := h.le; change ((y.push u).push v).size ≤ _; simp only [ByteArray.size_push]; omega⟩

instance byteCost_triple {x y : ByteArray} {n : Nat} (u v w : UInt8) [h : ByteCost x y n] :
    ByteCost x (CodeBuf.pushTriple y u v w) (n + 3) :=
  ⟨by have := h.le; change (((y.push u).push v).push w).size ≤ _; simp only [ByteArray.size_push]; omega⟩

instance byteCost_ite {x y z : ByteArray} {n m : Nat} {c : Prop} [Decidable c]
    [h1 : ByteCost x y n] [h2 : ByteCost x z m] :
    ByteCost x (if c then y else z) (max n m) :=
  ⟨by have := h1.le; have := h2.le; split <;> omega⟩

instance byteCost_rexOpt {x y : ByteArray} {n : Nat} (r xx b : Bool) [h : ByteCost x y n] :
    ByteCost x (pushRexOpt y r xx b) (n + 1) := by
  unfold pushRexOpt
  have : ByteCost x (if (r || xx || b) = true then y.push (byteToU8 (rexByte false r xx b)) else y)
      (max (n + 1) n) := inferInstance
  exact ⟨by have := this.le; omega⟩

instance byteCost_le32 {x y : ByteArray} {n : Nat} (v : UInt32) [h : ByteCost x y n] :
    ByteCost x (pushLe32 y v) (n + 4) := by
  unfold pushLe32; infer_instance

instance byteCost_le32i {x y : ByteArray} {n : Nat} (v : Int32) [h : ByteCost x y n] :
    ByteCost x (pushLe32i y v) (n + 4) := by
  unfold pushLe32i; infer_instance

instance byteCost_le64 {x y : ByteArray} {n : Nat} (v : UInt64) [h : ByteCost x y n] :
    ByteCost x (pushLe64 y v) (n + 8) := by
  unfold pushLe64; infer_instance

theorem ByteCost.mono {x y : ByteArray} {n m : Nat} (h : ByteCost x y n) (hm : n ≤ m) :
    ByteCost x y m := ⟨Nat.le_trans h.le (Nat.add_le_add_left hm _)⟩

instance byteCost_memRM {x y : ByteArray} {n : Nat} (f : Nat) (base : X64Reg) (d : Int32)
    [h : ByteCost x y n] : ByteCost x (pushMemRM y f base d) (n + 6) := by
  refine ⟨?_⟩
  have := h.le
  unfold pushMemRM
  dsimp only
  (repeat' split) <;>
    simp only [pushLe32i, pushLe32, ByteArray.size_push] <;> omega

instance byteCost_sibRM {x y : ByteArray} {n : Nat} (f : Nat) (base idx : X64Reg) (sc : Fin 4)
    (d : Int32) [h : ByteCost x y n] : ByteCost x (pushSibRM y f base idx sc d) (n + 6) := by
  refine ⟨?_⟩
  have := h.le
  unfold pushSibRM
  dsimp only
  (repeat' split) <;>
    simp only [pushLe32i, pushLe32, ByteArray.size_push] <;> omega

theorem Costs.step {b₀ b b' : CodeBuf} {n k : Nat} (h : Costs b₀ b n)
    (hk : b'.bytes.size ≤ b.bytes.size + k) : Costs b₀ b' (n + k) :=
  ⟨by have := h.le; omega⟩

/-- Every encoder appends at most 16 bytes. -/
macro "byte_cost" : tactic => `(tactic| (
  dsimp only [CodeBuf.withBytes]
  exact Nat.le_trans (inferInstance : ByteCost _ _ _).le (Nat.add_le_add_left (by decide) _)))

instance Costs.refl (b : CodeBuf) : Costs b b 0 := ⟨Nat.le_refl _⟩

instance costs_emitMov64rr {b₀ : CodeBuf} {n : Nat} (b : CodeBuf) (dst src : X64Reg)
    [h : Costs b₀ b n] : Costs b₀ (emitMov64rr b dst src) (n + 16) :=
  h.step (by rcases b with ⟨bytes, pcs, fx⟩; unfold emitMov64rr; byte_cost)

instance costs_emitMov32rr {b₀ : CodeBuf} {n : Nat} (b : CodeBuf) (dst src : X64Reg)
    [h : Costs b₀ b n] : Costs b₀ (emitMov32rr b dst src) (n + 16) :=
  h.step (by rcases b with ⟨bytes, pcs, fx⟩; unfold emitMov32rr; byte_cost)

instance costs_emitMov64ri {b₀ : CodeBuf} {n : Nat} (b : CodeBuf) (dst : X64Reg) (imm : UInt64)
    [h : Costs b₀ b n] : Costs b₀ (emitMov64ri b dst imm) (n + 16) :=
  h.step (by rcases b with ⟨bytes, pcs, fx⟩; unfold emitMov64ri; byte_cost)

instance costs_emitMov64ri32 {b₀ : CodeBuf} {n : Nat} (b : CodeBuf) (dst : X64Reg) (imm : Int32)
    [h : Costs b₀ b n] : Costs b₀ (emitMov64ri32 b dst imm) (n + 16) :=
  h.step (by rcases b with ⟨bytes, pcs, fx⟩; unfold emitMov64ri32; byte_cost)

instance costs_emitMov32ri {b₀ : CodeBuf} {n : Nat} (b : CodeBuf) (dst : X64Reg) (imm : UInt32)
    [h : Costs b₀ b n] : Costs b₀ (emitMov32ri b dst imm) (n + 16) :=
  h.step (by rcases b with ⟨bytes, pcs, fx⟩; unfold emitMov32ri; byte_cost)

instance costs_emitMov64rm {b₀ : CodeBuf} {n : Nat} (b : CodeBuf) (dst base : X64Reg) (disp : Int32)
    [h : Costs b₀ b n] : Costs b₀ (emitMov64rm b dst base disp) (n + 16) :=
  h.step (by rcases b with ⟨bytes, pcs, fx⟩; unfold emitMov64rm; byte_cost)

instance costs_emitMov32rm {b₀ : CodeBuf} {n : Nat} (b : CodeBuf) (dst base : X64Reg) (disp : Int32)
    [h : Costs b₀ b n] : Costs b₀ (emitMov32rm b dst base disp) (n + 16) :=
  h.step (by rcases b with ⟨bytes, pcs, fx⟩; unfold emitMov32rm; byte_cost)

instance costs_emitMovzx8rm {b₀ : CodeBuf} {n : Nat} (b : CodeBuf) (dst base : X64Reg) (disp : Int32)
    [h : Costs b₀ b n] : Costs b₀ (emitMovzx8rm b dst base disp) (n + 16) :=
  h.step (by rcases b with ⟨bytes, pcs, fx⟩; unfold emitMovzx8rm; byte_cost)

instance costs_emitMovzx16rm {b₀ : CodeBuf} {n : Nat} (b : CodeBuf) (dst base : X64Reg) (disp : Int32)
    [h : Costs b₀ b n] : Costs b₀ (emitMovzx16rm b dst base disp) (n + 16) :=
  h.step (by rcases b with ⟨bytes, pcs, fx⟩; unfold emitMovzx16rm; byte_cost)

instance costs_emitMov64mr {b₀ : CodeBuf} {n : Nat} (b : CodeBuf) (base : X64Reg) (disp : Int32) (src : X64Reg)
    [h : Costs b₀ b n] : Costs b₀ (emitMov64mr b base disp src) (n + 16) :=
  h.step (by rcases b with ⟨bytes, pcs, fx⟩; unfold emitMov64mr; byte_cost)

instance costs_emitMov32mr {b₀ : CodeBuf} {n : Nat} (b : CodeBuf) (base : X64Reg) (disp : Int32) (src : X64Reg)
    [h : Costs b₀ b n] : Costs b₀ (emitMov32mr b base disp src) (n + 16) :=
  h.step (by rcases b with ⟨bytes, pcs, fx⟩; unfold emitMov32mr; byte_cost)

instance costs_emitMov32mi {b₀ : CodeBuf} {n : Nat} (b : CodeBuf) (base : X64Reg) (disp : Int32) (imm : UInt32)
    [h : Costs b₀ b n] : Costs b₀ (emitMov32mi b base disp imm) (n + 16) :=
  h.step (by rcases b with ⟨bytes, pcs, fx⟩; unfold emitMov32mi; byte_cost)

instance costs_emitXor64rm {b₀ : CodeBuf} {n : Nat} (b : CodeBuf) (dst base : X64Reg) (disp : Int32)
    [h : Costs b₀ b n] : Costs b₀ (emitXor64rm b dst base disp) (n + 16) :=
  h.step (by rcases b with ⟨bytes, pcs, fx⟩; unfold emitXor64rm; byte_cost)

instance costs_emitAlu64rr {b₀ : CodeBuf} {n : Nat} (b : CodeBuf) (op : X64AluOp) (dst src : X64Reg)
    [h : Costs b₀ b n] : Costs b₀ (emitAlu64rr b op dst src) (n + 16) :=
  h.step (by rcases b with ⟨bytes, pcs, fx⟩; unfold emitAlu64rr; byte_cost)

instance costs_emitAlu32rr {b₀ : CodeBuf} {n : Nat} (b : CodeBuf) (op : X64AluOp) (dst src : X64Reg)
    [h : Costs b₀ b n] : Costs b₀ (emitAlu32rr b op dst src) (n + 16) :=
  h.step (by rcases b with ⟨bytes, pcs, fx⟩; unfold emitAlu32rr; byte_cost)

instance costs_emitAlu64ri32 {b₀ : CodeBuf} {n : Nat} (b : CodeBuf) (op : X64AluOp) (dst : X64Reg) (imm : Int32)
    [h : Costs b₀ b n] : Costs b₀ (emitAlu64ri32 b op dst imm) (n + 16) :=
  h.step (by rcases b with ⟨bytes, pcs, fx⟩; unfold emitAlu64ri32; byte_cost)

instance costs_emitAlu32ri32 {b₀ : CodeBuf} {n : Nat} (b : CodeBuf) (op : X64AluOp) (dst : X64Reg) (imm : Int32)
    [h : Costs b₀ b n] : Costs b₀ (emitAlu32ri32 b op dst imm) (n + 16) :=
  h.step (by rcases b with ⟨bytes, pcs, fx⟩; unfold emitAlu32ri32; byte_cost)

instance costs_emitCmovcc64rr {b₀ : CodeBuf} {n : Nat} (b : CodeBuf) (cc : X64Cond) (dst src : X64Reg)
    [h : Costs b₀ b n] : Costs b₀ (emitCmovcc64rr b cc dst src) (n + 16) :=
  h.step (by rcases b with ⟨bytes, pcs, fx⟩; unfold emitCmovcc64rr; byte_cost)

instance costs_emitTest64rr {b₀ : CodeBuf} {n : Nat} (b : CodeBuf) (x y : X64Reg)
    [h : Costs b₀ b n] : Costs b₀ (emitTest64rr b x y) (n + 16) :=
  h.step (by rcases b with ⟨bytes, pcs, fx⟩; unfold emitTest64rr; byte_cost)

instance costs_emitTest32rr {b₀ : CodeBuf} {n : Nat} (b : CodeBuf) (x y : X64Reg)
    [h : Costs b₀ b n] : Costs b₀ (emitTest32rr b x y) (n + 16) :=
  h.step (by rcases b with ⟨bytes, pcs, fx⟩; unfold emitTest32rr; byte_cost)

instance costs_emitTest64ri32 {b₀ : CodeBuf} {n : Nat} (b : CodeBuf) (x : X64Reg) (imm : Int32)
    [h : Costs b₀ b n] : Costs b₀ (emitTest64ri32 b x imm) (n + 16) :=
  h.step (by rcases b with ⟨bytes, pcs, fx⟩; unfold emitTest64ri32; byte_cost)

instance costs_emitTest32ri32 {b₀ : CodeBuf} {n : Nat} (b : CodeBuf) (x : X64Reg) (imm : UInt32)
    [h : Costs b₀ b n] : Costs b₀ (emitTest32ri32 b x imm) (n + 16) :=
  h.step (by rcases b with ⟨bytes, pcs, fx⟩; unfold emitTest32ri32; byte_cost)

instance costs_emitShift64imm {b₀ : CodeBuf} {n : Nat} (b : CodeBuf) (op : X64ShiftOp) (dst : X64Reg) (imm : UInt8)
    [h : Costs b₀ b n] : Costs b₀ (emitShift64imm b op dst imm) (n + 16) :=
  h.step (by rcases b with ⟨bytes, pcs, fx⟩; unfold emitShift64imm; byte_cost)

instance costs_emitShift32imm {b₀ : CodeBuf} {n : Nat} (b : CodeBuf) (op : X64ShiftOp) (dst : X64Reg) (imm : UInt8)
    [h : Costs b₀ b n] : Costs b₀ (emitShift32imm b op dst imm) (n + 16) :=
  h.step (by rcases b with ⟨bytes, pcs, fx⟩; unfold emitShift32imm; byte_cost)

instance costs_emitLea64Disp {b₀ : CodeBuf} {n : Nat} (b : CodeBuf) (dst base : X64Reg) (disp : Int32)
    [h : Costs b₀ b n] : Costs b₀ (emitLea64Disp b dst base disp) (n + 16) :=
  h.step (by rcases b with ⟨bytes, pcs, fx⟩; unfold emitLea64Disp; byte_cost)

instance costs_emitLea64Sib {b₀ : CodeBuf} {n : Nat} (b : CodeBuf) (dst base idx : X64Reg) (scaleLog2 : Fin 4) (disp : Int32)
    [h : Costs b₀ b n] : Costs b₀ (emitLea64Sib b dst base idx scaleLog2 disp) (n + 16) :=
  h.step (by rcases b with ⟨bytes, pcs, fx⟩; unfold emitLea64Sib; byte_cost)

instance costs_emitJmpRel8 {b₀ : CodeBuf} {n : Nat} (b : CodeBuf) (off : Int8)
    [h : Costs b₀ b n] : Costs b₀ (emitJmpRel8 b off) (n + 16) :=
  h.step (by rcases b with ⟨bytes, pcs, fx⟩; unfold emitJmpRel8; byte_cost)

instance costs_emitJmpRel32 {b₀ : CodeBuf} {n : Nat} (b : CodeBuf) (off : Int32)
    [h : Costs b₀ b n] : Costs b₀ (emitJmpRel32 b off) (n + 16) :=
  h.step (by rcases b with ⟨bytes, pcs, fx⟩; unfold emitJmpRel32; byte_cost)

instance costs_emitJmpReg {b₀ : CodeBuf} {n : Nat} (b : CodeBuf) (tgt : X64Reg)
    [h : Costs b₀ b n] : Costs b₀ (emitJmpReg b tgt) (n + 16) :=
  h.step (by rcases b with ⟨bytes, pcs, fx⟩; unfold emitJmpReg; byte_cost)

instance costs_emitJccRel8 {b₀ : CodeBuf} {n : Nat} (b : CodeBuf) (cc : X64Cond) (off : Int8)
    [h : Costs b₀ b n] : Costs b₀ (emitJccRel8 b cc off) (n + 16) :=
  h.step (by rcases b with ⟨bytes, pcs, fx⟩; unfold emitJccRel8; byte_cost)

instance costs_emitJccRel32 {b₀ : CodeBuf} {n : Nat} (b : CodeBuf) (cc : X64Cond) (off : Int32)
    [h : Costs b₀ b n] : Costs b₀ (emitJccRel32 b cc off) (n + 16) :=
  h.step (by rcases b with ⟨bytes, pcs, fx⟩; unfold emitJccRel32; byte_cost)

instance costs_emitPush64 {b₀ : CodeBuf} {n : Nat} (b : CodeBuf) (r : X64Reg)
    [h : Costs b₀ b n] : Costs b₀ (emitPush64 b r) (n + 16) :=
  h.step (by rcases b with ⟨bytes, pcs, fx⟩; unfold emitPush64; byte_cost)

theorem savedRegs_length (m : UInt8) : (savedRegs m).length ≤ 5 := List.length_filterMap_le _ _

instance costs_emitSaves {b₀ : CodeBuf} {n : Nat} (b : CodeBuf) (m : UInt8) [h : Costs b₀ b n] : Costs b₀ (emitSaves b m) (n + 80) := by
  have key : ∀ (l : List X64Reg) (b : CodeBuf), (l.foldl emitPush64 b).bytes.size ≤ b.bytes.size + 16 * l.length := by
    intro l
    induction l with
    | nil => exact fun b => Nat.le_refl _
    | cons r l ih =>
      intro b
      have h1 := ih (emitPush64 b r)
      have h2 : (emitPush64 b r).bytes.size ≤ b.bytes.size + 16 := by rcases b with ⟨bytes, pcs, fx⟩; unfold emitPush64; byte_cost
      rw [List.foldl_cons, List.length_cons]; omega
  have h1 := key (savedRegs m) b
  have h2 := savedRegs_length m
  exact h.step (by unfold emitSaves; omega)

instance costs_emitRestores {b₀ : CodeBuf} {n : Nat} (b : CodeBuf) (m : UInt8) [h : Costs b₀ b n] : Costs b₀ (emitRestores b m) (n + 80) := by
  have key : ∀ (l : List X64Reg) (b : CodeBuf), (l.foldl emitPop64 b).bytes.size ≤ b.bytes.size + 16 * l.length := by
    intro l
    induction l with
    | nil => exact fun b => Nat.le_refl _
    | cons r l ih =>
      intro b
      have h1 := ih (emitPop64 b r)
      have h2 : (emitPop64 b r).bytes.size ≤ b.bytes.size + 16 := by rcases b with ⟨bytes, pcs, fx⟩; unfold emitPop64; byte_cost
      rw [List.foldl_cons, List.length_cons]; omega
  have h1 := key (savedRegs m).reverse b
  have h2 := savedRegs_length m
  rw [List.length_reverse] at h1
  exact h.step (by unfold emitRestores; omega)

instance costs_emitPop64 {b₀ : CodeBuf} {n : Nat} (b : CodeBuf) (r : X64Reg)
    [h : Costs b₀ b n] : Costs b₀ (emitPop64 b r) (n + 16) :=
  h.step (by rcases b with ⟨bytes, pcs, fx⟩; unfold emitPop64; byte_cost)

instance costs_emitCallRel32 {b₀ : CodeBuf} {n : Nat} (b : CodeBuf) (off : Int32)
    [h : Costs b₀ b n] : Costs b₀ (emitCallRel32 b off) (n + 16) :=
  h.step (by rcases b with ⟨bytes, pcs, fx⟩; unfold emitCallRel32; byte_cost)

instance costs_emitCallReg {b₀ : CodeBuf} {n : Nat} (b : CodeBuf) (tgt : X64Reg)
    [h : Costs b₀ b n] : Costs b₀ (emitCallReg b tgt) (n + 16) :=
  h.step (by rcases b with ⟨bytes, pcs, fx⟩; unfold emitCallReg; byte_cost)

instance costs_emitRet {b₀ : CodeBuf} {n : Nat} (b : CodeBuf)
    [h : Costs b₀ b n] : Costs b₀ (emitRet b) (n + 16) :=
  h.step (by rcases b with ⟨bytes, pcs, fx⟩; unfold emitRet; byte_cost)

instance costs_emitCmp64rm {b₀ : CodeBuf} {n : Nat} (b : CodeBuf) (dst base : X64Reg) (disp : Int32)
    [h : Costs b₀ b n] : Costs b₀ (emitCmp64rm b dst base disp) (n + 16) :=
  h.step (by rcases b with ⟨bytes, pcs, fx⟩; unfold emitCmp64rm; byte_cost)

instance costs_emitAdd64rm {b₀ : CodeBuf} {n : Nat} (b : CodeBuf) (dst base : X64Reg) (disp : Int32)
    [h : Costs b₀ b n] : Costs b₀ (emitAdd64rm b dst base disp) (n + 16) :=
  h.step (by rcases b with ⟨bytes, pcs, fx⟩; unfold emitAdd64rm; byte_cost)

instance costs_emitSub64rm {b₀ : CodeBuf} {n : Nat} (b : CodeBuf) (dst base : X64Reg) (disp : Int32)
    [h : Costs b₀ b n] : Costs b₀ (emitSub64rm b dst base disp) (n + 16) :=
  h.step (by rcases b with ⟨bytes, pcs, fx⟩; unfold emitSub64rm; byte_cost)

instance costs_emitGuessSlot {b₀ : CodeBuf} {n : Nat} (b : CodeBuf) (dst src ctx : X64Reg)
    [h : Costs b₀ b n] : Costs b₀ (emitGuessSlot b dst src ctx) (n + 64) := by
  unfold emitGuessSlot
  exact costs_emitAlu64rr _ _ _ _ (h := costs_emitAlu32ri32 _ _ _ _ (h := costs_emitShift64imm _ _ _ _
    (h := costs_emitMov64rr _ _ _)))

instance costs_emitGuessTry {b₀ : CodeBuf} {n : Nat} (b : CodeBuf) (wr : Bool) (span : UInt32) (w o : X64Reg)
    [h : Costs b₀ b n] : Costs b₀ (emitGuessTry b wr span w o) (n + 512) := by
  refine h.step ?_
  have hc : Costs b (emitGuessTry b wr span w o) 512 := by
    haveI : Costs b b 0 := ⟨Nat.le_refl _⟩
    unfold emitGuessTry
    cases wr <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
      exact ⟨Nat.le_trans (inferInstance : Costs b _ _).le (by omega)⟩
  exact hc.le


instance costs_movqTo {b₀ : CodeBuf} {n : Nat} (b : CodeBuf) (xmm : UInt8) (gpr : X64Reg)
    [h : Costs b₀ b n] : Costs b₀ (emitMovqXmmFromGpr b xmm gpr) (n + 16) :=
  h.step (by
    rcases b with ⟨bytes, pcs, fx⟩; unfold emitMovqXmmFromGpr pushMovq
    dsimp only [CodeBuf.withBytes]; simp only [ByteArray.size_push]; omega)

instance costs_movqFrom {b₀ : CodeBuf} {n : Nat} (b : CodeBuf) (gpr : X64Reg) (xmm : UInt8)
    [h : Costs b₀ b n] : Costs b₀ (emitMovqGprFromXmm b gpr xmm) (n + 16) :=
  h.step (by
    rcases b with ⟨bytes, pcs, fx⟩; unfold emitMovqGprFromXmm pushMovq
    dsimp only [CodeBuf.withBytes]; simp only [ByteArray.size_push]; omega)

instance costs_callFixup {b₀ : CodeBuf} {n : Nat} (b : CodeBuf) (id : UInt32)
    [h : Costs b₀ b n] : Costs b₀ (emitCallFixup b id) (n + 16) :=
  h.step (by
    unfold emitCallFixup
    rw [emitRel32Fixup_size]
    have : (b.emitU8 0xE8).bytes.size = b.bytes.size + 1 := ByteArray.size_push
    omega)

instance costs_ite {b₀ x y : CodeBuf} {n m : Nat} {c : Prop} [Decidable c]
    [h1 : Costs b₀ x n] [h2 : Costs b₀ y m] : Costs b₀ (if c then x else y) (max n m) :=
  ⟨by have := h1.le; have := h2.le; split <;> omega⟩

/-! ### In-place patches cost nothing -/

/-- `y` is as long as `x`. -/
class SameSize (x y : ByteArray) : Prop where
  eq : y.size = x.size

instance SameSize.refl (x : ByteArray) : SameSize x x := ⟨rfl⟩

instance sameSize_set {x y : ByteArray} (k : Nat) (v : UInt8) [h : SameSize x y] :
    SameSize x (y.set! k v) := ⟨by rw [CodeBuf.byteArray_size_set!]; exact h.eq⟩

instance sameSize_patch32 {x y : ByteArray} (k t : Nat) [h : SameSize x y] :
    SameSize x (patchRel32At y k t) :=
  ⟨by unfold patchRel32At CodeBuf.patchI32LE; dsimp only; rw [CodeBuf.patchU32LE_size]; exact h.eq⟩

instance sameSize_patch8 {x y : ByteArray} (k t : Nat) [h : SameSize x y] :
    SameSize x (patchRel8At y k t) := by
  unfold patchRel8At; infer_instance

instance costs_patched {b₀ b : CodeBuf} {n : Nat} (y : ByteArray) [h : Costs b₀ b n]
    [hp : SameSize b.bytes y] : Costs b₀ ⟨y, b.pcOffs, b.fixupData⟩ n :=
  ⟨by change y.size ≤ _; rw [hp.eq]; exact h.le⟩

instance costs_withBytes {b₀ b : CodeBuf} {n : Nat} (f : ByteArray → ByteArray)
    [h : Costs b₀ b n] [hp : SameSize b.bytes (f b.bytes)] : Costs b₀ (b.withBytes f) n :=
  ⟨by rcases b with ⟨x, _, _⟩; change (f x).size ≤ _; rw [hp.eq]; exact h.le⟩

/-! ### The shared helpers -/

theorem Costs.mono {b₀ b : CodeBuf} {n m : Nat} (h : Costs b₀ b n) (hm : n ≤ m) :
    Costs b₀ b m := ⟨Nat.le_trans h.le (Nat.add_le_add_left hm _)⟩

instance costs_initRegionSlot {b₀ : CodeBuf} {n : Nat} (b : CodeBuf) (tblOff : Int32) (tag : Nat)
    (ctxBase : X64Reg) (p l : Int32) (chk : Bool) (tblBase : X64Reg) [h : Costs b₀ b n] :
    Costs b₀ (emitX64InitRegionSlot b tblOff tag ctxBase p l chk tblBase) (n + 256) := by
  refine h.step ?_
  have key : ∀ c : Bool, (emitX64InitRegionSlot b tblOff tag ctxBase p l c tblBase).bytes.size ≤
      b.bytes.size + 256 := by
    intro c
    unfold emitX64InitRegionSlot
    cases c <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
      exact Nat.le_trans (inferInstance : Costs b _ _).le (Nat.add_le_add_left (by decide) _)
  exact key chk

theorem costs_refresh (ver : Version) (cfg : AgaveConfig) (b : CodeBuf) (c t : X64Reg)
    (ro wr : Int32) :
    Costs b (emitRet (emitX64InitRegionTables ver cfg b c ro wr t)) 4096 := by
  unfold emitX64InitRegionTables
  dsimp only [List.foldl]
  exact Costs.mono inferInstance (by decide)

theorem costs_extFast (wr : Bool) (b : CodeBuf) (off : Int32) :
    Costs b (emitX64ExtFast wr b off) 4096 := by
  unfold emitX64ExtFast
  cases wr <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
    exact Costs.mono inferInstance (by decide)

theorem costs_translate (ver : Version) (cfg : AgaveConfig) (wr : Bool) (b : CodeBuf)
    (r? : Option UInt32) : Costs b (emitX64TranslateHelper ver cfg wr b r?) 16384 := by
  unfold emitX64TranslateHelper
  cases wr <;> cases r? <;> by_cases hs : cfg.stackFrameSize > 0 <;>
    cases hg : cfg.enableStackFrameGaps <;>
    simp only [hs, Bool.and_true, Bool.and_false, decide_true,
      decide_false, Bool.false_eq_true, ↓reduceIte] <;>
    exact Costs.mono inferInstance (by decide)

/-! ### The size of a program without cold machinery -/

theorem label_facts (s : EmitState) (tid : UInt32) (f : CodeBuf → CodeBuf) :
    ((s.markTargetHere tid).withCb f).cb = f s.cb ∧
    ((s.markTargetHere tid).withCb f).targetOffs.size = s.targetOffs.size ∧
    ((s.markTargetHere tid).withCb f).hasWinExtLoad = s.hasWinExtLoad ∧
    ((s.markTargetHere tid).withCb f).hasWinExtStore = s.hasWinExtStore ∧
    ((s.markTargetHere tid).withCb f).coldRawPool = s.coldRawPool ∧
    ((s.markTargetHere tid).withCb f).faultDescs = s.faultDescs := by
  rw [withCb_cb, withCb_tasks, markTargetHere_cb, mark_size]
  refine ⟨rfl, rfl, ?_, ?_, (mark_tasks s tid).2.2.2.2.2, (mark_tasks s tid).2.2.2.2.1⟩ <;>
    (rcases s with ⟨⟨_, _, _, _, _, _, _, _, _, _⟩, _⟩
     simp only [EmitState.markTargetHere, EmitState.setTargetOff]
     split <;> rfl)

theorem label_facts_of {s t : EmitState} {tid : UInt32} {f : CodeBuf → CodeBuf}
    (ht : t = (s.markTargetHere tid).withCb f) :
    t.cb = f s.cb ∧ t.targetOffs.size = s.targetOffs.size ∧ t.hasWinExtLoad = s.hasWinExtLoad ∧
    t.hasWinExtStore = s.hasWinExtStore ∧ t.coldRawPool = s.coldRawPool ∧
    t.faultDescs = s.faultDescs := by rw [ht]; exact label_facts s tid f

attribute [local irreducible] sFault sOverrun sEpilogue sFaultShared sOocPure sRefresh sLoad
  sStore sSyscall sExtLoad sExtStore sRunEntry sMidEntry sCore sFaultTable sPool sEnd

theorem faultTable_size (fds : Array FaultDesc) (b : CodeBuf) :
    (fds.foldl (fun acc fd => ((acc.emitU32LE fd.haltPc).emitU16LE fd.cuRefund).emitU8
      fd.exitCode |>.emitU8 fd.auxInfo) b).bytes.size = b.bytes.size + 8 * fds.size := by
  rw [← Array.foldl_toList, ← Array.length_toList]
  generalize fds.toList = l
  induction l generalizing b with
  | nil => rfl
  | cons a l ih =>
    rw [List.foldl_cons, ih, List.length_cons]
    have : (((b.emitU32LE a.haltPc).emitU16LE a.cuRefund).emitU8 a.exitCode |>.emitU8
        a.auxInfo).bytes.size = b.bytes.size + 8 := by
      rcases b with ⟨x, _, _⟩
      simp [CodeBuf.emitU8, CodeBuf.emitU16LE, CodeBuf.emitU32LE, ByteArray.size_push]
    omega

/-- The size of the image and of the table of target ids, for a program whose emission in front of the shared
    helpers is small. -/
theorem size_of_small (ir : PackedIrProg) (plan : MachPlan) (hcr : plan.hasCallReg = false)
    (hsy : plan.hasSyscalls = false)
    (h1 : (sOocPure ir (drvInp plan)).cb.bytes.size ≤ 2 ^ 20)
    (h2 : (sOocPure ir (drvInp plan)).targetOffs.size ≤ 2 ^ 20)
    (h3 : (sOocPure ir (drvInp plan)).hasWinExtLoad = false)
    (h4 : (sOocPure ir (drvInp plan)).hasWinExtStore = false)
    (h5 : (sOocPure ir (drvInp plan)).coldRawPool.refs.isEmpty = true)
    (h6 : (sOocPure ir (drvInp plan)).coldRawPool.words.size ≤ 2 ^ 20)
    (h7 : (sOocPure ir (drvInp plan)).faultDescs.size ≤ 2 ^ 20) :
    (compileX64CodeBuf ir plan).1.bytes.size < 2 ^ 24 ∧ (compileX64CodeBuf ir plan).2.size < 2 ^ 32 := by
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := label_facts_of (t := sRefresh ir (drvInp plan))
    (s := sOocPure ir (drvInp plan)) (tid := (drvTargets ir (drvInp plan)).refreshWinTables)
    (f := fun b => emitRet (emitX64InitRegionTables
      ir.version plan.cfg b rdi frameOffRoWinTbl frameOffWrWinTbl rsi))
    (by unfold sRefresh refreshPhase; rfl)
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := label_facts_of (t := sLoad ir (drvInp plan))
    (s := sRefresh ir (drvInp plan)) (tid := (drvTargets ir (drvInp plan)).translateLoad)
    (f := fun b => emitX64TranslateHelper ir.version
      plan.cfg false (emitX64ExtFast false b (frameOffCtx + 16)) none)
    (by unfold sLoad loadPhase; rfl)
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := label_facts_of (t := sStore ir (drvInp plan))
    (s := sLoad ir (drvInp plan)) (tid := (drvTargets ir (drvInp plan)).translateStore)
    (f := fun b => emitX64TranslateHelper ir.version
      plan.cfg true (emitX64ExtFast true b (frameOffCtx + 16))
      (some (drvTargets ir (drvInp plan)).refreshWinTables))
    (by unfold sStore storePhase; rfl)
  have hcr' : (drvInp plan).info.hasCallReg = false := hcr
  have hsy' : (drvInp plan).info.hasSyscalls = false := hsy
  have d1 : sSyscall ir (drvInp plan) = sStore ir (drvInp plan) := by
    unfold sSyscall syscallPhase; rw [hsy']; rfl
  have d2 : sExtLoad ir (drvInp plan) = sStore ir (drvInp plan) := by
    unfold sExtLoad extLoadPhase; rw [d1, c3, b3, a3, h3]; rfl
  have d3 : sExtStore ir (drvInp plan) = sStore ir (drvInp plan) := by
    unfold sExtStore extStorePhase; rw [d2, c4, b4, a4, h4]; rfl
  have hr : hasRuns (sStore ir (drvInp plan)) = false := by
    unfold hasRuns; rw [c5, b5, a5, h5]; rfl
  have d4 : sRunEntry ir (drvInp plan) = sStore ir (drvInp plan) := by
    unfold sRunEntry runEntryPhase; rw [d3, hr]; rfl
  have d5 : sMidEntry ir (drvInp plan) = sStore ir (drvInp plan) := by
    unfold sMidEntry midEntryPhase; rw [d4, hcr']; rfl
  have d6 : sCore ir (drvInp plan) = sStore ir (drvInp plan) := by
    unfold sCore corePhase; rw [d3, d5, hr, hcr']; rfl
  obtain ⟨e1, e2, _, _, e5, _⟩ := label_facts_of (t := sFaultTable ir (drvInp plan))
    (s := sStore ir (drvInp plan)) (tid := (drvTargets ir (drvInp plan)).faultTable)
    (f := fun b => (sStore ir (drvInp plan)).faultDescs.foldl
        (fun acc fd => ((acc.emitU32LE fd.haltPc).emitU16LE fd.cuRefund).emitU8
          fd.exitCode |>.emitU8 fd.auxInfo) b)
    (by unfold sFaultTable faultTablePhase; dsimp only; rw [d6, (mark_tasks _ _).2.2.2.2.1])
  obtain ⟨g1, g2, _, _, _, _⟩ := label_facts_of (t := sPool ir (drvInp plan))
    (s := sFaultTable ir (drvInp plan)) (tid := (drvTargets ir (drvInp plan)).coldRawPool)
    (f := fun b => (b.emitByteArray (sFaultTable ir (drvInp plan)).coldRawPool.words).emitByteArray
        (sFaultTable ir (drvInp plan)).coldRawPool.refs)
    (by unfold sPool poolPhase; dsimp only; rw [(mark_tasks _ _).2.2.2.2.2])
  have k : sEnd ir (drvInp plan) = (sPool ir (drvInp plan)).markTargetHere
      (drvTargets ir (drvInp plan)).pcTable := by
    unfold sEnd pcTablePhase; dsimp only; rw [hcr']; rfl
  have q1 := (costs_refresh ir.version plan.cfg (sOocPure ir (drvInp plan)).cb rdi rsi
    frameOffRoWinTbl frameOffWrWinTbl).le
  have q2 := (costs_extFast false (sRefresh ir (drvInp plan)).cb (frameOffCtx + 16)).le
  have q3 := (costs_translate ir.version plan.cfg false
    (emitX64ExtFast false (sRefresh ir (drvInp plan)).cb (frameOffCtx + 16)) none).le
  have q4 := (costs_extFast true (sLoad ir (drvInp plan)).cb (frameOffCtx + 16)).le
  have q5 := (costs_translate ir.version plan.cfg true
    (emitX64ExtFast true (sLoad ir (drvInp plan)).cb (frameOffCtx + 16))
    (some (drvTargets ir (drvInp plan)).refreshWinTables)).le
  replace a1 := congrArg (fun b : CodeBuf => b.bytes.size) a1
  replace b1 := congrArg (fun b : CodeBuf => b.bytes.size) b1
  replace c1 := congrArg (fun b : CodeBuf => b.bytes.size) c1
  replace e1 := congrArg (fun b : CodeBuf => b.bytes.size) e1
  replace g1 := congrArg (fun b : CodeBuf => b.bytes.size) g1

  rw [faultTable_size, c6, b6, a6] at e1
  have hrefs : (sOocPure ir (drvInp plan)).coldRawPool.refs.size = 0 := by
    simpa [ByteArray.isEmpty] using h5
  have g1' : (sPool ir (drvInp plan)).cb.bytes.size = (sFaultTable ir (drvInp plan)).cb.bytes.size +
      (sOocPure ir (drvInp plan)).coldRawPool.words.size +
      (sOocPure ir (drvInp plan)).coldRawPool.refs.size := by
    rw [g1, e5, c5, b5, a5]
    generalize (sFaultTable ir (drvInp plan)).cb = b
    rcases b with ⟨x, _, _⟩
    simp [CodeBuf.emitByteArray, ByteArray.size_append]
  constructor
  · rw [(compiled_cb ir plan).1, k, markTargetHere_cb]
    omega
  · rw [final_size, k, mark_size]
    omega

/-- **A program with no indirect call, syscall, external window or cold run fits**, given the
    evaluated size of everything in front of the window-table refresh. -/
theorem fits_of_small (ir : PackedIrProg) (plan : MachPlan) (hcr : plan.hasCallReg = false)
    (hsy : plan.hasSyscalls = false)
    (h1 : (sOocPure ir (drvInp plan)).cb.bytes.size ≤ 2 ^ 20)
    (h2 : (sOocPure ir (drvInp plan)).targetOffs.size ≤ 2 ^ 20)
    (h3 : (sOocPure ir (drvInp plan)).hasWinExtLoad = false)
    (h4 : (sOocPure ir (drvInp plan)).hasWinExtStore = false)
    (h5 : (sOocPure ir (drvInp plan)).coldRawPool.refs.isEmpty = true)
    (h6 : (sOocPure ir (drvInp plan)).coldRawPool.words.size ≤ 2 ^ 20)
    (h7 : (sOocPure ir (drvInp plan)).faultDescs.size ≤ 2 ^ 20) : DriverFits ir plan :=
  let ⟨h, h'⟩ := size_of_small ir plan hcr hsy h1 h2 h3 h4 h5 h6 h7
  ⟨Nat.lt_trans h (by decide), h'⟩

#trjitt_verify_axioms size_of_small
#trjitt_verify_axioms fits_of_small

/-! ## A compiled program -/

namespace Covered

open Trjitt.Ir
open Trjitt.Backend.X64SliceSim
open Trjitt.Backend.X64Rel

/-- `mov64 r0, 7; add64 r0, r1; ja +1; exit; exit`. The block `[0, 3)` ends in a jump over the
    first `exit`. -/
def text : ByteArray := ByteArray.mk #[
  0xb7, 0x00, 0x00, 0x00, 0x07, 0x00, 0x00, 0x00, -- 0: mov64 r0, 7
  0x0f, 0x10, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, -- 1: add64 r0, r1
  0x05, 0x00, 0x01, 0x00, 0x00, 0x00, 0x00, 0x00, -- 2: ja +1
  0x95, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, -- 3: exit
  0x95, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00] -- 4: exit

theorem accepted :
    (verifyProgramWithConfig .v3 text 0 (.forVersion .v3)).toOption.isSome = true := by
  decide +kernel

def prog : VerifiedProgram :=
  (verifyProgramWithConfig .v3 text 0 (.forVersion .v3)).toOption.get accepted

theorem verified : verifyProgramWithConfig .v3 text 0 (.forVersion .v3) = .ok prog := by
  have key : ∀ (x : Except VerifyError VerifiedProgram) (h : x.toOption.isSome = true),
      x = .ok (x.toOption.get h) := by
    intro x h; cases x with
    | ok p => rfl
    | error e => cases h
  exact key _ accepted

/-- The program after the production optimizer, and its production plan. -/
def ir : PackedIrProg := cabiOptPass.run (liftVerifiedProgramWithRaw prog text)
def cfg : CfgSummary := FastFrontend.buildBlockBoundsCfg ir
def plan : MachPlan := buildMachPlan ir cfg

theorem shape : plan.blocks.size = 2 ∧ plan.blocks[0]!.startPc.toNat = 0 ∧
    plan.blocks[0]!.endPc.toNat = 3 ∧ plan.blocks[0]!.blockMaxCu.toNat = 3 ∧ ir.numSlots = 5 ∧
    plan.hasCallReg = false ∧ plan.hasSyscalls = false ∧
    ir.getSlot 0 = .alu64Imm .mov 0 7 ∧ ir.getSlot 1 = .alu64Reg .add 0 1 ∧
    ir.getSlot 2 = .ja 1 := by decide +kernel

/-- The driver's state in front of the shared helpers, evaluated. -/
theorem front : (sOocPure ir (drvInp plan)).cb.bytes.size ≤ 2 ^ 20 ∧
    (sOocPure ir (drvInp plan)).targetOffs.size ≤ 2 ^ 20 ∧
    (sOocPure ir (drvInp plan)).hasWinExtLoad = false ∧
    (sOocPure ir (drvInp plan)).hasWinExtStore = false ∧
    (sOocPure ir (drvInp plan)).coldRawPool.refs.isEmpty = true ∧
    (sOocPure ir (drvInp plan)).coldRawPool.words.size ≤ 2 ^ 20 ∧
    (sOocPure ir (drvInp plan)).faultDescs.size ≤ 2 ^ 20 := by decide +kernel

theorem fits : DriverFits ir plan := by
  obtain ⟨_, _, _, _, _, h1, h2, _⟩ := shape
  obtain ⟨a, b, c, d, e, f, g⟩ := front
  exact fits_of_small ir plan h1 h2 a b c d e f g

theorem block0 : clearAt ir (drvInp plan) 0 = 0 ∧
    (LoopSuperblock.select? ir ((drvInp plan).block 0) (kindAt ir (drvInp plan) 0)).isNone = true ∧
    ((drvInp plan).block 0).slices.isEmpty = true ∧ machPlanEndsUnit ir plan 0 = false ∧
    machPlanEndsUnit ir plan 1 = false ∧
    ((drvInp plan).block 0).endPc.toNat = 3 := by decide +kernel

theorem wf : PackedIrWf ir :=
  cabiOptPass.wf _ (verifyProgramWithConfig_liftWithRaw_wf _ _ _ _ _ verified)

open ZellicX86 in
/-- **`coveredBlock_compiled` applies to this program**: from a funded state at the image offset
    of pc 0, the machine runs block 0 to the image offset of pc 4. No premise about the
    program, its plan or the driver is left; what remains is the state relation at entry and
    what the caller wants at the exit. -/
theorem trace (a : X64Arch) (base : Addr) (L : X64Site) (sys : SyscallHandler)
    {entry : PackedIrState → X64Arch.MachineState → Prop}
    {halt : ExitCode → VmState → X64Arch.MachineState → Prop}
    {st : PackedIrState} {ms : X64Arch.MachineState} (hpc : st.vm.pc = 0)
    (hcold : st.coldMidBlock = false) (hfund : 3 ≤ st.vm.cu.toInt)
    (hrel : X64Boundary ms.1 st 0)
    (hat : X64At a.profile.feat base (compileX64 ir plan).code (finalAt ir plan 0) ms.1)
    (hI : Inv a.profile.feat L st ms.1)
    (hentry : ∀ (st' : PackedIrState) (mt : X64Arch.MachineState),
      st'.vm.pc = 4 → st'.coldMidBlock = false → X64Boundary mt.1 st' 0 →
      X64At a.profile.feat base (compileX64 ir plan).code (finalAt ir plan 4) mt.1 →
      Inv a.profile.feat L st' mt.1 → entry st' mt) :
    ∃ (k : Nat) (mt : X64Arch.MachineState), StepN a.machine k ms mt ∧
      CfgTraceSim.CfgTrace a.machine Bnd ir plan sys entry halt 3 st mt := by
  obtain ⟨s1, s2, s3, s4, s5, _, _, o0, o1, o2⟩ := shape
  obtain ⟨b1, b2, b3, e0, e1, e2⟩ := block0
  have hid : jumpId ir 4 = 4 := by unfold jumpId; rw [s5]; rfl
  have run1 : Run (coveredIn plan) ir (blockEnv (hotPlan (drvInp plan)) ((drvInp plan).block 0)
      (drvXmm ir (drvInp plan))) 1 1 2 2 1 := by
    have h := Run.cons (frag := coveredIn plan) (ir := ir)
      (env := blockEnv (hotPlan (drvInp plan)) ((drvInp plan).block 0) (drvXmm ir (drvInp plan)))
      (pc := 1) (cu := 1) (pcEnd := 2) (cuEnd := 2) (len := 0)
      (by change 1 < ((drvInp plan).block 0).endPc.toNat; rw [e2]; decide) (by rw [s5]; decide)
      ⟨by rw [o1]; exact .alu64Reg .add 0 1 trivial trivial, e1⟩
    rw [o1] at h
    exact h (.nil 2 2)
  have run0 : Run (coveredIn plan) ir (blockEnv (hotPlan (drvInp plan)) ((drvInp plan).block 0)
      (drvXmm ir (drvInp plan))) 0 0 2 2 2 := by
    have h := Run.cons (frag := coveredIn plan) (ir := ir)
      (env := blockEnv (hotPlan (drvInp plan)) ((drvInp plan).block 0) (drvXmm ir (drvInp plan)))
      (pc := 0) (cu := 0) (pcEnd := 2) (cuEnd := 2) (len := 1)
      (by change 0 < ((drvInp plan).block 0).endPc.toNat; rw [e2]; decide) (by rw [s5]; decide)
      ⟨by rw [o0]; exact .mov64Imm 0 7, e0⟩
    rw [o0] at h
    exact h run1
  have h := coveredBlock_compiled a base L ir cfg wf fits (i := 0) (by
      change 0 < plan.blocks.size; rw [s1]; decide)
    (pcJ := 2) (cuJ := 2) (len := 2) (off := 1) sys (entry := entry) (halt := halt) (st := st)
    (ms := ms) b1 (Option.isNone_iff_eq_none.mp b2) b3
    (by change Run _ _ _ plan.blocks[0]!.startPc.toNat 0 2 2 2; rw [s2]; exact run0) o2
    (by change 2 < plan.blocks[0]!.endPc.toNat; rw [s3]; decide)
    (by change plan.blocks[0]!.endPc.toNat ≤ 3; rw [s3]; decide)
    (by change 3 ≤ plan.blocks[0]!.blockMaxCu.toNat; rw [s4]; decide)
    (by change plan.blocks[0]!.blockMaxCu.toNat < _; rw [s4]; decide)
    (by change _ = plan.blocks[0]!.startPc.toNat; rw [s2]; exact hpc) hcold
    (by change (plan.blocks[0]!.blockMaxCu.toNat : Int) ≤ _; rw [s4]; exact hfund) hrel
    (by
      change X64At _ _ (compileX64 ir plan).code
        (finalAt ir plan plan.blocks[0]!.startPc.toNat) _
      rw [s2]; exact hat) hI
    (fun st' mt h1 h2 h3 h4 h5 => hentry st' mt h1 h2 h3
      (by
        change X64At _ _ (compileX64 ir plan).code (finalAt ir plan (jumpId ir 4)) _ at h4
        rw [hid] at h4; exact h4) h5)
  change ∃ k mt, _ ∧ CfgTraceSim.CfgTrace _ _ _ _ _ _ _ plan.blocks[0]!.blockMaxCu.toNat _ _ at h
  rw [s4] at h
  exact h

#trjitt_verify_axioms trace

end Covered

end Trjitt.Backend.X64DriverTotal
