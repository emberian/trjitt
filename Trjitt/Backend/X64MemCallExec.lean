-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Backend.X64MemCallWhole
import Trjitt.Backend.X64MemCallFind
import Trjitt.Backend.X64MemCallBodies
import Trjitt.Backend.X64MemCallVals
import Trjitt.Backend.X64MemSpans

/-!
# Routine-Level Execution of `X64MemCall` (`Trjitt.Backend.X64MemCallExec`)

Composes the verified constant-length (`X64MemCallAsm`, `X64MemCallFind`, `X64MemCallBodies`) and
variable-length (`X64MemCallWhole`) routine components into a single top-level theorem
`memCall_exec`: executing `memCallItems k deepest bias load store pro` from `J = off stub` either:
1. **Refuses** and jumps to `off pro` with `FastW env hp` and `Keep [rax, rcx, rdx]` (preserving
   `rcx` untouched whenever `dep + 1 ≥ maxD`), or
2. **Answers** `copy`/`move`, `set`, or `cmp` in place and returns to `[hp]` (`rsp = hp + 8`) with
   the exact register, compute-unit, and host-memory effects matching `X64MemHandler`.
-/

namespace Trjitt.Backend.X64MemCall
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

open BitVec ZellicX86 Trjitt.Sbpf Trjitt.Ir
open Trjitt.Tactics Trjitt.Tactics.ZellicX86Sim Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Encoder Trjitt.Emit.X64Step Trjitt.Emit.X64Stepper
open Trjitt.Emit.MemAndCallSim
open Trjitt.Backend Trjitt.Backend.BitVecBridges Trjitt.Backend.X64IsaLemmas
open Trjitt.Backend.X64CodeBuf Trjitt.Backend.X64EmitOps Trjitt.Backend.X64Emit
open Trjitt.Backend.X64HostOracle
open Trjitt.Backend.X64XmmProofs (movqXmmFromGprBytes movqGprFromXmmBytes)
open Trjitt.Backend.X64StoreFault Trjitt.Backend.X64CallKit
open Trjitt.Backend.X64SsePubkey (movupsRm)
open Trjitt.Backend.X64MemFill (movupsMr InBuf FillOk Fill SrcOk toBytesLE_getElem filled_write)
open Trjitt.Backend.X64MemRoutine (Asm resolve labelAt toward At keep_set addr_up addr_down aimAsm
  memLeave memLimit lMiss lDone look viaExt copyMove setFill cmpDiff Diff
  Regs Lies lies_of_winPtr lies_apart Looking bsf64rr)
open Trjitt.Backend.X64OpSimMem (WinPtr step_mov32mi)

/-! ## 1. Outcome Specification & Label/Length Helpers -/

/-- Outcome of executing a shared memory-wrapper routine from `J` (right after `CALL stub`). -/
inductive MemOutcome (prof : Profile) (ver : Version) (env : HostEnv) (HL : HostLayout)
    (m : GuestMem) (k : Key) (pro : UInt32) (off : UInt32 → Nat)
    (hp dep maxD : Nat) (r10 : UInt64) (s0 : State) (s' : State) (policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop := by table_policy) : Prop
  /-- Refused and jumped to `off pro`. `rcx` is untouched whenever `dep + 1 ≥ maxD`. -/
  | refused (g' : Gprs) (mem' : ZellicX86.Memory) (vec' : VecRegs) (cf' zf' : Bool)
      (is : Is s0.cpu.pkru s0.cpu.rflags.df s' ⟨Addr.add env.code.base (off pro), g', mem', vec', cf', zf'⟩)
      (fr : MemFrame (FastW env hp) s0.proc.mm.mem mem')
      (kg : Keep [rax, rcx, rdx] s0.cpu.gpr g')
      (hrcx : dep + 1 ≥ maxD → g'.get rcx = s0.cpu.gpr.get rcx)
  /-- Answered `copy`/`move`: copied `n` non-overlapping bytes `S → D`, debited `14`, set `r0 := r1`, returned. -/
  | copied (hk : k.kind = .copy ∨ k.kind = .move)
      (sC : State) (D S : Addr) (n : Nat)
      (hleave : rd64 s0.proc.mm.mem (Addr.add env.ctx 0xC0) = memLeaveWord)
      (hdep : dep + 1 < maxD)
      (hcu : 14 ≤ (s0.cpu.gpr.get r15).toNat)
      (hn0 : 0 < n) (hn : n < 2750) (hr3 : (s0.cpu.gpr.get r8).toNat = n)
      (hapart : (s0.cpu.gpr.get rdi).toNat + n ≤ (s0.cpu.gpr.get rsi).toNat ∨
                (s0.cpu.gpr.get rsi).toNat + n ≤ (s0.cpu.gpr.get rdi).toNat)
      (frC : MemFrame (FastW env hp) s0.proc.mm.mem sC.proc.mm.mem)
      (hpkC : sC.cpu.pkru = s0.cpu.pkru)
      (hmC : GuestMapped ver prof.feat env HL m sC)
      (hEC : EnvOk prof.feat env sC)
      (wD : WinPtr HL m (s0.cpu.gpr.get rdi).toNat n true D)
      (wS : WinPtr HL m (s0.cpu.gpr.get rsi).toNat n false S)
      (g' : Gprs) (mem' : ZellicX86.Memory) (vec' : VecRegs) (cf' zf' : Bool)
      (is : Is s0.cpu.pkru s0.cpu.rflags.df s' ⟨rd64 s0.proc.mm.mem (Addr.add env.stack.base hp), g', mem', vec', cf', zf'⟩)
      (fr : MemFrame (InBuf D n) sC.proc.mm.mem mem')
      (hv : ∀ i, i < n → mem'.readByte (D.add i) = sC.proc.mm.mem.readByte (S.add i))
      (kg : Keep [rax, rcx, rdx, rbx, rsp, r15] s0.cpu.gpr g')
      (hsp : g'.get rsp = Addr.add env.stack.base (hp + 8))
      (hr0 : g'.get rbx = s0.cpu.gpr.get rdi)
      (h15 : g'.get r15 = s0.cpu.gpr.get r15 - 14)
  /-- Answered `set`: filled `n` bytes at `D` with `r2 & 0xFF`, debited `15`, set `r2 := r2 & 0xFF`, `r0 := r1`, returned. -/
  | filled (hk : k.kind = .set)
      (sC : State) (D : Addr) (n : Nat)
      (hleave : rd64 s0.proc.mm.mem (Addr.add env.ctx 0xC0) = memLeaveWord)
      (hdep : dep + 1 < maxD)
      (hcu : 15 ≤ (s0.cpu.gpr.get r15).toNat)
      (hn0 : 0 < n) (hn : n < 2750) (hr3 : (s0.cpu.gpr.get r8).toNat = n)
      (frC : MemFrame (FastW env hp) s0.proc.mm.mem sC.proc.mm.mem)
      (hpkC : sC.cpu.pkru = s0.cpu.pkru)
      (hmC : GuestMapped ver prof.feat env HL m sC)
      (hEC : EnvOk prof.feat env sC)
      (wD : WinPtr HL m (s0.cpu.gpr.get rdi).toNat n true D)
      (g' : Gprs) (mem' : ZellicX86.Memory) (vec' : VecRegs) (cf' zf' : Bool)
      (is : Is s0.cpu.pkru s0.cpu.rflags.df s' ⟨rd64 s0.proc.mm.mem (Addr.add env.stack.base hp), g', mem', vec', cf', zf'⟩)
      (fr : MemFrame (InBuf D n) sC.proc.mm.mem mem')
      (hv : ∀ i, i < n → mem'.readByte (D.add i) = (s0.cpu.gpr.get rsi).setWidth 8)
      (kg : Keep [rax, rcx, rdx, rbx, rsi, rsp, r15] s0.cpu.gpr g')
      (hsp : g'.get rsp = Addr.add env.stack.base (hp + 8))
      (hr0 : g'.get rbx = s0.cpu.gpr.get rdi)
      (hr2 : g'.get rsi = s0.cpu.gpr.get rsi &&& 255#64)
      (h15 : g'.get r15 = s0.cpu.gpr.get r15 - 15)
  /-- Answered `cmp`: zeroed `[r10 + 4092]`, compared `n` bytes `A` vs `B`, stored `r`, debited `18`, set `r0`, `r4`, returned. -/
  | compared (hk : k.kind = .cmp)
      (sC : State) (A B D_res : Addr) (n : Nat) (r : BitVec 32)
      (hleave : rd64 s0.proc.mm.mem (Addr.add env.ctx 0xC0) = memLeaveWord)
      (hdep : dep + 1 < maxD)
      (hcu : 18 ≤ (s0.cpu.gpr.get r15).toNat)
      (halign : r10.toNat % 4 = 0)
      (hn0 : 0 < n) (hn : n < 2750) (hr3 : (s0.cpu.gpr.get r8).toNat = n)
      (frC : MemFrame (FastW env hp) s0.proc.mm.mem sC.proc.mm.mem)
      (hpkC : sC.cpu.pkru = s0.cpu.pkru)
      (hmC : GuestMapped ver prof.feat env HL m sC)
      (hEC : EnvOk prof.feat env sC)
      (wA : WinPtr HL m (s0.cpu.gpr.get rdi).toNat n false A)
      (wB : WinPtr HL m (s0.cpu.gpr.get rsi).toNat n false B)
      (wR : WinPtr HL m (r10 + 4092).toNat 4 true D_res)
      (g' : Gprs) (mem1 mem2 mem3 : ZellicX86.Memory) (vec' : VecRegs) (cf' zf' : Bool)
      (fr1 : MemFrame (InBuf D_res 4) sC.proc.mm.mem mem1)
      (hz1 : ∀ i, i < 4 → mem1.readByte (D_res.add i) = 0)
      (hdiff : Diff (fun i => mem1.readByte (A.add i)) (fun i => mem1.readByte (B.add i)) n r)
      (fr2 : MemFrame (InBuf D_res 4) mem1 mem2)
      (hv2 : ∀ i, i < 4 → mem2.readByte (D_res.add i) = (r >>> (8 * i)).setWidth 8)
      (fr3 : MemFrame (FastW env hp) mem2 mem3)
      (is : Is s0.cpu.pkru s0.cpu.rflags.df s' ⟨rd64 s0.proc.mm.mem (Addr.add env.stack.base hp), g', mem3, vec', cf', zf'⟩)
      (kg : Keep [rax, rcx, rdx, rbx, r9, rsp, r15] s0.cpu.gpr g')
      (hsp : g'.get rsp = Addr.add env.stack.base (hp + 8))
      (hr0 : g'.get rbx = r.signExtend 64)
      (hr4 : g'.get r9 = (r10 + 4092).toBitVec)
      (h15 : g'.get r15 = s0.cpu.gpr.get r15 - 18)

private theorem ofNat_toNat64 (x : BitVec 64) : BitVec.ofNat 64 x.toNat = x :=
  BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt x.isLt])

private theorem keep_sub {a b : List X64Reg} {g1 g2 : Gprs} (h : Keep a g1 g2)
    (hs : ∀ r, r ∈ a → r ∈ b := by decide) : Keep b g1 g2 :=
  fun r hr => h r (fun ha => hr (hs r ha))

private theorem hasLbl_append (x : Nat) : ∀ (a b : List Asm),
    hasLbl x (a ++ b) = (hasLbl x a || hasLbl x b)
  | [], b => by simp [hasLbl]
  | .lbl l :: a, b => by simp [hasLbl, hasLbl_append, Bool.or_assoc]
  | .ins _ :: a, b | .jmp _ :: a, b | .jcc _ _ :: a, b | .call _ :: a, b => by
    simp [hasLbl, hasLbl_append]

private def lblsIn (lo hi : Nat) : List Asm → Bool
  | [] => true
  | .lbl l :: cs => (decide (lo ≤ l) && decide (l ≤ hi)) && lblsIn lo hi cs
  | _ :: cs => lblsIn lo hi cs

private theorem hasLbl_false_of_lblsIn (x lo hi : Nat) : ∀ (cs : List Asm),
    lblsIn lo hi cs = true → (x < lo ∨ hi < x) → hasLbl x cs = false
  | [], _, _ => rfl
  | .lbl l :: cs, h, hx => by
    simp only [lblsIn, Bool.and_eq_true, decide_eq_true_eq] at h
    have hne : (l == x) = false := beq_eq_false_iff_ne.mpr (by omega)
    simp only [hasLbl, hne, Bool.false_or]
    exact hasLbl_false_of_lblsIn x lo hi cs h.2 hx
  | .ins _ :: cs, h, hx | .jmp _ :: cs, h, hx | .jcc _ _ :: cs, h, hx | .call _ :: cs, h, hx =>
    hasLbl_false_of_lblsIn x lo hi cs h hx

private theorem labelAt_mid (x : Nat) (a b c : List Asm) (ha : hasLbl x a = false) (hb : hasLbl x b = true) :
    labelAt x 0 (a ++ b ++ c) = labelAt x (asmLen a) b := by
  simp only [List.append_assoc, labelAt_append, ha, Bool.false_eq_true, ↓reduceIte, hb, Nat.zero_add]

private theorem labelAt_at (x : Nat) (a b : List Asm) (ha : hasLbl x a = false) :
    labelAt x 0 (a ++ .lbl x :: b) = asmLen a := by
  simp only [labelAt_append, ha, Bool.false_eq_true, ↓reduceIte, Nat.zero_add, labelAt, beq_self_eq_true]

private theorem hasLbl_map_ins {α : Type} (x : Nat) (f : α → List Byte) : ∀ (l : List α),
    hasLbl x (l.map fun a => Asm.ins (f a)) = false
  | [] => rfl
  | _ :: l => hasLbl_map_ins x f l

private theorem hasLbl_movePieces (x : Nat) : ∀ (f : Nat) (ps : List Nat),
    hasLbl x (movePieces f ps) = false
  | 0, _ => rfl
  | f + 1, ps => by
    unfold movePieces
    split
    · rfl
    · rw [hasLbl_append, hasLbl_append, hasLbl_map_ins, hasLbl_map_ins, hasLbl_movePieces]
      rfl

private theorem hasLbl_moveBody (x n : Nat) (hx : x ≠ 60) : hasLbl x (moveBody n) = false := by
  unfold moveBody
  split
  · split <;> rfl
  · split
    · exact hasLbl_movePieces x 3 _
    · rw [hasLbl_append, hasLbl_append, hasLbl_append, hasLbl_movePieces]
      simp only [hasLbl, beq_eq_false_iff_ne.mpr (Ne.symm hx), Bool.or_false, Bool.false_or]
      split
      · rfl
      · split
        · rfl
        · exact hasLbl_movePieces x 1 _

private theorem hasLbl_setBody (x n : Nat) (c : UInt8) (hx : x ≠ 60) :
    hasLbl x (setBody n c) = false := by
  unfold setBody
  rw [hasLbl_append]
  have h1 : hasLbl x (if c == 0 then [.ins (xorps 0 0)]
      else [.ins (mov64ri rax (0x0101010101010101 * c.toUInt64)),
            .ins (movqXmmFromGprBytes 0 rax), .ins (punpcklqdq 0 0)]) = false := by
    split <;> rfl
  rw [h1, Bool.false_or]
  split
  · exact hasLbl_map_ins x _ _
  · rw [hasLbl_append]
    simp only [hasLbl, beq_eq_false_iff_ne.mpr (Ne.symm hx), Bool.false_or, Bool.or_false]
    split
    · rfl
    · split
      · rfl
      · exact hasLbl_map_ins x _ _

private theorem hasLbl_cmpBody_fst (x n : Nat) (res : Int32) :
    hasLbl x (cmpBody n res).1 = false := by
  have hfl : ∀ (l : List (Nat × Nat)),
      hasLbl x (l.map fun (d, i) =>
        [.ins (movupsRm (xmm (i + 1)) rdx (Int32.ofNat d)),
         .ins (movupsRm 7 rcx (Int32.ofNat d)),
         .ins (pcmpeqb (xmm (i + 1)) 7)] ++
        (if i == 0 then [] else [.ins (pand 1 (xmm (i + 1)))])).flatten = false := by
    intro l
    induction l with
    | nil => rfl
    | cons p l ih =>
      simp only [List.map_cons, List.flatten_cons, hasLbl_append, ih, Bool.or_false]
      split <;> simp [hasLbl, hasLbl_append]
  unfold cmpBody
  simp only [hasLbl_append, hasLbl, hfl, doneCmp, Bool.or_false, Bool.false_or]; rfl

private theorem hasLbl_cmpBody_snd (x n : Nat) (res : Int32) (h70 : x ≠ 70) (h71 : x ≠ 71) :
    hasLbl x (cmpBody n res).2 = false := by
  unfold cmpBody
  simp only [hasLbl_append, hasLbl, storeCmp, doneCmp,
    beq_eq_false_iff_ne.mpr (Ne.symm h70), beq_eq_false_iff_ne.mpr (Ne.symm h71),
    Bool.or_false, Bool.false_or]

private theorem hasLbl_find_fst (x : Nat) (va out : X64Reg) (sd : Side) (st : Bool) (n : Int32) (l : Nat)
    (hl1 : x ≠ l + 1) : hasLbl x (find va out sd st n l).1 = false := by
  cases sd with
  | frame => rfl
  | region i => rfl
  | any => simp [find, hasLbl, beq_eq_false_iff_ne.mpr (Ne.symm hl1)]

private theorem hasLbl_findExtWay (x : Nat) (va out : X64Reg) (st : Bool) (n disp : Int32)
    (lHere lMissWay lBack : Nat) (hl : x ≠ lHere) :
    hasLbl x (findExtWay va out st n disp lHere lMissWay lBack) = false := by
  unfold findExtWay
  simp only [hasLbl_append, hasLbl, beq_eq_false_iff_ne.mpr (Ne.symm hl), Bool.false_or, Bool.or_false]
  cases st <;> rfl

private theorem hasLbl_find_snd (x : Nat) (va out : X64Reg) (sd : Side) (st : Bool) (n : Int32) (l : Nat)
    (hl : x ≠ l) (hl20 : x ≠ l + 20) : hasLbl x (find va out sd st n l).2 = false := by
  cases sd with
  | frame => rfl
  | region i => rfl
  | any =>
    unfold find; dsimp only
    rw [hasLbl_append,
        hasLbl_findExtWay x va out st n ctxOffRegionGuess l (l + 20) (l + 1) hl,
        hasLbl_findExtWay x va out st n ctxOffRegionGuessHi (l + 20) lOut (l + 1) hl20]
    rfl

private theorem hasLbl_gate (x : Nat) : hasLbl x gate = false := rfl
private theorem hasLbl_depth (x : Nat) (d : UInt8) : hasLbl x (depth d) = false := rfl
private theorem hasLbl_budget (x u : Nat) : hasLbl x (budget u) = false := rfl
private theorem hasLbl_cmpAlign (x : Nat) : hasLbl x cmpAlign = false := rfl
private theorem hasLbl_overlap (x : Nat) (n : Int32) : hasLbl x (overlap n) = false := rfl
private theorem hasLbl_doneDst (x u : Nat) : hasLbl x (doneDst u) = false := rfl

private theorem hasLbl_look (x : Nat) (va out : X64Reg) (d : Int32) (ext back : Nat) (hb : x ≠ back) :
    hasLbl x (look va out d ext back) = false := by
  simp [look, hasLbl, beq_eq_false_iff_ne.mpr (Ne.symm hb)]

private theorem hasLbl_viaExt (x : Nat) (va out : X64Reg) (tid : UInt32) (ext back : Nat) (he : x ≠ ext) :
    hasLbl x (viaExt va out tid ext back) = false := by
  simp [viaExt, X64MemRoutine.frame, hasLbl, beq_eq_false_iff_ne.mpr (Ne.symm he)]

private theorem hasLbl_lOut_whole (kd : Kind) (d : UInt8) (res : Int32) (load store : UInt32) :
    hasLbl lOut (wholeCode kd d res load store) = false := by
  unfold wholeCode
  cases kd with
  | copy | move =>
    simp only [hasLbl_append, hasLbl_gate, hasLbl_depth, hasLbl_budget, hasLbl_doneDst,
      hasLbl_look lOut rdi rdx 136 20 21 (by decide), hasLbl_look lOut rsi rbx 56 22 23 (by decide),
      hasLbl_viaExt lOut rdi rdx store 20 21 (by decide), hasLbl_viaExt lOut rsi rbx load 22 23 (by decide),
      show hasLbl lOut copyMove = false by decide +kernel,
      X64MemRoutine.frame, hasLbl, Bool.false_or, Bool.or_false]
    decide
  | set =>
    simp only [hasLbl_append, hasLbl_gate, hasLbl_depth, hasLbl_budget, hasLbl_doneDst,
      hasLbl_look lOut rdi rdx 136 28 29 (by decide), hasLbl_viaExt lOut rdi rdx store 28 29 (by decide),
      show hasLbl lOut setFill = false by decide +kernel,
      X64MemRoutine.frame, hasLbl, Bool.false_or, Bool.or_false]
    decide
  | cmp =>
    simp only [hasLbl_append, hasLbl_gate, hasLbl_depth, hasLbl_budget, hasLbl_cmpAlign,
      hasLbl_look lOut rdi rdx 56 24 25 (by decide), hasLbl_look lOut rsi rbx 56 26 27 (by decide),
      hasLbl_viaExt lOut rdi rdx load 24 25 (by decide), hasLbl_viaExt lOut rsi rbx load 26 27 (by decide),
      show hasLbl lOut cmpDiff = false by decide +kernel,
      X64MemRoutine.frame, storeCmp, doneCmp, clearCmp, hasLbl, Bool.false_or, Bool.or_false]
    decide

private theorem hasLbl_lOut_code (k : Key) (d : UInt8) (bias : Nat) (load store : UInt32) :
    hasLbl lOut (code k d bias load store) = false := by
  unfold code; dsimp only
  split
  · exact hasLbl_lOut_whole k.kind d _ load store
  · cases k.kind with
    | copy | move =>
      have hd1 := hasLbl_find_fst lOut rdi rdx k.dst true (Int32.ofNat k.len.toNat) 80 (by decide)
      have hd2 := hasLbl_find_snd lOut rdi rdx k.dst true (Int32.ofNat k.len.toNat) 80 (by decide) (by decide)
      have hs1 := hasLbl_find_fst lOut rsi rcx k.src false (Int32.ofNat k.len.toNat) 82 (by decide)
      have hs2 := hasLbl_find_snd lOut rsi rcx k.src false (Int32.ofNat k.len.toNat) 82 (by decide) (by decide)
      have ho : hasLbl lOut (if k.apart then [] else overlap (Int32.ofNat k.len.toNat)) = false := by
        split <;> rfl
      simp only [hasLbl_append, hasLbl_gate, hasLbl_depth, hasLbl_budget, ho, hd1, hd2, hs1, hs2,
        hasLbl_moveBody lOut _ (by decide), hasLbl_doneDst, Bool.false_or]
    | set =>
      have hd1 := hasLbl_find_fst lOut rdi rdx k.dst true (Int32.ofNat k.len.toNat) 80 (by decide)
      have hd2 := hasLbl_find_snd lOut rdi rdx k.dst true (Int32.ofNat k.len.toNat) 80 (by decide) (by decide)
      simp only [hasLbl_append, hasLbl_gate, hasLbl_depth, hasLbl_budget, hd1, hd2,
        hasLbl_setBody lOut _ _ (by decide), hasLbl_doneDst, Bool.false_or]
    | cmp =>
      have hd1 := hasLbl_find_fst lOut rdi rdx k.dst false (Int32.ofNat k.len.toNat) 80 (by decide)
      have hd2 := hasLbl_find_snd lOut rdi rdx k.dst false (Int32.ofNat k.len.toNat) 80 (by decide) (by decide)
      have hs1 := hasLbl_find_fst lOut rsi rcx k.src false (Int32.ofNat k.len.toNat) 82 (by decide)
      have hs2 := hasLbl_find_snd lOut rsi rcx k.src false (Int32.ofNat k.len.toNat) 82 (by decide) (by decide)
      have hc1 := hasLbl_cmpBody_fst lOut k.len.toNat (Int32.ofNat (4092 + bias))
      have hc2 := hasLbl_cmpBody_snd lOut k.len.toNat (Int32.ofNat (4092 + bias)) (by decide) (by decide)
      simp only [hasLbl_append, hasLbl_gate, hasLbl_depth, hasLbl_budget, hasLbl_cmpAlign,
        hd1, hd2, hs1, hs2, hc1, hc2, Bool.false_or]

private theorem asmLen_aimAsm (l s : UInt32) : ∀ (cs : List Asm),
    asmLen (cs.map (aimAsm l s)) = asmLen cs
  | [] => rfl
  | .ins _ :: cs => by simp only [List.map_cons, aimAsm, asmLen_cons, Asm.len, asmLen_aimAsm]
  | .jmp _ :: cs => by simp only [List.map_cons, aimAsm, asmLen_cons, Asm.len, asmLen_aimAsm]
  | .jcc _ _ :: cs => by simp only [List.map_cons, aimAsm, asmLen_cons, Asm.len, asmLen_aimAsm]
  | .lbl _ :: cs => by simp only [List.map_cons, aimAsm, asmLen_cons, Asm.len, asmLen_aimAsm]
  | .call t :: cs => by simp only [List.map_cons, aimAsm, asmLen_cons, Asm.len, asmLen_aimAsm]

theorem code_len_le_any (k : Key) (d : UInt8) (bias : Nat) (load store : UInt32) :
    asmLen (code k d bias load store) ≤ 1531 := by
  rw [← code_aim k d bias load store, asmLen_aimAsm]
  exact Nat.le_trans (code_len_le k d bias) (by decide)

private theorem memCallItems_split {img : ByteArray} {off : UInt32 → Nat} {J : Nat}
    {k : Key} {d : UInt8} {bias : Nat} {load store pro : UInt32}
    (hI : ItemsAt img off J (memCallItems k d bias load store pro)) :
    let cs := code k d bias load store
    let L : Nat → Nat := fun x => labelAt x 0 (cs ++ [.lbl lOut])
    AsmAt img off L J 0 cs ∧ L lOut = asmLen cs ∧
    CodeBuf.SliceAt img (J + asmLen cs) ((jmpRel32 (rel32Disp (J + asmLen cs + 5) (off pro))).map byteToU8) ∧
    J + asmLen cs + 5 ≤ img.size := by
  intro cs L
  unfold memCallItems at hI
  rw [itemsAt_append, itemsLen_resolve, asmLen_append] at hI
  obtain ⟨hcs, hjmp⟩ := hI
  have hlen0 : asmLen [.lbl lOut] = 0 := rfl
  rw [hlen0, Nat.add_zero] at hjmp
  have hAsm : AsmAt img off L J 0 (cs ++ [.lbl lOut]) := by
    unfold AsmAt; rw [Nat.add_zero]; exact hcs
  rw [asmAt_append] at hAsm
  have hLout : L lOut = asmLen cs := by
    dsimp only [L]
    rw [labelAt_append, hasLbl_lOut_code]
    simp [labelAt]
  simp only [ItemsAt, List.length_cons, List.length_nil] at hjmp
  have h5 : [0xE9#8] ++ le32i (rel32Disp (J + asmLen cs + 1 + 4) (off pro)) =
      jmpRel32 (rel32Disp (J + asmLen cs + 5) (off pro)) := by
    rw [show J + asmLen cs + 1 + 4 = J + asmLen cs + 5 by omega]; rfl
  rw [h5] at hjmp
  have hlen5 : ∀ d : Int32, (jmpRel32 d).length = 5 := fun _ => by simp [jmpRel32, le32i, le32]
  have hfit : J + asmLen cs + 5 ≤ img.size := by
    have := hjmp.1.1
    rw [List.length_map, hlen5] at this
    exact this
  exact ⟨hAsm.1, hLout, hjmp.1, hfit⟩

/-- From `lOut`, one `jmp pro` step lands at `off pro` and produces `MemOutcome.refused`. -/
private theorem jmp_pro_refused {prof : Profile} {ver : Version} {env : HostEnv} {HL : HostLayout}
    {m : GuestMem} {img : ByteArray} {off : UInt32 → Nat} {k : Key} {pro : UInt32}
    {s0 s : State} {J hp dep maxD : Nat} {r10 : UInt64} {g : Gprs} {M : ZellicX86.Memory → VecRegs → Prop}
    (hload : CodeBuf.LoadedX64 prof.feat s0 env.code.base img) (hfit : img.size ≤ env.code.len)
    (hreach : env.code.len < 2 ^ 31)
    (henv : EnvOk prof.feat env s0) (hp_le : hp ≤ env.stack.len) (hpro : off pro < img.size)
    (hM_fr : ∀ {mem vec}, M mem vec → MemFrame (FastW env hp) s0.proc.mm.mem mem)
    {kOut : Nat} (hkOut : J + kOut + 5 ≤ img.size)
    (hjmp : CodeBuf.SliceAt img (J + kOut) ((jmpRel32 (rel32Disp (J + kOut + 5) (off pro))).map byteToU8))
    (kg : Keep [rax, rcx, rdx] s0.cpu.gpr g)
    (hrcx : dep + 1 ≥ maxD → g.get rcx = s0.cpu.gpr.get rcx)
    (hAt : At s0 env.code.base M (J + kOut) g s) :
    ExecReach prof s (MemOutcome prof ver env HL m k pro off hp dep maxD r10 s0) := by
  obtain ⟨mem, vec, cf, zf, is, hM⟩ := hAt
  have fr := hM_fr hM
  have hload' : CodeBuf.LoadedX64 prof.feat s env.code.base img :=
    loaded_of_frame (hi := hp) henv hp_le hfit is.pkru (by rw [is.mem]; exact fr) hload
  have bjmp := bytesAt_of_sliceAt_x64 hload' hjmp
  have hcan : Addr.canonical prof.feat.la57 (Addr.add env.code.base (off pro)) = true :=
    HostSpan.canonicalLa48_implies_x86_canonical henv.code_canon prof.feat.la57 (Nat.lt_of_lt_of_le hpro hfit)
  have hstep := K.jmp32 is _ _ (off pro) bjmp
    (rel32_target_exact _ _ _ (by omega) (by omega)) hcan rfl
  exact ExecReach.of_steps (hstep.mono fun s' is' => .refused g mem vec cf zf is' fr kg hrcx)

private theorem fillOk_img_of_winPtr {prof : Profile} {ver : Version} {env : HostEnv} {HL : HostLayout}
    {m : GuestMem} {img : ByteArray} {sC : State} {va n : Nat} {D : Addr}
    (hload : CodeBuf.LoadedX64 prof.feat sC env.code.base img) (hfit : img.size ≤ env.code.len)
    (henv : EnvOk prof.feat env sC) (hm : GuestMapped ver prof.feat env HL m sC)
    (wD : WinPtr HL m va n true D) :
    FillOk prof sC env.code.base (ImgSlice img) D n := by
  obtain ⟨w, o, lD, -⟩ := lies_of_winPtr wD hm
  exact {
    noalias := henv.noalias
    canon := lD.canon hm
    write := lD.write rfl
    code := fun h => bytesAt_of_sliceAt_x64 hload h
    apart := fun {k bs} hs i hi => by
      have hsz := hs.1; rw [List.length_map] at hsz
      rw [addr_add_add]
      exact lD.off hm henv.code_canon (hm.owned_sep _ (owns_of_valid lD.valid)).2.2 (by omega) }

private theorem srcOk_of_winPtrs {prof : Profile} {ver : Version} {env : HostEnv} {HL : HostLayout}
    {m : GuestMem} {sC : State} {va vb n : Nat} {D S : Addr}
    (hm : GuestMapped ver prof.feat env HL m sC)
    (wD : WinPtr HL m va n true D) (wS : WinPtr HL m vb n false S)
    (hapart : va + n ≤ vb ∨ vb + n ≤ va) :
    SrcOk prof sC D S n (fun i => sC.proc.mm.mem.readByte (S.add i)) := by
  obtain ⟨w1, o1, lD, e1⟩ := lies_of_winPtr wD hm
  obtain ⟨w2, o2, lS, e2⟩ := lies_of_winPtr wS hm
  exact {
    read := lS.read
    apart := fun i hi => lies_apart lD lS e1 e2 hm hapart hi
    val := fun _ _ => rfl }

private theorem winPtr_off_stack {prof : Profile} {ver : Version} {env : HostEnv} {HL : HostLayout}
    {m : GuestMem} {sC : State} {va n : Nat} {D : Addr}
    (henv : EnvOk prof.feat env sC) (hm : GuestMapped ver prof.feat env HL m sC)
    (wD : WinPtr HL m va n true D) {q : Nat} (hq : q < env.stack.len) :
    ¬ InBuf D n (Addr.add env.stack.base q) := by
  obtain ⟨w, o, lD, -⟩ := lies_of_winPtr wD hm
  exact lD.off hm henv.stack_canon (hm.owned_sep _ (owns_of_valid lD.valid)).2.1 hq

private theorem and32_255_eq (x : BitVec 64) :
    ((x.setWidth 32 &&& (255 : Int32).toBitVec).setWidth 64) = x &&& 255#64 := by
  apply BitVec.eq_of_toNat_eq
  have h1 : ((255 : Int32).toBitVec).toNat = 2 ^ 8 - 1 := by decide
  have h2 : (255#64).toNat = 2 ^ 8 - 1 := by decide
  simp only [BitVec.toNat_setWidth, BitVec.toNat_and, h1, h2, Nat.and_two_pow_sub_one_eq_mod]
  omega

/-! ## 2. Entry Condition & Shared Prefix Execution -/

section Exec

variable {prof : Profile} {ver : Version} {cfg : AgaveConfig} {env : HostEnv} {HL : HostLayout}
  {m : GuestMem} {img : ByteArray} {off : UInt32 → Nat}
  {k : Key} {deepest : UInt8} {bias J hp top dep maxD : Nat} {load store pro : UInt32}
  {r10 : UInt64} {s0 : State}

/-- Entry invariant right after `CALL stub`: `ProbeEntry` plus header fields, register values,
    and validity of any static sides/bounds encoded in `k`. -/
structure MemCallEntry (prof : Profile) (ver : Version) (cfg : AgaveConfig) (env : HostEnv)
    (HL : HostLayout) (m : GuestMem) (k : Key) (deepest : UInt8) (bias hp top dep maxD : Nat)
    (r10 : UInt64) (s0 : State) (policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop := by table_policy) : Prop where
  probe   : ProbeEntry ver cfg prof.feat env HL m s0 hp top
  hp96    : 96 ≤ hp
  hp56    : hp + 56 ≤ env.stack.len
  noGaps  : cfg.enableStackFrameGaps = false
  maxD_lt : maxD ≤ 128
  maxD_pos : 0 < maxD
  deep_eq : deepest.toNat = maxD - 1
  dep_lt  : dep < 2 ^ 64
  hdep    : rd64 s0.proc.mm.mem (Addr.add env.stack.base (hp + 48)) = BitVec.ofNat 64 dep
  hr10    : rd64 s0.proc.mm.mem (Addr.add env.stack.base (hp + 40)) = r10.toBitVec
  hctx    : rd64 s0.proc.mm.mem (Addr.add env.stack.base (hp + 16)) = env.ctx
  hent    : rd64 s0.proc.mm.mem (Addr.add env.stack.base (hp + 56)) = Addr.add env.stack.base top
  len_ok  : k.len.toNat ≠ 0 →
      (s0.cpu.gpr.get r8).toNat = k.len.toNat ∧
      ownLen k.kind k.len.toUInt64 = true ∧
      SideValid m (UInt64.ofBitVec (s0.cpu.gpr.get rdi)) k.len.toNat k.dst ∧
      (k.kind ≠ .set → SideValid m (UInt64.ofBitVec (s0.cpu.gpr.get rsi)) k.len.toNat k.src) ∧
      (k.kind = .set → s0.cpu.gpr.get rsi = k.fill.toUInt64.toBitVec) ∧
      ((k.kind = .copy ∨ k.kind = .move) → k.apart = true →
        (∀ i, k.dst = .region i → (s0.cpu.gpr.get rdi).toNat % 2 ^ 32 + k.len.toNat ≤ 2 ^ 32) →
        (∀ j, k.src = .region j → (s0.cpu.gpr.get rsi).toNat % 2 ^ 32 + k.len.toNat ≤ 2 ^ 32) →
        (s0.cpu.gpr.get rdi).toNat + k.len.toNat ≤ (s0.cpu.gpr.get rsi).toNat ∨
        (s0.cpu.gpr.get rsi).toNat + k.len.toNat ≤ (s0.cpu.gpr.get rdi).toNat)
  cmp_res : k.kind = .cmp → dep + 1 < maxD →
      WinPtr HL m (r10 + 4092).toNat 4 true
        (s0.cpu.gpr.get rbp + (Int32.ofNat (4092 + bias)).toBitVec.signExtend 64)

private theorem canonical_in_code {henv : EnvOk prof.feat env s0} {hfit : img.size ≤ env.code.len}
    {o : Nat} (ho : o < img.size) :
    Addr.canonical prof.feat.la57 (Addr.add env.code.base o) = true :=
  HostSpan.canonicalLa48_implies_x86_canonical henv.code_canon prof.feat.la57 (Nat.lt_of_lt_of_le ho hfit)

private theorem imgCode_eq (hload : CodeBuf.LoadedX64 prof.feat s0 env.code.base img) :
    ImgCode prof s0 img env.code.base (fun mem _ => mem = s0.proc.mm.mem) := by
  intro t kt gt o bs ht hslice
  obtain ⟨mem, vec, cf, zf, is, rfl⟩ := ht
  have hb := bytesAt_of_sliceAt_x64 hload hslice
  intro i hi
  obtain ⟨hcan, hchk, hrd⟩ := hb i hi
  exact ⟨hcan, by rw [is.mem, is.pkru]; exact hchk, by rw [is.mem]; exact hrd⟩

private theorem at_entry (E : MemCallEntry prof ver cfg env HL m k deepest bias hp top dep maxD r10 s0)
    (hrip : s0.cpu.rip = Addr.add env.code.base J) :
    At s0 env.code.base (fun mem _ => mem = s0.proc.mm.mem) (J + 0) s0.cpu.gpr s0 :=
  ⟨s0.proc.mm.mem, s0.cpu.vec, s0.cpu.rflags.cf, s0.cpu.rflags.zf,
    ⟨by rw [Nat.add_zero]; exact hrip, rfl, rfl, rfl, rfl, rfl, E.probe.tf, E.probe.ac, rfl, rfl, E.probe.shstk⟩,
    rfl⟩

/-- Run `undo` then `jmp pro` from `L lMiss`. -/
private theorem run_undo_refused {L : Nat → Nat} {kOut kM : Nat} {gM g_ent : Gprs} {sM : State}
    (hload : CodeBuf.LoadedX64 prof.feat s0 env.code.base img) (hfit : img.size ≤ env.code.len)
    (hreach : env.code.len < 2 ^ 31) (hpro : off pro < img.size)
    (E : MemCallEntry prof ver cfg env HL m k deepest bias hp top dep maxD r10 s0)
    (hdep_lt : dep + 1 < maxD)
    (hLout : L lOut = kOut) (hkOut : J + kOut + 5 ≤ img.size) (hOutLt : kOut < 2 ^ 30)
    (hjmp : CodeBuf.SliceAt img (J + kOut) ((jmpRel32 (rel32Disp (J + kOut + 5) (off pro))).map byteToU8))
    (hLm : L lMiss = kM)
    (hcu : AsmAt img off L J kM [.lbl lMiss, .ins (movqGprFromXmmBytes rcx 1),
      .ins (movqGprFromXmmBytes rbx 2), .ins (Trjitt.Emit.X64Encoder.pop64 rax), .jmp lOut])
    (hkM : kM + asmLen [.lbl lMiss, .ins (movqGprFromXmmBytes rcx 1),
      .ins (movqGprFromXmmBytes rbx 2), .ins (Trjitt.Emit.X64Encoder.pop64 rax), .jmp lOut] < 2 ^ 30)
    (kge : Keep [rax, rcx, rdx] s0.cpu.gpr g_ent)
    (hspe : g_ent.get rsp = Addr.add env.stack.base hp)
    (kgM : Keep [rax, rcx, rdx, rbx, rsp] g_ent gM)
    (hspM : gM.get rsp = Addr.add env.stack.base (hp - 8))
    (hM : LAt env s0 hp (g_ent.get rax) (g_ent.get rcx) (g_ent.get rbx) J (L lMiss) gM sM) :
    ExecReach prof sM (MemOutcome prof ver env HL m k pro off hp dep maxD r10 s0) := by
  have henv := E.probe.env_ok; have hhp56 := E.hp56
  have hcanOut : Addr.canonical prof.feat.la57 (Addr.add env.code.base (J + L lOut)) = true :=
    canonical_in_code (henv := henv) (hfit := hfit) (by rw [hLout]; omega)
  rw [← hLm] at hcu hkM
  refine ExecReach.trans (undo_run hload hfit E.probe hspe kgM hspM hcu hkM
    (by rw [hLout]; exact hOutLt) hcanOut hM) fun sU ⟨gU, memU, vecU, cfU, zfU, isU, kgU, frU⟩ => ?_
  rw [hLout] at isU
  have hU : At s0 env.code.base (fun mem _ => MemFrame (FastW env hp) s0.proc.mm.mem mem) (J + kOut) gU sU :=
    ⟨memU, vecU, cfU, zfU, isU, frU⟩
  exact jmp_pro_refused hload hfit hreach henv (by omega) hpro
    (fun fr => fr) hkOut hjmp (kge.trans (keep_sub kgU))
    (fun hc => absurd hdep_lt (by omega)) hU

/-- Run the shared prefix `gate ++ depth deepest ++ budget k.kind.units`. -/
private theorem prefix_run {L : Nat → Nat} {kOut : Nat}
    (hload : CodeBuf.LoadedX64 prof.feat s0 env.code.base img) (hfit : img.size ≤ env.code.len)
    (hreach : env.code.len < 2 ^ 31) (hpro : off pro < img.size)
    (E : MemCallEntry prof ver cfg env HL m k deepest bias hp top dep maxD r10 s0)
    (hLout : L lOut = kOut) (hkOut : J + kOut + 5 ≤ img.size) (hOutLt : kOut < 2 ^ 30)
    (hjmp : CodeBuf.SliceAt img (J + kOut) ((jmpRel32 (rel32Disp (J + kOut + 5) (off pro))).map byteToU8))
    (hc : AsmAt img off L J 0 (gate ++ depth deepest ++ budget k.kind.units))
    (hrip : s0.cpu.rip = Addr.add env.code.base J) :
    ExecReach prof s0 (fun s' =>
      MemOutcome prof ver env HL m k pro off hp dep maxD r10 s0 s' ∨
      (rd64 s0.proc.mm.mem (Addr.add env.ctx 0xC0) = memLeaveWord ∧
       dep + 1 < maxD ∧ k.kind.units ≤ (s0.cpu.gpr.get r15).toNat ∧
       At s0 env.code.base (fun mem _ => mem = s0.proc.mm.mem)
         (J + asmLen (gate ++ depth deepest ++ budget k.kind.units))
         (s0.cpu.gpr.set rdx env.ctx) s')) := by
  have henv := E.probe.env_ok; have hhp56 := E.hp56
  have C : ImgCode prof s0 img env.code.base (fun mem _ => mem = s0.proc.mm.mem) := imgCode_eq hload
  have hcanOut : Addr.canonical prof.feat.la57 (Addr.add env.code.base (J + L lOut)) = true :=
    canonical_in_code (henv := henv) (hfit := hfit) (by rw [hLout]; omega)
  rw [asmAt_append, asmAt_append] at hc
  obtain ⟨⟨hgate, hdepth⟩, hbud⟩ := hc
  have lgate : asmLen gate = 19 := by decide +kernel
  have ldep : asmLen (depth deepest) = 12 := by simp [depth, asmLen, Asm.len, cmpRsp8]
  have lbud : asmLen (budget k.kind.units) ≤ 14 := by cases k.kind <;> decide +kernel
  have hsp0 : s0.cpu.gpr.get rsp = Addr.add env.stack.base hp := E.probe.rsp
  have h0 := at_entry E hrip
  -- 1. gate
  refine ExecReach.trans (gate_run C (fun h => h) henv (by omega) E.hctx rfl hgate
    (by omega) (by rw [hLout]; exact hOutLt) hcanOut h0 hsp0) fun s1 h1 => ?_
  by_cases hlv : rd64 s0.proc.mm.mem (Addr.add env.ctx 0xC0) = memLeaveWord
  case neg =>
    simp only [hlv, ↓reduceIte, hLout] at h1
    exact (jmp_pro_refused hload hfit hreach henv (by omega) hpro
      (fun h => by subst h; exact MemFrame.refl henv.noalias) hkOut hjmp
      (keep_set (Keep.refl _ _) (by simp)) (fun _ => gprs_get_set_ne _ (by decide) _) h1).mono fun _ => .inl
  simp only [hlv, ↓reduceIte, Nat.zero_add] at h1
  -- 2. depth
  have hsp1 : (s0.cpu.gpr.set rdx env.ctx).get rsp = Addr.add env.stack.base hp := by
    rw [gprs_get_set_ne _ (by decide), hsp0]
  have hdeep128 : deepest.toNat < 128 := by have := E.deep_eq; have := E.maxD_lt; have := E.maxD_pos; omega
  refine ExecReach.trans (depth_run (deepest := deepest) C (fun h => h) henv (by omega)
    hdeep128 E.dep_lt E.hdep
    (by simpa using hdepth) (by omega) (by rw [hLout]; exact hOutLt) hcanOut h1 hsp1) fun s2 h2 => ?_
  by_cases hdep_ok : dep < deepest.toNat
  case neg =>
    simp only [hdep_ok, ↓reduceIte, hLout] at h2
    exact (jmp_pro_refused hload hfit hreach henv (by omega) hpro
      (fun h => by subst h; exact MemFrame.refl henv.noalias) hkOut hjmp
      (keep_set (Keep.refl _ _) (by simp)) (fun _ => gprs_get_set_ne _ (by decide) _) h2).mono fun _ => .inl
  simp only [hdep_ok, ↓reduceIte] at h2
  have hdep_lt : dep + 1 < maxD := by have := E.deep_eq; have := E.maxD_pos; omega
  -- 3. budget
  have hcu_lt : (s0.cpu.gpr.get r15).toNat < 2 ^ 64 := BitVec.isLt _
  have h15 : (s0.cpu.gpr.set rdx env.ctx).get r15 = BitVec.ofNat 64 (s0.cpu.gpr.get r15).toNat := by
    rw [gprs_get_set_ne _ (by decide)]; exact (ofNat_toNat64 _).symm
  have hu128 : k.kind.units < 128 := by cases k.kind <;> decide
  refine ExecReach.trans (budget_run C hu128 hcu_lt
    (by simpa [asmLen_append] using hbud) (by omega)
    (by rw [hLout]; exact hOutLt) hcanOut h2 h15) fun s3 h3 => ?_
  by_cases hcu_ok : k.kind.units ≤ (s0.cpu.gpr.get r15).toNat
  case neg =>
    simp only [hcu_ok, ↓reduceIte, hLout] at h3
    exact (jmp_pro_refused hload hfit hreach henv (by omega) hpro
      (fun h => by subst h; exact MemFrame.refl henv.noalias) hkOut hjmp
      (keep_set (Keep.refl _ _) (by simp)) (fun hc => absurd hdep_lt (by omega)) h3).mono fun _ => .inl
  simp only [hcu_ok, ↓reduceIte] at h3
  exact ExecReach.refl (.inr ⟨hlv, hdep_lt, hcu_ok, h3.cast (by rw [asmLen_append, asmLen_append, Nat.add_assoc]) rfl⟩)

/-! ## 3. Variable-Length Branches (`k.len = 0`) -/

private theorem copyMove_len : asmLen copyMove = 315 := by decide +kernel

private theorem copyMove_lbl_le : ∀ l ∈ [30, 31, 32, 33, 34, 35, 36],
    hasLbl l copyMove = true ∧ labelAt l 0 copyMove ≤ 315 := by
  intro l hl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

set_option maxHeartbeats 600000 in
private theorem wholeCopy_exec {s3 : State}
    (hload : CodeBuf.LoadedX64 prof.feat s0 env.code.base img) (hfit : img.size ≤ env.code.len)
    (hreach : env.code.len < 2 ^ 31) (hpro : off pro < img.size)
    (hStIn : off store < img.size) (hResS : ResolvesAt prof ver env img (off store) true)
    (hLdIn : off load < img.size) (hResL : ResolvesAt prof ver env img (off load) false)
    (E : MemCallEntry prof ver cfg env HL m k deepest bias hp top dep maxD r10 s0)
    (hlen0 : k.len.toNat = 0) (hkind : k.kind = .copy ∨ k.kind = .move)
    (hlv : rd64 s0.proc.mm.mem (Addr.add env.ctx 0xC0) = memLeaveWord)
    (hdep_lt : dep + 1 < maxD) (hcu_ok : 14 ≤ (s0.cpu.gpr.get r15).toNat)
    (hI : ItemsAt img off J (memCallItems k deepest bias load store pro))
    (h3 : At s0 env.code.base (fun mem _ => mem = s0.proc.mm.mem)
      (J + asmLen (gate ++ depth deepest ++ budget 14)) (s0.cpu.gpr.set rdx env.ctx) s3) :
    ExecReach prof s3 (MemOutcome prof ver env HL m k pro off hp dep maxD r10 s0) := by
  let cs := code k deepest bias load store
  let L : Nat → Nat := fun x => labelAt x 0 (cs ++ [.lbl lOut])
  obtain ⟨hCode, hLout, hjmp, hJfit⟩ := memCallItems_split hI
  change AsmAt img off L J 0 cs at hCode
  change L lOut = asmLen cs at hLout
  change CodeBuf.SliceAt img (J + asmLen cs) ((jmpRel32 (rel32Disp (J + asmLen cs + 5) (off pro))).map byteToU8) at hjmp
  change J + asmLen cs + 5 ≤ img.size at hJfit
  have hcs_le : asmLen cs ≤ 1531 := code_len_le_any k deepest bias load store
  have hOutLt : asmLen cs < 2 ^ 30 := by omega
  have henv := E.probe.env_ok; have hhp56 := E.hp56; have hhp96 := E.hp96
  have hcanAt : ∀ {x : Nat}, x ≤ asmLen cs →
      Addr.canonical prof.feat.la57 (Addr.add env.code.base (J + x)) = true := fun hx =>
    canonical_in_code (henv := henv) (hfit := hfit) (by omega)
  let pfx := gate ++ depth deepest ++ budget 14
  let enter' : List Asm := [.ins (Trjitt.Emit.X64Encoder.push64 rax),
    .ins (movqXmmFromGprBytes 1 rcx), .ins (movqXmmFromGprBytes 2 rbx),
    X64MemRoutine.frame, .ins (alu64ri32 .cmp r8 memLimit), .jcc .ae lMiss]
  let undo : List Asm := [.lbl lMiss, .ins (movqGprFromXmmBytes rcx 1),
    .ins (movqGprFromXmmBytes rbx 2), .ins (Trjitt.Emit.X64Encoder.pop64 rax), .jmp lOut]
  let pop : Asm := .ins (alu64ri32 .add rsp 8)
  let chk : List Asm := [.ins (test64rr r8 r8), .jcc .e lMiss,
     .ins (mov64rr rax rdi), .ins (alu64rr .sub rax rsi), .ins (alu64rr .cmp rax r8), .jcc .b lMiss,
     .ins (mov64rr rax rsi), .ins (alu64rr .sub rax rdi), .ins (alu64rr .cmp rax r8), .jcc .b lMiss]
  let lk1 := look rdi rdx 136 20 21
  let lk2 := look rsi rbx 56 22 23
  let tailDone : List Asm := [.lbl lDone, pop] ++ doneDst 14
  let vx1 := viaExt rdi rdx store 20 21
  let vx2 := viaExt rsi rbx load 22 23
  have hcs_w : cs = pfx ++ enter' ++ chk ++ lk1 ++ lk2 ++ copyMove ++ tailDone ++ vx1 ++ vx2 ++ undo := by
    dsimp only [cs]; unfold code; simp only [hlen0, beq_self_eq_true, ↓reduceIte]
    rcases hkind with hk | hk <;>
      (rw [hk]; unfold wholeCode; simp [pfx, enter', chk, lk1, lk2, tailDone, vx1, vx2, pop, undo, Kind.units, List.append_assoc])
  let kE := asmLen pfx
  let kB := kE + asmLen enter'
  let k1 := kB + asmLen chk
  let k2 := k1 + asmLen lk1
  let kCM := k2 + asmLen lk2
  let kD := kCM + asmLen copyMove
  let kV1 := kD + asmLen tailDone
  let kV2 := kV1 + asmLen vx1
  let kU := kV2 + asmLen vx2
  have hlen_all : asmLen cs = asmLen pfx + asmLen enter' + asmLen chk + asmLen lk1 + asmLen lk2 +
      asmLen copyMove + asmLen tailDone + asmLen vx1 + asmLen vx2 + asmLen undo := by
    rw [hcs_w]; simp only [asmLen_append]
  have hno_pfx : ∀ x, hasLbl x pfx = false := fun x => by simp [pfx, hasLbl_append, hasLbl_gate, hasLbl_depth, hasLbl_budget]
  have hno_ent : ∀ x, hasLbl x enter' = false := fun x => by simp [enter', X64MemRoutine.frame, hasLbl]
  have hno_chk : ∀ x, hasLbl x chk = false := fun x => by simp [chk, hasLbl]
  have hno_lk1 : ∀ x, x ≠ 21 → hasLbl x lk1 = false := fun x hx => hasLbl_look x rdi rdx 136 20 21 hx
  have hno_lk2 : ∀ x, x ≠ 23 → hasLbl x lk2 = false := fun x hx => hasLbl_look x rsi rbx 56 22 23 hx
  have hno_vx1 : ∀ x, x ≠ 20 → hasLbl x vx1 = false := fun x hx => hasLbl_viaExt x rdi rdx store 20 21 hx
  have hno_vx2 : ∀ x, x ≠ 22 → hasLbl x vx2 = false := fun x hx => hasLbl_viaExt x rsi rbx load 22 23 hx
  have hno_cm : ∀ x, x < 30 ∨ 36 < x → hasLbl x copyMove = false :=
    fun x hx => hasLbl_false_of_lblsIn x 30 36 copyMove (by decide +kernel) hx
  have hno_tail : ∀ x, x ≠ lDone → hasLbl x tailDone = false := fun x hx => by
    simp [tailDone, pop, hasLbl_append, hasLbl_doneDst, hasLbl, beq_eq_false_iff_ne.mpr (Ne.symm hx)]
  have hL21 : L 21 = k2 := by
    have h := labelAt_mid 21 (pfx ++ enter' ++ chk) lk1 (lk2 ++ copyMove ++ tailDone ++ vx1 ++ vx2 ++ undo ++ [.lbl lOut])
      (by simp only [hasLbl_append, hno_pfx, hno_ent, hno_chk, Bool.or_self]) (by decide +kernel)
    have heq : cs ++ [.lbl lOut] = (pfx ++ enter' ++ chk) ++ lk1 ++ (lk2 ++ copyMove ++ tailDone ++ vx1 ++ vx2 ++ undo ++ [.lbl lOut]) := by
      rw [hcs_w]; simp [List.append_assoc]
    dsimp only [L]; rw [heq, h]
    have : labelAt 21 (asmLen (pfx ++ enter' ++ chk)) lk1 = asmLen (pfx ++ enter' ++ chk) + asmLen lk1 := by
      simp [lk1, look, labelAt, asmLen, Asm.len]; omega
    rw [this]; simp only [asmLen_append, k2, k1, kB, kE]
  have hL23 : L 23 = kCM := by
    have h := labelAt_mid 23 (pfx ++ enter' ++ chk ++ lk1) lk2 (copyMove ++ tailDone ++ vx1 ++ vx2 ++ undo ++ [.lbl lOut])
      (by simp only [hasLbl_append, hno_pfx, hno_ent, hno_chk, hno_lk1 23 (by decide), Bool.or_self]) (by decide +kernel)
    have heq : cs ++ [.lbl lOut] = (pfx ++ enter' ++ chk ++ lk1) ++ lk2 ++ (copyMove ++ tailDone ++ vx1 ++ vx2 ++ undo ++ [.lbl lOut]) := by
      rw [hcs_w]; simp [List.append_assoc]
    dsimp only [L]; rw [heq, h]
    have : labelAt 23 (asmLen (pfx ++ enter' ++ chk ++ lk1)) lk2 = asmLen (pfx ++ enter' ++ chk ++ lk1) + asmLen lk2 := by
      simp [lk2, look, labelAt, asmLen, Asm.len]; omega
    rw [this]; simp only [asmLen_append, kCM, k2, k1, kB, kE]
  have hL_cm : ∀ l, l ∈ [30, 31, 32, 33, 34, 35, 36] → L l = labelAt l kCM copyMove := by
    intro l hl
    have h30 : 30 ≤ l ∧ l ≤ 36 := by simp at hl; omega
    have hin : hasLbl l copyMove = true := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
    have h := labelAt_mid l (pfx ++ enter' ++ chk ++ lk1 ++ lk2) copyMove (tailDone ++ vx1 ++ vx2 ++ undo ++ [.lbl lOut])
      (by simp only [hasLbl_append, hno_pfx, hno_ent, hno_chk, hno_lk1 l (by omega), hno_lk2 l (by omega), Bool.or_self]) hin
    have heq : cs ++ [.lbl lOut] = (pfx ++ enter' ++ chk ++ lk1 ++ lk2) ++ copyMove ++ (tailDone ++ vx1 ++ vx2 ++ undo ++ [.lbl lOut]) := by
      rw [hcs_w]; simp [List.append_assoc]
    dsimp only [L]; rw [heq, h]
    rw [show asmLen (pfx ++ enter' ++ chk ++ lk1 ++ lk2) = kCM by simp only [asmLen_append, kCM, k2, k1, kB, kE]]
  have hLDone : L lDone = kD := by
    have heq : cs ++ [.lbl lOut] = (pfx ++ enter' ++ chk ++ lk1 ++ lk2 ++ copyMove) ++ .lbl lDone :: (pop :: doneDst 14 ++ vx1 ++ vx2 ++ undo ++ [.lbl lOut]) := by
      rw [hcs_w]; simp [tailDone, List.append_assoc]
    dsimp only [L]; rw [heq, labelAt_at lDone _ _ (by simp only [hasLbl_append, hno_pfx, hno_ent, hno_chk,
      hno_lk1 lDone (by decide), hno_lk2 lDone (by decide), hno_cm lDone (by decide), Bool.or_self])]
    simp only [asmLen_append, kD, kCM, k2, k1, kB, kE]
  have hL20 : L 20 = kV1 := by
    have heq : cs ++ [.lbl lOut] = (pfx ++ enter' ++ chk ++ lk1 ++ lk2 ++ copyMove ++ tailDone) ++ .lbl 20 :: (vx1.tail ++ vx2 ++ undo ++ [.lbl lOut]) := by
      rw [hcs_w]; simp [vx1, viaExt, List.append_assoc]
    dsimp only [L]; rw [heq, labelAt_at 20 _ _ (by simp only [hasLbl_append, hno_pfx, hno_ent, hno_chk,
      hno_lk1 20 (by decide), hno_lk2 20 (by decide), hno_cm 20 (by decide), hno_tail 20 (by decide), Bool.or_self])]
    simp only [asmLen_append, kV1, kD, kCM, k2, k1, kB, kE]
  have hL22 : L 22 = kV2 := by
    have heq : cs ++ [.lbl lOut] = (pfx ++ enter' ++ chk ++ lk1 ++ lk2 ++ copyMove ++ tailDone ++ vx1) ++ .lbl 22 :: (vx2.tail ++ undo ++ [.lbl lOut]) := by
      rw [hcs_w]; simp [vx2, viaExt, List.append_assoc]
    dsimp only [L]; rw [heq, labelAt_at 22 _ _ (by simp only [hasLbl_append, hno_pfx, hno_ent, hno_chk,
      hno_lk1 22 (by decide), hno_lk2 22 (by decide), hno_cm 22 (by decide), hno_tail 22 (by decide),
      hno_vx1 22 (by decide), Bool.or_self])]
    simp only [asmLen_append, kV2, kV1, kD, kCM, k2, k1, kB, kE]
  have hLMiss : L lMiss = kU := by
    have heq : cs ++ [.lbl lOut] = (pfx ++ enter' ++ chk ++ lk1 ++ lk2 ++ copyMove ++ tailDone ++ vx1 ++ vx2) ++ .lbl lMiss :: (undo.tail ++ [.lbl lOut]) := by
      rw [hcs_w]; simp [undo, List.append_assoc]
    dsimp only [L]; rw [heq, labelAt_at lMiss _ _ (by simp only [hasLbl_append, hno_pfx, hno_ent, hno_chk,
      hno_lk1 lMiss (by decide), hno_lk2 lMiss (by decide), hno_cm lMiss (by decide), hno_tail lMiss (by decide),
      hno_vx1 lMiss (by decide), hno_vx2 lMiss (by decide), Bool.or_self])]
    simp only [asmLen_append, kU, kV2, kV1, kD, kCM, k2, k1, kB, kE]
  rw [hcs_w, asmAt_append, asmAt_append, asmAt_append, asmAt_append, asmAt_append, asmAt_append,
      asmAt_append, asmAt_append, asmAt_append] at hCode
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨-, hEnt⟩, hChk⟩, hLk1⟩, hLk2⟩, hCM⟩, hTail⟩, hVx1⟩, hVx2⟩, hUndo⟩ := hCode
  have hEnt' : AsmAt img off L J kE enter' := by simpa [kE] using hEnt
  have hChk' : AsmAt img off L J kB chk := by simpa [asmLen_append, kB, kE] using hChk
  have hLk1' : AsmAt img off L J k1 lk1 := by simpa [asmLen_append, k1, kB, kE, Nat.add_assoc] using hLk1
  have hLk2' : AsmAt img off L J k2 lk2 := by simpa [asmLen_append, k2, k1, kB, kE, Nat.add_assoc] using hLk2
  have hCM' : AsmAt img off L J kCM copyMove := by simpa [asmLen_append, kCM, k2, k1, kB, kE, Nat.add_assoc] using hCM
  have hTail' : AsmAt img off L J kD tailDone := by simpa [asmLen_append, kD, kCM, k2, k1, kB, kE, Nat.add_assoc] using hTail
  have hVx1' : AsmAt img off L J kV1 vx1 := by simpa [asmLen_append, kV1, kD, kCM, k2, k1, kB, kE, Nat.add_assoc] using hVx1
  have hVx2' : AsmAt img off L J kV2 vx2 := by simpa [asmLen_append, kV2, kV1, kD, kCM, k2, k1, kB, kE, Nat.add_assoc] using hVx2
  have hUndo' : AsmAt img off L J kU undo := by simpa [asmLen_append, kU, kV2, kV1, kD, kCM, k2, k1, kB, kE, Nat.add_assoc] using hUndo
  let g3 := s0.cpu.gpr.set rdx env.ctx
  have hsp3 : g3.get rsp = Addr.add env.stack.base hp := by rw [gprs_get_set_ne _ (by decide), E.probe.rsp]
  have kg3 : Keep [rax, rcx, rdx] s0.cpu.gpr g3 := keep_set (Keep.refl _ _) (by simp)
  have hlt_u : kU + asmLen undo < 2 ^ 30 := by dsimp only [kU, kV2, kV1, kD, kCM, k2, k1, kB, kE]; omega
  have hle_u : kU ≤ asmLen cs := by dsimp only [kU, kV2, kV1, kD, kCM, k2, k1, kB, kE]; omega
  -- Step 1: enter'
  refine ExecReach.trans (enter'_run hload hfit E.probe hsp3 hEnt'
    (by dsimp only [kE, enter'] at hlen_all ⊢; omega) (by rw [hLMiss]; omega)
    (hcanAt (by rw [hLMiss]; omega)) h3) fun s4 ⟨g4, kg4, hsp4, h4⟩ => ?_
  rcases h4 with ⟨h4, hcx4, hn_lt⟩ | hMiss4
  case inr => exact run_undo_refused hload hfit hreach hpro E hdep_lt hLout hJfit hOutLt hjmp hLMiss hUndo' hlt_u kg3 hsp3 kg4 hsp4 hMiss4
  have hr8_4 : g4.get r8 = s0.cpu.gpr.get r8 := (kg4 r8 (by decide)).trans (kg3 r8 (by decide))
  have hrdi_4 : g4.get rdi = s0.cpu.gpr.get rdi := (kg4 rdi (by decide)).trans (kg3 rdi (by decide))
  have hrsi_4 : g4.get rsi = s0.cpu.gpr.get rsi := (kg4 rsi (by decide)).trans (kg3 rsi (by decide))
  let n := (s0.cpu.gpr.get r8).toNat
  have hn_lt' : n < 2750 := by rw [gprs_get_set_ne _ (by decide)] at hn_lt; exact hn_lt
  have hr8_nat : g4.get r8 = BitVec.ofNat 64 n := by rw [hr8_4]; exact (ofNat_toNat64 _).symm
  -- Step 2: test r8, r8; je lMiss; overlap checks
  have CL : ImgCode prof s0 img env.code.base (Looking env s0 hp (g3.get rax) (g3.get rcx) (g3.get rbx)) :=
    imgCode_looking hload hfit E.probe
  dsimp only [chk] at hChk'
  rw [asmAt_cons_ins, asmAt_cons_jcc, asmAt_cons_ins, asmAt_cons_ins, asmAt_cons_ins, asmAt_cons_jcc,
      asmAt_cons_ins, asmAt_cons_ins, asmAt_cons_ins, asmAt_cons_jcc] at hChk'
  obtain ⟨ct1, ct2, co1, co2, co3, co4, cp1, cp2, cp3, cp4, -⟩ := hChk'
  have l_chk : asmLen chk = (test64rr r8 r8).length + 6 + (mov64rr rax rdi).length + (alu64rr .sub rax rsi).length +
      (alu64rr .cmp rax r8).length + 6 + (mov64rr rax rsi).length + (alu64rr .sub rax rdi).length +
      (alu64rr .cmp rax r8).length + 6 := by simp [chk, asmLen, Asm.len]; omega
  have hlt_chk : kB + asmLen chk < 2 ^ 30 := by dsimp only [kB, kE]; omega
  have t_nz := at_jcc_step CL (h4.cast rfl rfl) .e lMiss
    (fun _ _ _ _ is _ => by have st := K.test64rr is r8 r8 _ (CL h4 ct1) rfl; rw [Nat.add_assoc] at st; exact st)
    ct2 (by omega) (by rw [hLMiss]; omega) (hcanAt (by rw [hLMiss]; omega)) rfl
  refine ExecReach.trans (ExecReach.of_steps t_nz) fun s5 h5 => ?_
  rw [hr8_nat, BitVec.and_self] at h5
  by_cases hn0 : n = 0
  · have hz : (BitVec.ofNat 64 n == (0 : BitVec 64)) = true := by rw [hn0]; rfl
    simp only [ccVal, hz, ↓reduceIte] at h5
    exact run_undo_refused hload hfit hreach hpro E hdep_lt hLout hJfit hOutLt hjmp hLMiss hUndo' hlt_u kg3 hsp3 kg4 hsp4 h5
  have hnz : (BitVec.ofNat 64 n == (0 : BitVec 64)) = false := beq_eq_false_iff_ne.mpr fun e => hn0 (by
    have := congrArg BitVec.toNat e; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this; exact this)
  simp only [ccVal, hnz, Bool.false_eq_true, ↓reduceIte] at h5
  refine ExecReach.trans (ExecReach.of_steps (h5.reg fun _ _ _ _ is _ => by
    have st := K.mov64rr is rax rdi _ (CL h5 co1) rfl; rw [hrdi_4, show (3 : Nat) = (mov64rr rax rdi).length from rfl, Nat.add_assoc] at st
    exact st.mono fun _ h => ⟨_, _, h⟩)) fun s6 h6 => ?_
  refine ExecReach.trans (ExecReach.of_steps (h6.reg fun _ _ _ _ is _ => by
    have st := K.sub64rr is rax rsi _ (CL h6 co2) rfl
    rw [gprs_get_set_self, gprs_get_set_ne _ (by decide), hrsi_4, show (3 : Nat) = (alu64rr .sub rax rsi).length from rfl, Nat.add_assoc] at st
    exact st.mono fun _ h => ⟨_, _, h⟩)) fun s7 h7 => ?_
  have t_ov1 := at_jcc_step CL h7 .b lMiss
    (fun _ _ _ _ is _ => by
      have st := K.cmp64rr is rax r8 _ (CL h7 co3) rfl
      rw [gprs_get_set_self, gprs_get_set_ne _ (by decide), gprs_get_set_ne _ (by decide), hr8_nat,
          show (3 : Nat) = (alu64rr .cmp rax r8).length from rfl, Nat.add_assoc] at st; exact st)
    co4 (by omega) (by rw [hLMiss]; omega) (hcanAt (by rw [hLMiss]; omega)) rfl
  refine ExecReach.trans (ExecReach.of_steps t_ov1) fun s8 h8 => ?_
  let g8 := (g4.set rax (s0.cpu.gpr.get rdi)).set rax (s0.cpu.gpr.get rdi - s0.cpu.gpr.get rsi)
  have k8 : Keep [rax, rcx, rdx, rbx, rsp] g3 g8 := keep_set (keep_set kg4 (by simp)) (by simp)
  have hsp8 : g8.get rsp = Addr.add env.stack.base (hp - 8) := by
    dsimp only [g8]; rw [gprs_get_set_ne _ (by decide), gprs_get_set_ne _ (by decide), hsp4]
  by_cases hov1 : (s0.cpu.gpr.get rdi - s0.cpu.gpr.get rsi).toNat < n
  · have hcf : decide ((s0.cpu.gpr.get rdi - s0.cpu.gpr.get rsi).toNat < (BitVec.ofNat 64 n).toNat) = true := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact decide_eq_true hov1
    simp only [ccVal, hcf, ↓reduceIte] at h8
    exact run_undo_refused hload hfit hreach hpro E hdep_lt hLout hJfit hOutLt hjmp hLMiss hUndo' hlt_u kg3 hsp3 k8 hsp8 h8
  have hcf1 : decide ((s0.cpu.gpr.get rdi - s0.cpu.gpr.get rsi).toNat < (BitVec.ofNat 64 n).toNat) = false := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact decide_eq_false hov1
  simp only [ccVal, hcf1, Bool.false_eq_true, ↓reduceIte] at h8
  refine ExecReach.trans (ExecReach.of_steps (h8.reg fun _ _ _ _ is _ => by
    have st := K.mov64rr is rax rsi _ (CL h8 cp1) rfl
    rw [gprs_get_set_ne _ (by decide), gprs_get_set_ne _ (by decide), hrsi_4,
        show (3 : Nat) = (mov64rr rax rsi).length from rfl, Nat.add_assoc] at st
    exact st.mono fun _ h => ⟨_, _, h⟩)) fun s9 h9 => ?_
  refine ExecReach.trans (ExecReach.of_steps (h9.reg fun _ _ _ _ is _ => by
    have st := K.sub64rr is rax rdi _ (CL h9 cp2) rfl
    rw [gprs_get_set_self, gprs_get_set_ne _ (by decide), gprs_get_set_ne _ (by decide), gprs_get_set_ne _ (by decide),
        hrdi_4, show (3 : Nat) = (alu64rr .sub rax rdi).length from rfl, Nat.add_assoc] at st
    exact st.mono fun _ h => ⟨_, _, h⟩)) fun s10 h10 => ?_
  have t_ov2 := at_jcc_step CL h10 .b lMiss
    (fun _ _ _ _ is _ => by
      have st := K.cmp64rr is rax r8 _ (CL h10 cp3) rfl
      rw [gprs_get_set_self, gprs_get_set_ne _ (by decide), gprs_get_set_ne _ (by decide),
          gprs_get_set_ne _ (by decide), gprs_get_set_ne _ (by decide), hr8_nat,
          show (3 : Nat) = (alu64rr .cmp rax r8).length from rfl, Nat.add_assoc] at st; exact st)
    cp4 (by omega) (by rw [hLMiss]; omega) (hcanAt (by rw [hLMiss]; omega)) rfl
  refine ExecReach.trans (ExecReach.of_steps t_ov2) fun s11 h11 => ?_
  let g11 := (g8.set rax (s0.cpu.gpr.get rsi)).set rax (s0.cpu.gpr.get rsi - s0.cpu.gpr.get rdi)
  have k11 : Keep [rax, rcx, rdx, rbx, rsp] g3 g11 := keep_set (keep_set k8 (by simp)) (by simp)
  have hsp11 : g11.get rsp = Addr.add env.stack.base (hp - 8) := by
    dsimp only [g11]; rw [gprs_get_set_ne _ (by decide), gprs_get_set_ne _ (by decide), hsp8]
  by_cases hov2 : (s0.cpu.gpr.get rsi - s0.cpu.gpr.get rdi).toNat < n
  · have hcf : decide ((s0.cpu.gpr.get rsi - s0.cpu.gpr.get rdi).toNat < (BitVec.ofNat 64 n).toNat) = true := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact decide_eq_true hov2
    simp only [ccVal, hcf, ↓reduceIte] at h11
    exact run_undo_refused hload hfit hreach hpro E hdep_lt hLout hJfit hOutLt hjmp hLMiss hUndo' hlt_u kg3 hsp3 k11 hsp11 h11
  have hcf2 : decide ((s0.cpu.gpr.get rsi - s0.cpu.gpr.get rdi).toNat < (BitVec.ofNat 64 n).toNat) = false := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact decide_eq_false hov2
  simp only [ccVal, hcf2, Bool.false_eq_true, ↓reduceIte] at h11
  have hapart : (s0.cpu.gpr.get rdi).toNat + n ≤ (s0.cpu.gpr.get rsi).toNat ∨
      (s0.cpu.gpr.get rsi).toNat + n ≤ (s0.cpu.gpr.get rdi).toNat := by
    have h1lt := (s0.cpu.gpr.get rdi).isLt; have h2lt := (s0.cpu.gpr.get rsi).isLt
    by_cases hle : (s0.cpu.gpr.get rsi).toNat ≤ (s0.cpu.gpr.get rdi).toNat
    · right; rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr hle)] at hov1; omega
    · left; rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by omega))] at hov2; omega
  have h11' : LAt env s0 hp (g3.get rax) (g3.get rcx) (g3.get rbx) J k1 g11 s11 :=
    h11.cast (by dsimp only [k1]; omega) rfl
  -- Step 3: lookExt dst (rdi -> rdx, wr = true) & src (rsi -> rbx, wr = false)
  have hR1 : Regs rdi rdx := ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
  have hR2 : Regs rsi rbx := ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
  rw [← hL20] at hVx1'
  rw [← hL22] at hVx2'
  refine ExecReach.trans (lookExt_asm_run (va := rdi) (out := rdx) (d := 136) (tid := store) (ext := 20) (back := 21) (wr := true)
    (v := UInt64.ofBitVec (s0.cpu.gpr.get rdi)) hR1 (by decide) (by decide) hload hfit hreach E.probe rfl hStIn hResS (by omega) hn_lt'
    hLk1' hVx1' (by dsimp only [k1, kB, kE, lk1] at hlen_all ⊢; omega) (by rw [hL20]; dsimp only [kV1, kD, kCM, k2, k1, kB, kE, vx1] at hlen_all ⊢; omega)
    hL21 (by rw [hLMiss]; omega)
    (hcanAt (by rw [hL20]; dsimp only [kV1, kD, kCM, k2, k1, kB, kE]; omega))
    (hcanAt (by rw [hLMiss]; omega))
    (hcanAt (by rw [hL21]; dsimp only [k2, k1, kB, kE]; omega))
    (by rw [k11 rdi (by decide), kg3 rdi (by decide)])
    (by rw [k11 r8 (by decide), kg3 r8 (by decide)]; exact (ofNat_toNat64 _).symm)
    (by dsimp only [g11, g8]; rw [gprs_get_set_ne _ (by decide), gprs_get_set_ne _ (by decide), gprs_get_set_ne _ (by decide), gprs_get_set_ne _ (by decide), hcx4])
    hsp11 h11') fun s12 ⟨g12, k12, h12⟩ => ?_
  have k12_all : Keep [rax, rcx, rdx, rbx, rsp] g3 g12 := k11.trans (keep_sub k12)
  have hsp12 : g12.get rsp = Addr.add env.stack.base (hp - 8) := (k12 rsp (by decide)).trans hsp11
  rcases h12 with ⟨h12, wD, hcx12⟩ | hMiss12
  case inr => exact run_undo_refused hload hfit hreach hpro E hdep_lt hLout hJfit hOutLt hjmp hLMiss hUndo' hlt_u kg3 hsp3 k12_all hsp12 hMiss12
  rw [hL21] at h12
  refine ExecReach.trans (lookExt_asm_run (va := rsi) (out := rbx) (d := 56) (tid := load) (ext := 22) (back := 23) (wr := false)
    (v := UInt64.ofBitVec (s0.cpu.gpr.get rsi)) hR2 (by decide) (by decide) hload hfit hreach E.probe rfl hLdIn hResL (by omega) hn_lt'
    hLk2' hVx2' (by dsimp only [k2, k1, kB, kE, lk2] at hlen_all ⊢; omega) (by rw [hL22]; dsimp only [kV2, kV1, kD, kCM, k2, k1, kB, kE, vx2] at hlen_all ⊢; omega)
    hL23 (by rw [hLMiss]; omega)
    (hcanAt (by rw [hL22]; dsimp only [kV2, kV1, kD, kCM, k2, k1, kB, kE]; omega))
    (hcanAt (by rw [hLMiss]; omega))
    (hcanAt (by rw [hL23]; dsimp only [kCM, k2, k1, kB, kE]; omega))
    (by rw [k12_all rsi (by decide), kg3 rsi (by decide)])
    (by rw [k12_all r8 (by decide), kg3 r8 (by decide)]; exact (ofNat_toNat64 _).symm)
    hcx12 hsp12 h12) fun s13 ⟨g13, k13, h13⟩ => ?_
  have k13_all : Keep [rax, rcx, rdx, rbx, rsp] g3 g13 := k12_all.trans (keep_sub k13)
  have hsp13 : g13.get rsp = Addr.add env.stack.base (hp - 8) := (k13 rsp (by decide)).trans hsp12
  rcases h13 with ⟨h13, wS, -⟩ | hMiss13
  case inr => exact run_undo_refused hload hfit hreach hpro E hdep_lt hLout hJfit hOutLt hjmp hLMiss hUndo' hlt_u kg3 hsp3 k13_all hsp13 hMiss13
  rw [hL23] at h13
  -- Step 4: copyMove_asm_run from s13 (= sC)
  obtain ⟨memC, vecC, cfC, zfC, isC, frC, hxC, hcC, hbC⟩ := h13
  have hpkC : s13.cpu.pkru = s0.cpu.pkru := isC.pkru
  have hfrC : MemFrame (FastW env hp) s0.proc.mm.mem s13.proc.mm.mem := by rw [isC.mem]; exact frC
  have hEC := envOk_of_frame henv hpkC hfrC
  have hmC := mapped_of_frame E.probe.mapped henv (by omega) hpkC hfrC
  have hloadC := loaded_of_frame (hi := hp) henv (by omega) hfit hpkC hfrC hload
  have hD_eq : g13.get rdx = g12.get rdx := k13 rdx (by decide)
  let D := g12.get rdx
  let S := g13.get rbx
  have zFill := fillOk_img_of_winPtr hloadC hfit hEC hmC wD
  have hSrc := srcOk_of_winPtrs hmC wD wS hapart
  have hFill0 : Fill s13 env.code.base D n (fun i => s13.proc.mm.mem.readByte (Addr.add S i)) (J + kCM) g13 (fun _ => False) s13 :=
    ⟨s13.proc.mm.mem, s13.cpu.vec, s13.cpu.rflags.cf, s13.cpu.rflags.zf,
      ⟨isC.rip, isC.gpr, rfl, rfl, rfl, rfl, isC.tf, isC.ac, rfl, rfl, isC.shstk⟩,
      MemFrame.refl hEC.noalias, fun _ _ h => False.elim h⟩
  have hsh_cm : ∀ l, hasLbl l copyMove = true → labelAt l kCM copyMove = labelAt l 0 copyMove + kCM := by
    intro l hl; have := labelAt_shift l 0 kCM copyMove hl; rwa [Nat.zero_add] at this
  have hcanCM : ∀ l ∈ [30, 31, 32, 33, 34, 35, 36, lDone], Addr.canonical prof.feat.la57 (Addr.add env.code.base (J + L l)) = true := by
    have hkCM_le : kCM + asmLen copyMove ≤ asmLen cs := by dsimp only [kCM, k2, k1, kB, kE]; omega
    have hlen_cm := copyMove_len
    intro l hl
    apply hcanAt (x := L l)
    by_cases hld : l = lDone
    · rw [hld, hLDone]; dsimp only [kD]; omega
    · have hcm : l ∈ [30, 31, 32, 33, 34, 35, 36] := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl ⊢
        rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        all_goals first | simp | exact absurd rfl hld
      obtain ⟨h1, h2⟩ := copyMove_lbl_le l hcm
      rw [hL_cm l hcm, hsh_cm l h1]
      have hkCM_315 : 315 + kCM ≤ asmLen cs := by omega
      exact Nat.le_trans (Nat.add_le_add_right h2 kCM) hkCM_315
  refine ExecReach.trans (copyMove_asm_run zFill hSrc hn_lt' hCM' (by dsimp only [kCM, k2, k1, kB, kE]; omega) hLDone
    (hL_cm 30 (by simp)) (hL_cm 31 (by simp)) (hL_cm 32 (by simp)) (hL_cm 33 (by simp))
    (hL_cm 34 (by simp)) (hL_cm 35 (by simp)) (hL_cm 36 (by simp)) hcanCM
    (addr_add_zero S).symm (by rw [hD_eq]; exact (addr_add_zero D).symm)
    (by rw [k13_all r8 (by decide), kg3 r8 (by decide)]; exact (ofNat_toNat64 _).symm)
    hFill0) fun s14 ⟨g14, k14, h14⟩ => ?_
  -- Step 5: pop (add rsp, 8) ++ doneDst 14
  rw [hLDone] at h14
  dsimp only [tailDone, pop] at hTail'
  rw [asmAt_append, asmAt_cons_lbl, asmAt_cons_ins] at hTail'
  obtain ⟨⟨cpop, -⟩, hDone⟩ := hTail'
  have h14_sp : g14.get rsp = Addr.add env.stack.base (hp - 8) := (k14 rsp (by decide)).trans hsp13
  refine ExecReach.trans (ExecReach.of_steps (h14.reg fun _ _ _ _ is => by
    have st := K.add64ri is rsp 8 _ (h14.bytes zFill cpop) rfl
    rw [h14_sp, addr_up (c := 8) (o := hp) (by decide +kernel) (by omega), Nat.add_assoc] at st
    exact st.mono fun _ h => ⟨_, _, _, h⟩)) fun s15 h15 => ?_
  have hretC : rd64 s13.proc.mm.mem (Addr.add env.stack.base hp) = rd64 s0.proc.mm.mem (Addr.add env.stack.base hp) :=
    hfrC.rd64 (fastW_above henv (Nat.le_refl _) (by omega))
  have hDone' : AsmAt img off L J (kD + (alu64ri32 .add rsp 8).length) (doneDst 14) := by
    simpa [asmLen, Asm.len] using hDone
  refine ExecReach.trans (doneDst_run (hp := hp) zFill hEC (by omega)
    (fun i hi => winPtr_off_stack hEC hmC wD (by omega))
    (by rw [hretC]; exact E.probe.ret) (by decide) hDone'
    (gprs_get_set_self _ _ _) h15) fun s16 ⟨g16, mem16, vec16, cf16, zf16, is16, fr16, hv16, k16, hsp16, hr0_16, h15_16⟩ => ?_
  rw [hretC, hpkC, isC.df] at is16
  have k15_all : Keep [rax, rcx, rdx, rbx, rsp] s0.cpu.gpr (g14.set rsp (Addr.add env.stack.base hp)) :=
    (keep_sub kg3).trans (k13_all.trans ((keep_sub k14).trans (keep_set (Keep.refl _ _) (by simp))))
  have k16_all : Keep [rax, rcx, rdx, rbx, rsp, r15] s0.cpu.gpr g16 :=
    (keep_sub k15_all).trans (keep_sub k16)
  exact ExecReach.refl (.copied hkind s13 D S n hlv hdep_lt hcu_ok
    (by omega) hn_lt' rfl hapart hfrC hpkC hmC hEC wD wS g16 mem16 vec16 cf16 zf16
    is16 fr16 hv16 k16_all hsp16
    (by rw [hr0_16, k15_all rdi (by decide)])
    (by rw [h15_16, k15_all r15 (by decide)]; rfl))

private theorem wholeSet_exec {s3 : State}
    (hload : CodeBuf.LoadedX64 prof.feat s0 env.code.base img) (hfit : img.size ≤ env.code.len)
    (hreach : env.code.len < 2 ^ 31) (hpro : off pro < img.size)
    (hStIn : off store < img.size) (hResS : ResolvesAt prof ver env img (off store) true)
    (E : MemCallEntry prof ver cfg env HL m k deepest bias hp top dep maxD r10 s0)
    (hlen0 : k.len.toNat = 0) (hkind : k.kind = .set)
    (hlv : rd64 s0.proc.mm.mem (Addr.add env.ctx 0xC0) = memLeaveWord)
    (hdep_lt : dep + 1 < maxD) (hcu_ok : 15 ≤ (s0.cpu.gpr.get r15).toNat)
    (hI : ItemsAt img off J (memCallItems k deepest bias load store pro))
    (h3 : At s0 env.code.base (fun mem _ => mem = s0.proc.mm.mem)
      (J + asmLen (gate ++ depth deepest ++ budget 15)) (s0.cpu.gpr.set rdx env.ctx) s3) :
    ExecReach prof s3 (MemOutcome prof ver env HL m k pro off hp dep maxD r10 s0) := by
  let cs := code k deepest bias load store
  let L : Nat → Nat := fun x => labelAt x 0 (cs ++ [.lbl lOut])
  obtain ⟨hCode, hLout, hjmp, hJfit⟩ := memCallItems_split hI
  change AsmAt img off L J 0 cs at hCode
  change L lOut = asmLen cs at hLout
  change CodeBuf.SliceAt img (J + asmLen cs) ((jmpRel32 (rel32Disp (J + asmLen cs + 5) (off pro))).map byteToU8) at hjmp
  change J + asmLen cs + 5 ≤ img.size at hJfit
  have hcs_le : asmLen cs ≤ 1531 := code_len_le_any k deepest bias load store
  have hOutLt : asmLen cs < 2 ^ 30 := by omega
  have henv := E.probe.env_ok; have hhp56 := E.hp56; have hhp96 := E.hp96
  have hcanAt : ∀ {x : Nat}, x ≤ asmLen cs →
      Addr.canonical prof.feat.la57 (Addr.add env.code.base (J + x)) = true := fun hx =>
    canonical_in_code (henv := henv) (hfit := hfit) (by omega)
  let pfx := gate ++ depth deepest ++ budget 15
  let enter' : List Asm := [.ins (Trjitt.Emit.X64Encoder.push64 rax),
    .ins (movqXmmFromGprBytes 1 rcx), .ins (movqXmmFromGprBytes 2 rbx),
    X64MemRoutine.frame, .ins (alu64ri32 .cmp r8 memLimit), .jcc .ae lMiss]
  let undo : List Asm := [.lbl lMiss, .ins (movqGprFromXmmBytes rcx 1),
    .ins (movqGprFromXmmBytes rbx 2), .ins (Trjitt.Emit.X64Encoder.pop64 rax), .jmp lOut]
  let pop : Asm := .ins (alu64ri32 .add rsp 8)
  let chk : List Asm := [.ins (alu64ri32 .cmp r8 8), .jcc .b lMiss]
  let lk1 := look rdi rdx 136 28 29
  let tailDone : List Asm := [.lbl lDone, pop, .ins (alu32ri32 .and rsi 255)] ++ doneDst 15
  let vx1 := viaExt rdi rdx store 28 29
  have hcs_w : cs = pfx ++ enter' ++ chk ++ lk1 ++ setFill ++ tailDone ++ vx1 ++ undo := by
    dsimp only [cs]; unfold code; simp only [hlen0, beq_self_eq_true, ↓reduceIte, hkind]
    unfold wholeCode; simp [pfx, enter', chk, lk1, tailDone, vx1, pop, undo, Kind.units, List.append_assoc]
  let kE := asmLen pfx
  let kB := kE + asmLen enter'
  let k1 := kB + asmLen chk
  let kSF := k1 + asmLen lk1
  let kD := kSF + asmLen setFill
  let kV1 := kD + asmLen tailDone
  let kU := kV1 + asmLen vx1
  have hlen_all : asmLen cs = asmLen pfx + asmLen enter' + asmLen chk + asmLen lk1 +
      asmLen setFill + asmLen tailDone + asmLen vx1 + asmLen undo := by
    rw [hcs_w]; simp only [asmLen_append]
  have hno_pfx : ∀ x, hasLbl x pfx = false := fun x => by simp [pfx, hasLbl_append, hasLbl_gate, hasLbl_depth, hasLbl_budget]
  have hno_ent : ∀ x, hasLbl x enter' = false := fun x => by simp [enter', X64MemRoutine.frame, hasLbl]
  have hno_chk : ∀ x, hasLbl x chk = false := fun x => by simp [chk, hasLbl]
  have hno_lk1 : ∀ x, x ≠ 29 → hasLbl x lk1 = false := fun x hx => hasLbl_look x rdi rdx 136 28 29 hx
  have hno_vx1 : ∀ x, x ≠ 28 → hasLbl x vx1 = false := fun x hx => hasLbl_viaExt x rdi rdx store 28 29 hx
  have hno_sf : ∀ x, x < 50 ∨ 52 < x → hasLbl x setFill = false :=
    fun x hx => hasLbl_false_of_lblsIn x 50 52 setFill (by decide +kernel) hx
  have hno_tail : ∀ x, x ≠ lDone → hasLbl x tailDone = false := fun x hx => by
    simp [tailDone, pop, hasLbl_append, hasLbl_doneDst, hasLbl, beq_eq_false_iff_ne.mpr (Ne.symm hx)]
  have hL29 : L 29 = kSF := by
    have heq : cs ++ [.lbl lOut] = (pfx ++ enter' ++ chk) ++ lk1 ++ (setFill ++ tailDone ++ vx1 ++ undo ++ [.lbl lOut]) := by
      rw [hcs_w]; simp [List.append_assoc]
    dsimp only [L]; rw [heq, labelAt_mid 29 _ _ _ (by simp only [hasLbl_append, hno_pfx, hno_ent, hno_chk, Bool.or_self]) (by decide +kernel)]
    have : labelAt 29 (asmLen (pfx ++ enter' ++ chk)) lk1 = asmLen (pfx ++ enter' ++ chk) + asmLen lk1 := by
      simp [lk1, look, labelAt, asmLen, Asm.len]; omega
    rw [this]; simp only [asmLen_append, kSF, k1, kB, kE]
  have hL50 : L 50 = kSF + asmLen [.ins (mov64rr rax rsi), .ins (alu32ri32 .and rax 255),
      .ins (mov64ri rcx 0x0101010101010101), .ins (imul64rr rax rcx), .ins (mov64rr rcx r8)] := by
    have heq : cs ++ [.lbl lOut] = (pfx ++ enter' ++ chk ++ lk1) ++ setFill ++ (tailDone ++ vx1 ++ undo ++ [.lbl lOut]) := by
      rw [hcs_w]; simp [List.append_assoc]
    dsimp only [L]; rw [heq, labelAt_mid 50 _ _ _ (by simp only [hasLbl_append, hno_pfx, hno_ent, hno_chk, hno_lk1 50 (by decide), Bool.or_self]) (by decide +kernel)]
    rw [show asmLen (pfx ++ enter' ++ chk ++ lk1) = 0 + kSF by simp only [asmLen_append, kSF, k1, kB, kE]; omega,
        labelAt_shift 50 0 kSF setFill (by decide +kernel)]
    have h1 : labelAt 50 0 setFill = 26 := (by decide +kernel)
    have h2 : asmLen [.ins (mov64rr rax rsi), .ins (alu32ri32 .and rax 255),
      .ins (mov64ri rcx 0x0101010101010101), .ins (imul64rr rax rcx), .ins (mov64rr rcx r8)] = 26 := (by decide +kernel)
    omega
  have hL51 : L 51 = L 50 + asmLen ([.lbl 50, .ins (alu64ri32 .cmp rcx 32), .jcc .b 51] ++
      X64MemRoutine.set8 0 ++ X64MemRoutine.set8 8 ++ X64MemRoutine.set8 16 ++ X64MemRoutine.set8 24 ++
      [.ins (alu64ri32 .add rdx 32), .ins (alu64ri32 .sub rcx 32), .jmp 50]) := by
    have heq : cs ++ [.lbl lOut] = (pfx ++ enter' ++ chk ++ lk1) ++ setFill ++ (tailDone ++ vx1 ++ undo ++ [.lbl lOut]) := by
      rw [hcs_w]; simp [List.append_assoc]
    rw [hL50]
    show labelAt 51 0 (cs ++ [.lbl lOut]) = _
    rw [heq, labelAt_mid 51 _ _ _ (by simp only [hasLbl_append, hno_pfx, hno_ent, hno_chk, hno_lk1 51 (by decide), Bool.or_self]) (by decide +kernel)]
    rw [show asmLen (pfx ++ enter' ++ chk ++ lk1) = 0 + kSF by simp only [asmLen_append, kSF, k1, kB, kE]; omega,
        labelAt_shift 51 0 kSF setFill (by decide +kernel)]
    have h1 : labelAt 51 0 setFill = 64 := (by decide +kernel)
    have h2 : asmLen [.ins (mov64rr rax rsi), .ins (alu32ri32 .and rax 255),
      .ins (mov64ri rcx 0x0101010101010101), .ins (imul64rr rax rcx), .ins (mov64rr rcx r8)] = 26 := (by decide +kernel)
    have h3 : asmLen ([.lbl 50, .ins (alu64ri32 .cmp rcx 32), .jcc .b 51] ++
      X64MemRoutine.set8 0 ++ X64MemRoutine.set8 8 ++ X64MemRoutine.set8 16 ++ X64MemRoutine.set8 24 ++
      [.ins (alu64ri32 .add rdx 32), .ins (alu64ri32 .sub rcx 32), .jmp 50]) = 38 := (by decide +kernel)
    omega
  have hL52 : L 52 = L 51 + asmLen [.lbl 51, .ins (alu64ri32 .cmp rcx 8), .jcc .b 52,
      .ins (mov64mr rdx 0 rax), .ins (alu64ri32 .add rdx 8), .ins (alu64ri32 .sub rcx 8), .jmp 51] := by
    have heq : cs ++ [.lbl lOut] = (pfx ++ enter' ++ chk ++ lk1) ++ setFill ++ (tailDone ++ vx1 ++ undo ++ [.lbl lOut]) := by
      rw [hcs_w]; simp [List.append_assoc]
    rw [hL51, hL50]
    show labelAt 52 0 (cs ++ [.lbl lOut]) = _
    rw [heq, labelAt_mid 52 _ _ _ (by simp only [hasLbl_append, hno_pfx, hno_ent, hno_chk, hno_lk1 52 (by decide), Bool.or_self]) (by decide +kernel)]
    rw [show asmLen (pfx ++ enter' ++ chk ++ lk1) = 0 + kSF by simp only [asmLen_append, kSF, k1, kB, kE]; omega,
        labelAt_shift 52 0 kSF setFill (by decide +kernel)]
    have h1 : labelAt 52 0 setFill = 90 := (by decide +kernel)
    have h2 : asmLen [.ins (mov64rr rax rsi), .ins (alu32ri32 .and rax 255),
      .ins (mov64ri rcx 0x0101010101010101), .ins (imul64rr rax rcx), .ins (mov64rr rcx r8)] = 26 := (by decide +kernel)
    have h3 : asmLen ([.lbl 50, .ins (alu64ri32 .cmp rcx 32), .jcc .b 51] ++
      X64MemRoutine.set8 0 ++ X64MemRoutine.set8 8 ++ X64MemRoutine.set8 16 ++ X64MemRoutine.set8 24 ++
      [.ins (alu64ri32 .add rdx 32), .ins (alu64ri32 .sub rcx 32), .jmp 50]) = 38 := (by decide +kernel)
    have h4 : asmLen [.lbl 51, .ins (alu64ri32 .cmp rcx 8), .jcc .b 52,
      .ins (mov64mr rdx 0 rax), .ins (alu64ri32 .add rdx 8), .ins (alu64ri32 .sub rcx 8), .jmp 51] = 26 := (by decide +kernel)
    omega
  have hLDone : L lDone = kD := by
    have heq : cs ++ [.lbl lOut] = (pfx ++ enter' ++ chk ++ lk1 ++ setFill) ++
        .lbl lDone :: (tailDone.tail ++ vx1 ++ undo ++ [.lbl lOut]) := by
      rw [hcs_w]; simp [tailDone, List.append_assoc]
    dsimp only [L]; rw [heq, labelAt_at lDone _ _ (by simp only [hasLbl_append, hno_pfx, hno_ent,
      hno_chk, hno_lk1 lDone (by decide), hno_sf lDone (by decide), Bool.or_self])]
    simp only [asmLen_append, kD, kSF, k1, kB, kE]
  have hL28 : L 28 = kV1 := by
    have heq : cs ++ [.lbl lOut] = (pfx ++ enter' ++ chk ++ lk1 ++ setFill ++ tailDone) ++ .lbl 28 :: (vx1.tail ++ undo ++ [.lbl lOut]) := by
      rw [hcs_w]; simp [vx1, viaExt, List.append_assoc]
    dsimp only [L]; rw [heq, labelAt_at 28 _ _ (by simp only [hasLbl_append, hno_pfx, hno_ent, hno_chk,
      hno_lk1 28 (by decide), hno_sf 28 (by decide), hno_tail 28 (by decide), Bool.or_self])]
    simp only [asmLen_append, kV1, kD, kSF, k1, kB, kE]
  have hLMiss : L lMiss = kU := by
    have heq : cs ++ [.lbl lOut] = (pfx ++ enter' ++ chk ++ lk1 ++ setFill ++ tailDone ++ vx1) ++ .lbl lMiss :: (undo.tail ++ [.lbl lOut]) := by
      rw [hcs_w]; simp [undo, List.append_assoc]
    dsimp only [L]; rw [heq, labelAt_at lMiss _ _ (by simp only [hasLbl_append, hno_pfx, hno_ent, hno_chk,
      hno_lk1 lMiss (by decide), hno_sf lMiss (by decide), hno_tail lMiss (by decide),
      hno_vx1 lMiss (by decide), Bool.or_self])]
    simp only [asmLen_append, kU, kV1, kD, kSF, k1, kB, kE]
  rw [hcs_w, asmAt_append, asmAt_append, asmAt_append, asmAt_append, asmAt_append, asmAt_append, asmAt_append] at hCode
  obtain ⟨⟨⟨⟨⟨⟨⟨-, hEnt⟩, hChk⟩, hLk1⟩, hSF⟩, hTail⟩, hVx1⟩, hUndo⟩ := hCode
  have hEnt' : AsmAt img off L J kE enter' := by simpa [kE] using hEnt
  have hChk' : AsmAt img off L J kB chk := by simpa [asmLen_append, kB, kE] using hChk
  have hLk1' : AsmAt img off L J k1 lk1 := by simpa [asmLen_append, k1, kB, kE, Nat.add_assoc] using hLk1
  have hSF' : AsmAt img off L J kSF setFill := by simpa [asmLen_append, kSF, k1, kB, kE, Nat.add_assoc] using hSF
  have hTail' : AsmAt img off L J kD tailDone := by simpa [asmLen_append, kD, kSF, k1, kB, kE, Nat.add_assoc] using hTail
  have hVx1' : AsmAt img off L J kV1 vx1 := by simpa [asmLen_append, kV1, kD, kSF, k1, kB, kE, Nat.add_assoc] using hVx1
  have hUndo' : AsmAt img off L J kU undo := by simpa [asmLen_append, kU, kV1, kD, kSF, k1, kB, kE, Nat.add_assoc] using hUndo
  let g3 := s0.cpu.gpr.set rdx env.ctx
  have hsp3 : g3.get rsp = Addr.add env.stack.base hp := by rw [gprs_get_set_ne _ (by decide), E.probe.rsp]
  have kg3 : Keep [rax, rcx, rdx] s0.cpu.gpr g3 := keep_set (Keep.refl _ _) (by simp)
  have hlt_u : kU + asmLen undo < 2 ^ 30 := by dsimp only [kU, kV1, kD, kSF, k1, kB, kE]; omega
  have hle_u : kU ≤ asmLen cs := by dsimp only [kU, kV1, kD, kSF, k1, kB, kE]; omega
  refine ExecReach.trans (enter'_run hload hfit E.probe hsp3 hEnt' (by dsimp only [kE, enter'] at hlen_all ⊢; omega)
    (by rw [hLMiss]; omega) (hcanAt (by rw [hLMiss]; omega)) h3) fun s4 ⟨g4, kg4, hsp4, h4⟩ => ?_
  rcases h4 with ⟨h4, hcx4, hn_lt⟩ | hMiss4
  case inr => exact run_undo_refused hload hfit hreach hpro E hdep_lt hLout hJfit hOutLt hjmp hLMiss hUndo' hlt_u kg3 hsp3 kg4 hsp4 hMiss4
  have hr8_4 : g4.get r8 = s0.cpu.gpr.get r8 := (kg4 r8 (by decide)).trans (kg3 r8 (by decide))
  let n := (s0.cpu.gpr.get r8).toNat
  have hn_lt' : n < 2750 := by rw [gprs_get_set_ne _ (by decide)] at hn_lt; exact hn_lt
  have hr8_nat : g4.get r8 = BitVec.ofNat 64 n := by rw [hr8_4]; exact (ofNat_toNat64 _).symm
  have CL : ImgCode prof s0 img env.code.base (Looking env s0 hp (g3.get rax) (g3.get rcx) (g3.get rbx)) :=
    imgCode_looking hload hfit E.probe
  dsimp only [chk] at hChk'
  rw [asmAt_cons_ins, asmAt_cons_jcc] at hChk'
  obtain ⟨cc1, cc2, -⟩ := hChk'
  have t_lt8 := at_jcc_step CL (h4.cast rfl rfl) .b lMiss
    (fun _ _ _ _ is _ => by have st := K.cmp64ri is r8 8 _ (CL h4 cc1) rfl; rw [Nat.add_assoc] at st; exact st)
    cc2 (by have : asmLen chk = (alu64ri32 .cmp r8 8).length + 6 := rfl; dsimp only [kB, kE]; omega)
    (by rw [hLMiss]; omega) (hcanAt (by rw [hLMiss]; omega)) rfl
  refine ExecReach.trans (ExecReach.of_steps t_lt8) fun s5 h5 => ?_
  rw [hr8_nat, show ((8 : Int32).toBitVec.signExtend 64).toNat = 8 by decide +kernel,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h5
  by_cases h8 : n < 8
  · simp only [ccVal, h8, decide_true, ↓reduceIte] at h5
    exact run_undo_refused hload hfit hreach hpro E hdep_lt hLout hJfit hOutLt hjmp hLMiss hUndo' hlt_u kg3 hsp3 kg4 hsp4 h5
  simp only [ccVal, h8, decide_false, Bool.false_eq_true, ↓reduceIte] at h5
  have h5' : LAt env s0 hp (g3.get rax) (g3.get rcx) (g3.get rbx) J k1 g4 s5 :=
    h5.cast (by simp [k1, chk, asmLen, Asm.len]; omega) rfl
  have hR1 : Regs rdi rdx := ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
  rw [← hL28] at hVx1'
  refine ExecReach.trans (lookExt_asm_run (va := rdi) (out := rdx) (d := 136) (tid := store) (ext := 28) (back := 29) (wr := true)
    (v := UInt64.ofBitVec (s0.cpu.gpr.get rdi)) hR1 (by decide) (by decide) hload hfit hreach E.probe rfl hStIn hResS (by omega) hn_lt'
    hLk1' hVx1' (by dsimp only [k1, kB, kE, lk1] at hlen_all ⊢; omega) (by rw [hL28]; dsimp only [kV1, kD, kSF, k1, kB, kE, vx1] at hlen_all ⊢; omega)
    hL29 (by rw [hLMiss]; omega)
    (hcanAt (by rw [hL28]; dsimp only [kV1, kD, kSF, k1, kB, kE]; omega))
    (hcanAt (by rw [hLMiss]; omega))
    (hcanAt (by rw [hL29]; dsimp only [kSF, k1, kB, kE]; omega))
    (by rw [kg4 rdi (by decide), kg3 rdi (by decide)]) hr8_nat hcx4 hsp4 h5') fun s6 ⟨g6, k6, h6⟩ => ?_
  have k6_all : Keep [rax, rcx, rdx, rbx, rsp] g3 g6 := kg4.trans (keep_sub k6)
  have hsp6 : g6.get rsp = Addr.add env.stack.base (hp - 8) := (k6 rsp (by decide)).trans hsp4
  rcases h6 with ⟨h6, wD, -⟩ | hMiss6
  case inr => exact run_undo_refused hload hfit hreach hpro E hdep_lt hLout hJfit hOutLt hjmp hLMiss hUndo' hlt_u kg3 hsp3 k6_all hsp6 hMiss6
  rw [hL29] at h6
  obtain ⟨memC, vecC, cfC, zfC, isC, frC, hxC, hcC, hbC⟩ := h6
  have hpkC : s6.cpu.pkru = s0.cpu.pkru := isC.pkru
  have hfrC : MemFrame (FastW env hp) s0.proc.mm.mem s6.proc.mm.mem := by rw [isC.mem]; exact frC
  have hEC := envOk_of_frame henv hpkC hfrC
  have hmC := mapped_of_frame E.probe.mapped henv (by omega) hpkC hfrC
  have hloadC := loaded_of_frame (hi := hp) henv (by omega) hfit hpkC hfrC hload
  let D := g6.get rdx
  have zFill := fillOk_img_of_winPtr hloadC hfit hEC hmC wD
  have hrsi6 : g6.get rsi = s0.cpu.gpr.get rsi := (k6_all rsi (by decide)).trans (kg3 rsi (by decide))
  have hFill0 : Fill s6 env.code.base D n (fun _ => (s0.cpu.gpr.get rsi).setWidth 8) (J + kSF) g6 (fun _ => False) s6 :=
    ⟨s6.proc.mm.mem, s6.cpu.vec, s6.cpu.rflags.cf, s6.cpu.rflags.zf,
      ⟨isC.rip, isC.gpr, rfl, rfl, rfl, rfl, isC.tf, isC.ac, rfl, rfl, isC.shstk⟩,
      MemFrame.refl hEC.noalias, fun _ _ h => False.elim h⟩
  have hlsf : asmLen setFill = 107 := by decide +kernel
  have hlp1 : asmLen [.ins (mov64rr rax rsi), .ins (alu32ri32 .and rax 255),
      .ins (mov64ri rcx 0x0101010101010101), .ins (imul64rr rax rcx), .ins (mov64rr rcx r8)] = 26 := by decide +kernel
  have hlp2 : asmLen ([.lbl 50, .ins (alu64ri32 .cmp rcx 32), .jcc .b 51] ++
      X64MemRoutine.set8 0 ++ X64MemRoutine.set8 8 ++ X64MemRoutine.set8 16 ++ X64MemRoutine.set8 24 ++
      [.ins (alu64ri32 .add rdx 32), .ins (alu64ri32 .sub rcx 32), .jmp 50]) = 38 := by decide +kernel
  have hlp3 : asmLen [.lbl 51, .ins (alu64ri32 .cmp rcx 8), .jcc .b 52,
      .ins (mov64mr rdx 0 rax), .ins (alu64ri32 .add rdx 8), .ins (alu64ri32 .sub rcx 8), .jmp 51] = 26 := by decide +kernel
  refine ExecReach.trans (setFill_asm_run zFill (fun _ _ => by rw [hrsi6]) (by omega) hn_lt' hSF'
    (by dsimp only [kSF, k1, kB, kE]; omega) hL50 hL51 hL52
    (hcanAt (by rw [hL50, hlp1]; dsimp only [kSF, k1, kB, kE]; omega))
    (hcanAt (by rw [hL51, hL50, hlp1, hlp2]; dsimp only [kSF, k1, kB, kE]; omega))
    (by rw [hLDone, hL52, hL51, hL50, hlp1, hlp2, hlp3]; dsimp only [kD]; omega)
    (hcanAt (by rw [hLDone]; dsimp only [kD, kSF, k1, kB, kE]; omega))
    (hcanAt (by rw [hL52, hL51, hL50, hlp1, hlp2, hlp3]; dsimp only [kSF, k1, kB, kE]; omega))
    (addr_add_zero D).symm (by rw [k6_all r8 (by decide), kg3 r8 (by decide)]; exact (ofNat_toNat64 _).symm)
    hFill0) fun s7 ⟨g7, k7, h7⟩ => ?_
  dsimp only [tailDone, pop] at hTail'
  rw [asmAt_append, asmAt_cons_lbl, asmAt_cons_ins, asmAt_cons_ins] at hTail'
  obtain ⟨⟨cpop, cand, -⟩, hDone⟩ := hTail'
  have h7_sp : g7.get rsp = Addr.add env.stack.base (hp - 8) := (k7 rsp (by decide)).trans hsp6
  have h7_si : g7.get rsi = s0.cpu.gpr.get rsi := (k7 rsi (by decide)).trans hrsi6
  refine ExecReach.trans (ExecReach.of_steps (h7.reg fun _ _ _ _ is => by
    have st := K.add64ri is rsp 8 _ (h7.bytes zFill cpop) rfl
    rw [h7_sp, addr_up (c := 8) (o := hp) (by decide +kernel) (by omega), Nat.add_assoc] at st
    exact st.mono fun _ h => ⟨_, _, _, h⟩)) fun s8 h8_s => ?_
  refine ExecReach.trans (ExecReach.of_steps (h8_s.reg fun _ _ _ _ is => by
    have st := K.and32ri is rsi 255 _ (h8_s.bytes zFill cand) rfl
    rw [gprs_get_set_ne _ (by decide), h7_si, and32_255_eq, Nat.add_assoc] at st
    exact st.mono fun _ h => ⟨_, _, _, h⟩)) fun s9 h9 => ?_
  have hretC : rd64 s6.proc.mm.mem (Addr.add env.stack.base hp) = rd64 s0.proc.mm.mem (Addr.add env.stack.base hp) :=
    hfrC.rd64 (fastW_above henv (Nat.le_refl _) (by omega))
  have hDone' : AsmAt img off L J (kD + (alu64ri32 .add rsp 8).length + (alu32ri32 .and rsi 255).length) (doneDst 15) := by
    simpa [asmLen, Asm.len, Nat.add_assoc] using hDone
  refine ExecReach.trans (doneDst_run (hp := hp) zFill hEC (by omega)
    (fun i hi => winPtr_off_stack hEC hmC wD (by omega))
    (by rw [hretC]; exact E.probe.ret) (by decide) hDone'
    (by rw [gprs_get_set_ne _ (by decide), gprs_get_set_self]) h9) fun s10 ⟨g10, mem10, vec10, cf10, zf10, is10, fr10, hv10, k10, hsp10, hr0_10, h15_10⟩ => ?_
  rw [hretC, hpkC, isC.df] at is10
  have k9_all : Keep [rax, rcx, rdx, rbx, rsi, rsp] s0.cpu.gpr ((g7.set rsp (Addr.add env.stack.base hp)).set rsi (s0.cpu.gpr.get rsi &&& 255#64)) :=
    (keep_sub kg3).trans ((keep_sub k6_all).trans ((keep_sub k7).trans
      (keep_set (keep_set (Keep.refl _ _) (by simp)) (by simp))))
  have k10_all : Keep [rax, rcx, rdx, rbx, rsi, rsp, r15] s0.cpu.gpr g10 :=
    (keep_sub k9_all).trans (keep_sub k10)
  exact ExecReach.refl (.filled hkind s6 D n hlv hdep_lt hcu_ok (by omega) hn_lt' rfl
    hfrC hpkC hmC hEC wD g10 mem10 vec10 cf10 zf10 is10 fr10 hv10 k10_all hsp10
    (by rw [hr0_10, k9_all rdi (by decide)])
    (by rw [k10 rsi (by decide), gprs_get_set_self])
    (by rw [h15_10, k9_all r15 (by decide)]; rfl))

private theorem wholeCmp_exec {s3 : State}
    (hload : CodeBuf.LoadedX64 prof.feat s0 env.code.base img) (hfit : img.size ≤ env.code.len)
    (hreach : env.code.len < 2 ^ 31) (hpro : off pro < img.size)
    (hLdIn : off load < img.size) (hResL : ResolvesAt prof ver env img (off load) false)
    (E : MemCallEntry prof ver cfg env HL m k deepest bias hp top dep maxD r10 s0)
    (hlen0 : k.len.toNat = 0) (hkind : k.kind = .cmp)
    (hlv : rd64 s0.proc.mm.mem (Addr.add env.ctx 0xC0) = memLeaveWord)
    (hdep_lt : dep + 1 < maxD) (hcu_ok : 18 ≤ (s0.cpu.gpr.get r15).toNat)
    (hI : ItemsAt img off J (memCallItems k deepest bias load store pro))
    (h3 : At s0 env.code.base (fun mem _ => mem = s0.proc.mm.mem)
      (J + asmLen (gate ++ depth deepest ++ budget 18)) (s0.cpu.gpr.set rdx env.ctx) s3) :
    ExecReach prof s3 (MemOutcome prof ver env HL m k pro off hp dep maxD r10 s0) := by
  let cs := code k deepest bias load store
  let L : Nat → Nat := fun x => labelAt x 0 (cs ++ [.lbl lOut])
  obtain ⟨hCode, hLout, hjmp, hJfit⟩ := memCallItems_split hI
  change AsmAt img off L J 0 cs at hCode
  change L lOut = asmLen cs at hLout
  change CodeBuf.SliceAt img (J + asmLen cs) ((jmpRel32 (rel32Disp (J + asmLen cs + 5) (off pro))).map byteToU8) at hjmp
  change J + asmLen cs + 5 ≤ img.size at hJfit
  have hcs_le : asmLen cs ≤ 1531 := code_len_le_any k deepest bias load store
  have hOutLt : asmLen cs < 2 ^ 30 := by omega
  have henv := E.probe.env_ok; have hhp56 := E.hp56; have hhp96 := E.hp96
  have hcanAt : ∀ {x : Nat}, x ≤ asmLen cs →
      Addr.canonical prof.feat.la57 (Addr.add env.code.base (J + x)) = true := fun hx =>
    canonical_in_code (henv := henv) (hfit := hfit) (by omega)
  have hcanOut : Addr.canonical prof.feat.la57 (Addr.add env.code.base (J + L lOut)) = true :=
    hcanAt (by rw [hLout]; exact Nat.le_refl _)
  have C : ImgCode prof s0 img env.code.base (fun mem _ => mem = s0.proc.mm.mem) := imgCode_eq hload
  let res : Int32 := Int32.ofNat (4092 + bias)
  let pfx := gate ++ depth deepest ++ budget 18
  let enter' : List Asm := [.ins (Trjitt.Emit.X64Encoder.push64 rax),
    .ins (movqXmmFromGprBytes 1 rcx), .ins (movqXmmFromGprBytes 2 rbx),
    X64MemRoutine.frame, .ins (alu64ri32 .cmp r8 memLimit), .jcc .ae lMiss]
  let undo : List Asm := [.lbl lMiss, .ins (movqGprFromXmmBytes rcx 1),
    .ins (movqGprFromXmmBytes rbx 2), .ins (Trjitt.Emit.X64Encoder.pop64 rax), .jmp lOut]
  let pop : Asm := .ins (alu64ri32 .add rsp 8)
  let chk : List Asm := [.ins (alu64ri32 .cmp r8 8), .jcc .b lMiss]
  let lk1 := look rdi rdx 56 24 25
  let lk2 := look rsi rbx 56 26 27
  let tailDone : List Asm := [pop] ++ storeCmp res
  let vx1 := viaExt rdi rdx load 24 25
  let vx2 := viaExt rsi rbx load 26 27
  have hcs_w : cs = pfx ++ cmpAlign ++ enter' ++ chk ++ lk1 ++ lk2 ++ [clearCmp res] ++ cmpDiff ++ tailDone ++ vx1 ++ vx2 ++ undo := by
    dsimp only [cs]; unfold code; simp only [hlen0, beq_self_eq_true, ↓reduceIte, hkind]
    unfold wholeCode; simp [pfx, enter', chk, lk1, lk2, tailDone, vx1, vx2, pop, undo, res, Kind.units, List.append_assoc]
  let kA := asmLen pfx
  let kE := kA + asmLen cmpAlign
  let kB := kE + asmLen enter'
  let k1 := kB + asmLen chk
  let k2 := k1 + asmLen lk1
  let kCl := k2 + asmLen lk2
  let kCD := kCl + asmLen [clearCmp res]
  let kT := kCD + asmLen cmpDiff
  let kV1 := kT + asmLen tailDone
  let kV2 := kV1 + asmLen vx1
  let kU := kV2 + asmLen vx2
  have hlen_all : asmLen cs = asmLen pfx + asmLen cmpAlign + asmLen enter' + asmLen chk +
      asmLen lk1 + asmLen lk2 + asmLen [clearCmp res] + asmLen cmpDiff + asmLen tailDone +
      asmLen vx1 + asmLen vx2 + asmLen undo := by
    rw [hcs_w]; simp only [asmLen_append]
  have hno_pfx : ∀ x, hasLbl x pfx = false := fun x => by simp [pfx, hasLbl_append, hasLbl_gate, hasLbl_depth, hasLbl_budget]
  have hno_ent : ∀ x, hasLbl x enter' = false := fun x => by simp [enter', X64MemRoutine.frame, hasLbl]
  have hno_chk : ∀ x, hasLbl x chk = false := fun x => by simp [chk, hasLbl]
  have hno_lk1 : ∀ x, x ≠ 25 → hasLbl x lk1 = false := fun x hx => hasLbl_look x rdi rdx 56 24 25 hx
  have hno_lk2 : ∀ x, x ≠ 27 → hasLbl x lk2 = false := fun x hx => hasLbl_look x rsi rbx 56 26 27 hx
  have hno_vx1 : ∀ x, x ≠ 24 → hasLbl x vx1 = false := fun x hx => hasLbl_viaExt x rdi rdx load 24 25 hx
  have hno_vx2 : ∀ x, x ≠ 26 → hasLbl x vx2 = false := fun x hx => hasLbl_viaExt x rsi rbx load 26 27 hx
  have hno_clr : ∀ x, hasLbl x [clearCmp res] = false := fun x => by simp [clearCmp, hasLbl]
  have hno_tail : ∀ x, hasLbl x tailDone = false := fun x => by simp [tailDone, pop, storeCmp, doneCmp, hasLbl_append, hasLbl]
  have hno_cd : ∀ x, x < 40 ∨ 42 < x → hasLbl x cmpDiff = false :=
    fun x hx => hasLbl_false_of_lblsIn x 40 42 cmpDiff (by decide +kernel) hx
  have hL25 : L 25 = k2 := by
    have heq : cs ++ [.lbl lOut] = (pfx ++ cmpAlign ++ enter' ++ chk) ++ lk1 ++ (lk2 ++ [clearCmp res] ++ cmpDiff ++ tailDone ++ vx1 ++ vx2 ++ undo ++ [.lbl lOut]) := by
      rw [hcs_w]; simp [List.append_assoc]
    dsimp only [L]; rw [heq, labelAt_mid 25 _ _ _ (by simp only [hasLbl_append, hno_pfx, hasLbl_cmpAlign, hno_ent, hno_chk, Bool.or_self]) (by decide +kernel)]
    have : labelAt 25 (asmLen (pfx ++ cmpAlign ++ enter' ++ chk)) lk1 = asmLen (pfx ++ cmpAlign ++ enter' ++ chk) + asmLen lk1 := by
      simp [lk1, look, labelAt, asmLen, Asm.len]; omega
    rw [this]; simp only [asmLen_append, k2, k1, kB, kE, kA]
  have hL27 : L 27 = kCl := by
    have heq : cs ++ [.lbl lOut] = (pfx ++ cmpAlign ++ enter' ++ chk ++ lk1) ++ lk2 ++ ([clearCmp res] ++ cmpDiff ++ tailDone ++ vx1 ++ vx2 ++ undo ++ [.lbl lOut]) := by
      rw [hcs_w]; simp [List.append_assoc]
    dsimp only [L]; rw [heq, labelAt_mid 27 _ _ _ (by simp only [hasLbl_append, hno_pfx, hasLbl_cmpAlign, hno_ent, hno_chk, hno_lk1 27 (by decide), Bool.or_self]) (by decide +kernel)]
    have : labelAt 27 (asmLen (pfx ++ cmpAlign ++ enter' ++ chk ++ lk1)) lk2 = asmLen (pfx ++ cmpAlign ++ enter' ++ chk ++ lk1) + asmLen lk2 := by
      simp [lk2, look, labelAt, asmLen, Asm.len]; omega
    rw [this]; simp only [asmLen_append, kCl, k2, k1, kB, kE, kA]
  have hL40 : L 40 = kCD + (mov64rr rcx r8).length := by
    have heq : cs ++ [.lbl lOut] = (pfx ++ cmpAlign ++ enter' ++ chk ++ lk1 ++ lk2 ++ [clearCmp res]) ++ cmpDiff ++ (tailDone ++ vx1 ++ vx2 ++ undo ++ [.lbl lOut]) := by
      rw [hcs_w]; simp [List.append_assoc]
    dsimp only [L]; rw [heq, labelAt_mid 40 _ _ _ (by simp only [hasLbl_append, hno_pfx, hasLbl_cmpAlign, hno_ent, hno_chk,
      hno_lk1 40 (by decide), hno_lk2 40 (by decide), hno_clr, Bool.or_self]) (by decide +kernel)]
    rw [show asmLen (pfx ++ cmpAlign ++ enter' ++ chk ++ lk1 ++ lk2 ++ [clearCmp res]) = 0 + kCD by simp only [asmLen_append, kCD, kCl, k2, k1, kB, kE, kA]; omega,
        labelAt_shift 40 0 kCD cmpDiff (by decide +kernel)]
    have : labelAt 40 0 cmpDiff = (mov64rr rcx r8).length := (by decide +kernel); omega
  have hL41 : L 41 = L 40 + asmLen [.lbl 40, .ins (mov64rm rax rdx 0), .ins (xor64rm rax rbx 0), .jcc .ne 41,
      .ins (alu64ri32 .add rdx 8), .ins (alu64ri32 .add rbx 8), .ins (alu64ri32 .sub rcx 8),
      .ins (alu64ri32 .cmp rcx 8), .jcc .a 40, .ins (alu64rr .add rdx rcx), .ins (alu64rr .add rbx rcx),
      .ins (mov64rm rax rdx (-8)), .ins (xor64rm rax rbx (-8)), .jcc .e 42,
      .ins (alu64ri32 .sub rdx 8), .ins (alu64ri32 .sub rbx 8)] := by
    have heq : cs ++ [.lbl lOut] = (pfx ++ cmpAlign ++ enter' ++ chk ++ lk1 ++ lk2 ++ [clearCmp res]) ++ cmpDiff ++ (tailDone ++ vx1 ++ vx2 ++ undo ++ [.lbl lOut]) := by
      rw [hcs_w]; simp [List.append_assoc]
    rw [hL40]
    show labelAt 41 0 (cs ++ [.lbl lOut]) = _
    rw [heq, labelAt_mid 41 _ _ _ (by simp only [hasLbl_append, hno_pfx, hasLbl_cmpAlign, hno_ent, hno_chk,
      hno_lk1 41 (by decide), hno_lk2 41 (by decide), hno_clr, Bool.or_self]) (by decide +kernel)]
    rw [show asmLen (pfx ++ cmpAlign ++ enter' ++ chk ++ lk1 ++ lk2 ++ [clearCmp res]) = 0 + kCD by simp only [asmLen_append, kCD, kCl, k2, k1, kB, kE, kA]; omega,
        labelAt_shift 41 0 kCD cmpDiff (by decide +kernel)]
    have h41_eq : labelAt 41 0 cmpDiff = (mov64rr rcx r8).length +
        asmLen [.lbl 40, .ins (mov64rm rax rdx 0), .ins (xor64rm rax rbx 0), .jcc .ne 41,
          .ins (alu64ri32 .add rdx 8), .ins (alu64ri32 .add rbx 8), .ins (alu64ri32 .sub rcx 8),
          .ins (alu64ri32 .cmp rcx 8), .jcc .a 40, .ins (alu64rr .add rdx rcx), .ins (alu64rr .add rbx rcx),
          .ins (mov64rm rax rdx (-8)), .ins (xor64rm rax rbx (-8)), .jcc .e 42,
          .ins (alu64ri32 .sub rdx 8), .ins (alu64ri32 .sub rbx 8)] := by decide +kernel
    omega
  have hL42 : L 42 = kCD + asmLen cmpDiff := by
    have heq : cs ++ [.lbl lOut] = (pfx ++ cmpAlign ++ enter' ++ chk ++ lk1 ++ lk2 ++ [clearCmp res]) ++ cmpDiff ++ (tailDone ++ vx1 ++ vx2 ++ undo ++ [.lbl lOut]) := by
      rw [hcs_w]; simp [List.append_assoc]
    dsimp only [L]; rw [heq, labelAt_mid 42 _ _ _ (by simp only [hasLbl_append, hno_pfx, hasLbl_cmpAlign, hno_ent, hno_chk,
      hno_lk1 42 (by decide), hno_lk2 42 (by decide), hno_clr, Bool.or_self]) (by decide +kernel)]
    rw [show asmLen (pfx ++ cmpAlign ++ enter' ++ chk ++ lk1 ++ lk2 ++ [clearCmp res]) = 0 + kCD by simp only [asmLen_append, kCD, kCl, k2, k1, kB, kE, kA]; omega,
        labelAt_shift 42 0 kCD cmpDiff (by decide +kernel)]
    have : labelAt 42 0 cmpDiff = asmLen cmpDiff := (by decide +kernel); omega
  have hL24 : L 24 = kV1 := by
    have heq : cs ++ [.lbl lOut] = (pfx ++ cmpAlign ++ enter' ++ chk ++ lk1 ++ lk2 ++ [clearCmp res] ++ cmpDiff ++ tailDone) ++ .lbl 24 :: (vx1.tail ++ vx2 ++ undo ++ [.lbl lOut]) := by
      rw [hcs_w]; simp [vx1, viaExt, List.append_assoc]
    dsimp only [L]; rw [heq, labelAt_at 24 _ _ (by simp only [hasLbl_append, hno_pfx, hasLbl_cmpAlign, hno_ent, hno_chk,
      hno_lk1 24 (by decide), hno_lk2 24 (by decide), hno_clr, hno_cd 24 (by decide), hno_tail, Bool.or_self])]
    simp only [asmLen_append, kV1, kT, kCD, kCl, k2, k1, kB, kE, kA]
  have hL26 : L 26 = kV2 := by
    have heq : cs ++ [.lbl lOut] = (pfx ++ cmpAlign ++ enter' ++ chk ++ lk1 ++ lk2 ++ [clearCmp res] ++ cmpDiff ++ tailDone ++ vx1) ++ .lbl 26 :: (vx2.tail ++ undo ++ [.lbl lOut]) := by
      rw [hcs_w]; simp [vx2, viaExt, List.append_assoc]
    dsimp only [L]; rw [heq, labelAt_at 26 _ _ (by simp only [hasLbl_append, hno_pfx, hasLbl_cmpAlign, hno_ent, hno_chk,
      hno_lk1 26 (by decide), hno_lk2 26 (by decide), hno_clr, hno_cd 26 (by decide), hno_tail,
      hno_vx1 26 (by decide), Bool.or_self])]
    simp only [asmLen_append, kV2, kV1, kT, kCD, kCl, k2, k1, kB, kE, kA]
  have hLMiss : L lMiss = kU := by
    have heq : cs ++ [.lbl lOut] = (pfx ++ cmpAlign ++ enter' ++ chk ++ lk1 ++ lk2 ++ [clearCmp res] ++ cmpDiff ++ tailDone ++ vx1 ++ vx2) ++ .lbl lMiss :: (undo.tail ++ [.lbl lOut]) := by
      rw [hcs_w]; simp [undo, List.append_assoc]
    dsimp only [L]; rw [heq, labelAt_at lMiss _ _ (by simp only [hasLbl_append, hno_pfx, hasLbl_cmpAlign, hno_ent, hno_chk,
      hno_lk1 lMiss (by decide), hno_lk2 lMiss (by decide), hno_clr, hno_cd lMiss (by decide), hno_tail,
      hno_vx1 lMiss (by decide), hno_vx2 lMiss (by decide), Bool.or_self])]
    simp only [asmLen_append, kU, kV2, kV1, kT, kCD, kCl, k2, k1, kB, kE, kA]
  rw [hcs_w, asmAt_append, asmAt_append, asmAt_append, asmAt_append, asmAt_append, asmAt_append,
      asmAt_append, asmAt_append, asmAt_append, asmAt_append, asmAt_append] at hCode
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, hAlg⟩, hEnt⟩, hChk⟩, hLk1⟩, hLk2⟩, hClr⟩, hCD⟩, hTail⟩, hVx1⟩, hVx2⟩, hUndo⟩ := hCode
  have hAlg' : AsmAt img off L J kA cmpAlign := by simpa [kA] using hAlg
  have hEnt' : AsmAt img off L J kE enter' := by simpa [asmLen_append, kE, kA] using hEnt
  have hChk' : AsmAt img off L J kB chk := by simpa [asmLen_append, kB, kE, kA, Nat.add_assoc] using hChk
  have hLk1' : AsmAt img off L J k1 lk1 := by simpa [asmLen_append, k1, kB, kE, kA, Nat.add_assoc] using hLk1
  have hLk2' : AsmAt img off L J k2 lk2 := by simpa [asmLen_append, k2, k1, kB, kE, kA, Nat.add_assoc] using hLk2
  have hClr' : AsmAt img off L J kCl [clearCmp res] := by simpa [asmLen_append, kCl, k2, k1, kB, kE, kA, Nat.add_assoc] using hClr
  have hCD' : AsmAt img off L J kCD cmpDiff := by simpa [asmLen_append, kCD, kCl, k2, k1, kB, kE, kA, Nat.add_assoc] using hCD
  have hTail' : AsmAt img off L J kT tailDone := by simpa [asmLen_append, kT, kCD, kCl, k2, k1, kB, kE, kA, Nat.add_assoc] using hTail
  have hVx1' : AsmAt img off L J kV1 vx1 := by simpa [asmLen_append, kV1, kT, kCD, kCl, k2, k1, kB, kE, kA, Nat.add_assoc] using hVx1
  have hVx2' : AsmAt img off L J kV2 vx2 := by simpa [asmLen_append, kV2, kV1, kT, kCD, kCl, k2, k1, kB, kE, kA, Nat.add_assoc] using hVx2
  have hUndo' : AsmAt img off L J kU undo := by simpa [asmLen_append, kU, kV2, kV1, kT, kCD, kCl, k2, k1, kB, kE, kA, Nat.add_assoc] using hUndo
  have hlt_u : kU + asmLen undo < 2 ^ 30 := by dsimp only [kU, kV2, kV1, kT, kCD, kCl, k2, k1, kB, kE, kA]; omega
  have hle_u : kU ≤ asmLen cs := by dsimp only [kU, kV2, kV1, kT, kCD, kCl, k2, k1, kB, kE, kA]; omega
  -- Step 1: cmpAlign
  have hsp3 : (s0.cpu.gpr.set rdx env.ctx).get rsp = Addr.add env.stack.base hp := by
    rw [gprs_get_set_ne _ (by decide), E.probe.rsp]
  refine ExecReach.trans (cmpAlign_run C (fun h => h) henv (by omega) E.hr10 hAlg'
    (by dsimp only [kA]; omega) (by rw [hLout]; exact hOutLt) hcanOut h3 hsp3) fun sA hA => ?_
  let gA := (s0.cpu.gpr.set rdx env.ctx).set rax r10.toBitVec
  have kgA : Keep [rax, rcx, rdx] s0.cpu.gpr gA := keep_set (keep_set (Keep.refl _ _) (by simp)) (by simp)
  have hspA : gA.get rsp = Addr.add env.stack.base hp := by dsimp only [gA]; rw [gprs_get_set_ne _ (by decide), hsp3]
  by_cases halign : r10.toNat % 4 = 0
  case neg =>
    simp only [halign, ↓reduceIte, hLout] at hA
    exact jmp_pro_refused hload hfit hreach henv (by omega) hpro
      (fun h => by subst h; exact MemFrame.refl henv.noalias) hJfit hjmp kgA (fun hc => absurd hdep_lt (by omega)) hA
  simp only [halign, ↓reduceIte] at hA
  -- Step 2: enter'
  refine ExecReach.trans (enter'_run hload hfit E.probe hspA hEnt' (by dsimp only [kE, kA, enter'] at hlen_all ⊢; omega)
    (by rw [hLMiss]; omega) (hcanAt (by rw [hLMiss]; omega)) hA) fun s4 ⟨g4, kg4, hsp4, h4⟩ => ?_
  rcases h4 with ⟨h4, hcx4, hn_lt⟩ | hMiss4
  case inr => exact run_undo_refused hload hfit hreach hpro E hdep_lt hLout hJfit hOutLt hjmp hLMiss hUndo' hlt_u kgA hspA kg4 hsp4 hMiss4
  have hr8_4 : g4.get r8 = s0.cpu.gpr.get r8 := (kg4 r8 (by decide)).trans (kgA r8 (by decide))
  let n := (s0.cpu.gpr.get r8).toNat
  have hn_lt' : n < 2750 := by dsimp only [gA] at hn_lt; rw [gprs_get_set_ne _ (by decide), gprs_get_set_ne _ (by decide)] at hn_lt; exact hn_lt
  have hr8_nat : g4.get r8 = BitVec.ofNat 64 n := by rw [hr8_4]; exact (ofNat_toNat64 _).symm
  -- Step 3: cmp r8, 8; jb lMiss
  have CL : ImgCode prof s0 img env.code.base (Looking env s0 hp (gA.get rax) (gA.get rcx) (gA.get rbx)) :=
    imgCode_looking hload hfit E.probe
  dsimp only [chk] at hChk'
  rw [asmAt_cons_ins, asmAt_cons_jcc] at hChk'
  obtain ⟨cc1, cc2, -⟩ := hChk'
  have t_lt8 := at_jcc_step CL (h4.cast rfl rfl) .b lMiss
    (fun _ _ _ _ is _ => by have st := K.cmp64ri is r8 8 _ (CL h4 cc1) rfl; rw [Nat.add_assoc] at st; exact st)
    cc2 (by have : asmLen chk = (alu64ri32 .cmp r8 8).length + 6 := rfl; dsimp only [kB, kE, kA]; omega)
    (by rw [hLMiss]; omega) (hcanAt (by rw [hLMiss]; omega)) rfl
  refine ExecReach.trans (ExecReach.of_steps t_lt8) fun s5 h5 => ?_
  rw [hr8_nat, show ((8 : Int32).toBitVec.signExtend 64).toNat = 8 by decide +kernel,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h5
  by_cases h8 : n < 8
  · simp only [ccVal, h8, decide_true, ↓reduceIte] at h5
    exact run_undo_refused hload hfit hreach hpro E hdep_lt hLout hJfit hOutLt hjmp hLMiss hUndo' hlt_u kgA hspA kg4 hsp4 h5
  simp only [ccVal, h8, decide_false, Bool.false_eq_true, ↓reduceIte] at h5
  have h5' : LAt env s0 hp (gA.get rax) (gA.get rcx) (gA.get rbx) J k1 g4 s5 :=
    h5.cast (by simp [k1, chk, asmLen, Asm.len]; omega) rfl
  -- Step 4: lookExt A (rdi -> rdx, wr = false) and B (rsi -> rbx, wr = false)
  have hR1 : Regs rdi rdx := ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
  have hR2 : Regs rsi rbx := ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
  rw [← hL24] at hVx1'
  rw [← hL26] at hVx2'
  refine ExecReach.trans (lookExt_asm_run (va := rdi) (out := rdx) (d := 56) (tid := load) (ext := 24) (back := 25) (wr := false)
    (v := UInt64.ofBitVec (s0.cpu.gpr.get rdi)) hR1 (by decide) (by decide) hload hfit hreach E.probe rfl hLdIn hResL (by omega) hn_lt'
    hLk1' hVx1' (by dsimp only [k1, kB, kE, kA, lk1] at hlen_all ⊢; omega) (by rw [hL24]; dsimp only [kV1, kT, kCD, kCl, k2, k1, kB, kE, kA, vx1] at hlen_all ⊢; omega)
    hL25 (by rw [hLMiss]; omega)
    (hcanAt (by rw [hL24]; dsimp only [kV1, kT, kCD, kCl, k2, k1, kB, kE, kA]; omega))
    (hcanAt (by rw [hLMiss]; omega))
    (hcanAt (by rw [hL25]; dsimp only [k2, k1, kB, kE, kA]; omega))
    (by rw [kg4 rdi (by decide), kgA rdi (by decide)]) hr8_nat hcx4 hsp4 h5') fun s6 ⟨g6, k6, h6⟩ => ?_
  have k6_all : Keep [rax, rcx, rdx, rbx, rsp] gA g6 := kg4.trans (keep_sub k6)
  have hsp6 : g6.get rsp = Addr.add env.stack.base (hp - 8) := (k6 rsp (by decide)).trans hsp4
  rcases h6 with ⟨h6, wA, hcx6⟩ | hMiss6
  case inr => exact run_undo_refused hload hfit hreach hpro E hdep_lt hLout hJfit hOutLt hjmp hLMiss hUndo' hlt_u kgA hspA k6_all hsp6 hMiss6
  rw [hL25] at h6
  refine ExecReach.trans (lookExt_asm_run (va := rsi) (out := rbx) (d := 56) (tid := load) (ext := 26) (back := 27) (wr := false)
    (v := UInt64.ofBitVec (s0.cpu.gpr.get rsi)) hR2 (by decide) (by decide) hload hfit hreach E.probe rfl hLdIn hResL (by omega) hn_lt'
    hLk2' hVx2' (by dsimp only [k2, k1, kB, kE, kA, lk2] at hlen_all ⊢; omega) (by rw [hL26]; dsimp only [kV2, kV1, kT, kCD, kCl, k2, k1, kB, kE, kA, vx2] at hlen_all ⊢; omega)
    hL27 (by rw [hLMiss]; omega)
    (hcanAt (by rw [hL26]; dsimp only [kV2, kV1, kT, kCD, kCl, k2, k1, kB, kE, kA]; omega))
    (hcanAt (by rw [hLMiss]; omega))
    (hcanAt (by rw [hL27]; dsimp only [kCl, k2, k1, kB, kE, kA]; omega))
    (by rw [k6_all rsi (by decide), kgA rsi (by decide)])
    (by rw [k6_all r8 (by decide), kgA r8 (by decide)]; exact (ofNat_toNat64 _).symm)
    hcx6 hsp6 h6) fun s7 ⟨g7, k7, h7⟩ => ?_
  have k7_all : Keep [rax, rcx, rdx, rbx, rsp] gA g7 := k6_all.trans (keep_sub k7)
  have hsp7 : g7.get rsp = Addr.add env.stack.base (hp - 8) := (k7 rsp (by decide)).trans hsp6
  rcases h7 with ⟨h7, wB, -⟩ | hMiss7
  case inr => exact run_undo_refused hload hfit hreach hpro E hdep_lt hLout hJfit hOutLt hjmp hLMiss hUndo' hlt_u kgA hspA k7_all hsp7 hMiss7
  rw [hL27] at h7
  -- Step 5: clearCmp -> mem1; cmpDiff -> r; pop; mov32mr -> mem2; doneCmp -> mem3
  obtain ⟨memC, vecC, cfC, zfC, isC, frC, hxC, hcC, hbC⟩ := h7
  have hpkC : s7.cpu.pkru = s0.cpu.pkru := isC.pkru
  have hfrC : MemFrame (FastW env hp) s0.proc.mm.mem s7.proc.mm.mem := by rw [isC.mem]; exact frC
  have hEC := envOk_of_frame henv hpkC hfrC
  have hmC := mapped_of_frame E.probe.mapped henv (by omega) hpkC hfrC
  have hloadC := loaded_of_frame (hi := hp) henv (by omega) hfit hpkC hfrC hload
  let A := g6.get rdx
  let B := g7.get rbx
  let D_res := s0.cpu.gpr.get rbp + res.toBitVec.signExtend 64
  have wR : WinPtr HL m (r10 + 4092).toNat 4 true D_res := E.cmp_res hkind hdep_lt
  obtain ⟨_, _, lA, -⟩ := lies_of_winPtr wA hmC
  obtain ⟨_, _, lB, -⟩ := lies_of_winPtr wB hmC
  obtain ⟨_, _, lR, -⟩ := lies_of_winPtr wR hmC
  have hbp7 : g7.get rbp = s0.cpu.gpr.get rbp := (k7_all rbp (by decide)).trans (kgA rbp (by decide))
  dsimp only [clearCmp] at hClr'
  rw [asmAt_cons_ins] at hClr'
  obtain ⟨cclr, -⟩ := hClr'
  have bclr : BytesAt prof.feat s7 (Addr.add env.code.base (J + kCl)) (mov32mi rbp res 0) :=
    bytesAt_of_sliceAt_x64 hloadC cclr
  have hwrC : X86SpanPerm prof.feat s7 ⟨D_res, 4⟩ .write := lR.write rfl
  have hst_clr := step_mov32mi isC rbp res 0 ⟨D_res, 4⟩ 0 bclr hwrC (show 0 + 4 ≤ 4 by decide)
    (by rw [hbp7]; exact (addr_add_zero D_res).symm)
  rw [addr_add_add, Nat.add_assoc] at hst_clr
  refine ExecReach.trans (ExecReach.of_steps hst_clr) fun s8 is8 => ?_
  let mem1 := writeBytes s7.proc.mm.mem (D_res.add 0) (toBytesLE (0 : UInt32).toBitVec 4)
  have hmem1_eq : s8.proc.mm.mem = mem1 := by dsimp only [mem1]; rw [is8.mem, isC.mem]; rfl
  have hfw1 := filled_write (val := fun _ => (0 : Byte)) (done := fun _ => False)
    (lR.canon hmC) (MemFrame.refl hEC.noalias) (fun _ _ h => nomatch h) (o := 0) (bs := toBytesLE (0 : UInt32).toBitVec 4)
    (by decide) (fun j hj => by rw [toBytesLE_getElem]; simp)
    (fun j hj => by
      have hj' : j < 4 := by rwa [zellicX86_toBytesLE_length] at hj
      exact mapped_of_spanPerm hwrC (o := 0) (n := 4) (show 0 + 4 ≤ 4 by decide) j hj')
  have fr1 : MemFrame (InBuf D_res 4) s7.proc.mm.mem mem1 := hfw1.1
  have hz1 : ∀ i : Nat, i < 4 → mem1.readByte (D_res.add i) = 0 :=
    fun i hi => hfw1.2 i hi (Or.inr ⟨Nat.zero_le _, by rw [zellicX86_toBytesLE_length]; exact hi⟩)
  have hload1 : CodeBuf.LoadedX64 prof.feat s8 env.code.base img := by
    intro i hi
    obtain ⟨hc, hk, hr⟩ := hloadC i hi
    exact ⟨hc, by rw [is8.pkru, isC.pkru.symm, hmem1_eq, fr1.check]; exact hk,
      by rw [hmem1_eq, fr1.read _ (lR.off hmC hEC.code_canon (hmC.owned_sep _ (owns_of_valid lR.valid)).2.2 (by omega))]; exact hr⟩
  have hreadA1 : X86SpanPerm prof.feat s8 ⟨A, n⟩ .read := fun i hi => by
    obtain ⟨hc, hk⟩ := lA.read i hi
    exact ⟨hc, by rw [is8.pkru, isC.pkru.symm, hmem1_eq, fr1.check]; exact hk⟩
  have hreadB1 : X86SpanPerm prof.feat s8 ⟨B, n⟩ .read := fun i hi => by
    obtain ⟨hc, hk⟩ := lB.read i hi
    exact ⟨hc, by rw [is8.pkru, isC.pkru.symm, hmem1_eq, fr1.check]; exact hk⟩
  have hrip8 : s8.cpu.rip = Addr.add env.code.base (J + kCD) := by
    rw [is8.rip]
    exact congrArg (Addr.add env.code.base)
      (by simp only [kCD, clearCmp, asmLen, List.map, List.sum_cons, List.sum_nil, Asm.len]; omega)
  have hAt8 : At s8 env.code.base (fun mem _ => mem = s8.proc.mm.mem) (J + kCD) g7 s8 :=
    ⟨s8.proc.mm.mem, s8.cpu.vec, s8.cpu.rflags.cf, s8.cpu.rflags.zf,
      ⟨hrip8, is8.gpr, rfl, rfl, rfl, rfl, is8.tf, is8.ac, rfl, rfl, is8.shstk⟩, rfl⟩
  have h_41_le : (mov64rr rcx r8).length + asmLen [.lbl 40, .ins (mov64rm rax rdx 0), .ins (xor64rm rax rbx 0), .jcc .ne 41,
      .ins (alu64ri32 .add rdx 8), .ins (alu64ri32 .add rbx 8), .ins (alu64ri32 .sub rcx 8),
      .ins (alu64ri32 .cmp rcx 8), .jcc .a 40, .ins (alu64rr .add rdx rcx), .ins (alu64rr .add rbx rcx),
      .ins (mov64rm rax rdx (-8)), .ins (xor64rm rax rbx (-8)), .jcc .e 42,
      .ins (alu64ri32 .sub rdx 8), .ins (alu64ri32 .sub rbx 8)] ≤ asmLen cmpDiff := by decide +kernel
  refine ExecReach.trans (cmpDiff_asm_run (imgCode_eq hload1) (fun h => h) hreadA1 hreadB1
    (by omega) hn_lt' hCD' (by dsimp only [kCD, kCl, k2, k1, kB, kE, kA]; omega) hL40 hL41 hL42
    (hcanAt (by rw [hL40]; dsimp only [kCD, kCl, k2, k1, kB, kE, kA]; omega))
    (hcanAt (by rw [hL41, hL40]; dsimp only [kCD, kCl, k2, k1, kB, kE, kA]; omega))
    (hcanAt (by rw [hL42]; dsimp only [kCD, kCl, k2, k1, kB, kE, kA]; omega))
    (by rw [k7 rdx (by decide)]; exact (addr_add_zero A).symm)
    (addr_add_zero B).symm
    (by rw [k7_all r8 (by decide), kgA r8 (by decide)]; exact (ofNat_toNat64 _).symm)
    hAt8) fun s9 ⟨g9, h9, k9, hdiff9⟩ => ?_
  dsimp only [tailDone, pop, storeCmp] at hTail'
  rw [List.cons_append, List.nil_append, asmAt_cons_ins, asmAt_cons_ins] at hTail'
  obtain ⟨cpop, cst, hDone⟩ := hTail'
  have C1 : ImgCode prof s8 img env.code.base (fun mem _ => mem = s8.proc.mm.mem) := imgCode_eq hload1
  have hsp9 : g9.get rsp = Addr.add env.stack.base (hp - 8) := (k9 rsp (by decide)).trans hsp7
  have hbp9 : g9.get rbp = s0.cpu.gpr.get rbp := (k9 rbp (by decide)).trans hbp7
  have h9' : At s8 env.code.base (fun mem _ => mem = s8.proc.mm.mem) (J + kT) g9 s9 := h9
  refine ExecReach.trans (ExecReach.of_steps (h9'.reg fun _ _ _ _ is _ => by
    have st := K.add64ri is rsp 8 _ (C1 h9' cpop) rfl
    rw [hsp9, addr_up (c := 8) (o := hp) (by decide +kernel) (by omega), Nat.add_assoc] at st
    exact st.mono fun _ h => ⟨_, _, h⟩)) fun s10 h10 => ?_
  obtain ⟨mem10, vec10, cf10, zf10, is10, rfl⟩ := h10
  have bst : BytesAt prof.feat s10 (Addr.add env.code.base (J + (kT + (alu64ri32 .add rsp 8).length))) (mov32mr rbp res rax) :=
    bytesAt_of_sliceAt_x64 (by
      intro i hi; obtain ⟨hc, hk, hr⟩ := hload1 i hi
      exact ⟨hc, by rw [is10.mem, is10.pkru]; exact hk, by rw [is10.mem]; exact hr⟩) cst
  have hwR10 : X86SpanPerm prof.feat s10 ⟨D_res, 4⟩ .write := fun i hi => by
    obtain ⟨hc, hk⟩ := lR.write rfl i hi
    exact ⟨hc, by rw [is10.mem, is10.pkru, is8.pkru, isC.pkru.symm, hmem1_eq, fr1.check]; exact hk⟩
  have hst_wr := K.mov32mr is10 rbp res rax _ ⟨D_res, 4⟩ 0 bst hwR10 (show 0 + 4 ≤ 4 by decide)
    (by rw [gprs_get_set_ne _ (by decide), hbp9]; exact (addr_add_zero D_res).symm) rfl
  refine ExecReach.trans (ExecReach.of_steps hst_wr) fun s11 is11 => ?_
  let r : BitVec 32 := (g9.get rax).setWidth 32
  have hrax10 : (g9.set rsp (Addr.add env.stack.base hp)).get rax = g9.get rax := gprs_get_set_ne _ (by decide) _
  let mem2 := writeBytes mem1 (D_res.add 0) (toBytesLE r 4)
  have hmem2_eq : s11.proc.mm.mem = mem2 := by rw [is11.mem, hmem1_eq, hrax10]; rfl
  have hfw2 := filled_write (val := fun i => (r >>> (8 * i)).setWidth 8) (done := fun _ => False)
    (lR.canon hmC) (MemFrame.refl fr1.noalias) (fun _ _ h => nomatch h) (o := 0) (bs := toBytesLE r 4)
    (by rw [zellicX86_toBytesLE_length]; decide) (fun j hj => by rw [toBytesLE_getElem, Nat.zero_add])
    (fun j hj => by
      have hj' : j < 4 := by rwa [zellicX86_toBytesLE_length] at hj
      have hm := mapped_of_spanPerm hwR10 (o := 0) (n := 4) (show 0 + 4 ≤ 4 by decide) j hj'
      rwa [is10.mem, hmem1_eq] at hm)
  have fr2 : MemFrame (InBuf D_res 4) mem1 mem2 := hfw2.1
  have hv2 : ∀ i : Nat, i < 4 → mem2.readByte (D_res.add i) = (r >>> (8 * i)).setWidth 8 :=
    fun i hi => hfw2.2 i hi (Or.inr ⟨Nat.zero_le _, by rw [zellicX86_toBytesLE_length]; exact hi⟩)
  have hE11 : EnvOk prof.feat env s11 := by
    have hfr12 : MemFrame (InBuf D_res 4) s7.proc.mm.mem mem2 := fr1.trans fr2
    have hpk11 : s11.cpu.pkru = s7.cpu.pkru := is11.pkru.trans (is8.pkru.trans isC.pkru.symm)
    exact {
      code_canon := hEC.code_canon, stack_canon := hEC.stack_canon, ctx_canon := hEC.ctx_canon
      stack_code := hEC.stack_code, ctx_code := hEC.ctx_code, ctx_stack := hEC.ctx_stack
      noalias := by rw [hmem2_eq]; exact hfr12.noalias
      stack_read := fun i hi => by obtain ⟨hc, hk⟩ := hEC.stack_read i hi; exact ⟨hc, by rw [hpk11, hmem2_eq, hfr12.check]; exact hk⟩
      stack_write := fun i hi => by obtain ⟨hc, hk⟩ := hEC.stack_write i hi; exact ⟨hc, by rw [hpk11, hmem2_eq, hfr12.check]; exact hk⟩
      ctx_read := fun i hi => by obtain ⟨hc, hk⟩ := hEC.ctx_read i hi; exact ⟨hc, by rw [hpk11, hmem2_eq, hfr12.check]; exact hk⟩
      ctx_write := fun i hi => by obtain ⟨hc, hk⟩ := hEC.ctx_write i hi; exact ⟨hc, by rw [hpk11, hmem2_eq, hfr12.check]; exact hk⟩ }
  have hload11 : CodeBuf.LoadedX64 prof.feat s11 env.code.base img := by
    have hfr12 : MemFrame (InBuf D_res 4) s7.proc.mm.mem mem2 := fr1.trans fr2
    have hpk11 : s11.cpu.pkru = s7.cpu.pkru := is11.pkru.trans (is8.pkru.trans isC.pkru.symm)
    intro i hi
    obtain ⟨hc, hk, hr⟩ := hloadC i hi
    exact ⟨hc, by rw [hpk11, hmem2_eq, hfr12.check]; exact hk,
      by rw [hmem2_eq, hfr12.read _ (lR.off hmC hEC.code_canon (hmC.owned_sep _ (owns_of_valid lR.valid)).2.2 (by omega))]; exact hr⟩
  have hstk_eq : ∀ q, hp ≤ q → q + 8 ≤ env.stack.len →
      rd64 s11.proc.mm.mem (Addr.add env.stack.base q) = rd64 s0.proc.mm.mem (Addr.add env.stack.base q) := fun q hq1 hq2 => by
    rw [hmem2_eq, (fr1.trans fr2).rd64 (fun i hi => by rw [addr_add_add]; exact winPtr_off_stack hEC hmC wR (by omega))]
    exact hfrC.rd64 (fastW_above henv hq1 hq2)
  have hAt11 : At s11 env.code.base (fun mem _ => mem = s11.proc.mm.mem)
      (J + (kT + (alu64ri32 .add rsp 8).length + (mov32mr rbp res rax).length))
      (g9.set rsp (Addr.add env.stack.base hp)) s11 :=
    ⟨s11.proc.mm.mem, s11.cpu.vec, s11.cpu.rflags.cf, s11.cpu.rflags.zf,
      ⟨by rw [is11.rip, Nat.add_assoc], is11.gpr, rfl, rfl, rfl, rfl, is11.tf, is11.ac, rfl, rfl, is11.shstk⟩, rfl⟩
  refine ExecReach.trans (doneCmp_run (hp := hp) (r10 := r10) (res64 := r.signExtend 64) hload11 hfit (fun h => h) hE11 E.hp96 (by omega)
    (by rw [hstk_eq hp (Nat.le_refl _) (by omega)]; exact E.probe.ret)
    (by rw [hstk_eq (hp + 40) (by omega) (by omega)]; exact E.hr10)
    (.inr ⟨rfl, by rw [hrax10]⟩) hDone (gprs_get_set_self _ _ _) hAt11)
    fun s12 ⟨g12, mem3, vec12, cf12, zf12, is12, fr3, k12, hsp12, hr0_12, hr4_12, h15_12⟩ => ?_
  rw [hstk_eq hp (Nat.le_refl _) (by omega)] at is12
  rw [hmem2_eq] at fr3
  have hpk11_0 : s11.cpu.pkru = s0.cpu.pkru := is11.pkru.trans is8.pkru
  have hdf11_0 : s11.cpu.rflags.df = s0.cpu.rflags.df := is11.df.trans is8.df
  rw [hpk11_0, hdf11_0] at is12
  rw [hmem1_eq] at hdiff9
  have k10_all : Keep [rax, rcx, rdx, rbx, rsp] s0.cpu.gpr (g9.set rsp (Addr.add env.stack.base hp)) :=
    (keep_sub kgA).trans (k7_all.trans ((keep_sub k9).trans (keep_set (Keep.refl _ _) (by simp))))
  have k12_all : Keep [rax, rcx, rdx, rbx, r9, rsp, r15] s0.cpu.gpr g12 :=
    (keep_sub k10_all).trans (keep_sub k12)
  exact ExecReach.refl (.compared hkind s7 A B D_res n r hlv hdep_lt hcu_ok halign (by omega) hn_lt' rfl
    hfrC hpkC hmC hEC wA wB wR g12 mem1 mem2 mem3 vec12 cf12 zf12
    fr1 hz1 hdiff9 fr2 hv2 fr3 is12 k12_all hsp12 hr0_12 hr4_12
    (by rw [h15_12, k10_all r15 (by decide)]))

/-! ## 4. Constant-Length Branches (`k.len > 0`) -/

private theorem constCopy_exec {s3 : State}
    (hload : CodeBuf.LoadedX64 prof.feat s0 env.code.base img) (hfit : img.size ≤ env.code.len)
    (hreach : env.code.len < 2 ^ 31) (hpro : off pro < img.size)
    (E : MemCallEntry prof ver cfg env HL m k deepest bias hp top dep maxD r10 s0)
    (hlen0 : k.len.toNat ≠ 0) (hkind : k.kind = .copy ∨ k.kind = .move)
    (hlv : rd64 s0.proc.mm.mem (Addr.add env.ctx 0xC0) = memLeaveWord)
    (hdep_lt : dep + 1 < maxD) (hcu_ok : 14 ≤ (s0.cpu.gpr.get r15).toNat)
    (hI : ItemsAt img off J (memCallItems k deepest bias load store pro))
    (h3 : At s0 env.code.base (fun mem _ => mem = s0.proc.mm.mem)
      (J + asmLen (gate ++ depth deepest ++ budget 14)) (s0.cpu.gpr.set rdx env.ctx) s3) :
    ExecReach prof s3 (MemOutcome prof ver env HL m k pro off hp dep maxD r10 s0) := by
  let cs := code k deepest bias load store
  let L : Nat → Nat := fun x => labelAt x 0 (cs ++ [.lbl lOut])
  obtain ⟨hCode, hLout, hjmp, hJfit⟩ := memCallItems_split hI
  change AsmAt img off L J 0 cs at hCode
  change L lOut = asmLen cs at hLout
  change CodeBuf.SliceAt img (J + asmLen cs) ((jmpRel32 (rel32Disp (J + asmLen cs + 5) (off pro))).map byteToU8) at hjmp
  change J + asmLen cs + 5 ≤ img.size at hJfit
  have hcs_le : asmLen cs ≤ 1531 := code_len_le_any k deepest bias load store
  have hOutLt : asmLen cs < 2 ^ 30 := by omega
  have henv := E.probe.env_ok; have hhp56 := E.hp56
  have hcanAt : ∀ {x : Nat}, x ≤ asmLen cs →
      Addr.canonical prof.feat.la57 (Addr.add env.code.base (J + x)) = true := fun hx =>
    canonical_in_code (henv := henv) (hfit := hfit) (by omega)
  have hcanOut : Addr.canonical prof.feat.la57 (Addr.add env.code.base (J + L lOut)) = true :=
    hcanAt (by rw [hLout]; exact Nat.le_refl _)
  have C : ImgCode prof s0 img env.code.base (fun mem _ => mem = s0.proc.mm.mem) := imgCode_eq hload
  obtain ⟨hr8_len, hown, hvd_dst, hvd_src, -, hapart_k⟩ := E.len_ok hlen0
  let n := k.len.toNat
  let i32 := Int32.ofNat n
  have hcs_ne : (k.len.toNat == 0) = false := beq_eq_false_iff_ne.mpr hlen0
  have hn_bounds : 8 ≤ n ∧ n < 2750 := by
    rcases hkind with hk | hk <;>
      (rw [hk] at hown; unfold ownLen at hown; simp only [Bool.and_eq_true, decide_eq_true_eq] at hown;
       exact ⟨by show 8 ≤ k.len.toUInt64.toNat; exact hown.1, by show k.len.toUInt64.toNat < 2750; exact hown.2⟩)
  let pfx := gate ++ depth deepest ++ budget 14
  let d := find rdi rdx k.dst true i32 80
  let s_f := find rsi rcx k.src false i32 82
  let ov := if k.apart then [] else overlap i32
  have hcs_c : cs = pfx ++ ov ++ d.1 ++ s_f.1 ++ moveBody n ++ doneDst 14 ++ d.2 ++ s_f.2 := by
    dsimp only [cs]; unfold code; dsimp only
    rcases hkind with hk | hk <;> (simp only [hcs_ne, Bool.false_eq_true, ↓reduceIte, hk, Kind.units]; simp [pfx, ov, d, s_f, n, i32, List.append_assoc])
  let kOv := asmLen pfx
  let kD1 := kOv + asmLen ov
  let kS1 := kD1 + asmLen d.1
  let kMB := kS1 + asmLen s_f.1
  let kDn := kMB + asmLen (moveBody n)
  let kD2 := kDn + asmLen (doneDst 14)
  let kS2 := kD2 + asmLen d.2
  have hlen_c : asmLen cs = asmLen pfx + asmLen ov + asmLen d.1 + asmLen s_f.1 +
      asmLen (moveBody n) + asmLen (doneDst 14) + asmLen d.2 + asmLen s_f.2 := by
    rw [hcs_c]; simp only [asmLen_append]
  rw [hcs_c, asmAt_append, asmAt_append, asmAt_append, asmAt_append, asmAt_append, asmAt_append, asmAt_append] at hCode
  obtain ⟨⟨⟨⟨⟨⟨⟨-, hOv⟩, hD1⟩, hS1⟩, hMB⟩, hDone⟩, hD2⟩, hS2⟩ := hCode
  have hOv' : AsmAt img off L J kOv ov := by simpa [kOv] using hOv
  have hD1' : AsmAt img off L J kD1 d.1 := by simpa [asmLen_append, kD1, kOv] using hD1
  have hS1' : AsmAt img off L J kS1 s_f.1 := by simpa [asmLen_append, kS1, kD1, kOv, Nat.add_assoc] using hS1
  have hMB' : AsmAt img off L J kMB (moveBody n) := by simpa [asmLen_append, kMB, kS1, kD1, kOv, Nat.add_assoc] using hMB
  have hDone' : AsmAt img off L J kDn (doneDst 14) := by simpa [asmLen_append, kDn, kMB, kS1, kD1, kOv, Nat.add_assoc] using hDone
  have hD2' : AsmAt img off L J kD2 d.2 := by simpa [asmLen_append, kD2, kDn, kMB, kS1, kD1, kOv, Nat.add_assoc] using hD2
  have hS2' : AsmAt img off L J kS2 s_f.2 := by simpa [asmLen_append, kS2, kD2, kDn, kMB, kS1, kD1, kOv, Nat.add_assoc] using hS2
  -- Step 1: optional overlap check
  have h_after_ov : ExecReach prof s3 (fun s4 =>
      MemOutcome prof ver env HL m k pro off hp dep maxD r10 s0 s4 ∨
      ∃ g4, Keep [rax, rcx, rdx] s0.cpu.gpr g4 ∧
        ((∀ i, k.dst = .region i → (s0.cpu.gpr.get rdi).toNat % 2 ^ 32 + n ≤ 2 ^ 32) →
         (∀ j, k.src = .region j → (s0.cpu.gpr.get rsi).toNat % 2 ^ 32 + n ≤ 2 ^ 32) →
         (s0.cpu.gpr.get rdi).toNat + n ≤ (s0.cpu.gpr.get rsi).toNat ∨
         (s0.cpu.gpr.get rsi).toNat + n ≤ (s0.cpu.gpr.get rdi).toNat) ∧
        At s0 env.code.base (fun mem _ => mem = s0.proc.mm.mem) (J + kD1) g4 s4) := by
    by_cases hap : k.apart = true
    · have hov_nil : ov = [] := by simp [ov, hap]
      have hkD1 : kD1 = kOv := by simp [kD1, hov_nil]
      exact ExecReach.refl (.inr ⟨_, keep_set (Keep.refl _ _) (by simp),
        hapart_k hkind hap, h3.cast (by rw [hkD1]) rfl⟩)
    · have hov_eq : ov = overlap i32 := by simp [ov, hap]
      rw [hov_eq] at hOv'
      refine ExecReach.trans (overlap_run C (a := UInt64.ofBitVec (s0.cpu.gpr.get rdi))
        (b := UInt64.ofBitVec (s0.cpu.gpr.get rsi)) (by omega) hn_bounds.2 hOv'
        (by rw [← hov_eq]; dsimp only [kOv]; omega) (by rw [hLout]; exact hOutLt) hcanOut h3
        (by rw [gprs_get_set_ne _ (by decide)]) (by rw [gprs_get_set_ne _ (by decide)]))
        fun s4 ⟨v, ok, hok_ap, h4⟩ => ?_
      by_cases hok : ok = true
      · simp only [hok, ↓reduceIte] at h4
        exact ExecReach.refl (.inr ⟨_, keep_set (keep_set (Keep.refl _ _) (by simp)) (by simp),
          fun _ _ => hok_ap hok, h4.cast (by rw [← hov_eq]) rfl⟩)
      · simp only [hok, Bool.false_eq_true, ↓reduceIte, hLout] at h4
        exact (jmp_pro_refused hload hfit hreach henv (by omega) hpro
          (fun h => by subst h; exact MemFrame.refl henv.noalias) hJfit hjmp
          (keep_set (keep_set (Keep.refl _ _) (by simp)) (by simp))
          (fun hc => absurd hdep_lt (by omega)) h4).mono fun _ => .inl
  refine ExecReach.trans h_after_ov fun s4 h4 => ?_
  rcases h4 with hout | ⟨g4, kg4, hapart_fn, h4⟩
  · exact ExecReach.refl hout
  have hno_pfx : ∀ x, hasLbl x pfx = false := fun x => by simp [pfx, hasLbl_append, hasLbl_gate, hasLbl_depth, hasLbl_budget]
  have hno_ov : ∀ x, hasLbl x ov = false := fun x => by dsimp only [ov]; split <;> rfl
  have hno_d1 : ∀ x, x ≠ 81 → hasLbl x d.1 = false := fun x hx => hasLbl_find_fst x rdi rdx k.dst true i32 80 hx
  have hno_d2 : ∀ x, x ≠ 80 → x ≠ 100 → hasLbl x d.2 = false := fun x h1 h2 => hasLbl_find_snd x rdi rdx k.dst true i32 80 h1 h2
  have hno_s1 : ∀ x, x ≠ 83 → hasLbl x s_f.1 = false := fun x hx => hasLbl_find_fst x rsi rcx k.src false i32 82 hx
  have hL81 : k.dst = .any → L 81 = kS1 := fun hd => by
    have heq : cs ++ [.lbl lOut] = (pfx ++ ov) ++ d.1 ++ (s_f.1 ++ moveBody n ++ doneDst 14 ++ d.2 ++ s_f.2 ++ [.lbl lOut]) := by
      rw [hcs_c]; simp [List.append_assoc]
    dsimp only [L]; rw [heq, labelAt_mid 81 _ _ _ (by simp only [hasLbl_append, hno_pfx, hno_ov, Bool.or_self]) (by simp [d, hd, find, hasLbl])]
    simp [d, hd, find, labelAt, asmLen_append, asmLen, Asm.len, kS1, kD1, kOv]; omega
  have hL80 : k.dst = .any → L 80 = kD2 := fun hd => by
    have heq : cs ++ [.lbl lOut] = (pfx ++ ov ++ d.1 ++ s_f.1 ++ moveBody n ++ doneDst 14) ++ .lbl 80 :: (d.2.tail ++ s_f.2 ++ [.lbl lOut]) := by
      rw [hcs_c]; simp [d, hd, find, findExtWay, List.append_assoc]
    dsimp only [L]; rw [heq, labelAt_at 80 _ _ (by simp only [hasLbl_append, hno_pfx, hno_ov,
      hno_d1 80 (by decide), hno_s1 80 (by decide), hasLbl_moveBody 80 n (by decide), hasLbl_doneDst, Bool.or_self])]
    simp only [asmLen_append, kD2, kDn, kMB, kS1, kD1, kOv]
  have hL100 : k.dst = .any → L 100 = kD2 + asmLen (findExtWay rdi rdx true i32 ctxOffRegionGuess 80 100 81) := fun hd => by
    let w0 := findExtWay rdi rdx true i32 ctxOffRegionGuess 80 100 81
    let w1 := findExtWay rdi rdx true i32 ctxOffRegionGuessHi 100 lOut 81
    have hd2_eq : d.2 = w0 ++ .lbl 100 :: w1.tail := by simp [d, hd, find, w0, w1, findExtWay]
    have heq : cs ++ [.lbl lOut] = (pfx ++ ov ++ d.1 ++ s_f.1 ++ moveBody n ++ doneDst 14 ++ w0) ++ .lbl 100 :: (w1.tail ++ s_f.2 ++ [.lbl lOut]) := by
      rw [hcs_c, hd2_eq]; simp [List.append_assoc]
    dsimp only [L]; rw [heq, labelAt_at 100 _ _ (by simp only [w0, hasLbl_append, hno_pfx, hno_ov,
      hno_d1 100 (by decide), hno_s1 100 (by decide), hasLbl_moveBody 100 n (by decide), hasLbl_doneDst,
      hasLbl_findExtWay 100 rdi rdx true i32 ctxOffRegionGuess 80 100 81 (by decide), Bool.or_self])]
    simp only [asmLen_append, w0, kD2, kDn, kMB, kS1, kD1, kOv]
  have hL83 : k.src = .any → L 83 = kMB := fun hs => by
    have heq : cs ++ [.lbl lOut] = (pfx ++ ov ++ d.1) ++ s_f.1 ++ (moveBody n ++ doneDst 14 ++ d.2 ++ s_f.2 ++ [.lbl lOut]) := by
      rw [hcs_c]; simp [List.append_assoc]
    dsimp only [L]; rw [heq, labelAt_mid 83 _ _ _ (by simp only [hasLbl_append, hno_pfx, hno_ov,
      hno_d1 83 (by decide), Bool.or_self]) (by simp [s_f, hs, find, hasLbl])]
    simp [s_f, hs, find, labelAt, asmLen_append, asmLen, Asm.len, kMB, kS1, kD1, kOv]; omega
  have hL82 : k.src = .any → L 82 = kS2 := fun hs => by
    have heq : cs ++ [.lbl lOut] = (pfx ++ ov ++ d.1 ++ s_f.1 ++ moveBody n ++ doneDst 14 ++ d.2) ++ .lbl 82 :: (s_f.2.tail ++ [.lbl lOut]) := by
      rw [hcs_c]; simp [s_f, hs, find, findExtWay, List.append_assoc]
    dsimp only [L]; rw [heq, labelAt_at 82 _ _ (by simp only [hasLbl_append, hno_pfx, hno_ov,
      hno_d1 82 (by decide), hno_d2 82 (by decide) (by decide), hno_s1 82 (by decide),
      hasLbl_moveBody 82 n (by decide), hasLbl_doneDst, Bool.or_self])]
    simp only [asmLen_append, kS2, kD2, kDn, kMB, kS1, kD1, kOv]
  have hL102 : k.src = .any → L 102 = kS2 + asmLen (findExtWay rsi rcx false i32 ctxOffRegionGuess 82 102 83) := fun hs => by
    let w0 := findExtWay rsi rcx false i32 ctxOffRegionGuess 82 102 83
    let w1 := findExtWay rsi rcx false i32 ctxOffRegionGuessHi 102 lOut 83
    have hs2_eq : s_f.2 = w0 ++ .lbl 102 :: w1.tail := by simp [s_f, hs, find, w0, w1, findExtWay]
    have heq : cs ++ [.lbl lOut] = (pfx ++ ov ++ d.1 ++ s_f.1 ++ moveBody n ++ doneDst 14 ++ d.2 ++ w0) ++ .lbl 102 :: (w1.tail ++ [.lbl lOut]) := by
      rw [hcs_c, hs2_eq]; simp [List.append_assoc]
    dsimp only [L]; rw [heq, labelAt_at 102 _ _ (by simp only [w0, hasLbl_append, hno_pfx, hno_ov,
      hno_d1 102 (by decide), hno_d2 102 (by decide) (by decide), hno_s1 102 (by decide),
      hasLbl_moveBody 102 n (by decide), hasLbl_doneDst,
      hasLbl_findExtWay 102 rsi rcx false i32 ctxOffRegionGuess 82 102 83 (by decide), Bool.or_self])]
    simp only [asmLen_append, w0, kS2, kD2, kDn, kMB, kS1, kD1, kOv]
  have hL60 : 256 < n → L 60 = kMB + (mov32ri rax (UInt32.ofNat (n / 64))).length := fun h256 => by
    have hmb_eq : moveBody n = [.ins (mov32ri rax (UInt32.ofNat (n / 64)))] ++ .lbl 60 :: (movePieces 1 (pieces 16 64) ++
        [.ins (alu64ri32 .add rcx 64), .ins (alu64ri32 .add rdx 64), .ins (alu32ri32 .sub rax 1), .jcc .ne 60] ++
        (let r := n % 64; if r == 0 then [] else if r < 16 then
          [.ins (movupsRm 0 rcx (Int32.ofInt ((r : Int) - 16))), .ins (movupsMr rdx (Int32.ofInt ((r : Int) - 16)) 0)]
         else movePieces 1 (pieces 16 r))) := by
      unfold moveBody; simp [show ¬(n < 16) by omega, show ¬(n ≤ 256) by omega, List.append_assoc]
    have heq : cs ++ [.lbl lOut] = (pfx ++ ov ++ d.1 ++ s_f.1 ++ [.ins (mov32ri rax (UInt32.ofNat (n / 64)))]) ++
        .lbl 60 :: (movePieces 1 (pieces 16 64) ++ [.ins (alu64ri32 .add rcx 64), .ins (alu64ri32 .add rdx 64),
          .ins (alu32ri32 .sub rax 1), .jcc .ne 60] ++
          (let r := n % 64; if r == 0 then [] else if r < 16 then
            [.ins (movupsRm 0 rcx (Int32.ofInt ((r : Int) - 16))), .ins (movupsMr rdx (Int32.ofInt ((r : Int) - 16)) 0)]
           else movePieces 1 (pieces 16 r)) ++ doneDst 14 ++ d.2 ++ s_f.2 ++ [.lbl lOut]) := by
      rw [hcs_c, hmb_eq]; simp [List.append_assoc]
    dsimp only [L]; rw [heq, labelAt_at 60 _ _ (by simp only [hasLbl_append, hno_pfx, hno_ov, hasLbl,
      hno_d1 60 (by decide), hno_s1 60 (by decide), Bool.or_self])]
    simp only [asmLen_append, kMB, kS1, kD1, kOv]; simp only [asmLen, List.map, List.sum_cons, List.sum_nil, Asm.len]; omega
  -- Step 2: find dst & src
  have hR1 : FindRegs rdi rdx := ⟨by decide, by decide, by decide, by decide, by decide⟩
  have hR2 : FindRegs rsi rcx := ⟨by decide, by decide, by decide, by decide, by decide⟩
  have hhp64 : hp + 64 ≤ env.stack.len := by have := E.probe.below; have := E.probe.topIn; omega
  have htab : TablesHold ver cfg env top s0.proc.mm.mem := E.probe.tables
  refine ExecReach.trans (find_run hR1 C (fun h => h) henv E.probe.mapped htab E.noGaps
    hhp64 E.probe.topIn E.hctx E.hent (by omega) hn_bounds.2 hvd_dst
    hD1' (fun _ => hD2') (by dsimp only [kD1, kOv, d, i32, n] at hlen_c ⊢; omega)
    (fun _ => by dsimp only [kD2, kDn, kMB, kS1, kD1, kOv, d, i32, n] at hlen_c ⊢; omega)
    hL80 hL100 hL81 (by rw [hLout]; exact hOutLt)
    hcanOut (fun _ => hcanAt (by dsimp only [kD2, kDn, kMB, kS1, kD1, kOv]; omega))
    (fun hd => hcanAt (by rw [hL100 hd]; have : asmLen d.2 = asmLen (findExtWay rdi rdx true i32 ctxOffRegionGuess 80 100 81) + asmLen (findExtWay rdi rdx true i32 ctxOffRegionGuessHi 100 lOut 81) := (by simp [d, hd, find, asmLen_append]); dsimp only [kD2, kDn, kMB, kS1, kD1, kOv] at hlen_c ⊢; omega))
    (fun _ => hcanAt (by dsimp only [kD1, kOv, d, i32, n] at hlen_c ⊢; omega))
    h4 (by rw [kg4 rdi (by decide)]) (by rw [kg4 rsp (by decide), E.probe.rsp]))
    fun s5 ⟨g5, k5, h5⟩ => ?_
  have kg5 : Keep [rax, rcx, rdx] s0.cpu.gpr g5 := kg4.trans (keep_sub k5)
  rcases h5 with ⟨h5, wD, hmodD⟩ | hOut5
  case inr =>
    rw [hLout] at hOut5
    exact jmp_pro_refused hload hfit hreach henv (by omega) hpro
      (fun h => by subst h; exact MemFrame.refl henv.noalias) hJfit hjmp kg5 (fun hc => absurd hdep_lt (by omega)) hOut5
  refine ExecReach.trans (find_run hR2 C (fun h => h) henv E.probe.mapped htab E.noGaps
    hhp64 E.probe.topIn E.hctx E.hent (by omega) hn_bounds.2 (hvd_src (by rcases hkind with hk | hk <;> (rw [hk]; decide)))
    hS1' (fun _ => hS2') (by dsimp only [kS1, kD1, kOv, s_f, i32, n] at hlen_c ⊢; omega)
    (fun _ => by dsimp only [kS2, kD2, kDn, kMB, kS1, kD1, kOv, s_f, i32, n] at hlen_c ⊢; omega)
    hL82 hL102 hL83 (by rw [hLout]; exact hOutLt)
    hcanOut (fun _ => hcanAt (by dsimp only [kS2, kD2, kDn, kMB, kS1, kD1, kOv]; omega))
    (fun hs => hcanAt (by rw [hL102 hs]; have : asmLen s_f.2 = asmLen (findExtWay rsi rcx false i32 ctxOffRegionGuess 82 102 83) + asmLen (findExtWay rsi rcx false i32 ctxOffRegionGuessHi 102 lOut 83) := (by simp [s_f, hs, find, asmLen_append]); dsimp only [kS2, kD2, kDn, kMB, kS1, kD1, kOv] at hlen_c ⊢; omega))
    (fun _ => hcanAt (by dsimp only [kS1, kD1, kOv, s_f, i32, n] at hlen_c ⊢; omega))
    (h5.cast rfl rfl)
    (by rw [kg5 rsi (by decide)]) (by rw [kg5 rsp (by decide), E.probe.rsp]))
    fun s6 ⟨g6, k6, h6⟩ => ?_
  have kg6 : Keep [rax, rcx, rdx] s0.cpu.gpr g6 := kg5.trans (keep_sub k6)
  rcases h6 with ⟨h6, wS, hmodS⟩ | hOut6
  case inr =>
    rw [hLout] at hOut6
    exact jmp_pro_refused hload hfit hreach henv (by omega) hpro
      (fun h => by subst h; exact MemFrame.refl henv.noalias) hJfit hjmp kg6 (fun hc => absurd hdep_lt (by omega)) hOut6
  have hapart := hapart_fn hmodD hmodS
  -- Step 3: moveBody n ++ doneDst 14
  let D := g5.get rdx
  let S := g6.get rcx
  have zFill := fillOk_img_of_winPtr hload hfit henv E.probe.mapped wD
  have hSrc := srcOk_of_winPtrs E.probe.mapped wD wS hapart
  obtain ⟨mem6, vec6, cf6, zf6, is6, rfl⟩ := h6
  have hFill0 : Fill s0 env.code.base D n (fun i => s0.proc.mm.mem.readByte (S.add i)) (J + kMB) g6 (fun _ => False) s6 :=
    ⟨s0.proc.mm.mem, vec6, cf6, zf6, is6, MemFrame.refl henv.noalias, fun _ _ h => False.elim h⟩
  refine ExecReach.trans (moveBody_run zFill hSrc hn_bounds.1 hn_bounds.2 hMB' (by dsimp only [kMB, kS1, kD1, kOv]; omega) hL60
    (fun h256 => hcanAt (by
      have hmb_ge : (mov32ri rax (UInt32.ofNat (n / 64))).length ≤ asmLen (moveBody n) := by
        unfold moveBody; simp [show ¬(n < 16) by omega, show ¬(n ≤ 256) by omega, asmLen_append, asmLen, Asm.len]
      dsimp only [kMB, kS1, kD1, kOv]; omega))
    (addr_add_zero S).symm (by rw [k6 rdx (by decide)]; exact (addr_add_zero D).symm) hFill0)
    fun s7 ⟨g7, k7, h7⟩ => ?_
  refine ExecReach.trans (doneDst_run zFill henv (by omega)
    (fun i hi => winPtr_off_stack henv E.probe.mapped wD (by omega))
    E.probe.ret (by decide) hDone'
    (by rw [k7 rsp (by decide), kg6 rsp (by decide), E.probe.rsp]) h7)
    fun s8 ⟨g8, mem8, vec8, cf8, zf8, is8, fr8, hv8, k8, hsp8, hr0_8, h15_8⟩ => ?_
  have kg7 : Keep [rax, rcx, rdx, rbx] s0.cpu.gpr g7 := (keep_sub kg6).trans k7
  have kg8 : Keep [rax, rcx, rdx, rbx, rsp, r15] s0.cpu.gpr g8 := (keep_sub kg7).trans (keep_sub k8)
  exact ExecReach.refl (.copied hkind s0 D S n hlv hdep_lt hcu_ok
    (by omega) hn_bounds.2 hr8_len hapart (MemFrame.refl henv.noalias) rfl E.probe.mapped henv wD wS
    g8 mem8 vec8 cf8 zf8 is8 fr8 hv8 kg8 hsp8
    (by rw [hr0_8, kg7 rdi (by decide)])
    (by rw [h15_8, kg7 r15 (by decide)]; rfl))

private theorem constSet_exec {s3 : State}
    (hload : CodeBuf.LoadedX64 prof.feat s0 env.code.base img) (hfit : img.size ≤ env.code.len)
    (hreach : env.code.len < 2 ^ 31) (hpro : off pro < img.size)
    (E : MemCallEntry prof ver cfg env HL m k deepest bias hp top dep maxD r10 s0)
    (hlen0 : k.len.toNat ≠ 0) (hkind : k.kind = .set)
    (hlv : rd64 s0.proc.mm.mem (Addr.add env.ctx 0xC0) = memLeaveWord)
    (hdep_lt : dep + 1 < maxD) (hcu_ok : 15 ≤ (s0.cpu.gpr.get r15).toNat)
    (hI : ItemsAt img off J (memCallItems k deepest bias load store pro))
    (h3 : At s0 env.code.base (fun mem _ => mem = s0.proc.mm.mem)
      (J + asmLen (gate ++ depth deepest ++ budget 15)) (s0.cpu.gpr.set rdx env.ctx) s3) :
    ExecReach prof s3 (MemOutcome prof ver env HL m k pro off hp dep maxD r10 s0) := by
  let cs := code k deepest bias load store
  let L : Nat → Nat := fun x => labelAt x 0 (cs ++ [.lbl lOut])
  obtain ⟨hCode, hLout, hjmp, hJfit⟩ := memCallItems_split hI
  change AsmAt img off L J 0 cs at hCode
  change L lOut = asmLen cs at hLout
  change CodeBuf.SliceAt img (J + asmLen cs) ((jmpRel32 (rel32Disp (J + asmLen cs + 5) (off pro))).map byteToU8) at hjmp
  change J + asmLen cs + 5 ≤ img.size at hJfit
  have hcs_le : asmLen cs ≤ 1531 := code_len_le_any k deepest bias load store
  have hOutLt : asmLen cs < 2 ^ 30 := by omega
  have henv := E.probe.env_ok; have hhp56 := E.hp56
  have hcanAt : ∀ {x : Nat}, x ≤ asmLen cs →
      Addr.canonical prof.feat.la57 (Addr.add env.code.base (J + x)) = true := fun hx =>
    canonical_in_code (henv := henv) (hfit := hfit) (by omega)
  have hcanOut : Addr.canonical prof.feat.la57 (Addr.add env.code.base (J + L lOut)) = true :=
    hcanAt (by rw [hLout]; exact Nat.le_refl _)
  have C : ImgCode prof s0 img env.code.base (fun mem _ => mem = s0.proc.mm.mem) := imgCode_eq hload
  obtain ⟨hr8_len, hown, hvd_dst, -, hset_val, -⟩ := E.len_ok hlen0
  let n := k.len.toNat
  let i32 := Int32.ofNat n
  have hcs_ne : (k.len.toNat == 0) = false := beq_eq_false_iff_ne.mpr hlen0
  have hn_bounds : 16 ≤ n ∧ n < 2750 := by
    rw [hkind] at hown; unfold ownLen at hown
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hown
    exact ⟨by show 16 ≤ k.len.toUInt64.toNat; exact hown.1, by show k.len.toUInt64.toNat < 2750; exact hown.2⟩
  let pfx := gate ++ depth deepest ++ budget 15
  let d := find rdi rdx k.dst true i32 80
  have hcs_c : cs = pfx ++ d.1 ++ setBody n k.fill ++ doneDst 15 ++ d.2 := by
    dsimp only [cs]; unfold code; dsimp only
    simp only [hcs_ne, Bool.false_eq_true, ↓reduceIte, hkind, Kind.units]
    simp [pfx, d, n, i32, List.append_assoc]
  let kD1 := asmLen pfx
  let kSB := kD1 + asmLen d.1
  let kDn := kSB + asmLen (setBody n k.fill)
  let kD2 := kDn + asmLen (doneDst 15)
  have hlen_c : asmLen cs = asmLen pfx + asmLen d.1 + asmLen (setBody n k.fill) +
      asmLen (doneDst 15) + asmLen d.2 := by
    rw [hcs_c]; simp only [asmLen_append]
  rw [hcs_c, asmAt_append, asmAt_append, asmAt_append, asmAt_append] at hCode
  obtain ⟨⟨⟨⟨-, hD1⟩, hSB⟩, hDone⟩, hD2⟩ := hCode
  have hD1' : AsmAt img off L J kD1 d.1 := by simpa [kD1] using hD1
  have hSB' : AsmAt img off L J kSB (setBody n k.fill) := by simpa [asmLen_append, kSB, kD1] using hSB
  have hDone' : AsmAt img off L J kDn (doneDst 15) := by simpa [asmLen_append, kDn, kSB, kD1, Nat.add_assoc] using hDone
  have hD2' : AsmAt img off L J kD2 d.2 := by simpa [asmLen_append, kD2, kDn, kSB, kD1, Nat.add_assoc] using hD2
  have hno_pfx : ∀ x, hasLbl x pfx = false := fun x => by simp [pfx, hasLbl_append, hasLbl_gate, hasLbl_depth, hasLbl_budget]
  have hno_d1 : ∀ x, x ≠ 81 → hasLbl x d.1 = false := fun x hx => hasLbl_find_fst x rdi rdx k.dst true i32 80 hx
  have hL81 : k.dst = .any → L 81 = kSB := fun hd => by
    have heq : cs ++ [.lbl lOut] = pfx ++ d.1 ++ (setBody n k.fill ++ doneDst 15 ++ d.2 ++ [.lbl lOut]) := by
      rw [hcs_c]; simp [List.append_assoc]
    dsimp only [L]; rw [heq, labelAt_mid 81 _ _ _ (hno_pfx 81) (by simp [d, hd, find, hasLbl])]
    simp [d, hd, find, labelAt, asmLen, Asm.len, kSB, kD1]; omega
  have hL80 : k.dst = .any → L 80 = kD2 := fun hd => by
    have heq : cs ++ [.lbl lOut] = (pfx ++ d.1 ++ setBody n k.fill ++ doneDst 15) ++ .lbl 80 :: (d.2.tail ++ [.lbl lOut]) := by
      rw [hcs_c]; simp [d, hd, find, findExtWay, List.append_assoc]
    dsimp only [L]; rw [heq, labelAt_at 80 _ _ (by simp only [hasLbl_append, hno_pfx,
      hno_d1 80 (by decide), hasLbl_setBody 80 n k.fill (by decide), hasLbl_doneDst, Bool.or_self])]
    simp only [asmLen_append, kD2, kDn, kSB, kD1]
  have hL100 : k.dst = .any → L 100 = kD2 + asmLen (findExtWay rdi rdx true i32 ctxOffRegionGuess 80 100 81) := fun hd => by
    let w0 := findExtWay rdi rdx true i32 ctxOffRegionGuess 80 100 81
    let w1 := findExtWay rdi rdx true i32 ctxOffRegionGuessHi 100 lOut 81
    have hd2_eq : d.2 = w0 ++ .lbl 100 :: w1.tail := by simp [d, hd, find, w0, w1, findExtWay]
    have heq : cs ++ [.lbl lOut] = (pfx ++ d.1 ++ setBody n k.fill ++ doneDst 15 ++ w0) ++ .lbl 100 :: (w1.tail ++ [.lbl lOut]) := by
      rw [hcs_c, hd2_eq]; simp [List.append_assoc]
    dsimp only [L]; rw [heq, labelAt_at 100 _ _ (by simp only [w0, hasLbl_append, hno_pfx,
      hno_d1 100 (by decide), hasLbl_setBody 100 n k.fill (by decide), hasLbl_doneDst,
      hasLbl_findExtWay 100 rdi rdx true i32 ctxOffRegionGuess 80 100 81 (by decide), Bool.or_self])]
    simp only [asmLen_append, w0, kD2, kDn, kSB, kD1]
  have hL60 : 256 < n → L 60 = kSB +
      asmLen (if k.fill == 0 then [.ins (xorps 0 0)]
              else [.ins (mov64ri rax (0x0101010101010101 * k.fill.toUInt64)),
                    .ins (movqXmmFromGprBytes 0 rax), .ins (punpcklqdq 0 0)]) +
      (mov32ri rax (UInt32.ofNat (n / 64))).length := fun h256 => by
    let pre : List Asm := if k.fill == 0 then [.ins (xorps 0 0)]
      else [.ins (mov64ri rax (0x0101010101010101 * k.fill.toUInt64)),
            .ins (movqXmmFromGprBytes 0 rax), .ins (punpcklqdq 0 0)]
    have hpre_no : hasLbl 60 pre = false := by dsimp only [pre]; split <;> rfl
    have hsb_eq : setBody n k.fill = pre ++ [.ins (mov32ri rax (UInt32.ofNat (n / 64)))] ++
        .lbl 60 :: ([.ins (movupsMr rdx 0 0), .ins (movupsMr rdx 16 0), .ins (movupsMr rdx 32 0), .ins (movupsMr rdx 48 0),
          .ins (alu64ri32 .add rdx 64), .ins (alu32ri32 .sub rax 1), .jcc .ne 60] ++
          (let r := n % 64; if r == 0 then [] else if r < 16 then [.ins (movupsMr rdx (Int32.ofInt ((r : Int) - 16)) 0)]
           else (pieces 16 r).map fun (d : Nat) => .ins (movupsMr rdx (Int32.ofInt (d : Int)) 0))) := by
      unfold setBody; simp [pre, show ¬(n ≤ 256) by omega, List.append_assoc]
    have heq : cs ++ [.lbl lOut] = (pfx ++ d.1 ++ pre ++ [.ins (mov32ri rax (UInt32.ofNat (n / 64)))]) ++
        .lbl 60 :: ([.ins (movupsMr rdx 0 0), .ins (movupsMr rdx 16 0), .ins (movupsMr rdx 32 0), .ins (movupsMr rdx 48 0),
          .ins (alu64ri32 .add rdx 64), .ins (alu32ri32 .sub rax 1), .jcc .ne 60] ++
          (let r := n % 64; if r == 0 then [] else if r < 16 then [.ins (movupsMr rdx (Int32.ofInt ((r : Int) - 16)) 0)]
           else (pieces 16 r).map fun (d : Nat) => .ins (movupsMr rdx (Int32.ofInt (d : Int)) 0)) ++
          doneDst 15 ++ d.2 ++ [.lbl lOut]) := by
      rw [hcs_c, hsb_eq]; simp [List.append_assoc]
    dsimp only [L]; rw [heq, labelAt_at 60 _ _ (by simp only [hasLbl_append, hno_pfx, hpre_no, hasLbl,
      hno_d1 60 (by decide), Bool.or_self])]
    simp only [asmLen_append, pre, kSB, kD1]; simp only [asmLen, List.map, List.sum_cons, List.sum_nil, Asm.len]; omega
  have hR1 : FindRegs rdi rdx := ⟨by decide, by decide, by decide, by decide, by decide⟩
  have hhp64 : hp + 64 ≤ env.stack.len := by have := E.probe.below; have := E.probe.topIn; omega
  have htab : TablesHold ver cfg env top s0.proc.mm.mem := E.probe.tables
  refine ExecReach.trans (find_run hR1 C (fun h => h) henv E.probe.mapped htab E.noGaps
    hhp64 E.probe.topIn E.hctx E.hent (by omega) hn_bounds.2 hvd_dst
    hD1' (fun _ => hD2') (by dsimp only [kD1, d, i32, n] at hlen_c ⊢; omega)
    (fun _ => by dsimp only [kD2, kDn, kSB, kD1, d, i32, n] at hlen_c ⊢; omega)
    hL80 hL100 hL81 (by rw [hLout]; exact hOutLt)
    hcanOut (fun _ => hcanAt (by dsimp only [kD2, kDn, kSB, kD1]; omega))
    (fun hd => hcanAt (by rw [hL100 hd]; have : asmLen d.2 = asmLen (findExtWay rdi rdx true i32 ctxOffRegionGuess 80 100 81) + asmLen (findExtWay rdi rdx true i32 ctxOffRegionGuessHi 100 lOut 81) := (by simp [d, hd, find, asmLen_append]); dsimp only [kD2, kDn, kSB, kD1] at hlen_c ⊢; omega))
    (fun _ => hcanAt (by dsimp only [kD1, d, i32, n] at hlen_c ⊢; omega))
    h3 (by rw [gprs_get_set_ne _ (by decide)]) (by rw [gprs_get_set_ne _ (by decide), E.probe.rsp]))
    fun s4 ⟨g4, k4, h4⟩ => ?_
  have kg4 : Keep [rax, rcx, rdx] s0.cpu.gpr g4 := (keep_set (Keep.refl _ _) (by simp)).trans (keep_sub k4)
  rcases h4 with ⟨h4, wD, -⟩ | hOut4
  case inr =>
    rw [hLout] at hOut4
    exact jmp_pro_refused hload hfit hreach henv (by omega) hpro
      (fun h => by subst h; exact MemFrame.refl henv.noalias) hJfit hjmp kg4 (fun hc => absurd hdep_lt (by omega)) hOut4
  let D := g4.get rdx
  have zFill := fillOk_img_of_winPtr hload hfit henv E.probe.mapped wD
  obtain ⟨mem4, vec4, cf4, zf4, is4, rfl⟩ := h4
  have hFill0 : Fill s0 env.code.base D n (fun _ => k.fill.toBitVec) (J + kSB) g4 (fun _ => False) s4 :=
    ⟨s0.proc.mm.mem, vec4, cf4, zf4, is4, MemFrame.refl henv.noalias, fun _ _ h => False.elim h⟩
  refine ExecReach.trans (setBody_run zFill hn_bounds.1 hn_bounds.2 hSB' (by dsimp only [kSB, kD1]; omega) hL60
    (fun h256 => hcanAt (by
      have hpre_le : asmLen (if k.fill == 0 then [.ins (xorps 0 0)]
          else [.ins (mov64ri rax (0x0101010101010101 * k.fill.toUInt64)),
                .ins (movqXmmFromGprBytes 0 rax), .ins (punpcklqdq 0 0)]) +
          (mov32ri rax (UInt32.ofNat (n / 64))).length ≤ asmLen (setBody n k.fill) := by
        unfold setBody; simp [show ¬(n ≤ 256) by omega, asmLen_append, asmLen, Asm.len]
      dsimp only [kSB, kD1]; omega))
    (addr_add_zero D).symm hFill0) fun s5 ⟨g5, k5, h5⟩ => ?_
  refine ExecReach.trans (doneDst_run zFill henv (by omega)
    (fun i hi => winPtr_off_stack henv E.probe.mapped wD (by omega))
    E.probe.ret (by decide) hDone'
    (by rw [k5 rsp (by decide), kg4 rsp (by decide), E.probe.rsp]) h5)
    fun s6 ⟨g6, mem6, vec6, cf6, zf6, is6, fr6, hv6, k6, hsp6, hr0_6, h15_6⟩ => ?_
  have kg5 : Keep [rax, rcx, rdx] s0.cpu.gpr g5 := kg4.trans (keep_sub k5)
  have kg6 : Keep [rax, rcx, rdx, rbx, rsi, rsp, r15] s0.cpu.gpr g6 := (keep_sub kg5).trans (keep_sub k6)
  have hfill_si : s0.cpu.gpr.get rsi = k.fill.toUInt64.toBitVec := hset_val hkind
  have hbyte_eq : k.fill.toBitVec = (s0.cpu.gpr.get rsi).setWidth 8 := by
    rw [hfill_si]; apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_setWidth, UInt8.toNat_toUInt64, Nat.mod_eq_of_lt k.fill.toNat_lt]
  have h255 : s0.cpu.gpr.get rsi = s0.cpu.gpr.get rsi &&& 255#64 := by
    rw [hfill_si]; apply BitVec.eq_of_toNat_eq
    have h2 : (255#64).toNat = 2 ^ 8 - 1 := by decide
    simp only [BitVec.toNat_and, h2, Nat.and_two_pow_sub_one_eq_mod]
    show k.fill.toNat = k.fill.toNat % 256
    exact (Nat.mod_eq_of_lt k.fill.toNat_lt).symm
  exact ExecReach.refl (.filled hkind s0 D n hlv hdep_lt hcu_ok (by omega) hn_bounds.2 hr8_len
    (MemFrame.refl henv.noalias) rfl E.probe.mapped henv wD g6 mem6 vec6 cf6 zf6 is6 fr6
    (fun i hi => by rw [hv6 i hi, hbyte_eq]) kg6 hsp6
    (by rw [hr0_6, kg5 rdi (by decide)])
    (by rw [k6 rsi (by decide), kg5 rsi (by decide)]; exact h255)
    (by rw [h15_6, kg5 r15 (by decide)]; rfl))

private theorem constCmp_exec {s3 : State}
    (hload : CodeBuf.LoadedX64 prof.feat s0 env.code.base img) (hfit : img.size ≤ env.code.len)
    (hreach : env.code.len < 2 ^ 31) (hpro : off pro < img.size)
    (E : MemCallEntry prof ver cfg env HL m k deepest bias hp top dep maxD r10 s0)
    (hlen0 : k.len.toNat ≠ 0) (hkind : k.kind = .cmp)
    (hlv : rd64 s0.proc.mm.mem (Addr.add env.ctx 0xC0) = memLeaveWord)
    (hdep_lt : dep + 1 < maxD) (hcu_ok : 18 ≤ (s0.cpu.gpr.get r15).toNat)
    (hI : ItemsAt img off J (memCallItems k deepest bias load store pro))
    (h3 : At s0 env.code.base (fun mem _ => mem = s0.proc.mm.mem)
      (J + asmLen (gate ++ depth deepest ++ budget 18)) (s0.cpu.gpr.set rdx env.ctx) s3) :
    ExecReach prof s3 (MemOutcome prof ver env HL m k pro off hp dep maxD r10 s0) := by
  let cs := code k deepest bias load store
  let L : Nat → Nat := fun x => labelAt x 0 (cs ++ [.lbl lOut])
  obtain ⟨hCode, hLout, hjmp, hJfit⟩ := memCallItems_split hI
  change AsmAt img off L J 0 cs at hCode
  change L lOut = asmLen cs at hLout
  change CodeBuf.SliceAt img (J + asmLen cs) ((jmpRel32 (rel32Disp (J + asmLen cs + 5) (off pro))).map byteToU8) at hjmp
  change J + asmLen cs + 5 ≤ img.size at hJfit
  have hcs_le : asmLen cs ≤ 1531 := code_len_le_any k deepest bias load store
  have hOutLt : asmLen cs < 2 ^ 30 := by omega
  have henv := E.probe.env_ok; have hhp56 := E.hp56; have hhp96 := E.hp96
  have hcanAt : ∀ {x : Nat}, x ≤ asmLen cs →
      Addr.canonical prof.feat.la57 (Addr.add env.code.base (J + x)) = true := fun hx =>
    canonical_in_code (henv := henv) (hfit := hfit) (by omega)
  have hcanOut : Addr.canonical prof.feat.la57 (Addr.add env.code.base (J + L lOut)) = true :=
    hcanAt (by rw [hLout]; exact Nat.le_refl _)
  have C : ImgCode prof s0 img env.code.base (fun mem _ => mem = s0.proc.mm.mem) := imgCode_eq hload
  obtain ⟨hr8_len, hown, hvd_dst, hvd_src, -, -⟩ := E.len_ok hlen0
  let n := k.len.toNat
  let i32 := Int32.ofNat n
  let res := Int32.ofNat (4092 + bias)
  have hcs_ne : (k.len.toNat == 0) = false := beq_eq_false_iff_ne.mpr hlen0
  have hn_bounds : 16 ≤ n ∧ n ≤ 64 ∧ n % 16 = 0 := by
    rw [hkind] at hown; unfold ownLen at hown
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hown
    exact ⟨by show 16 ≤ k.len.toUInt64.toNat; exact hown.1.1,
           by show k.len.toUInt64.toNat ≤ 64; exact hown.1.2,
           by have := congrArg UInt64.toNat hown.2; simpa [UInt64.toNat_mod] using this⟩
  let pfx := gate ++ depth deepest ++ budget 18
  let d := find rdi rdx k.dst false i32 80
  let s_f := find rsi rcx k.src false i32 82
  let cb := cmpBody n res
  have hcs_c : cs = pfx ++ cmpAlign ++ d.1 ++ s_f.1 ++ cb.1 ++ cb.2 ++ d.2 ++ s_f.2 := by
    dsimp only [cs]; unfold code; dsimp only
    simp only [hcs_ne, Bool.false_eq_true, ↓reduceIte, hkind, Kind.units]
    simp [pfx, d, s_f, cb, n, i32, res, List.append_assoc]
  let kA := asmLen pfx
  let kD1 := kA + asmLen cmpAlign
  let kS1 := kD1 + asmLen d.1
  let kC1 := kS1 + asmLen s_f.1
  let kC2 := kC1 + asmLen cb.1
  let kD2 := kC2 + asmLen cb.2
  let kS2 := kD2 + asmLen d.2
  have hlen_c : asmLen cs = asmLen pfx + asmLen cmpAlign + asmLen d.1 + asmLen s_f.1 +
      asmLen cb.1 + asmLen cb.2 + asmLen d.2 + asmLen s_f.2 := by
    rw [hcs_c]; simp only [asmLen_append]
  rw [hcs_c, asmAt_append, asmAt_append, asmAt_append, asmAt_append, asmAt_append, asmAt_append, asmAt_append] at hCode
  obtain ⟨⟨⟨⟨⟨⟨⟨-, hAlg⟩, hD1⟩, hS1⟩, hC1⟩, hC2⟩, hD2⟩, hS2⟩ := hCode
  have hAlg' : AsmAt img off L J kA cmpAlign := by simpa [kA] using hAlg
  have hD1' : AsmAt img off L J kD1 d.1 := by simpa [asmLen_append, kD1, kA] using hD1
  have hS1' : AsmAt img off L J kS1 s_f.1 := by simpa [asmLen_append, kS1, kD1, kA, Nat.add_assoc] using hS1
  have hC1' : AsmAt img off L J kC1 cb.1 := by simpa [asmLen_append, kC1, kS1, kD1, kA, Nat.add_assoc] using hC1
  have hC2' : AsmAt img off L J kC2 cb.2 := by simpa [asmLen_append, kC2, kC1, kS1, kD1, kA, Nat.add_assoc] using hC2
  have hD2' : AsmAt img off L J kD2 d.2 := by simpa [asmLen_append, kD2, kC2, kC1, kS1, kD1, kA, Nat.add_assoc] using hD2
  have hS2' : AsmAt img off L J kS2 s_f.2 := by simpa [asmLen_append, kS2, kD2, kC2, kC1, kS1, kD1, kA, Nat.add_assoc] using hS2
  -- Step 1: cmpAlign
  refine ExecReach.trans (cmpAlign_run C (fun h => h) henv (by omega) E.hr10 hAlg'
    (by dsimp only [kA]; omega) (by rw [hLout]; exact hOutLt) hcanOut h3 (by rw [gprs_get_set_ne _ (by decide), E.probe.rsp])) fun sA hA => ?_
  have kgA : Keep [rax, rcx, rdx] s0.cpu.gpr ((s0.cpu.gpr.set rdx env.ctx).set rax r10.toBitVec) :=
    keep_set (keep_set (Keep.refl _ _) (by simp)) (by simp)
  by_cases halign : r10.toNat % 4 = 0
  case neg =>
    simp only [halign, ↓reduceIte, hLout] at hA
    exact jmp_pro_refused hload hfit hreach henv (by omega) hpro
      (fun h => by subst h; exact MemFrame.refl henv.noalias) hJfit hjmp kgA (fun hc => absurd hdep_lt (by omega)) hA
  simp only [halign, ↓reduceIte] at hA
  have hno_pfx : ∀ x, hasLbl x pfx = false := fun x => by simp [pfx, hasLbl_append, hasLbl_gate, hasLbl_depth, hasLbl_budget]
  have hno_d1 : ∀ x, x ≠ 81 → hasLbl x d.1 = false := fun x hx => hasLbl_find_fst x rdi rdx k.dst false i32 80 hx
  have hno_d2 : ∀ x, x ≠ 80 → x ≠ 100 → hasLbl x d.2 = false := fun x h1 h2 => hasLbl_find_snd x rdi rdx k.dst false i32 80 h1 h2
  have hno_s1 : ∀ x, x ≠ 83 → hasLbl x s_f.1 = false := fun x hx => hasLbl_find_fst x rsi rcx k.src false i32 82 hx
  have hno_cb1 : ∀ x, hasLbl x cb.1 = false := fun x => hasLbl_cmpBody_fst x n res
  have hno_cb2 : ∀ x, x ≠ 70 → x ≠ 71 → hasLbl x cb.2 = false := fun x h70 h71 => hasLbl_cmpBody_snd x n res h70 h71
  have hL81 : k.dst = .any → L 81 = kS1 := fun hd => by
    have heq : cs ++ [.lbl lOut] = (pfx ++ cmpAlign) ++ d.1 ++ (s_f.1 ++ cb.1 ++ cb.2 ++ d.2 ++ s_f.2 ++ [.lbl lOut]) := by
      rw [hcs_c]; simp [List.append_assoc]
    dsimp only [L]; rw [heq, labelAt_mid 81 _ _ _ (by simp only [hasLbl_append, hno_pfx, hasLbl_cmpAlign, Bool.or_self]) (by simp [d, hd, find, hasLbl])]
    simp [d, hd, find, labelAt, asmLen_append, asmLen, Asm.len, kS1, kD1, kA]; omega
  have hL80 : k.dst = .any → L 80 = kD2 := fun hd => by
    have heq : cs ++ [.lbl lOut] = (pfx ++ cmpAlign ++ d.1 ++ s_f.1 ++ cb.1 ++ cb.2) ++ .lbl 80 :: (d.2.tail ++ s_f.2 ++ [.lbl lOut]) := by
      rw [hcs_c]; simp [d, hd, find, findExtWay, List.append_assoc]
    dsimp only [L]; rw [heq, labelAt_at 80 _ _ (by simp only [hasLbl_append, hno_pfx, hasLbl_cmpAlign,
      hno_d1 80 (by decide), hno_s1 80 (by decide), hno_cb1, hno_cb2 80 (by decide) (by decide), Bool.or_self])]
    simp only [asmLen_append, kD2, kC2, kC1, kS1, kD1, kA]
  have hL100 : k.dst = .any → L 100 = kD2 + asmLen (findExtWay rdi rdx false i32 ctxOffRegionGuess 80 100 81) := fun hd => by
    let w0 := findExtWay rdi rdx false i32 ctxOffRegionGuess 80 100 81
    let w1 := findExtWay rdi rdx false i32 ctxOffRegionGuessHi 100 lOut 81
    have hd2_eq : d.2 = w0 ++ .lbl 100 :: w1.tail := by simp [d, hd, find, w0, w1, findExtWay]
    have heq : cs ++ [.lbl lOut] = (pfx ++ cmpAlign ++ d.1 ++ s_f.1 ++ cb.1 ++ cb.2 ++ w0) ++ .lbl 100 :: (w1.tail ++ s_f.2 ++ [.lbl lOut]) := by
      rw [hcs_c, hd2_eq]; simp [List.append_assoc]
    dsimp only [L]; rw [heq, labelAt_at 100 _ _ (by simp only [w0, hasLbl_append, hno_pfx, hasLbl_cmpAlign,
      hno_d1 100 (by decide), hno_s1 100 (by decide), hno_cb1, hno_cb2 100 (by decide) (by decide),
      hasLbl_findExtWay 100 rdi rdx false i32 ctxOffRegionGuess 80 100 81 (by decide), Bool.or_self])]
    simp only [asmLen_append, w0, kD2, kC2, kC1, kS1, kD1, kA]
  have hL83 : k.src = .any → L 83 = kC1 := fun hs => by
    have heq : cs ++ [.lbl lOut] = (pfx ++ cmpAlign ++ d.1) ++ s_f.1 ++ (cb.1 ++ cb.2 ++ d.2 ++ s_f.2 ++ [.lbl lOut]) := by
      rw [hcs_c]; simp [List.append_assoc]
    dsimp only [L]; rw [heq, labelAt_mid 83 _ _ _ (by simp only [hasLbl_append, hno_pfx, hasLbl_cmpAlign,
      hno_d1 83 (by decide), Bool.or_self]) (by simp [s_f, hs, find, hasLbl])]
    simp [s_f, hs, find, labelAt, asmLen_append, asmLen, Asm.len, kC1, kS1, kD1, kA]; omega
  have hL82 : k.src = .any → L 82 = kS2 := fun hs => by
    have heq : cs ++ [.lbl lOut] = (pfx ++ cmpAlign ++ d.1 ++ s_f.1 ++ cb.1 ++ cb.2 ++ d.2) ++ .lbl 82 :: (s_f.2.tail ++ [.lbl lOut]) := by
      rw [hcs_c]; simp [s_f, hs, find, findExtWay, List.append_assoc]
    dsimp only [L]; rw [heq, labelAt_at 82 _ _ (by simp only [hasLbl_append, hno_pfx, hasLbl_cmpAlign,
      hno_d1 82 (by decide), hno_d2 82 (by decide) (by decide), hno_s1 82 (by decide),
      hno_cb1, hno_cb2 82 (by decide) (by decide), Bool.or_self])]
    simp only [asmLen_append, kS2, kD2, kC2, kC1, kS1, kD1, kA]
  have hL102 : k.src = .any → L 102 = kS2 + asmLen (findExtWay rsi rcx false i32 ctxOffRegionGuess 82 102 83) := fun hs => by
    let w0 := findExtWay rsi rcx false i32 ctxOffRegionGuess 82 102 83
    let w1 := findExtWay rsi rcx false i32 ctxOffRegionGuessHi 102 lOut 83
    have hs2_eq : s_f.2 = w0 ++ .lbl 102 :: w1.tail := by simp [s_f, hs, find, w0, w1, findExtWay]
    have heq : cs ++ [.lbl lOut] = (pfx ++ cmpAlign ++ d.1 ++ s_f.1 ++ cb.1 ++ cb.2 ++ d.2 ++ w0) ++ .lbl 102 :: (w1.tail ++ [.lbl lOut]) := by
      rw [hcs_c, hs2_eq]; simp [List.append_assoc]
    dsimp only [L]; rw [heq, labelAt_at 102 _ _ (by simp only [w0, hasLbl_append, hno_pfx, hasLbl_cmpAlign,
      hno_d1 102 (by decide), hno_d2 102 (by decide) (by decide), hno_s1 102 (by decide),
      hno_cb1, hno_cb2 102 (by decide) (by decide),
      hasLbl_findExtWay 102 rsi rcx false i32 ctxOffRegionGuess 82 102 83 (by decide), Bool.or_self])]
    simp only [asmLen_append, w0, kS2, kD2, kC2, kC1, kS1, kD1, kA]
  have hL70 : L 70 = kC2 := by
    have heq : cs ++ [.lbl lOut] = (pfx ++ cmpAlign ++ d.1 ++ s_f.1 ++ cb.1) ++ .lbl 70 :: (cb.2.tail ++ d.2 ++ s_f.2 ++ [.lbl lOut]) := by
      rw [hcs_c]; simp [cb, cmpBody, List.append_assoc]
    dsimp only [L]; rw [heq, labelAt_at 70 _ _ (by simp only [hasLbl_append, hno_pfx, hasLbl_cmpAlign,
      hno_d1 70 (by decide), hno_s1 70 (by decide), hno_cb1, Bool.or_self])]
    simp only [asmLen_append, kC2, kC1, kS1, kD1, kA]
  have hL71 : L 71 = kC2 + asmLen [.lbl 70, .ins (mov64rm rax rdx 0), .ins (xor64rm rax rcx 0), .jcc .ne 71,
      .ins (alu64ri32 .add rdx 8), .ins (alu64ri32 .add rcx 8), .jmp 70] := by
    have heq : cs ++ [.lbl lOut] = (pfx ++ cmpAlign ++ d.1 ++ s_f.1 ++ cb.1 ++
        [.lbl 70, .ins (mov64rm rax rdx 0), .ins (xor64rm rax rcx 0), .jcc .ne 71,
         .ins (alu64ri32 .add rdx 8), .ins (alu64ri32 .add rcx 8), .jmp 70]) ++
        .lbl 71 :: ([.ins (bsf64rr rax rax), .ins (shift32imm .shr rax 3),
          .ins (alu64rr .add rdx rax), .ins (alu64rr .add rcx rax),
          .ins (movzx8rm rax rdx 0), .ins (movzx8rm rcx rcx 0), .ins (alu32rr .sub rax rcx)] ++
          storeCmp res ++ d.2 ++ s_f.2 ++ [.lbl lOut]) := by
      rw [hcs_c]; simp [cb, cmpBody, List.append_assoc]
    dsimp only [L]; rw [heq, labelAt_at 71 _ _ (by simp only [hasLbl_append, hno_pfx, hasLbl_cmpAlign, hasLbl,
      hno_d1 71 (by decide), hno_s1 71 (by decide), hno_cb1, Bool.or_self, Bool.false_or, Bool.or_false]; decide)]
    simp only [asmLen_append, kC2, kC1, kS1, kD1, kA]
  -- Step 2: find A & B
  have hR1 : FindRegs rdi rdx := ⟨by decide, by decide, by decide, by decide, by decide⟩
  have hR2 : FindRegs rsi rcx := ⟨by decide, by decide, by decide, by decide, by decide⟩
  have hhp64 : hp + 64 ≤ env.stack.len := by have := E.probe.below; have := E.probe.topIn; omega
  have htab : TablesHold ver cfg env top s0.proc.mm.mem := E.probe.tables
  refine ExecReach.trans (find_run hR1 C (fun h => h) henv E.probe.mapped htab E.noGaps
    hhp64 E.probe.topIn E.hctx E.hent (by omega) (by omega) hvd_dst
    hD1' (fun _ => hD2') (by dsimp only [kD1, kA, d, i32, n] at hlen_c ⊢; omega)
    (fun _ => by dsimp only [kD2, kC2, kC1, kS1, kD1, kA, d, i32, n] at hlen_c ⊢; omega)
    hL80 hL100 hL81 (by rw [hLout]; exact hOutLt)
    hcanOut (fun _ => hcanAt (by dsimp only [kD2, kC2, kC1, kS1, kD1, kA]; omega))
    (fun hd => hcanAt (by rw [hL100 hd]; have : asmLen d.2 = asmLen (findExtWay rdi rdx false i32 ctxOffRegionGuess 80 100 81) + asmLen (findExtWay rdi rdx false i32 ctxOffRegionGuessHi 100 lOut 81) := (by simp [d, hd, find, asmLen_append]); dsimp only [kD2, kC2, kC1, kS1, kD1, kA] at hlen_c ⊢; omega))
    (fun _ => hcanAt (by dsimp only [kD1, kA, d, i32, n] at hlen_c ⊢; omega))
    hA (by rw [kgA rdi (by decide)]) (by rw [kgA rsp (by decide), E.probe.rsp]))
    fun s4 ⟨g4, k4, h4⟩ => ?_
  have kg4 : Keep [rax, rcx, rdx] s0.cpu.gpr g4 := kgA.trans (keep_sub k4)
  rcases h4 with ⟨h4, wA, -⟩ | hOut4
  case inr =>
    rw [hLout] at hOut4
    exact jmp_pro_refused hload hfit hreach henv (by omega) hpro
      (fun h => by subst h; exact MemFrame.refl henv.noalias) hJfit hjmp kg4 (fun hc => absurd hdep_lt (by omega)) hOut4
  refine ExecReach.trans (find_run hR2 C (fun h => h) henv E.probe.mapped htab E.noGaps
    hhp64 E.probe.topIn E.hctx E.hent (by omega) (by omega) (hvd_src (by rw [hkind]; decide))
    hS1' (fun _ => hS2') (by dsimp only [kS1, kD1, kA, s_f, i32, n] at hlen_c ⊢; omega)
    (fun _ => by dsimp only [kS2, kD2, kC2, kC1, kS1, kD1, kA, s_f, i32, n] at hlen_c ⊢; omega)
    hL82 hL102 hL83 (by rw [hLout]; exact hOutLt)
    hcanOut (fun _ => hcanAt (by dsimp only [kS2, kD2, kC2, kC1, kS1, kD1, kA]; omega))
    (fun hs => hcanAt (by rw [hL102 hs]; have : asmLen s_f.2 = asmLen (findExtWay rsi rcx false i32 ctxOffRegionGuess 82 102 83) + asmLen (findExtWay rsi rcx false i32 ctxOffRegionGuessHi 102 lOut 83) := (by simp [s_f, hs, find, asmLen_append]); dsimp only [kS2, kD2, kC2, kC1, kS1, kD1, kA] at hlen_c ⊢; omega))
    (fun _ => hcanAt (by dsimp only [kS1, kD1, kA, s_f, i32, n] at hlen_c ⊢; omega))
    (h4.cast rfl rfl)
    (by rw [kg4 rsi (by decide)]) (by rw [kg4 rsp (by decide), E.probe.rsp]))
    fun s5 ⟨g5, k5, h5⟩ => ?_
  have kg5 : Keep [rax, rcx, rdx] s0.cpu.gpr g5 := kg4.trans (keep_sub k5)
  rcases h5 with ⟨h5, wB, -⟩ | hOut5
  case inr =>
    rw [hLout] at hOut5
    exact jmp_pro_refused hload hfit hreach henv (by omega) hpro
      (fun h => by subst h; exact MemFrame.refl henv.noalias) hJfit hjmp kg5 (fun hc => absurd hdep_lt (by omega)) hOut5
  -- Step 3: cmpBody_run
  let A := g4.get rdx
  let B := g5.get rcx
  let D_res := s0.cpu.gpr.get rbp + res.toBitVec.signExtend 64
  have wR : WinPtr HL m (r10 + 4092).toNat 4 true D_res := E.cmp_res hkind hdep_lt
  obtain ⟨_, _, lA, -⟩ := lies_of_winPtr wA E.probe.mapped
  obtain ⟨_, _, lB, -⟩ := lies_of_winPtr wB E.probe.mapped
  obtain ⟨_, _, lR, -⟩ := lies_of_winPtr wR E.probe.mapped
  have hle71 : asmLen [.lbl 70, .ins (mov64rm rax rdx 0), .ins (xor64rm rax rcx 0), .jcc .ne 71,
      .ins (alu64ri32 .add rdx 8), .ins (alu64ri32 .add rcx 8), .jmp 70] ≤ asmLen cb.2 := by
    dsimp only [cb, cmpBody]; simp [asmLen_append, asmLen, Asm.len]
  refine ExecReach.trans (cmpBody_run hload hfit henv E.hp96 (by omega) E.probe.ret E.hr10
    lA.read lB.read (lR.write rfl) (lR.canon E.probe.mapped)
    (fun o i ho => by rw [addr_add_add]; exact lR.off E.probe.mapped henv.code_canon (E.probe.mapped.owned_sep _ (owns_of_valid lR.valid)).2.2 (by omega))
    (fun q _ hq => winPtr_off_stack henv E.probe.mapped wR (by omega))
    hn_bounds.1 hn_bounds.2.1 hn_bounds.2.2
    (by rw [k5 rdx (by decide)]; exact (addr_add_zero A).symm)
    (addr_add_zero B).symm
    (by rw [kg5 rbp (by decide)]; exact (addr_add_zero D_res).symm)
    (by rw [kg5 rsp (by decide), E.probe.rsp])
    hC1' hC2' (by dsimp only [kC1, kS1, kD1, kA, cb, n] at hlen_c ⊢; omega)
    (by dsimp only [kC2, kC1, kS1, kD1, kA, cb, n] at hlen_c ⊢; omega) hL70 hL71
    (hcanAt (by rw [hL70]; dsimp only [kC2, kC1, kS1, kD1, kA]; omega))
    (hcanAt (by rw [hL71]; dsimp only [kC2, kC1, kS1, kD1, kA]; omega))
    (h5.cast rfl rfl))
    fun s6 ⟨r, g6, mem1, mem2, mem3, vec6, cf6, zf6, fr1, hz1, hdiff, fr2, hv2, fr3, is6, k6, hsp6, hr0_6, hr4_6, h15_6⟩ => ?_
  have kg6 : Keep [rax, rcx, rdx, rbx, r9, rsp, r15] s0.cpu.gpr g6 := (keep_sub kg5).trans k6
  exact ExecReach.refl (.compared hkind s0 A B D_res n r hlv hdep_lt hcu_ok halign (by omega) (by omega) hr8_len
    (MemFrame.refl henv.noalias) rfl E.probe.mapped henv wA wB wR g6 mem1 mem2 mem3 vec6 cf6 zf6
    fr1 hz1 hdiff fr2 hv2 fr3 is6 kg6 hsp6 hr0_6 hr4_6
    (by rw [h15_6, kg5 r15 (by decide)]))

/-! ## 5. Top-Level Dispatcher (`memCall_exec`) -/

/-- **Top-level routine execution**: runs `memCallItems k deepest bias load store pro` from `J` to
    either `MemOutcome.refused` (at `off pro`) or an answered `MemOutcome` (returned to `[hp]`). -/
theorem memCall_exec
    (hload : CodeBuf.LoadedX64 prof.feat s0 env.code.base img) (hfit : img.size ≤ env.code.len)
    (hreach : env.code.len < 2 ^ 31) (hpro : off pro < img.size)
    (hresL : k.len.toNat = 0 → k.kind ≠ .set → off load < img.size ∧ ResolvesAt prof ver env img (off load) false)
    (hresS : k.len.toNat = 0 → k.kind ≠ .cmp → off store < img.size ∧ ResolvesAt prof ver env img (off store) true)
    (E : MemCallEntry prof ver cfg env HL m k deepest bias hp top dep maxD r10 s0)
    (hI : ItemsAt img off J (memCallItems k deepest bias load store pro))
    (hrip : s0.cpu.rip = Addr.add env.code.base J) :
    ExecReach prof s0 (MemOutcome prof ver env HL m k pro off hp dep maxD r10 s0) := by
  let cs := code k deepest bias load store
  let L : Nat → Nat := fun x => labelAt x 0 (cs ++ [.lbl lOut])
  obtain ⟨hCode, hLout, hjmp, hJfit⟩ := memCallItems_split hI
  change AsmAt img off L J 0 cs at hCode
  change L lOut = asmLen cs at hLout
  change CodeBuf.SliceAt img (J + asmLen cs) ((jmpRel32 (rel32Disp (J + asmLen cs + 5) (off pro))).map byteToU8) at hjmp
  change J + asmLen cs + 5 ≤ img.size at hJfit
  have hcs_le : asmLen cs ≤ 1531 := code_len_le_any k deepest bias load store
  have hOutLt : asmLen cs < 2 ^ 30 := by omega
  have hAsmPfx : AsmAt img off L J 0 (gate ++ depth deepest ++ budget k.kind.units) := by
    have hsplit : ∃ tail, cs = (gate ++ depth deepest ++ budget k.kind.units) ++ tail := by
      dsimp only [cs]; unfold code; dsimp only
      by_cases h0 : k.len.toNat = 0
      · simp only [beq_iff_eq, h0, ↓reduceIte]; unfold wholeCode; exact ⟨_, by simp only [List.append_assoc]; rfl⟩
      · simp only [beq_eq_false_iff_ne.mpr h0, Bool.false_eq_true, ↓reduceIte]
        cases k.kind <;> exact ⟨_, by simp only [List.append_assoc]; rfl⟩
    obtain ⟨tail, ht⟩ := hsplit
    rw [ht, asmAt_append] at hCode
    exact hCode.1
  refine ExecReach.trans (prefix_run hload hfit hreach hpro E hLout hJfit hOutLt hjmp hAsmPfx hrip) fun s3 h3 => ?_
  rcases h3 with hout | ⟨hlv, hdep_lt, hcu_ok, h3⟩
  · exact ExecReach.refl hout
  by_cases hlen0 : k.len.toNat = 0
  · cases hk : k.kind with
    | copy =>
      obtain ⟨hStIn, hResS⟩ := hresS hlen0 (by rw [hk]; decide)
      obtain ⟨hLdIn, hResL⟩ := hresL hlen0 (by rw [hk]; decide)
      rw [hk] at hcu_ok h3
      exact wholeCopy_exec hload hfit hreach hpro hStIn hResS hLdIn hResL E hlen0 (.inl hk) hlv hdep_lt hcu_ok hI h3
    | move =>
      obtain ⟨hStIn, hResS⟩ := hresS hlen0 (by rw [hk]; decide)
      obtain ⟨hLdIn, hResL⟩ := hresL hlen0 (by rw [hk]; decide)
      rw [hk] at hcu_ok h3
      exact wholeCopy_exec hload hfit hreach hpro hStIn hResS hLdIn hResL E hlen0 (.inr hk) hlv hdep_lt hcu_ok hI h3
    | set =>
      obtain ⟨hStIn, hResS⟩ := hresS hlen0 (by rw [hk]; decide)
      rw [hk] at hcu_ok h3
      exact wholeSet_exec hload hfit hreach hpro hStIn hResS E hlen0 hk hlv hdep_lt hcu_ok hI h3
    | cmp =>
      obtain ⟨hLdIn, hResL⟩ := hresL hlen0 (by rw [hk]; decide)
      rw [hk] at hcu_ok h3
      exact wholeCmp_exec hload hfit hreach hpro hLdIn hResL E hlen0 hk hlv hdep_lt hcu_ok hI h3
  · cases hk : k.kind with
    | copy =>
      rw [hk] at hcu_ok h3
      exact constCopy_exec hload hfit hreach hpro E hlen0 (.inl hk) hlv hdep_lt hcu_ok hI h3
    | move =>
      rw [hk] at hcu_ok h3
      exact constCopy_exec hload hfit hreach hpro E hlen0 (.inr hk) hlv hdep_lt hcu_ok hI h3
    | set =>
      rw [hk] at hcu_ok h3
      exact constSet_exec hload hfit hreach hpro E hlen0 hk hlv hdep_lt hcu_ok hI h3
    | cmp =>
      rw [hk] at hcu_ok h3
      exact constCmp_exec hload hfit hreach hpro E hlen0 hk hlv hdep_lt hcu_ok hI h3

end Exec

#trjitt_verify_axioms memCall_exec

end Trjitt.Backend.X64MemCall
