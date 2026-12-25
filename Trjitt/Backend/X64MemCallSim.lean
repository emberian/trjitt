-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Backend.X64MemCallExec
import Trjitt.Backend.X64MemBetween
import Trjitt.Ir.FrameBounds

/-!
# Caller-Site Simulation of `X64MemCall` (`Trjitt.Backend.X64MemCallSim`)

Bridges `memCall_exec` (`X64MemCallExec`) into the `Live` / `HaltRel` / `GPath` framework used by
`X64ReturnSites` and `X64ProgramSim`:

- `nextFrame_winPtr`: under `FrameSafe` + `StackCovers` + `dep + 1 < maxCallDepth`, the callee's
  `[r10_callee - 4]` = `[r10_caller + 4092]` slot lies inside the writable guest stack at
  `[rbp + 4092 + bias]`.
- `memCall_live`: executing `callSiteItems pc32 0 stub` (into `memCallItems k deepest bias load store pro`)
  from `Live ... kS st 1 s0` produces one of three exact outcomes:
  1. `callDepthExceeded`: guest halts `.callDepthExceeded` and host reaches `HaltRel .callDepthExceeded`;
  2. Refused call (depth ok): guest enters `calledVm ir st t.toNat` and host reaches `Live` behind `proItems`;
  3. Answered call: guest executes the full 4-, 5-, or 8-slot wrapper (`GPath` with `1 ≤ steps`) and
     host returns directly to `kR = kS + itemsLen (callSiteItems pc32 0 stub)` in `Live` with the
     exact resulting registers, compute units, and guest memory.
-/

namespace Trjitt.Backend.X64MemCall

open BitVec ZellicX86 Trjitt.Sbpf Trjitt.Ir
open Trjitt.Tactics Trjitt.Tactics.ZellicX86Sim Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Encoder Trjitt.Emit.X64Step Trjitt.Emit.X64Stepper
open Trjitt.Emit.MemAndCallSim
open Trjitt.Backend Trjitt.Backend.BitVecBridges Trjitt.Backend.X64IsaLemmas
open Trjitt.Backend.X64CodeBuf Trjitt.Backend.X64EmitOps Trjitt.Backend.X64Emit
open Trjitt.Backend.X64HostOracle
open Trjitt.Backend.X64StoreFault Trjitt.Backend.X64StoreFaultGuest
open Trjitt.Backend.X64Adequacy Trjitt.Backend.X64Rel Trjitt.Backend.X64CallKit
open Trjitt.Backend.X64Proofs (EmittedAt)
open Trjitt.Backend.X64ColdStepper (x64CallFrameStep)
open Trjitt.Backend.X64SliceSim (X64At)
open Trjitt.Backend.Arm64OpSim (cu_refund_step)
open Trjitt.Backend.X64OpSimMem (MemInv WinPtr FramePos)
open Trjitt.Backend.X64OpSimCall
open Trjitt.Backend.X64MemBetween
open Trjitt.Backend.X64MemFill (InBuf toBytesLE_getElem)
open Trjitt.Backend.X64MemRoutine
open Trjitt.Backend.X64BlockRun (GPath)
open Trjitt.SvmSyscalls (SyscallCfg SliceDst solanaBuiltinSyscallHandler solanaBuiltin_invariants
  SYS_ABORT SYS_SOL_PANIC SYS_SOL_LOG SYS_SOL_LOG_64 SYS_SOL_LOG_COMPUTE_UNITS
  SYS_SOL_MEMCPY SYS_SOL_MEMMOVE SYS_SOL_MEMSET SYS_SOL_MEMCMP
  resolveReadSlice locateWrite blitGuestSliceFrom fillGuestSlice writeGuestSlice
  blitBytesSlice fillBytes fillBytes_size compareBytesDiffAt le32Bytes hostAligned hostOffset
  absDiffU64 consumeCu memOpCuCost)

/-! ## 1. Arithmetic, Stack Frame, and Memory Frame Helpers -/

private theorem cu_of_r15 {cu : Int64} {u : Nat} (hpos : ¬ cu ≤ 0)
    (hu : u ≤ (cu.toBitVec - 1#64).toNat) (hub : u < 2 ^ 30) :
    (u + 1 : Int) ≤ cu.toInt := by
  have h1 : 0 < cu.toInt := Int64.lt_iff_toInt_lt.mp (Int64.not_le.mp hpos)
  have hlt := cu.toBitVec.isLt
  have hto : cu.toInt = if 2 * cu.toBitVec.toNat < 2 ^ 64 then (cu.toBitVec.toNat : Int)
      else (cu.toBitVec.toNat : Int) - 2 ^ 64 := by
    rw [Int64.toInt, BitVec.toInt_eq_toNat_cond]; rfl
  have hbv : cu.toBitVec.toNat = cu.toInt.toNat := by split at hto <;> omega
  have hsub : (cu.toBitVec - 1#64).toNat = cu.toBitVec.toNat - 1 := by
    rw [BitVec.toNat_sub_of_le]
    · rfl
    · show (1#64).toNat ≤ cu.toBitVec.toNat; have : (1#64).toNat = 1 := rfl; omega
  omega

private theorem int64_sub_toInt {cu : Int64} {d : Nat} (hd : (d : Int) ≤ cu.toInt) (hdb : d < 2 ^ 30) :
    (cu - Int64.ofInt d).toInt = cu.toInt - d := by
  have hlt := cu.toInt_lt
  have hsz : Int64.size = 2 ^ 64 := rfl
  have hd_eq : (Int64.ofInt d).toInt = (d : Int) := by
    rw [Int64.toInt_ofInt, Int.bmod_eq_of_le (by rw [hsz]; omega) (by rw [hsz]; omega)]
  rw [Int64.toInt_sub, hd_eq, Int.bmod_eq_of_le (by omega) (by omega)]

private theorem int64_sub_toUInt64_toNat {cu : Int64} {d : Nat} (hd : (d : Int) ≤ cu.toInt) (hdb : d < 2 ^ 30) :
    (cu - Int64.ofInt d).toUInt64.toNat = (cu.toInt - d).toNat := by
  have h1 := int64_sub_toInt hd hdb
  have h2 := (cu - Int64.ofInt d).toInt_lt
  have h3 : 0 ≤ (cu - Int64.ofInt d).toInt := by omega
  have hbv : (cu - Int64.ofInt d).toUInt64.toNat = (cu - Int64.ofInt d).toBitVec.toNat := rfl
  rw [hbv]
  have hlt := (cu - Int64.ofInt d).toBitVec.isLt
  have hto : (cu - Int64.ofInt d).toInt =
      if 2 * (cu - Int64.ofInt d).toBitVec.toNat < 2 ^ 64 then ((cu - Int64.ofInt d).toBitVec.toNat : Int)
      else ((cu - Int64.ofInt d).toBitVec.toNat : Int) - 2 ^ 64 := by
    rw [Int64.toInt, BitVec.toInt_eq_toNat_cond]; rfl
  split at hto <;> omega

private theorem r15_sub_eq (cu : Int64) (u : Nat) (hu : u < 2 ^ 30) :
    (cu.toBitVec - 1#64) - BitVec.ofNat 64 u = (cu - Int64.ofInt (u + 1)).toBitVec := by
  have e : (cu - Int64.ofInt (u + 1)).toBitVec = cu.toBitVec - BitVec.ofNat 64 (u + 1) := by
    show cu.toBitVec - BitVec.ofInt 64 (↑(u + 1)) = _
    rw [BitVec.ofInt_natCast]
  rw [e, BitVec.sub_sub, BitVec.add_comm 1#64, ← BitVec.ofNat_add]

private theorem ofNat_of_sext32_nat (n : Nat) (hn : n < 2 ^ 31) :
    (Int32.ofNat n).toBitVec.signExtend 64 = BitVec.ofNat 64 n := by
  have e : Int32.ofNat n = Int32.ofInt (n : Int) := rfl
  rw [e]
  exact sext_ofInt_nat n hn

/-- Under `FrameSafe` + `StackCovers` + `dep + 1 < maxCallDepth`, `[r10_caller + 4092]` lies
    within `[stack.vaddr, stack.vaddr + stack.data.size)`. -/
private theorem nextFrame_bounds {prof : Profile} {a : X64Abi} {ir : PackedIrProg} {sys : SyscallHandler}
    {HL : HostLayout} {vm0 : VmState} {st : PackedIrState} {s0 : State}
    (hbum : ir.version.manualStackFrameBump = false) (hgap : ir.cfg.enableStackFrameGaps = false)
    (hfs : ir.cfg.stackFrameSize = 4096)
    (hFS : FrameSafe ir) (hsysWf : TargetSyscallWf sys)
    (hregs0 : RegsWf vm0) (hfr0 : vm0.frames = #[])
    (hcov : StackCovers ir.version ir.cfg FrameGuest.stackBase.toNat vm0.mem.stack.data.size (vm0.getReg 10))
    (hreach : PackedReach ir sys { vm := vm0 } st)
    (hstk_sz : st.vm.mem.stack.data.size = vm0.mem.stack.data.size)
    (hdep : st.vm.frames.size + 1 < ir.cfg.maxCallDepth)
    (hm : GuestMapped ir.version prof.feat (oracleEnv a) HL st.vm.mem s0) :
    (getRegion st.vm.mem .stack).vaddr.toNat = FrameGuest.stackBase.toNat ∧
    (st.vm.getReg 10 + 4092).toNat = (st.vm.getReg 10).toNat + 4092 ∧
    (getRegion st.vm.mem .stack).vaddr.toNat ≤ (st.vm.getReg 10).toNat ∧
    (getRegion st.vm.mem .stack).vaddr.toNat ≤ (st.vm.getReg 10 + 4092).toNat ∧
    (st.vm.getReg 10 + 4092).toNat - (getRegion st.vm.mem .stack).vaddr.toNat + 4 ≤
      (getRegion st.vm.mem .stack).data.size := by
  have h0 : FrameInv ir.version ir.cfg (vm0.getReg 10) vm0 :=
    ⟨hregs0, by rw [hfr0]; simp, fun i hi => by rw [hfr0] at hi; simp at hi,
      by rw [hfr0]; exact Nat.zero_le _⟩
  have hinv := hreach.frameInv hFS hsysWf.pcWf (fun _ _ _ h => hsysWf.fp h) h0 rfl
  have hbump : callFrameBump ir.version ir.cfg = 4096 := by
    unfold callFrameBump; simp [hbum, hgap, hfs]
  have hmaxI : st.vm.frames.size + 1 ≤ maxFrameIdx ir.cfg := by
    unfold maxFrameIdx; omega
  have hmul_le : (st.vm.frames.size + 1) * (callFrameBump ir.version ir.cfg).toNat ≤
      maxFrameIdx ir.cfg * (callFrameBump ir.version ir.cfg).toNat :=
    Nat.mul_le_mul_right _ hmaxI
  obtain ⟨hlo, hhi, hadr⟩ := hcov
  have h4096' : (callFrameBump ir.version ir.cfg).toNat = 4096 := by rw [hbump]; rfl
  rw [h4096'] at hmul_le hhi
  have hmul : (UInt64.ofNat st.vm.frames.size * callFrameBump ir.version ir.cfg).toNat =
      st.vm.frames.size * 4096 := by
    rw [hbump, UInt64.toNat_mul, UInt64.toNat_ofNat', Nat.mod_mul_mod]
    have h4096 : (4096 : UInt64).toNat = 4096 := rfl
    rw [h4096]
    exact Nat.mod_eq_of_lt (by omega)
  have h10 : (st.vm.getReg 10).toNat = (vm0.getReg 10).toNat + st.vm.frames.size * 4096 := by
    rw [hinv.r10, UInt64.toNat_add, hmul]
    exact Nat.mod_eq_of_lt (by omega)
  have h4092 : (st.vm.getReg 10 + 4092).toNat = (st.vm.getReg 10).toNat + 4092 := by
    rw [UInt64.toNat_add]
    have : (4092 : UInt64).toNat = 4092 := rfl
    rw [this]; exact Nat.mod_eq_of_lt (by omega)
  have hsv : (getRegion st.vm.mem .stack).vaddr.toNat = FrameGuest.stackBase.toNat := by
    have := hm.flat_vaddr .stack (by decide)
    simpa [getRegion, FrameGuest.stackBase, flatBase] using congrArg UInt64.toNat this
  exact ⟨hsv, h4092, by rw [hsv, h10]; omega, by rw [hsv, h4092, h10]; omega,
    by show _ ≤ st.vm.mem.stack.data.size; rw [hsv, h4092, h10, hstk_sz]; omega⟩

/-- Under `FrameSafe` + `StackCovers` + `dep + 1 < maxCallDepth`, the callee's `[r10_callee - 4]`
    (= `[r10_caller + 4092]`) result slot lies in the writable guest stack at `[rbp + 4092 + bias]`. -/
theorem nextFrame_winPtr {prof : Profile} {a : X64Abi} {ir : PackedIrProg} {sys : SyscallHandler}
    {HL : HostLayout} {vm0 vmE : VmState} {st : PackedIrState} {s0 : State}
    {bias : Nat} {ret : Nat → Addr → Prop} {thunk : CallKind → Addr → Prop}
    (hbum : ir.version.manualStackFrameBump = false) (hgap : ir.cfg.enableStackFrameGaps = false)
    (hfs : ir.cfg.stackFrameSize = 4096) (hbias : bias ≤ 4096)
    (hFS : FrameSafe ir) (hsysWf : TargetSyscallWf sys)
    (hregs0 : RegsWf vm0) (hfr0 : vm0.frames = #[])
    (hcov : StackCovers ir.version ir.cfg FrameGuest.stackBase.toNat vm0.mem.stack.data.size (vm0.getReg 10))
    (hreach : PackedReach ir sys { vm := vm0 } st)
    (hstk_sz : st.vm.mem.stack.data.size = vm0.mem.stack.data.size)
    (hstk_wr : st.vm.mem.stack.writable = true)
    (hdep : st.vm.frames.size + 1 < ir.cfg.maxCallDepth)
    (hm : GuestMapped ir.version prof.feat (oracleEnv a) HL st.vm.mem s0)
    (hL : LayoutOf a HL)
    (htop : s0.cpu.gpr.get rbp = x64HostFrameTop (a.site vmE bias ret thunk).arena bias (st.vm.getReg 10)) :
    WinPtr HL st.vm.mem (st.vm.getReg 10 + 4092).toNat 4 true
      (s0.cpu.gpr.get rbp + (Int32.ofNat (4092 + bias)).toBitVec.signExtend 64) := by
  obtain ⟨hsv, h4092, hr10_ge, hbase_le, hlen_le⟩ :=
    nextFrame_bounds hbum hgap hfs hFS hsysWf hregs0 hfr0 hcov hreach hstk_sz hdep hm
  have hptr : s0.cpu.gpr.get rbp + (Int32.ofNat (4092 + bias)).toBitVec.signExtend 64 =
      Addr.add (HL.base (.flat .stack)) ((st.vm.getReg 10 + 4092).toNat - (getRegion st.vm.mem .stack).vaddr.toNat) := by
    rw [htop, ofNat_of_sext32_nat _ (by omega)]
    unfold x64HostFrameTop X64Abi.site X64Abi.arena HostLayout.base Addr.add
    dsimp only
    rw [hL.2.1]
    have hsb : FrameGuest.stackBase.toNat = (0x200000000#64).toNat := rfl
    have hdiff : ((st.vm.getReg 10 + 4092).toNat - (getRegion st.vm.mem .stack).vaddr.toNat) =
        ((st.vm.getReg 10).toNat - (0x200000000#64).toNat) + 4092 := by
      rw [hsv, hsb, h4092]; omega
    have hsub10 : (st.vm.getReg 10).toBitVec - 0x200000000#64 =
        BitVec.ofNat 64 ((st.vm.getReg 10).toNat - (0x200000000#64).toNat) := by
      apply BitVec.eq_of_toNat_eq
      have hge : (0x200000000#64).toNat ≤ (st.vm.getReg 10).toBitVec.toNat := by
        show (0x200000000#64).toNat ≤ (st.vm.getReg 10).toNat; omega
      have hlt : (st.vm.getReg 10).toNat - (0x200000000#64).toNat < 2 ^ 64 := by
        have := (st.vm.getReg 10).toBitVec.isLt
        show (st.vm.getReg 10).toBitVec.toNat - _ < _; omega
      rw [BitVec.toNat_sub_of_le hge, BitVec.toNat_ofNat (x := (st.vm.getReg 10).toNat - (0x200000000#64).toNat), Nat.mod_eq_of_lt hlt]
      rfl
    have h4b : BitVec.ofNat 64 (4092 + bias) = BitVec.ofNat 64 bias + BitVec.ofNat 64 4092 := by
      rw [← BitVec.ofNat_add, Nat.add_comm]
    have h4s : BitVec.ofNat 64 (((st.vm.getReg 10).toNat - (0x200000000#64).toNat) + 4092) =
        BitVec.ofNat 64 ((st.vm.getReg 10).toNat - (0x200000000#64).toNat) + BitVec.ofNat 64 4092 :=
      BitVec.ofNat_add _ _
    have hid : ∀ (x y z w : BitVec 64), x + y - z + (z + w) = x + (y + w) := fun x y z w => by
      rw [← BitVec.add_assoc (x + y - z), BitVec.sub_add_cancel, BitVec.add_assoc]
    rw [hdiff, hsub10, h4b, h4s]
    exact hid _ _ _ _
  exact .flat .stack hbase_le hlen_le (fun _ => hstk_wr) hptr

/-! ## 2. Call-Site Entry (`callSiteItems pc32 0 stub`) -/

section Sim

variable {arch : X64Arch} {a : X64Abi} {img : ByteArray} {ver : Version} {cfg : AgaveConfig}
  {vmE : VmState} {bias : Nat} {ret : Nat → Addr → Prop} {thunk : CallKind → Addr → Prop}
  {ir : PackedIrProg} {st : PackedIrState} {off : UInt32 → Nat} {sys : SyscallHandler}

/-- Combined write zone for a memory-wrapper routine refusal + direct prologue:
    native stack `[0 .. p)` plus the context guess table `[ctx + 0x118 .. ctx + 0x918)`. -/
private def RefW (a : X64Abi) (p : Nat) (x : Addr) : Prop :=
  (a.stackBase.toNat ≤ x.toNat ∧ x.toNat < a.stackBase.toNat + p) ∨
  (a.ctx.toNat + 0x118 ≤ x.toNat ∧ x.toNat < a.ctx.toNat + 0x918)

private theorem zone_sub_refW {lo hi p : Nat} (h : hi ≤ p) {x : Addr} (hx : Zone a lo hi false x) :
    RefW a p x := by
  rcases hx with ⟨h1, h2⟩ | ⟨h1, _⟩
  · exact .inl ⟨by omega, by omega⟩
  · cases h1

private theorem fastW_sub_refW {hp p : Nat} (h : hp ≤ p) {x : Addr} (hx : FastW (oracleEnv a) hp x) :
    RefW a p x := by
  unfold FastW StackBelow oracleEnv X64Abi.stackSpan at hx
  dsimp only at hx
  rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact .inl ⟨h1, by omega⟩
  · exact .inr ⟨h1, h2⟩

private theorem refW_not_mapped (hwf : AbiWf a) {HL : HostLayout} {m : GuestMem} {s : State}
    {p : Nat} (hp : p ≤ a.stackDepth + 8) (henv : EnvOk arch.profile.feat (oracleEnv a) s)
    (hgm : GuestMapped ver arch.profile.feat (oracleEnv a) HL m s) {x : Addr}
    (hx : MappedBytes (oracleEnv a) HL m x) : ¬ RefW a p x := by
  obtain ⟨-, -, h3⟩ := mappedBytes_not_scratch hgm henv hx
  have h3' : ¬ (a.stackBase.toNat ≤ x.toNat ∧ x.toNat < a.stackBase.toNat + (a.stackDepth + 8)) := h3
  rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
  · omega
  · rcases hx with ⟨sp, hown, hx1, hx2⟩ | ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩
    · have hd := (hgm.owned_sep sp hown).1
      unfold HostSpan.disjoint at hd
      dsimp only [oracleEnv, X64HostOracle.HostEnv.ctxSpan] at hd
      omega
    · dsimp only [oracleEnv] at hx1 hx2; omega
    · dsimp only [oracleEnv] at hx1 hx2; omega

private theorem refW_not_code (hwf : AbiWf a) {p : Nat} (hp : p ≤ a.stackDepth + 8)
    {i : Nat} (hi : i < a.codeLen) : ¬ RefW a p (a.codeBase.add i) := by
  have hcn : (a.codeBase.add i).toNat = a.codeBase.toNat + i :=
    span_add_toNat (sp := a.codeSpan) hwf.codeCanon (Nat.le_of_lt hi)
  have hsc := hwf.stack_code
  have hcc := hwf.ctx_code
  unfold HostSpan.disjoint at hsc hcc
  dsimp only [X64Abi.stackSpan, X64Abi.codeSpan, X64Abi.ctxSpan] at hsc hcc
  rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> (rw [hcn] at h1 h2; omega)

private theorem refW_load_stack (hwf : AbiWf a) {p o : Nat} {s0 s : State}
    (hw : Wrote (RefW a p) s0 s) (h1 : p ≤ o) (h2 : o + 8 ≤ a.stackDepth + 8) :
    load64 s.proc.mm.mem (a.stackBase.add o) = load64 s0.proc.mm.mem (a.stackBase.add o) := by
  have hst := hwf.stack_lt; have hct := hwf.ctx_lt; have hcs := hwf.ctx_stack_nat
  refine hw.load64 fun i hi hx => ?_
  have e : ((a.stackBase.add o).add i).toNat = a.stackBase.toNat + (o + i) := by
    rw [addr_add_add, addr_add_toNat _ _ (by omega)]
  rcases hx with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> (rw [e] at a1 a2; omega)

private theorem refW_load_ctx (hwf : AbiWf a) {p o : Nat} {s0 s : State}
    (hp : p ≤ a.stackDepth + 8) (hw : Wrote (RefW a p) s0 s) (h2 : o + 8 ≤ 0x118) :
    load64 s.proc.mm.mem (a.ctx.add o) = load64 s0.proc.mm.mem (a.ctx.add o) := by
  have hst := hwf.stack_lt; have hct := hwf.ctx_lt; have hcs := hwf.ctx_stack_nat
  refine hw.load64 fun i hi hx => ?_
  have e : ((a.ctx.add o).add i).toNat = a.ctx.toNat + (o + i) := by
    rw [addr_add_add, addr_add_toNat _ _ (by omega)]
  rcases hx with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> (rw [e] at a1 a2; omega)

private theorem live_of_refW {k0 n0 k n p : Nat} {st0 st1 : PackedIrState} {s0 s1 : State}
    (hwf : AbiWf a) (hroom : StackRoom a cfg) (himg : img.size ≤ a.codeLen)
    (h0 : Live arch.profile a img ver cfg vmE bias ret thunk k0 st0 n0 s0)
    (hB : Between arch.profile a img ver cfg st0.vm bias ret thunk k st1 n s1)
    (hm : st1.vm.mem = st0.vm.mem) (hp : p ≤ a.stackDepth + 8) (hw : Wrote (RefW a p) s0 s1) :
    Live arch.profile a img ver cfg vmE bias ret thunk k st1 n s1 := by
  obtain ⟨hb0, ha0, HL, hI⟩ := h0
  have hL := (between_of_memInv hwf hI hb0 ha0).1
  have henv := hI.env_ok
  have hgm : GuestMapped ver arch.profile.feat (oracleEnv a) HL st1.vm.mem s1 := by
    rw [hm]
    exact hI.mapped.frame henv hw.pkru hw.frame.check fun x hx =>
      hw.frame.read x (refW_not_mapped hwf hp henv hI.mapped hx)
  have htr : TrampOk arch.profile.feat (oracleEnv a) s1.proc.mm.mem :=
    TrampOk.of_eq (refW_load_ctx hwf hp hw (by decide)) hI.tramp
  have h1 := memInv_of_between hwf hroom himg hB hL hgm
    (hI.serv.frame hw.pkru hw.frame.check (fun _ => by rw [hm]) (by rw [hm]) (fun _ _ => by rw [hm])) htr
  rw [site_eq hI.inv.gmem rfl] at h1
  exact ⟨hB.rel.1, ⟨hB.rip, hB.loaded⟩, HL, h1⟩

private theorem hostEnv_of_refW {s0 s : State} {p : Nat}
    (hwf : AbiWf a) (himg : img.size ≤ a.codeLen) (hp : p ≤ a.stackDepth + 8)
    (he : HostEnv arch.profile a img s0) (hw : Wrote (RefW a p) s0 s)
    (htf : s.cpu.rflags.tf = false) (hac : s.cpu.rflags.ac = false) (hss : s.thread.shstk = none) :
    HostEnv arch.profile a img s :=
  { imgFits := himg
    loaded := fun i hi => by
      obtain ⟨c1, c2, c3⟩ := he.loaded i hi
      exact ⟨c1, by rw [hw.pkru, hw.frame.check]; exact c2,
        by rw [hw.frame.read _ (refW_not_code hwf hp (Nat.lt_of_lt_of_le hi himg))]; exact c3⟩
    noAlias := hw.frame.noalias
    ctxR := hw.perm he.ctxR, ctxW := hw.perm he.ctxW
    stackR := hw.perm he.stackR, stackW := hw.perm he.stackW
    tf := htf, ac := hac, shstk := hss }

private theorem saved_of_refW {s0 s : State} {p : Nat} (hwf : AbiWf a)
    (hp : p + 264 ≤ a.stackDepth) (hw : Wrote (RefW a p) s0 s) (hs : SavedFrame a s0.proc.mm.mem) :
    SavedFrame a s.proc.mm.mem := by
  have hD := hwf.stackRoom
  have w : ∀ o, p ≤ o → o + 8 ≤ a.stackDepth + 8 → _ := fun o h1 h2 => refW_load_stack hwf hw h1 h2
  exact ⟨(w _ (by omega) (by omega)).trans hs.r15, (w _ (by omega) (by omega)).trans hs.r14,
    (w _ (by omega) (by omega)).trans hs.r13, (w _ (by omega) (by omega)).trans hs.r12,
    (w _ (by omega) (by omega)).trans hs.rbp, (w _ (by omega) (by omega)).trans hs.rbx,
    (w _ (by omega) (by omega)).trans hs.ret⟩

private theorem tables_of_refW {s0 s : State} {p : Nat} (hwf : AbiWf a)
    (hp : p + 264 ≤ a.stackDepth) (hw : Wrote (RefW a p) s0 s) (ht : WinTables a ver cfg s0.proc.mm.mem) :
    WinTables a ver cfg s.proc.mm.mem := by
  have hD := hwf.stackRoom
  refine ht.congr (fun o h1 h2 => ?_) (fun k hk => ?_)
  · rw [show a.frameBase.add o = a.stackBase.add (a.stackDepth - 264 + o) from addr_add_add _ _ _]
    exact refW_load_stack hwf hw (by omega) (by omega)
  · unfold RegionWord at hk
    exact refW_load_ctx hwf (by omega) hw (by omega)

/-! ## 3. Refused Path (`MemOutcome.refused` -> `proItems`) -/

/-- When the routine refuses and jumps to `off pro` while `dep + 1 ≥ maxCallDepth`, `proItems`
    branches to `depthFaultItems` and returns `.callDepthExceeded` with the exact caller `pc32`. -/
private theorem refused_depth_halt {kS kR q : Nat} {s0 sT sP : State}
    {pc32 pro fault epi : UInt32} {step : Int32} {bE : CodeBuf}
    (hwf : AbiWf a) (hroom : StackRoom a cfg) (himg : img.size ≤ a.codeLen)
    (hmax : cfg.maxCallDepth < 2 ^ 31) (hpc : st.vm.pc = pc32.toNat)
    (hB : Between arch.profile a img ver cfg vmE bias ret thunk kS st 1 s0)
    (hdep : st.vm.frames.size + 1 ≥ cfg.maxCallDepth)
    (hsp : s0.cpu.gpr.get rsp = a.stackBase.add (q + 112)) (hq : q + 112 + 264 ≤ a.stackDepth)
    (hwT : Wrote (Zone a q (q + 112) false) s0 sT)
    (hgT : sT.cpu.gpr = (s0.cpu.gpr.set rcx (pc32.toBitVec.setWidth 64)).set rsp (a.stackBase.add (q + 104)))
    (hHT : Held a sT.proc.mm.mem (.w64 (.stk (q + 104)) (a.codeBase.add kR) ::
      callerHeader (q + 112) a.ctx (BitVec.ofNat 64 st.vm.frames.size) (st.vm.getReg 10).toBitVec a.frameBase))
    (hpro : ItemsAt img off (off pro) (proItems
      (Int32.ofInt ((cfg.maxCallDepth - 1 : Nat) : Int)) step fault))
    (hpad : ItemsAt img off (off fault) (depthFaultItems epi))
    (hfault : off fault < img.size) (hepi : off epi < img.size)
    (hemE : EmittedAt bE (emitX64EpilogueCommon bE) img (off epi))
    {gP : Gprs} {memP : ZellicX86.Memory} {vecP : VecRegs} {cfP zfP : Bool}
    (isP : Is sT.cpu.pkru sT.cpu.rflags.df sP ⟨Addr.add (oracleEnv a).code.base (off pro), gP, memP, vecP, cfP, zfP⟩)
    (frP : MemFrame (FastW (oracleEnv a) (q + 104)) sT.proc.mm.mem memP)
    (kgP : Keep [rax, rcx, rdx] sT.cpu.gpr gP)
    (hrcx : gP.get rcx = sT.cpu.gpr.get rcx) :
    ExecReach arch.profile sP (HaltRel a .callDepthExceeded { st.vm with cu := st.vm.cu - 1 }) := by
  have hst := hwf.stack_lt; have hct := hwf.ctx_lt; have hcs := hwf.ctx_stack_nat; have hD := hwf.stackRoom
  have hroom' := hroom; unfold StackRoom at hroom'
  have hm : 112 * st.vm.frames.size ≤ 112 * cfg.maxCallDepth := Nat.mul_le_mul_left _ hB.depth
  have hw0P : Wrote (RefW a (q + 112)) s0 sP :=
    (hwT.mono fun _ => zone_sub_refW (Nat.le_refl _)).trans
      ⟨isP.pkru, by rw [isP.mem]; exact frP.mono fun _ => fastW_sub_refW (by omega)⟩
  have heP : HostEnv arch.profile a img sP := hostEnv_of_refW hwf himg (by omega) (hB.env himg) hw0P isP.tf isP.ac isP.shstk
  have zP : RunIn arch.profile a img (q + 112) sP := ⟨hwf, heP, by omega⟩
  have hH0 : Held a s0.proc.mm.mem (callerHeader (q + 112) a.ctx (BitVec.ofNat 64 st.vm.frames.size)
      (st.vm.getReg 10).toBitVec a.frameBase) := by
    obtain ⟨p', hsp', -, -, hH'⟩ := hB.sp hwf hroom
    have : p' = q + 112 := by
      have e := congrArg BitVec.toNat (hsp'.symm.trans hsp)
      by_cases hb : p' < 2 ^ 47
      · rw [addr_add_toNat _ _ (by omega), addr_add_toNat _ _ (by omega)] at e; omega
      · have := (hH' (.w64 (.stk (p' + 8)) _) (by unfold callerHeader; kmem)).1
        have h' : p' + 8 + 8 ≤ a.stackDepth + 8 := this; omega
    subst this; exact hH'
  have hHP : Held a sP.proc.mm.mem (callerHeader (q + 112) a.ctx (BitVec.ofNat 64 st.vm.frames.size)
      (st.vm.getReg 10).toBitVec a.frameBase) := by
    intro f hf
    obtain ⟨m1, m2⟩ := hH0 f hf
    refine ⟨m1, ?_⟩
    unfold callerHeader at hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;>
      exact (refW_load_stack hwf hw0P (by omega) (by omega)).trans m2
  have hspP : sP.cpu.gpr.get rsp = a.stackBase.add (q + 104) := by
    rw [isP.gpr, kgP rsp (by decide), hgT, gprs_get_set_self]
  have hregP : ∀ i : Fin 10, sP.cpu.gpr.get (hostReg i) = (st.vm.getReg i.val.toUInt8).toBitVec := fun i => by
    rw [isP.gpr, kgP (hostReg i) (by revert i; decide), hgT,
      gprs_get_set_ne _ (by revert i; decide), gprs_get_set_ne _ (by revert i; decide)]
    exact hB.rel.1.1.2.2 i
  have hcuP : sP.cpu.gpr.get r15 = ({ st.vm with cu := st.vm.cu - 1 } : VmState).cu.toBitVec - BitVec.ofNat 64 0 := by
    rw [isP.gpr, kgP r15 (by decide), hgT, gprs_get_set_ne _ (by decide), gprs_get_set_ne _ (by decide)]
    exact hB.rel.1.2.trans (cu_refund_step st.vm.cu 0)
  have hrcxP : sP.cpu.gpr.rcx = pc32.toBitVec.setWidth 64 := by
    show sP.cpu.gpr.get rcx = _; rw [isP.gpr, hrcx, hgT, gprs_get_set_ne _ (by decide), gprs_get_set_self]
  have h0 := CS.start (lo := q) (c := false) zP isP.rip hHP
  obtain ⟨hhead, -⟩ := itemsAt_append.mp hpro
  simp only [thunkGuard, ItemsAt] at hhead
  obtain ⟨t1, t2, t3, -⟩ := hhead
  simp only [depthFaultItems, ItemsAt] at hpad
  obtain ⟨d1, d2, d3, -⟩ := hpad
  krun h0.load zP rax rsp 48 (.stk (q + 152)) _ (by rw [show q + 152 = q + 112 + 40 by omega]; unfold callerHeader; kmem)
    (by rw [hspP]; change a.stackBase.add (q + 104) + (48 : Int32).toBitVec.signExtend 64 = a.stackBase.add (q + 152);
        rw [show (48 : Int32).toBitVec.signExtend 64 = BitVec.ofNat 64 48 by decide +kernel]; exact addr_add_add a.stackBase (q + 104) 48) t1 => s1 h1
  kruns ExecReach.of_steps (h1.cmpJae_t zP rax _ (off fault) hfault t2 t3 (by
    rw [maxDepth_sext _ hmax]
    show _ ≤ (BitVec.ofNat 64 st.vm.frames.size).toNat
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)) => s2 h2
  krun h2.addri zP rsp 8 d1 => s3 h3
  krun h3.mov32ri zP rax _ d2 => s4 h4
  krun h4.jmp zP (off epi) hepi d3 => s5 h5
  -- Build `EpilogueEntry` directly from `h5`:
  have hw5 := h5.wrote
  have h5_stk : ∀ o, q + 112 ≤ o → o + 8 ≤ a.stackDepth + 8 →
      load64 s5.proc.mm.mem (a.stackBase.add o) = load64 sP.proc.mm.mem (a.stackBase.add o) :=
    fun o h1 h2 => zone_stack (o := o) hwf hw5 h1 h2
  have hsP := saved_of_refW hwf hq hw0P hB.saved
  let g5 : Gprs := { sP.cpu.gpr with
    rax := ExitCode.callDepthExceeded.toUInt32.toBitVec.setWidth 64,
    rsp := sP.cpu.gpr.rsp + (8 : Int32).toBitVec.signExtend 64 }
  have hEE : EpilogueEntry arch.profile a img .callDepthExceeded { st.vm with cu := st.vm.cu - 1 } (q + 112) s5 :=
    { env := h5.env zP
      regs := fun i => by
        rw [h5.gpr]
        have hreg_eq : g5.get (hostReg i) = sP.cpu.gpr.get (hostReg i) := by
          match i with
          | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ | ⟨7, _⟩ | ⟨8, _⟩ | ⟨9, _⟩ => rfl
        exact hreg_eq.trans (hregP i)
      cu := by rw [h5.gpr]; show sP.cpu.gpr.get r15 = _; rw [hcuP]; simp
      exit := by rw [h5.gpr]; exact ⟨fun _ => rfl, fun he => by cases he⟩
      haltPc := by
        rw [h5.gpr]; show sP.cpu.gpr.rcx = BitVec.ofNat 64 st.vm.pc
        rw [hrcxP, hpc]
        apply BitVec.eq_of_toNat_eq
        have : pc32.toBitVec.toNat < 2 ^ 32 := pc32.toBitVec.isLt
        rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; rfl
      sp := by
        rw [h5.gpr]; show sP.cpu.gpr.get rsp + (8 : Int32).toBitVec.signExtend 64 = a.stackBase.add (q + 112)
        have e8 : (8 : Int32).toBitVec.signExtend 64 = BitVec.ofNat 64 8 := by decide +kernel
        rw [hspP, e8]; exact addr_add_add a.stackBase (q + 104) 8
      spFits := by omega
      slotCtx := (h5_stk _ (by omega) (by omega)).trans (hHP (.w64 (.stk (q + 112 + 8)) _) (by unfold callerHeader; kmem)).2
      slotR10 := (h5_stk _ (by omega) (by omega)).trans (hHP (.w64 (.stk (q + 112 + 32)) _) (by unfold callerHeader; kmem)).2
      slotEntry := (h5_stk _ (by omega) (by omega)).trans (hHP (.w64 (.stk (q + 112 + 48)) _) (by unfold callerHeader; kmem)).2
      saved := ⟨(h5_stk _ (by omega) (by omega)).trans hsP.r15, (h5_stk _ (by omega) (by omega)).trans hsP.r14,
        (h5_stk _ (by omega) (by omega)).trans hsP.r13, (h5_stk _ (by omega) (by omega)).trans hsP.r12,
        (h5_stk _ (by omega) (by omega)).trans hsP.rbp, (h5_stk _ (by omega) (by omega)).trans hsP.rbx,
        (h5_stk _ (by omega) (by omega)).trans hsP.ret⟩ }
  exact ExecReach.of_steps (epilogue_haltRel arch.profile a img bE (off epi) _ _ (q + 112) s5 hwf hemE h5.rip hEE)

set_option maxHeartbeats 600000 in
/-- When the routine refuses and jumps to `off pro` while `dep + 1 < maxCallDepth`, `proItems`
    builds the callee frame and lands in `Live` at the callee's first slot. -/
private theorem refused_call_live {kS kR q : Nat} {s0 sT sP : State} {t pc32 pro fault : UInt32}
    (hwf : AbiWf a) (hroom : StackRoom a cfg) (himg : img.size ≤ a.codeLen)
    (hcfg : ir.cfg = cfg) (hver : ir.version = ver)
    (hmax : cfg.maxCallDepth < 2 ^ 31)
    (hfs : (if cfg.enableStackFrameGaps then 2 * cfg.stackFrameSize else cfg.stackFrameSize) < 2 ^ 31)
    (hL : Live arch.profile a img ver cfg vmE bias ret thunk kS st 1 s0)
    (hdep : ¬ st.vm.frames.size + 1 ≥ cfg.maxCallDepth)
    (hsp : s0.cpu.gpr.get rsp = a.stackBase.add (q + 112)) (hq : q + 112 + 264 ≤ a.stackDepth)
    (hwT : Wrote (Zone a q (q + 112) false) s0 sT) (hdfT : sT.cpu.rflags.df = s0.cpu.rflags.df)
    (hgT : sT.cpu.gpr = (s0.cpu.gpr.set rcx (pc32.toBitVec.setWidth 64)).set rsp (a.stackBase.add (q + 104)))
    (hHT : Held a sT.proc.mm.mem (.w64 (.stk (q + 104)) (a.codeBase.add kR) ::
      callerHeader (q + 112) a.ctx (BitVec.ofNat 64 st.vm.frames.size) (st.vm.getReg 10).toBitVec a.frameBase))
    (hpro : ItemsAt img off (off pro) (proItems
      (Int32.ofInt ((cfg.maxCallDepth - 1 : Nat) : Int)) (x64CallFrameStep ver cfg) fault))
    (hfault : off fault < img.size)
    (hret : ret (st.vm.pc + 1) (a.codeBase.add kR))
    (hth : thunk .direct (a.codeBase.add kR))
    {gP : Gprs} {memP : ZellicX86.Memory} {vecP : VecRegs} {cfP zfP : Bool}
    (isP : Is sT.cpu.pkru sT.cpu.rflags.df sP ⟨Addr.add (oracleEnv a).code.base (off pro), gP, memP, vecP, cfP, zfP⟩)
    (frP : MemFrame (FastW (oracleEnv a) (q + 104)) sT.proc.mm.mem memP)
    (kgP : Keep [rax, rcx, rdx] sT.cpu.gpr gP) :
    ExecReach arch.profile sP
      (Live arch.profile a img ver cfg vmE bias ret thunk
        (off pro + itemsLen (proItems (Int32.ofInt ((cfg.maxCallDepth - 1 : Nat) : Int))
          (x64CallFrameStep ver cfg) fault))
        { vm := calledVm ir st t.toNat } 0) := by
  have hB := hL.between hwf
  have hpl := hL.placed hwf
  have hst := hwf.stack_lt; have hct := hwf.ctx_lt; have hcs := hwf.ctx_stack_nat; have hD := hwf.stackRoom
  have hroom' := hroom; unfold StackRoom at hroom'
  have hm : 112 * (st.vm.frames.size + 1) ≤ 112 * cfg.maxCallDepth := Nat.mul_le_mul_left _ (by omega)
  have hw0P : Wrote (RefW a (q + 112)) s0 sP :=
    (hwT.mono fun _ => zone_sub_refW (Nat.le_refl _)).trans
      ⟨isP.pkru, by rw [isP.mem]; exact frP.mono fun _ => fastW_sub_refW (by omega)⟩
  have heP : HostEnv arch.profile a img sP := hostEnv_of_refW hwf himg (by omega) (hB.env himg) hw0P isP.tf isP.ac isP.shstk
  have zP : RunIn arch.profile a img (q + 112) sP := ⟨hwf, heP, by omega⟩
  have hHP : Held a sP.proc.mm.mem (.w64 (.stk (q + 104)) (a.codeBase.add kR) ::
      callerHeader (q + 112) a.ctx (BitVec.ofNat 64 st.vm.frames.size) (st.vm.getReg 10).toBitVec a.frameBase) := by
    intro f hf
    obtain ⟨m1, m2⟩ := hHT f hf
    refine ⟨m1, ?_⟩
    have stk : ∀ o, q + 104 ≤ o → o + 8 ≤ a.stackDepth + 8 →
        load64 sP.proc.mm.mem (a.stackBase.add o) = load64 sT.proc.mm.mem (a.stackBase.add o) := fun o h1 h2 => by
      rw [isP.mem]
      refine frP.rd64 fun i hi hx => ?_
      have e : ((a.stackBase.add o).add i).toNat = a.stackBase.toNat + (o + i) := by
        rw [addr_add_add, addr_add_toNat _ _ (by omega)]
      unfold FastW StackBelow oracleEnv X64Abi.stackSpan at hx
      dsimp only at hx
      rcases hx with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> (rw [e] at a1 a2; omega)
    unfold callerHeader at hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl <;> exact (stk _ (by omega) (by omega)).trans m2
  have hkeep0P : ∀ r : X64Reg, r ∉ [rax, rcx, rdx, rsp] → sP.cpu.gpr.get r = s0.cpu.gpr.get r := fun r hr => by
    rw [isP.gpr, kgP r (fun hm => hr (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hm ⊢; rcases hm with rfl | rfl | rfl <;> simp)),
      hgT, gprs_get_set_ne _ (fun e => hr (by rw [e]; simp)), gprs_get_set_ne _ (fun e => hr (by rw [e]; simp))]
  have hspP : sP.cpu.gpr.get rsp = a.stackBase.add (q + 104) := by
    rw [isP.gpr, kgP rsp (by decide), hgT, gprs_get_set_self]
  -- Step `proItems` from `sP` (identical to `callDirect_run` from `h3` on):
  let maxD := Int32.ofInt ((cfg.maxCallDepth - 1 : Nat) : Int)
  let step := x64CallFrameStep ver cfg
  let depth := BitVec.ofNat 64 st.vm.frames.size
  let r10v := (st.vm.getReg 10).toBitVec
  have hhd : depth.toNat < (maxD.toBitVec.signExtend 64).toNat := by
    rw [maxDepth_sext _ hmax]
    show (BitVec.ofNat 64 st.vm.frames.size).toNat < _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  unfold callerHeader at hHP
  have h3 := CS.start (lo := q) (c := false) zP isP.rip hHP
  obtain ⟨hguard, htail⟩ := itemsAt_append.mp hpro
  obtain ⟨hpush, htail⟩ := itemsAt_append.mp htail
  obtain ⟨hhead, htail⟩ := itemsAt_append.mp htail
  obtain ⟨hstep1, d17, hstep2⟩ := itemsAt_append.mp htail
  simp only [thunkGuard, ItemsAt] at hguard
  obtain ⟨t1, t2, t3, -⟩ := hguard
  simp only [proHead, ItemsAt] at hhead
  obtain ⟨t9, t10, t11, t12, t13, t14, t15, t16, -⟩ := hhead
  krun h3.load zP rax rsp 48 (.stk (q + 152)) depth (by rw [show q + 152 = q + 112 + 40 by omega]; kmem)
    (by rw [hspP]; change a.stackBase.add (q + 104) + (48 : Int32).toBitVec.signExtend 64 = a.stackBase.add (q + 152);
        rw [show (48 : Int32).toBitVec.signExtend 64 = BitVec.ofNat 64 48 by decide +kernel]; exact addr_add_add a.stackBase (q + 104) 48) t1 => s4 h4
  kruns ExecReach.of_steps (h4.cmpJae_f zP rax maxD (off fault) hfault t2 t3 hhd) => s5 h5
  replace h5 := h5.cast (k' := off pro + itemsLen (thunkGuard maxD fault)) (by unfold thunkGuard; klen) rfl (fun _ hf => hf)
  unfold pushItems at hpush
  kruns pushes_run zP s0.cpu.gpr.get [r11, r12, r13, r14, rbp] (q + 104) _ _ _ _ h5 (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl
      · exact ⟨by decide, hkeep0P r11 (by decide)⟩
      · exact ⟨by decide, hkeep0P r12 (by decide)⟩
      · exact ⟨by decide, hkeep0P r13 (by decide)⟩
      · exact ⟨by decide, hkeep0P r14 (by decide)⟩
      · exact ⟨by decide, hkeep0P rbp (by decide)⟩)
    hspP (by simp only [List.length_cons, List.length_nil]; omega)
    (by omega) (fun x hx => by kclear) hpush => s8 h8
  have hP : ∀ x, x + 8 ≤ q + 64 → Clear 8 (.stk x) (savedFacts s0.cpu.gpr.get (q + 104) [r11, r12, r13, r14, rbp]) := fun x hx =>
    savedFacts_clear _ _ _ (by simp only [List.length_cons, List.length_nil]; omega)
  generalize hPe : savedFacts s0.cpu.gpr.get (q + 104) [r11, r12, r13, r14, rbp] = P at h8 hP
  replace h8 := h8.cast rfl rfl (F' := .w64 (.stk (q + 104)) (a.codeBase.add kR) ::
      .w64 (.stk (q + 120)) a.ctx :: .w64 (.stk (q + 144)) r10v :: .w64 (.stk (q + 152)) depth :: .w64 (.stk (q + 160)) a.frameBase :: P) (by
    intro f hf
    simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hf ⊢
    rcases hf with h | h | h | h | h | h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr (.inl h)))
    · exact .inr (.inr (.inr (.inr (.inl h))))
    · exact .inr (.inr (.inr (.inr (.inr h))))
    · exact .inl h)
  krun h8.subri zP rsp (calleeHeaderBytes + 16) t9 => s11 h11
  have e64 : (calleeHeaderBytes + 16 : Int32).toBitVec.signExtend 64 = BitVec.ofNat 64 64 := by decide +kernel
  have esp : a.stackBase.add (q + 104 - 8 * [r11, r12, r13, r14, rbp].length) - (calleeHeaderBytes + 16 : Int32).toBitVec.signExtend 64 =
      a.stackBase.add q := by
    rw [e64, addr_add_sub _ _ _ (by simp only [List.length_cons, List.length_nil]; omega)]
    exact congrArg _ (by simp only [List.length_cons, List.length_nil]; omega)
  rw [esp] at h11
  krun h11.load zP rcx rsp (112 + frameOffCtx) (.stk (q + 120)) a.ctx (by kmem) (eas 120) t10 => s12 h12
  krun h12.store zP rsp frameOffCtx rcx (.stk (q + 8)) (show q + 8 + 8 ≤ _ by omega) ⟨by omega, by omega⟩ (by kclearP hP) (eas 8) t11 => s13 h13
  krun h13.load zP rcx rsp (112 + frameOffEntryRsp) (.stk (q + 160)) a.frameBase (by kmem) (eas 160) t12 => s14 h14
  krun h14.store zP rsp frameOffEntryRsp rcx (.stk (q + 48)) (show q + 48 + 8 ≤ _ by omega) ⟨by omega, by omega⟩ (by kclearP hP) (eas 48) t13 => s15 h15
  krun h15.addri zP rax 1 t14 => s16 h16
  krun h16.store zP rsp frameOffCallDepth rax (.stk (q + 40)) (show q + 40 + 8 ≤ _ by omega) ⟨by omega, by omega⟩ (by kclearP hP) (eas 40) t15 => s17 h17
  krun h17.load zP rcx rsp (112 + frameOffGuestR10) (.stk (q + 144)) r10v (by kmem) (eas 144) t16 => s18 h18
  replace h18 := h18.cast (k' := off pro + itemsLen (thunkGuard maxD fault) + itemsLen pushItems + itemsLen proHead)
    (by unfold proHead pushItems; klen) rfl (fun _ hf => hf)
  kruns h18.optAdd zP _ rcx step (optStep_zero step) hstep1 => s19 h19
  krun h19.store zP rsp frameOffGuestR10 rcx (.stk (q + 32)) (show q + 32 + 8 ≤ _ by omega) ⟨by omega, by omega⟩ (by kclearP hP) (eas 32) d17 => s20 h20
  kruns h20.optAdd zP _ rbp step (optStep_zero step) hstep2 => s21 h21
  -- Construct `Between` and `Live` at `s21`:
  have hw0F : Wrote (RefW a (q + 112)) s0 s21 :=
    hw0P.trans (h21.wrote.mono fun _ => zone_sub_refW (Nat.le_refl _))
  have hstep_eq := callStep_sext ver cfg hfs
  have he21 : HostEnv arch.profile a img s21 := h21.env zP
  have hdf21 : s21.cpu.rflags.df = false :=
    h21.df.trans (isP.df.trans (hdfT.trans hB.df))
  have hcodeR21 : X86SpanPerm arch.profile.feat s21 a.codeSpan .read := hw0F.perm hB.codeR
  have hrip21 : s21.cpu.rip = a.codeBase.add (off pro + itemsLen (proItems maxD step fault)) :=
    h21.rip.trans (congrArg a.codeBase.add (by unfold proItems; klen))
  have hsaved21 : SavedFrame a s21.proc.mm.mem := saved_of_refW hwf hq hw0F hB.saved
  have htab21 : WinTables a ver cfg s21.proc.mm.mem := tables_of_refW hwf hq hw0F hB.tables
  have w : ∀ d v, Fact.w64 (.stk (q + d)) v ∈ _ → load64 s21.proc.mm.mem ((a.stackBase.add q).add d) = v := fun d v hm => by
    rw [addr_add_add]; exact (h21.held _ hm).2
  have hi : X64HostInv arch.profile.feat (a.site st.vm bias ret thunk) st.vm.mem st.vm.frames (st.vm.getReg 10) s0 := hB.rel.2
  have hhead : X64Header s21.proc.mm.mem (a.stackBase.add q) a.ctx (st.vm.getReg 10 + callFrameBump ir.version ir.cfg)
      (st.vm.frames.size + 1) a.frameBase := by
    rw [hcfg, hver]
    refine ⟨w 8 _ (by kmem), ?_, ?_, w 48 _ (by kmem)⟩
    · have := w 32 _ (by kmem); rw [hstep_eq] at this; exact this.trans UInt64.toBitVec_add.symm
    · have := w 40 _ (by kmem)
      have e1 : (1 : Int32).toBitVec.signExtend 64 = 1#64 := by decide +kernel
      rw [e1] at this; exact this.trans (ofNat_succ64 _)
  have hPmem : ∀ f ∈ P, Fact.Holds a s21.proc.mm.mem f := fun f hf =>
    (h21.held f (by simp only [List.mem_cons]; exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr hf)))))))))).2
  have hPget : ∀ i r, ([r11, r12, r13, r14, rbp] : List X64Reg)[i]? = some r →
      load64 s21.proc.mm.mem ((a.stackBase.add q).add (104 - 8 * (i + 1))) = s0.cpu.gpr.get r := fun i r hri => by
    have h1 := (List.getElem?_eq_some_iff.mp hri).1
    have := hPmem _ (hPe ▸ savedFacts_mem s0.cpu.gpr.get [r11, r12, r13, r14, rbp] (q + 104) i r hri)
    rwa [addr_add_add, show q + (104 - 8 * (i + 1)) = q + 104 - 8 * (i + 1) by simp at h1; omega]
  have hq104 : load64 s21.proc.mm.mem ((a.stackBase.add q).add 104) = a.codeBase.add kR := w 104 _ (by kmem)
  have hxs : X64Saved (a.site st.vm bias ret thunk) s21.proc.mm.mem .direct (a.stackBase.add q) (guestFrame st) :=
    .of_all (by rw [hq104]; exact hth)
      ((hPget 4 rbp rfl).trans hi.top)
      ((hPget 3 r14 rfl).trans (hB.rel.1.1.2.2 ⟨9, by decide⟩))
      ((hPget 2 r13 rfl).trans (hB.rel.1.1.2.2 ⟨8, by decide⟩))
      ((hPget 1 r12 rfl).trans (hB.rel.1.1.2.2 ⟨7, by decide⟩))
      ((hPget 0 r11 rfl).trans (hB.rel.1.1.2.2 ⟨6, by decide⟩))
      (fun _ => by show ret (st.vm.pc + 1) (load64 s21.proc.mm.mem ((a.stackBase.add q).add 104)); rw [hq104]; exact hret)
      (fun h => by cases h)
  have hframes : FramesMapped (a.site st.vm bias ret thunk) s21.proc.mm.mem (st.vm.frames.push (guestFrame st))
      (a.stackBase.add q) (st.vm.getReg 10 + callFrameBump ir.version ir.cfg) := by
    have hcall : FramesMapped (a.site st.vm bias ret thunk) s21.proc.mm.mem st.vm.frames
        (a.stackBase.add (q + 112)) (st.vm.getReg 10) := by
      rw [← hsp]
      refine hi.frames.congr (show 112 * st.vm.frames.size ≤ a.frameBase.toNat by rw [X64Abi.frameBase_toNat hwf]; omega)
        (show a.frameBase.toNat + 56 ≤ 2 ^ 64 by rw [X64Abi.frameBase_toNat hwf]; omega) fun x hx1 hx2 => hw0F.frame.read x ?_
      rw [hsp, addr_add_toNat _ _ (by omega)] at hx1
      change x.toNat < a.frameBase.toNat + 56 at hx2
      rw [X64Abi.frameBase_toNat hwf] at hx2
      rintro (⟨a1, a2⟩ | ⟨a1, a2⟩) <;> omega
    have hq_sub : a.stackBase.add (q + 112) - BitVec.ofNat 64 CallKind.direct.bytes = a.stackBase.add q := by
      show a.stackBase.add (q + 112) - BitVec.ofNat 64 112 = _
      rw [addr_add_sub _ _ _ (by omega)]; exact congrArg _ (by omega)
    rw [← hq_sub]
    exact .push .direct hcall (by rwa [hq_sub]) (by rwa [hq_sub])
  -- Guest host parts from `GuestMapped`:
  obtain ⟨hb0, ha0, HL, hI⟩ := hL
  have hHL := (between_of_memInv hwf hI hb0 ha0).1
  have hgm21 : GuestMapped ver arch.profile.feat (oracleEnv a) HL st.vm.mem s21 :=
    hI.mapped.frame hI.env_ok hw0F.pkru hw0F.frame.check fun x hx =>
      hw0F.frame.read x (refW_not_mapped hwf (by omega) hI.env_ok hI.mapped hx)
  obtain ⟨p1, p2, p3⟩ := hostParts_of_mapped hHL he21 hgm21
  have hB21 : Between arch.profile a img ver cfg st.vm bias ret thunk
      (off pro + itemsLen (proItems maxD step fault)) { vm := calledVm ir st t.toNat } 0 s21 := by
    refine ⟨⟨⟨⟨he21.tf, ?_, fun i => ?_⟩, ?_⟩, ?_⟩, hrip21, he21.loaded, hsaved21, htab21, ?_, hdf21, hcodeR21, rfl⟩
    · show 11 ≤ (st.vm.setReg 10 _).regs.size
      simp only [VmState.setReg, Array.set!_eq_setIfInBounds, Array.size_setIfInBounds]; exact hB.rel.1.1.2.1
    · rw [h21.gpr]
      show _ = ((st.vm.setReg 10 _).getReg i.val.toUInt8).toBitVec
      rw [vmState_getReg_setReg_ne st.vm 10 _ _ (by have := i.isLt; intro e; have := congrArg UInt8.toNat e; simp at this; omega)]
      have hge : sP.cpu.gpr.get (hostReg i) = s0.cpu.gpr.get (hostReg i) := hkeep0P _ (by revert i; decide)
      have hge' : ({ sP.cpu.gpr with
          rax := depth + (1 : Int32).toBitVec.signExtend 64,
          rcx := r10v + step.toBitVec.signExtend 64,
          rsp := a.stackBase.add q,
          rbp := sP.cpu.gpr.rbp + step.toBitVec.signExtend 64 } : Gprs).get (hostReg i) = sP.cpu.gpr.get (hostReg i) := by
        match i with | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ | ⟨7, _⟩ | ⟨8, _⟩ | ⟨9, _⟩ => rfl
      exact (hge'.trans hge).trans (hB.rel.1.1.2.2 i)
    · rw [h21.gpr]
      show sP.cpu.gpr.get r15 = (st.vm.cu - 1).toBitVec - BitVec.ofNat 64 0
      rw [hkeep0P r15 (by decide), hB.rel.1.2]; simp
    · show X64HostInv arch.profile.feat (a.site st.vm bias ret thunk) st.vm.mem (st.vm.frames.push (guestFrame st))
        ((st.vm.setReg 10 (st.vm.getReg 10 + callFrameBump ir.version ir.cfg)).getReg 10) s21
      rw [vmState_getReg_setReg_self st.vm 10 _ (by show 10 < _; have := hB.rel.1.1.2.1; omega)]
      refine ⟨?_, ?_, p1, p2, p3, he21.ac, he21.shstk, he21.noAlias⟩
      · rw [h21.gpr]
        show sP.cpu.gpr.get rbp + step.toBitVec.signExtend 64 = _
        rw [hkeep0P rbp (by decide), hstep_eq, show s0.cpu.gpr.get rbp = x64HostFrameTop (a.site st.vm bias ret thunk).arena bias (st.vm.getReg 10) from hi.top]
        unfold x64HostFrameTop; rw [hcfg, hver, UInt64.toBitVec_add]
        have hbv : ∀ (x y z w v : BitVec 64), x + (y - z) - w + v = x + (y + v - z) - w :=
          fun x y z w v => by simp only [BitVec.sub_eq_add_neg]; ac_rfl
        exact hbv _ _ _ _ _
      · rw [h21.gpr]; exact hframes
    · show (st.vm.frames.push _).size ≤ cfg.maxCallDepth
      rw [Array.size_push]; omega
  exact ExecReach.refl (live_of_refW hwf hroom himg ⟨hb0, ha0, HL, hI⟩ hB21 rfl (by omega) hw0F)

/-! ## 4. Answered Path (`answered_live` + `copied` / `filled` / `compared`) -/

/-- Shared reconstruction of `Live` at `kR` after an answered memory-wrapper routine writes
    `InBuf D nD` (and `FastW` / `Zone`) and updates registers/CU/memory to `vm'`. -/
private theorem answered_live {kS kR q nD : Nat} {s0 sC s' : State} {HL : HostLayout}
    {D : Addr} {va : Nat} {vm' : VmState}
    (hwf : AbiWf a) (hroom : StackRoom a cfg) (himg : img.size ≤ a.codeLen)
    (hb0 : X64Boundary s0 st 1) (ha0 : X64At arch.profile.feat a.codeBase img kS s0)
    (hI0 : MemInv ver cfg arch.profile.feat (oracleEnv a) HL (a.site vmE bias ret thunk) (entryTop a) st s0)
    (hsp : s0.cpu.gpr.get rsp = a.stackBase.add (q + 112)) (hq : q + 112 + 264 ≤ a.stackDepth)
    (hEC : EnvOk arch.profile.feat (oracleEnv a) sC)
    (hmC : GuestMapped ver arch.profile.feat (oracleEnv a) HL st.vm.mem sC)
    (wD : WinPtr HL st.vm.mem va nD true D)
    (hwr : Wrote (CallW a (q + 88) D nD) s0 s')
    (hm' : GuestMapped ver arch.profile.feat (oracleEnv a) HL vm'.mem s')
    (htf : s'.cpu.rflags.tf = false) (hac : s'.cpu.rflags.ac = false)
    (hdf : s'.cpu.rflags.df = false) (hss : s'.thread.shstk = none)
    (hrip : s'.cpu.rip = a.codeBase.add kR)
    (hsp' : s'.cpu.gpr.get rsp = a.stackBase.add (q + 112))
    (hrbp' : s'.cpu.gpr.get rbp = s0.cpu.gpr.get rbp)
    (hregs : ∀ i : Fin 10, s'.cpu.gpr.get (hostReg i) = (vm'.getReg i.val.toUInt8).toBitVec)
    (hcu : s'.cpu.gpr.get x64Cu = vm'.cu.toBitVec)
    (hvm : 11 ≤ vm'.regs.size ∧ vm'.frames = st.vm.frames ∧ vm'.getReg 10 = st.vm.getReg 10)
    (hlay : ExtMemLayoutEq st.vm.mem vm'.mem) :
    Live arch.profile a img ver cfg vmE bias ret thunk kR { vm := vm' } 0 s' := by
  obtain ⟨⟨_, hsz_s, hwr_s, _, hsz_i, hwr_i, _, hsz_h, hwr_h, _, hsz_r, hwr_r⟩, _⟩ := hlay
  have hsz : ∀ rid, (getRegion vm'.mem rid).data.size = (getRegion st.vm.mem rid).data.size :=
    fun rid => by cases rid <;> simp [getRegion, hsz_s, hsz_i, hsz_h, hsz_r]
  obtain ⟨hHL, hB⟩ := between_of_memInv hwf hI0 hb0 ha0
  have henv := hB.env himg
  have hst := hwf.stack_lt; have hct := hwf.ctx_lt; have hcs := hwf.ctx_stack_nat; have hD := hwf.stackRoom
  have z : RunIn arch.profile a img (q + 112) s0 := ⟨hwf, henv, by omega⟩
  obtain ⟨w, o, lD, -⟩ := lies_of_winPtr wD hmC
  have hsep := hmC.owned_sep _ (owns_of_valid lD.valid)
  have offStk : ∀ x : Addr, a.stackBase.toNat ≤ x.toNat → x.toNat < a.stackBase.toNat + (a.stackDepth + 8) → ¬ InBuf D nD x := fun x h1 h2 => by
    have := lD.off hmC (sp := a.stackSpan) hEC.stack_canon hsep.2.1 (q := x.toNat - a.stackBase.toNat) (by show _ < a.stackDepth + 8; omega)
    rwa [show Addr.add a.stackSpan.base (x.toNat - a.stackBase.toNat) = x from BitVec.eq_of_toNat_eq (by
      show (a.stackBase.add _).toNat = _; rw [addr_add_toNat _ _ (by omega)]; omega)] at this
  have above : ∀ x : Addr, a.stackBase.toNat + (q + 112) ≤ x.toNat → x.toNat < a.stackBase.toNat + (a.stackDepth + 8) →
      s'.proc.mm.mem.readByte x = s0.proc.mm.mem.readByte x := fun x h1 h2 => hwr.frame.read x (by
    rintro (hz | hz | hz)
    · unfold Zone at hz; omega
    · exact offStk x (by omega) h2 hz
    · omega)
  have codeOff : ∀ i, i < img.size → ¬ CallW a (q + 88) D nD (a.codeBase.add i) := fun i hi => by
    rintro (hz | hz | hz)
    · exact zone_outside_code (lo := 0) (c := true) z hi hz
    · exact lD.off hmC (sp := a.codeSpan) hEC.code_canon hsep.2.2 (by show i < a.codeLen; omega) hz
    · have hn : (a.codeBase.add i).toNat = a.codeBase.toNat + i :=
        span_add_toNat (sp := a.codeSpan) hwf.codeCanon (show i ≤ a.codeLen by omega)
      have hd := hwf.ctx_code; unfold HostSpan.disjoint at hd; dsimp only [X64Abi.codeSpan, X64Abi.ctxSpan] at hd
      rw [hn] at hz; omega
  have hCtx : ∀ d, 0x68 ≤ d → d + 8 ≤ 0xF8 ∨ (0x108 ≤ d ∧ d + 8 ≤ 0x118) →
      load64 s'.proc.mm.mem (a.ctx.add d) = load64 s0.proc.mm.mem (a.ctx.add d) := fun d h1 h2 => by
    refine hwr.load64 fun i hi hx => ?_
    have e : ((a.ctx.add d).add i).toNat = a.ctx.toNat + (d + i) := by rw [addr_add_add, addr_add_toNat _ _ (by omega)]
    rcases hx with hx | hx | hx
    · unfold Zone at hx; rw [e] at hx; omega
    · refine lD.off hmC (sp := a.ctxSpan) hEC.ctx_canon hsep.1 (q := d + i) (by show _ < 0x918; omega) ?_
      rw [show Addr.add a.ctxSpan.base (d + i) = (a.ctx.add d).add i from (addr_add_add _ _ _).symm]; exact hx
    · rw [e] at hx; omega
  have hT : (oracleEnv a).tramp s'.proc.mm.mem = (oracleEnv a).tramp s0.proc.mm.mem := hCtx 0xB0 (by omega) (by omega)
  have hE' : HostEnv arch.profile a img s' :=
    { imgFits := himg
      loaded := fun i hi => by
        obtain ⟨c1, c2, c3⟩ := henv.loaded i hi
        exact ⟨c1, by rw [hwr.pkru, hwr.frame.check]; exact c2, by rw [hwr.frame.read _ (codeOff i hi)]; exact c3⟩
      noAlias := hwr.frame.noalias
      ctxR := hwr.perm henv.ctxR, ctxW := hwr.perm henv.ctxW
      stackR := hwr.perm henv.stackR, stackW := hwr.perm henv.stackW
      tf := htf, ac := hac, shstk := hss }
  have htab' : WinTables a ver cfg s'.proc.mm.mem := by
    have tz : ∀ o, 56 ≤ o → o + 8 ≤ 216 → load64 s'.proc.mm.mem (a.frameBase.add o) = load64 s0.proc.mm.mem (a.frameBase.add o) := fun o h5 h6 => by
      refine load64_congr fun i hi' => above _ ?_ ?_ <;>
        (rw [show a.frameBase.add o = a.stackBase.add (a.stackDepth - 264 + o) from addr_add_add _ _ _, addr_add_add, addr_add_toNat _ _ (by omega)]; omega)
    exact hB.tables.congr tz fun k hk => by unfold RegionWord at hk; exact hCtx _ (by omega) (by omega)
  have htr' : TrampOk arch.profile.feat (oracleEnv a) s'.proc.mm.mem :=
    TrampOk.of_eq hT hI0.tramp
  have hfar : FarSide arch a img ver HL vm' (q + 88) s0 s' :=
    { env := hE'
      mapped := hm'
      keep := fun x h1 h2 _ => above x (by omega) h2
      codeR := hwr.perm hB.codeR
      df := hdf.trans hB.df.symm
      tramp := htr'
      serve := fun hs => hs.frame hwr.pkru hwr.frame.check (fun _ => rfl) rfl }
  have hB' : Between arch.profile (movedAbi a HL) img ver cfg vm' bias ret thunk kR { vm := vm' } 0 s' :=
    between_of_farSide (q := q + 88) (refund := 0) hwf hroom hB hsp (by omega) hfar
      (fun x h1 h2 _ => above x (by omega) h2) hHL.2.1 hvm hrip hregs hcu (by
        rw [hrbp']
        have ht := hB.rel.2.top
        unfold x64HostFrameTop at ht
        rw [show s0.cpu.gpr.get rbp = _ from ht, stackOff_eq, hHL.2.1]
        exact congrArg (· - BitVec.ofNat 64 bias) (BitVec.add_comm _ _)) hsp' hB.df htab'
  rw [movedAbi_self hHL] at hB'
  have one : OneTable HL st.vm.mem HL vm'.mem :=
    ⟨hI0.mapped.ext_ok, hm'.ext_ok, regions_of_mapped hI0.mapped, regions_of_mapped hm',
      rfl, fun _ _ => rfl, fun rid _ => hsz rid⟩
  exact ⟨hB'.rel.1, ⟨hB'.rip, hB'.loaded⟩, HL, by
    have hI' := memInv_of_between hwf hroom himg hB' hHL hm'
      (hI0.serv.frame hwr.pkru hwr.frame.check hsz one.size fun i hi => (one.same hi).2.1) htr'
    have hsite : a.site vm' bias ret thunk = a.site vmE bias ret thunk := by
      have hs1 : a.site vm' bias ret thunk = a.site st.vm bias ret thunk := by
        unfold X64Abi.site X64Abi.arena
        simp only [← hsz_s, ← hwr_s, ← hsz_i, ← hwr_i, ← hsz_h, ← hwr_h, ← hsz_r, ← hwr_r]
      exact hs1.trans (site_eq hI0.inv.gmem rfl)
    rwa [hsite] at hI'⟩

private theorem extMemLayoutEq_setSlice {m : GuestMem} {d : SliceDst} {data : ByteArray}
    (hsz : data.size = (d.region m).data.size) : ExtMemLayoutEq m (m.setSlice d data) := by
  cases d with
  | stack =>
    exact ⟨⟨rfl, hsz.symm, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, fun i hi _ => ⟨rfl, rfl, rfl⟩⟩
  | input =>
    exact ⟨⟨rfl, rfl, rfl, rfl, hsz.symm, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, fun i hi _ => ⟨rfl, rfl, rfl⟩⟩
  | heap =>
    exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hsz.symm, rfl, rfl, rfl, rfl⟩, rfl, fun i hi _ => ⟨rfl, rfl, rfl⟩⟩
  | ext idx =>
    refine ⟨memLayoutEq_refl m, ?_, fun i hi1 hi2 => ?_⟩
    · simp [GuestMem.setSlice, Array.set!_eq_setIfInBounds, Array.size_setIfInBounds]
    · simp only [GuestMem.setSlice, Array.set!_eq_setIfInBounds]
      by_cases hEq : i = idx
      · subst hEq
        simp only [Array.getElem_setIfInBounds_self, SliceDst.region] at hsz ⊢
        rw [getElem!_pos m.extRegions i hi1] at hsz ⊢
        exact ⟨rfl, hsz.symm, rfl⟩
      · simp [Array.getElem_setIfInBounds_ne hi1 (Ne.symm hEq)]

private theorem setSlice_flat_sizes {m : GuestMem} {d : SliceDst} {data : ByteArray}
    (hsz : data.size = (d.region m).data.size) :
    (∀ rid, (getRegion (m.setSlice d data) rid).data.size = (getRegion m rid).data.size) ∧
    (m.setSlice d data).stack.writable = m.stack.writable := by
  obtain ⟨⟨_, h1, h2, _, h3, _, _, h4, _, _, h5, _⟩, _⟩ := extMemLayoutEq_setSlice hsz
  exact ⟨fun rid => by cases rid <;> simp [getRegion, h1, h3, h4, h5], h2.symm⟩

private theorem ofBytesLE_4_bytes (r : BitVec 32) {mem : ZellicX86.Memory} {p : Addr}
    (hb : ∀ i, i < 4 → mem.readByte (p.add i) = (r >>> (8 * i)).setWidth 8) :
    ofBytesLE 32 (readBytes mem p 4) = r := by
  have hr : readBytes mem p 4 = [mem.readByte (p.add 0), mem.readByte (p.add 1),
      mem.readByte (p.add 2), mem.readByte (p.add 3)] := by
    simp [readBytes, byteAddrs, List.range_succ, addr_add_zero]
  rw [hr, hb 0 (by decide), hb 1 (by decide), hb 2 (by decide), hb 3 (by decide)]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [ofBytesLE, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_ushiftRight, BitVec.getLsbD_zero, Bool.or_false, Nat.mul_zero, Nat.add_zero]
  by_cases h1 : i < 8
  · simp [h1, hi]
  · by_cases h2 : i < 16
    · have h2' : i - 8 < 8 := by omega
      have h2'' : 8 + (i - 8) = i := by omega
      simp [h1, hi, h2', h2'', show i - 8 < 32 by omega, show ¬(i - 8 ≥ 8) by omega, show ¬(i ≥ 16) by omega]
    · by_cases h3 : i < 24
      · have h3' : i - 16 < 8 := by omega
        have h3'' : 16 + (i - 16) = i := by omega
        simp [h1, h2, hi, h3', h3'', show i - 8 < 32 by omega, show i - 16 < 32 by omega,
          show ¬(i - 8 < 8) by omega, show ¬(i - 16 ≥ 8) by omega,
          show ¬(i ≥ 24) by omega, show i - 8 - 8 = i - 16 by omega]
      · have h4' : i - 24 < 8 := by omega
        have h4'' : 24 + (i - 24) = i := by omega
        simp [h1, h2, h3, hi, h4', h4'', show i - 8 < 32 by omega, show i - 16 < 32 by omega,
          show i - 24 < 32 by omega, show ¬(i - 8 < 8) by omega, show ¬(i - 16 < 8) by omega,
          show i - 8 - 8 = i - 16 by omega, show i - 16 - 8 = i - 24 by omega]

private theorem gpath_zero_eq {ir : PackedIrProg} {sys : SyscallHandler} {a b : PackedIrState}
    (h : GPath ir sys 0 a b) : a = b := by
  generalize he : (0 : Nat) = k at h
  cases h with
  | refl => rfl
  | step ht _ => rcases ht with ⟨_, rfl⟩ | ⟨_, _, h1⟩ <;> omega

private theorem sext32To64_of_bv (r : BitVec 32) :
    (sext32To64 (Int32.ofUInt32 (UInt32.ofBitVec r))).toBitVec = r.signExtend 64 :=
  sext32To64_toBitVec (Int32.ofUInt32 (UInt32.ofBitVec r))

/-- Extract all static guarantees from `callAt ir start pc = some k`. -/
private theorem callAt_spec {start pc : Nat} {k : Key} {st : PackedIrState}
    (hcall : callAt ir start pc = some k) (hvals : ValsHold ir start pc st.vm)
    (hF : FramePos 4096 st) (hss : st.vm.mem.stack.data.size < 2 ^ 32) :
    ir.getSlot pc = .callImm k.callee ∧
    ir.version.manualStackFrameBump = false ∧ ir.cfg.enableStackFrameGaps = false ∧
    ir.cfg.stackFrameSize = 4096 ∧ 1 ≤ ir.cfg.maxCallDepth ∧ ir.cfg.maxCallDepth ≤ 128 ∧
    shapeAt ir k.callee.toNat = some k.kind ∧
    (k.len.toNat ≠ 0 →
      (st.vm.getReg 3).toNat = k.len.toNat ∧
      ownLen k.kind k.len.toUInt64 = true ∧
      SideValid st.vm.mem (st.vm.getReg 1) k.len.toNat k.dst ∧
      (k.kind ≠ .set → SideValid st.vm.mem (st.vm.getReg 2) k.len.toNat k.src) ∧
      (k.kind = .set → st.vm.getReg 2 = k.fill.toUInt64) ∧
      ((k.kind = .copy ∨ k.kind = .move) → k.apart = true →
        (∀ i, k.dst = .region i → (st.vm.getReg 1).toNat % 2 ^ 32 + k.len.toNat ≤ 2 ^ 32) →
        (∀ j, k.src = .region j → (st.vm.getReg 2).toNat % 2 ^ 32 + k.len.toNat ≤ 2 ^ 32) →
        (st.vm.getReg 1).toNat + k.len.toNat ≤ (st.vm.getReg 2).toNat ∨
        (st.vm.getReg 2).toNat + k.len.toNat ≤ (st.vm.getReg 1).toNat)) := by
  unfold callAt at hcall
  cases hka : kindAt ir pc with
  | none => rw [hka] at hcall; cases hcall
  | some p =>
    rcases p with ⟨kd, t⟩
    rw [hka] at hcall; dsimp only at hcall
    unfold kindAt at hka
    cases hop : ir.getSlot pc <;> rw [hop] at hka
    all_goals try cases hka
    rename_i tgt
    dsimp only at hka
    split at hka
    · cases hka
    · rename_i hcond
      simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq, _root_.not_or, Bool.not_eq_true] at hcond
      obtain ⟨⟨⟨⟨hbum, hgap⟩, hfs⟩, hmd1⟩, hmd2⟩ := hcond
      cases hsh : shapeAt ir tgt.toNat with
      | none => rw [hsh] at hka; cases hka
      | some kd' =>
        rw [hsh] at hka; injection hka with hka; cases hka
        have h3 : ((valuesAt ir start pc)[3]!).Holds (st.vm.getReg 10) (st.vm.getReg 3) := hvals.2 ⟨3, by decide⟩
        have h1 : ((valuesAt ir start pc)[1]!).Holds (st.vm.getReg 10) (st.vm.getReg 1) := hvals.2 ⟨1, by decide⟩
        have h2 : ((valuesAt ir start pc)[2]!).Holds (st.vm.getReg 10) (st.vm.getReg 2) := hvals.2 ⟨2, by decide⟩
        cases hv3 : (valuesAt ir start pc)[3]! with
        | none =>
          rw [hv3] at hcall; injection hcall with hk; subst hk
          exact ⟨rfl, hbum, hgap, by omega, by omega, by omega, hsh, fun h => absurd rfl h⟩
        | frame _ =>
          rw [hv3] at hcall; injection hcall with hk; subst hk
          exact ⟨rfl, hbum, hgap, by omega, by omega, by omega, hsh, fun h => absurd rfl h⟩
        | const n =>
          rw [hv3] at hcall h3
          dsimp only at hcall
          have hr3 : st.vm.getReg 3 = n := h3
          split at hcall
          · injection hcall with hk; subst hk
            exact ⟨rfl, hbum, hgap, by omega, by omega, by omega, hsh, fun h => absurd rfl h⟩
          · rename_i hown
            have hown' : ownLen kd n = true := by
              cases h : ownLen kd n
              · rw [h] at hown; simp at hown
              · rfl
            have h8 : (8 : UInt64).toNat = 8 := rfl
            have h16 : (16 : UInt64).toNat = 16 := rfl
            have h64 : (64 : UInt64).toNat = 64 := rfl
            have h2750 : (2750 : UInt64).toNat = 2750 := rfl
            have hn_lt : n.toNat < 2750 := by
              cases kd <;> simp only [ownLen, Bool.and_eq_true, decide_eq_true_eq, UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt] at hown' <;> omega
            have hn_pos : 1 ≤ n.toNat := by
              cases kd <;> simp only [ownLen, Bool.and_eq_true, decide_eq_true_eq, UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt] at hown' <;> omega
            have hn32 : n.toUInt32.toNat = n.toNat := by
              rw [UInt64.toNat_toUInt32]; exact Nat.mod_eq_of_lt (by omega)
            have hn64 : n.toUInt32.toUInt64 = n := by
              apply UInt64.toNat_inj.mp; rw [UInt32.toNat_toUInt64, hn32]
            have hsd1 := sideValid_of_valsHold (r := 1) (n := n.toNat) hvals (by decide) hF hn_pos
            have hsd2 := sideValid_of_valsHold (r := 2) (n := n.toNat) hvals (by decide) hF hn_pos
            cases kd with
            | set =>
              cases hv2 : (valuesAt ir start pc)[2]! with
              | none =>
                rw [hv2] at hcall; dsimp only at hcall; injection hcall with hk; subst hk
                exact ⟨rfl, hbum, hgap, by omega, by omega, by omega, hsh, fun h => absurd rfl h⟩
              | frame _ =>
                rw [hv2] at hcall; dsimp only at hcall; injection hcall with hk; subst hk
                exact ⟨rfl, hbum, hgap, by omega, by omega, by omega, hsh, fun h => absurd rfl h⟩
              | const c =>
                rw [hv2] at hcall h2; dsimp only at hcall
                split at hcall
                · rename_i hc256
                  injection hcall with hk; subst hk
                  have hc_lt : c.toNat < 256 := UInt64.lt_iff_toNat_lt.mp hc256
                  refine ⟨rfl, hbum, hgap, by omega, by omega, by omega, hsh, fun _ =>
                    ⟨by rw [hr3, hn32], by rw [hn64]; exact hown', by rw [hn32]; exact hsd1,
                     (fun h => absurd rfl h), (fun _ => ?_), (fun h => by rcases h with h | h <;> cases h)⟩⟩
                  have : c.toUInt8.toUInt64 = c := by
                    apply UInt64.toNat_inj.mp
                    rw [UInt8.toNat_toUInt64, UInt64.toNat_toUInt8, Nat.mod_eq_of_lt hc_lt]
                  exact h2.trans this.symm
                · injection hcall with hk; subst hk
                  exact ⟨rfl, hbum, hgap, by omega, by omega, by omega, hsh, fun h => absurd rfl h⟩
            | cmp =>
              dsimp only at hcall; injection hcall with hk; subst hk
              exact ⟨rfl, hbum, hgap, by omega, by omega, by omega, hsh, fun _ =>
                ⟨by rw [hr3, hn32], by rw [hn64]; exact hown', by rw [hn32]; exact hsd1,
                 (fun _ => by rw [hn32]; exact hsd2), (fun h => by cases h), (fun h => by rcases h with h | h <;> cases h)⟩⟩
            | copy =>
              dsimp only at hcall; injection hcall with hk; subst hk
              refine ⟨rfl, hbum, hgap, by omega, by omega, by omega, hsh, fun _ =>
                ⟨by rw [hr3, hn32], by rw [hn64]; exact hown', by rw [hn32]; exact hsd1,
                 (fun _ => by rw [hn32]; exact hsd2), (fun h => by cases h), (fun _ hd hm1 hm2 => ?_)⟩⟩
              rw [hn32] at hm1 hm2 ⊢
              exact disjoint_sound hF rfl hss h1 h2 rfl rfl hd hm1 hm2
            | move =>
              dsimp only at hcall; injection hcall with hk; subst hk
              refine ⟨rfl, hbum, hgap, by omega, by omega, by omega, hsh, fun _ =>
                ⟨by rw [hr3, hn32], by rw [hn64]; exact hown', by rw [hn32]; exact hsd1,
                 (fun _ => by rw [hn32]; exact hsd2), (fun h => by cases h), (fun _ hd hm1 hm2 => ?_)⟩⟩
              rw [hn32] at hm1 hm2 ⊢
              exact disjoint_sound hF rfl hss h1 h2 rfl rfl hd hm1 hm2

/-! ## 5. Top-Level Caller-Site Simulation (`memCall_live`) -/

set_option maxHeartbeats 1200000 in
/-- **Top-level memory-wrapper direct call simulation**: executes `callSiteItems pc32 0 stub`
    targeting `memCallItems k deepest bias load store pro` from `Live ... kS st 1 s0` to one of
    three exact outcomes (`callDepthExceeded`, refused into `calledVm`, or answered in place via
    `GPath` back to `kR`). -/
theorem memCall_live {kS start : Nat} {s0 : State} {vm0 : VmState}
    {k : Key} {deepest : UInt8} {pc32 stub load store pro fault epi : UInt32} {bE : CodeBuf}
    (hwf : AbiWf a) (hroom : StackRoom a cfg) (himg : img.size ≤ a.codeLen)
    (hcfg : ir.cfg = cfg) (hver : ir.version = ver) (hbias : bias ≤ 4096)
    (hFS : ir.version.manualStackFrameBump = false → FrameSafe ir)
    (hsysWf : TargetSyscallWf sys)
    (hmem : a.answers = true → AnswersMem sys cfg)
    (hregs0 : RegsWf vm0) (hfr0 : vm0.frames = #[])
    (hcov : ir.version.manualStackFrameBump = false →
      StackCovers ir.version ir.cfg FrameGuest.stackBase.toNat vm0.mem.stack.data.size (vm0.getReg 10) ∧
      vm0.mem.stack.writable = true ∧ vm0.mem.stack.data.size < 2 ^ 32)
    (hreach : PackedReach ir sys { vm := vm0 } st)
    (hstk : st.vm.mem.stack.data.size = vm0.mem.stack.data.size ∧
            st.vm.mem.stack.writable = vm0.mem.stack.writable)
    (hFpos : ir.version.manualStackFrameBump = false → X64OpSimMem.FramePos ir.cfg.stackFrameSize st)
    (hvals : ValsHold ir start st.vm.pc st.vm)
    (hcall : callAt ir start st.vm.pc = some k)
    (hdeep : deepest.toNat = cfg.maxCallDepth - 1)
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hpc32 : st.vm.pc = pc32.toNat)
    (hL : Live arch.profile a img ver cfg vmE bias ret thunk kS st 1 s0)
    (hsite : ItemsAt img off kS (callSiteItems pc32 0 stub))
    (hstub : off stub < img.size)
    (hmemI : ItemsAt img off (off stub) (memCallItems k deepest bias load store pro))
    (hresL : k.len.toNat = 0 → k.kind ≠ .set → off load < img.size ∧ ResolvesAt arch.profile ver (oracleEnv a) img (off load) false)
    (hresS : k.len.toNat = 0 → k.kind ≠ .cmp → off store < img.size ∧ ResolvesAt arch.profile ver (oracleEnv a) img (off store) true)
    (hproI : ItemsAt img off (off pro) (proItems
      (Int32.ofInt ((cfg.maxCallDepth - 1 : Nat) : Int)) (x64CallFrameStep ver cfg) fault))
    (hpad : ItemsAt img off (off fault) (depthFaultItems epi))
    (hpro : off pro < img.size) (hfault : off fault < img.size) (hepi : off epi < img.size)
    (hkR : kS + itemsLen (callSiteItems pc32 0 stub) < img.size)
    (hret : ret (st.vm.pc + 1) (a.codeBase.add (kS + itemsLen (callSiteItems pc32 0 stub))))
    (hth : thunk .direct (a.codeBase.add (kS + itemsLen (callSiteItems pc32 0 stub))))
    (hemE : EmittedAt bE (emitX64EpilogueCommon bE) img (off epi)) :
    ExecReach arch.profile s0 fun s' =>
      (stepPackedIr ir sys st = .halt .callDepthExceeded { st.vm with cu := st.vm.cu - 1 } ∧
        HaltRel a .callDepthExceeded { st.vm with cu := st.vm.cu - 1 } s') ∨
      (stepPackedIr ir sys st = .cont (PackedIrState.clearWins (calledVm ir st k.callee.toNat)) ∧
        Live arch.profile a img ver cfg vmE bias ret thunk
          (off pro + itemsLen (proItems (Int32.ofInt ((cfg.maxCallDepth - 1 : Nat) : Int))
            (x64CallFrameStep ver cfg) fault))
          { vm := calledVm ir st k.callee.toNat } 0 s') ∨
      (∃ steps vm', 1 ≤ steps ∧ GPath ir sys steps st (PackedIrState.clearWins vm') ∧
        vm'.pc = st.vm.pc + 1 ∧ vm'.frames = st.vm.frames ∧ HostSide.of vm' = HostSide.of st.vm ∧
        vm'.mem.stack.data.size = st.vm.mem.stack.data.size ∧
        vm'.mem.stack.writable = st.vm.mem.stack.writable ∧
        Live arch.profile a img ver cfg vmE bias ret thunk
          (kS + itemsLen (callSiteItems pc32 0 stub)) { vm := vm' } 0 s') := by
  have ⟨hbum0, hfs0⟩ : ir.version.manualStackFrameBump = false ∧ ir.cfg.stackFrameSize = 4096 := by
    unfold callAt at hcall
    cases hka : kindAt ir st.vm.pc with
    | none => rw [hka] at hcall; cases hcall
    | some p =>
      unfold kindAt at hka
      cases h1 : ir.getSlot st.vm.pc <;> rw [h1] at hka
      all_goals try cases hka
      dsimp only at hka
      split at hka
      · cases hka
      · rename_i hc
        simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq, _root_.not_or, Bool.not_eq_true] at hc
        exact ⟨hc.1.1.1.1, by omega⟩
  obtain ⟨hcov', hwr0, hss0⟩ := hcov hbum0
  have hFp4096 : X64OpSimMem.FramePos 4096 st := by rw [← hfs0]; exact hFpos hbum0
  obtain ⟨hop, hbum, hgap_ir, hfs_ir, hmd1_ir, hmd2_ir, hshape, hlen_spec⟩ :=
    callAt_spec hcall hvals hFp4096 (by rw [hstk.1]; exact hss0)
  have hgap : cfg.enableStackFrameGaps = false := by rw [← hcfg]; exact hgap_ir
  have hfs_cfg : cfg.stackFrameSize = 4096 := by rw [← hcfg]; exact hfs_ir
  have hmd1 : 1 ≤ cfg.maxCallDepth := by rw [← hcfg]; exact hmd1_ir
  have hmd2 : cfg.maxCallDepth ≤ 128 := by rw [← hcfg]; exact hmd2_ir
  have htgt : (decide (k.callee.toNat ≥ ir.numSlots) || ir.getSlot k.callee.toNat == .empty) = false := by
    unfold shapeAt at hshape; dsimp only at hshape
    split at hshape
    · rename_i hc; rcases hc with ⟨h1, h2, -⟩
      rw [Nat.add_zero] at h2; rw [h2]
      simp only [show ¬(k.callee.toNat ≥ ir.numSlots) by omega, decide_false, Bool.false_or]; decide
    · split at hshape
      · rename_i hc; rcases hc with ⟨h1, h2, -⟩
        rw [Nat.add_zero] at h2; rw [h2]
        simp only [show ¬(k.callee.toNat ≥ ir.numSlots) by omega, decide_false, Bool.false_or]; decide
      · split at hshape
        · rename_i hc; rcases hc with ⟨h1, h2, -⟩
          rw [Nat.add_zero] at h2; rw [h2]
          simp only [show ¬(k.callee.toNat ≥ ir.numSlots) by omega, decide_false, Bool.false_or]; decide
        · split at hshape
          · rename_i hc; rcases hc with ⟨h1, h2, -⟩
            rw [Nat.add_zero] at h2
            rcases h2 with h2 | h2 <;> (rw [h2]; simp only [show ¬(k.callee.toNat ≥ ir.numSlots) by omega, decide_false, Bool.false_or]; decide)
          · cases hshape
  obtain ⟨hb0, ha0, HL, hI0⟩ := hL
  obtain ⟨hHL, hB⟩ := between_of_memInv hwf hI0 hb0 ha0
  obtain ⟨p, hsp, hp1, hp2, hH0⟩ := hB.sp hwf hroom
  have hst := hwf.stack_lt; have hct := hwf.ctx_lt; have hcs := hwf.ctx_stack_nat; have hD := hwf.stackRoom
  have hroom' := hroom; unfold StackRoom at hroom'
  have hm_dep : 112 * st.vm.frames.size ≤ 112 * cfg.maxCallDepth := Nat.mul_le_mul_left _ hB.depth
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 112 := ⟨p - 112, by omega⟩
  have hq96 : 96 ≤ q + 104 := by omega
  have henv := hB.env himg
  have z0 : RunIn arch.profile a img (q + 112) s0 := ⟨hwf, henv, by omega⟩
  -- Step 1: Execute `callSiteItems pc32 0 stub` (`mov rcx, pc32; call stub`)
  let kR := kS + itemsLen (callSiteItems pc32 0 stub)
  have hkR_eq : kR = kS + (mov32ri rcx pc32).length + 5 := by
    dsimp only [kR]; unfold callSiteItems optIns; simp [itemsLen, Item.len, Nat.add_assoc]
  unfold callerHeader at hH0
  have hcs0 := CS.start (lo := q) (c := false) z0 hB.rip hH0
  simp only [callSiteItems, optIns, beq_self_eq_true, ↓reduceIte, List.nil_append, ItemsAt] at hsite
  obtain ⟨cs1, cs2, -⟩ := hsite
  krun hcs0.mov32ri z0 rcx pc32 cs1 => s1 h1
  krun h1.call z0 (off stub) (q + 104) hsp (by omega) (by omega) (by kclear) hstub cs2 => sT hT
  have hwT : Wrote (Zone a q (q + 112) false) s0 sT := hT.wrote
  have hdfT : sT.cpu.rflags.df = s0.cpu.rflags.df := hT.df
  have hgT : sT.cpu.gpr = (s0.cpu.gpr.set rcx (pc32.toBitVec.setWidth 64)).set rsp (a.stackBase.add (q + 104)) := hT.gpr
  have heT := hT.env z0
  have hHT : Held a sT.proc.mm.mem (.w64 (.stk (q + 104)) (a.codeBase.add kR) ::
      callerHeader (q + 112) a.ctx (BitVec.ofNat 64 st.vm.frames.size) (st.vm.getReg 10).toBitVec a.frameBase) := by
    have hT_held := hT.held
    rw [← hkR_eq] at hT_held
    exact fun f hf => hT_held f (by unfold callerHeader at hf; exact hf)
  have hfactT : ∀ f ∈ (.w64 (.stk (q + 104)) (a.codeBase.add kR) ::
      callerHeader (q + 112) a.ctx (BitVec.ofNat 64 st.vm.frames.size) (st.vm.getReg 10).toBitVec a.frameBase),
      f.Holds a sT.proc.mm.mem := fun f hf => (hHT f hf).2
  have hwT_t : Wrote (Zone a q (q + 112) true) s0 sT :=
    hwT.mono fun x hx => hx.elim .inl fun ⟨h, _⟩ => Bool.noConfusion h
  have hgmT : GuestMapped ver arch.profile.feat (oracleEnv a) HL st.vm.mem sT :=
    mapped_wrote hwf (by omega) henv hwT_t hI0.mapped
  have htabT : WinTables a ver cfg sT.proc.mm.mem :=
    winTables_of_zone hwf (by omega) hwT hB.tables
  have hregT : ∀ i : Fin 10, sT.cpu.gpr.get (hostReg i) = (st.vm.getReg i.val.toUInt8).toBitVec := fun i => by
    rw [hgT, gprs_get_set_ne _ (by revert i; decide), gprs_get_set_ne _ (by revert i; decide)]
    exact hB.rel.1.1.2.2 i
  have hcuT : sT.cpu.gpr.get r15 = st.vm.cu.toBitVec - 1#64 := by
    rw [hgT, gprs_get_set_ne _ (by decide), gprs_get_set_ne _ (by decide)]
    exact hB.rel.1.2
  have hrbpT : sT.cpu.gpr.get rbp = s0.cpu.gpr.get rbp := by
    rw [hgT, gprs_get_set_ne _ (by decide), gprs_get_set_ne _ (by decide)]
  -- Build `MemCallEntry` at `sT`
  have E : MemCallEntry arch.profile ver cfg (oracleEnv a) HL st.vm.mem k deepest bias
      (q + 104) (a.stackDepth - 264) st.vm.frames.size cfg.maxCallDepth (st.vm.getReg 10) sT := {
    probe := {
      tf := heT.tf, ac := heT.ac, df := hdfT.trans hB.df, shstk := heT.shstk
      rsp := by rw [hgT, gprs_get_set_self]; rfl
      room := by omega
      below := by omega
      topIn := by show a.stackDepth - 264 + 272 ≤ a.stackDepth + 8; omega
      ctx := hfactT (.w64 (.stk (q + 112 + 8)) a.ctx) (by unfold callerHeader; kmem)
      entry := hfactT (.w64 (.stk (q + 112 + 48)) a.frameBase) (by unfold callerHeader; kmem)
      ret := by
        rw [show rd64 sT.proc.mm.mem (Addr.add (oracleEnv a).stack.base (q + 104)) = a.codeBase.add kR from
          hfactT (.w64 (.stk (q + 104)) (a.codeBase.add kR)) (by kmem)]
        exact code_canon z0 hkR
      env_ok := envOk_of_hostEnv hwf heT
      mapped := hgmT
      tables := fun j hj => htabT j hj }
    hp96 := hq96
    hp56 := by show q + 104 + 56 ≤ a.stackDepth + 8; omega
    noGaps := hgap
    maxD_lt := hmd2
    maxD_pos := by omega
    deep_eq := hdeep
    dep_lt := by have := hB.depth; omega
    hdep := hfactT (.w64 (.stk (q + 112 + 40)) _) (by unfold callerHeader; kmem)
    hr10 := hfactT (.w64 (.stk (q + 112 + 32)) _) (by unfold callerHeader; kmem)
    hctx := hfactT (.w64 (.stk (q + 112 + 8)) _) (by unfold callerHeader; kmem)
    hent := hfactT (.w64 (.stk (q + 112 + 48)) _) (by unfold callerHeader; kmem)
    len_ok := fun hne => by
      obtain ⟨l1, l2, l3, l4, l5, l6⟩ := hlen_spec hne
      have er1 : sT.cpu.gpr.get rdi = (st.vm.getReg 1).toBitVec := hregT ⟨1, by decide⟩
      have er2 : sT.cpu.gpr.get rsi = (st.vm.getReg 2).toBitVec := hregT ⟨2, by decide⟩
      have er3 : sT.cpu.gpr.get r8 = (st.vm.getReg 3).toBitVec := hregT ⟨3, by decide⟩
      rw [er1, er2, er3]
      exact ⟨l1, l2, l3, l4, fun h => by rw [l5 h], l6⟩
    cmp_res := fun _ hdl => by
      rw [hrbpT]
      have htop0 : s0.cpu.gpr.get rbp = x64HostFrameTop (a.site vmE bias ret thunk).arena bias (st.vm.getReg 10) :=
        hI0.inv.top
      exact nextFrame_winPtr hbum hgap_ir hfs_ir hbias (hFS hbum) hsysWf hregs0 hfr0 hcov' hreach
        hstk.1 (hstk.2.trans hwr0) (by rw [hcfg]; exact hdl) (hver ▸ hI0.mapped) hHL htop0 }
  -- Step 2: Run `memCall_exec` from `sT`
  refine ExecReach.trans (memCall_exec heT.loaded himg hwf.codeReach hpro hresL hresS E hmemI hT.rip)
    fun s' hout => ?_
  -- Step 3: Dispatch on `MemOutcome`
  cases hout with
  | refused gP memP vecP cfP zfP isP frP kgP hrcx =>
    by_cases hdep : st.vm.frames.size + 1 ≥ cfg.maxCallDepth
    · refine (refused_depth_halt hwf hroom himg (by omega) hpc32 hB hdep hsp hp1 hwT hgT hHT
        hproI hpad hfault hepi hemE isP frP kgP (hrcx hdep)).mono fun t ht =>
        .inl ⟨guest_callImm_depth hcu hpc hcold hop htgt (by rw [hcfg]; exact hdep), ht⟩
    · refine (refused_call_live hwf hroom himg hcfg hver (by omega) (by rw [hgap, hfs_cfg]; decide)
        ⟨hb0, ha0, HL, hI0⟩ hdep hsp hp1 hwT hdfT hgT hHT hproI hfault hret hth isP frP kgP).mono fun t ht =>
        .inr (.inl ⟨guest_callImm hcu hpc hcold hop htgt (by rw [hcfg]; exact hdep), ht⟩)
  | copied hk sC D S n hlv hdep_lt hcu_ok hn0 hn_lt hr3 hapart frC hpkC hmC hEC wD wS
      g' mem' vec' cf' zf' is' fr' hv' kg' hsp' hr0' h15' =>
    have hlv0 : (oracleEnv a).field64 s0.proc.mm.mem 0xC0 = memLeaveWord := by
      have hctx_eq : rd64 sT.proc.mm.mem (a.ctx.add 0xC0) = rd64 s0.proc.mm.mem (a.ctx.add 0xC0) :=
        refW_load_ctx hwf (by omega) (hwT.mono fun _ => zone_sub_refW (Nat.le_refl _)) (by decide)
      exact hctx_eq.symm.trans hlv
    obtain ⟨c, hcv, hsys⟩ := hmem (hI0.mapped.leave hlv0)
    have hcu15 : (15 : Int) ≤ st.vm.cu.toInt := cu_of_r15 hcu (by rw [← hcuT]; exact hcu_ok) (by decide)
    have hr1T : sT.cpu.gpr.get rdi = (st.vm.getReg 1).toBitVec := hregT ⟨1, by decide⟩
    have hr2T : sT.cpu.gpr.get rsi = (st.vm.getReg 2).toBitVec := hregT ⟨2, by decide⟩
    have hr3T : sT.cpu.gpr.get r8 = (st.vm.getReg 3).toBitVec := hregT ⟨3, by decide⟩
    rw [hr1T] at wD hapart hr0'
    rw [hr2T] at wS hapart
    rw [hr3T] at hr3
    have hr3' : (st.vm.getReg 3).toNat = n := hr3
    obtain ⟨buf, so, R, hso, hrd⟩ := read_slice hmC hgap wS hn0 hr3'
    obtain ⟨d, off_d, L_d, hwr_d, hoff_d, hv_d, hD_eq, hfit_d⟩ := write_slice hmC hgap wD hn0 hr3'
    let m' := st.vm.mem.setSlice d (blitBytesSlice (d.region st.vm.mem).data off_d buf so n)
    let hash : UInt32 := if k.kind = .copy then SYS_SOL_MEMCPY else SYS_SOL_MEMMOVE
    have hhash_or : hash = SYS_SOL_MEMCPY ∨ hash = SYS_SOL_MEMMOVE := by
      dsimp only [hash]; split
      · exact .inl rfl
      · exact .inr rfl
    have hhash_mem : hash ∈ memHashes := by
      rcases hhash_or with h | h <;> (rw [h]; decide)
    let vm2 : VmState := { (calledVm ir st k.callee.toNat).setReg 6 (st.vm.getReg 1) with
      cu := st.vm.cu - 3, pc := k.callee.toNat + 2 }
    have hvm2_regs : vm2.getReg 1 = st.vm.getReg 1 ∧ vm2.getReg 2 = st.vm.getReg 2 ∧ vm2.getReg 3 = st.vm.getReg 3 :=
      ⟨(vmState_getReg_setReg_ne _ 6 1 _ (by decide)).trans (vmState_getReg_setReg_ne st.vm 10 1 _ (by decide)),
       (vmState_getReg_setReg_ne _ 6 2 _ (by decide)).trans (vmState_getReg_setReg_ne st.vm 10 2 _ (by decide)),
       (vmState_getReg_setReg_ne _ 6 3 _ (by decide)).trans (vmState_getReg_setReg_ne st.vm 10 3 _ (by decide))⟩
    have hu2 : consumeCu vm2 (memOpCuCost (vm2.getReg 3)) = some { vm2 with cu := vm2.cu - 10 } :=
      units_ok (by show 0 ≤ (st.vm.cu - Int64.ofInt (3 : Nat)).toInt; rw [int64_sub_toInt (d := 3) (by omega) (by decide)]; omega)
        (by show 10 ≤ (st.vm.cu - Int64.ofInt (3 : Nat)).toUInt64.toNat; rw [int64_sub_toUInt64_toNat (d := 3) (by omega) (by decide)]; omega)
        (by rw [hvm2_regs.2.2, hr3']; exact hn_lt)
    have hne3 : (vm2.getReg 3 == 0) = false := by
      rw [hvm2_regs.2.2, beq_eq_false_iff_ne]; intro e; rw [e] at hr3'; simp at hr3'; omega
    have hdiff_u : ¬ absDiffU64 (vm2.getReg 1) (vm2.getReg 2) < vm2.getReg 3 := by
      have hapart' : (st.vm.getReg 1).toNat + n ≤ (st.vm.getReg 2).toNat ∨
          (st.vm.getReg 2).toNat + n ≤ (st.vm.getReg 1).toNat := hapart
      rw [hvm2_regs.1, hvm2_regs.2.1, hvm2_regs.2.2]
      unfold absDiffU64; rw [UInt64.lt_iff_toNat_lt, hr3']
      split
      · rename_i hge; rw [UInt64.toNat_sub_of_le _ _ hge]; rw [ge_iff_le, UInt64.le_iff_toNat_le] at hge; omega
      · rename_i hge
        have hle : st.vm.getReg 1 ≤ st.vm.getReg 2 := by rw [UInt64.le_iff_toNat_le]; rw [ge_iff_le, UInt64.le_iff_toNat_le] at hge; omega
        rw [UInt64.toNat_sub_of_le _ _ hle]; rw [UInt64.le_iff_toNat_le] at hle; omega
    have hblit : blitGuestSliceFrom c.vm vm2.mem (vm2.getReg 1) buf so (vm2.getReg 3) = some m' := by
      unfold blitGuestSliceFrom
      rw [hcv, hne3, show vm2.mem = st.vm.mem from rfl, hvm2_regs.1, hvm2_regs.2.2, L_d]
      simp only [Bool.false_eq_true, ↓reduceIte, hwr_d, hr3']
      rfl
    have hsol : solanaBuiltinSyscallHandler c hash vm2 = .cont (answer vm2 m') := by
      have hR' : resolveReadSlice c.vm vm2.mem (vm2.getReg 2) (vm2.getReg 3) = some (buf, so) := by
        rw [hcv, hvm2_regs.2.1, hvm2_regs.2.2]; exact R
      rcases hhash_or with h | h
      · rw [h]
        simp only [solanaBuiltinSyscallHandler, show (SYS_SOL_MEMCPY == SYS_ABORT) = false by decide,
          show (SYS_SOL_MEMCPY == SYS_SOL_PANIC) = false by decide, show (SYS_SOL_MEMCPY == SYS_SOL_LOG) = false by decide,
          show (SYS_SOL_MEMCPY == SYS_SOL_LOG_64) = false by decide, show (SYS_SOL_MEMCPY == SYS_SOL_LOG_COMPUTE_UNITS) = false by decide,
          BEq.rfl, Bool.or_self, Bool.false_eq_true, ↓reduceIte, hu2, hdiff_u, decide_false, Bool.and_false, hR', hblit]; rfl
      · rw [h]
        simp only [solanaBuiltinSyscallHandler, show (SYS_SOL_MEMMOVE == SYS_ABORT) = false by decide,
          show (SYS_SOL_MEMMOVE == SYS_SOL_PANIC) = false by decide, show (SYS_SOL_MEMMOVE == SYS_SOL_LOG) = false by decide,
          show (SYS_SOL_MEMMOVE == SYS_SOL_LOG_64) = false by decide, show (SYS_SOL_MEMMOVE == SYS_SOL_MEMCPY) = false by decide,
          show (SYS_SOL_MEMMOVE == SYS_SOL_LOG_COMPUTE_UNITS) = false by decide,
          BEq.rfl, Bool.or_self, Bool.false_eq_true, ↓reduceIte, hu2, hR', hblit]; rfl
    have hsh' : shapeAt ir k.callee.toNat = some (if hash = SYS_SOL_MEMCPY then .copy else .move) := by
      rcases hk with hk | hk
      · have : hash = SYS_SOL_MEMCPY := by dsimp only [hash]; rw [hk]; rfl
        rw [this]; simpa [hk] using hshape
      · have : hash = SYS_SOL_MEMMOVE := by dsimp only [hash]; rw [hk]; decide
        rw [this, ite_eq_right (fun h => absurd h (by decide))]; simpa [hk] using hshape
    have hgp := wrapper_copy_goes hcold hB.rel.1.1.2.1 hpc hop hsh' hhash_or (by rw [hcfg]; exact hdep_lt) hcu15
      (hsys hash hhash_mem vm2 _ hsol)
    have hm' : GuestMapped ver arch.profile.feat (oracleEnv a) HL m' s' := by
      subst hD_eq
      refine mapped_setSlice (V := fun i => sC.proc.mm.mem.readByte (S.add i)) hmC hEC hv_d hfit_d blit_size
        (fun i hi => by rw [blit_in hso hoff_d hi]; exact (hrd i hi).symm)
        (fun j hj ho => blit_out hso hoff_d (by rw [blit_size] at hj; exact hj) ho)
        (is'.pkru.trans hpkC.symm) (by rw [is'.mem]; exact fr') (fun i hi => by rw [is'.mem]; exact hv' i hi)
    have hF : MemFrame (CallW a (q + 88) D n) s0.proc.mm.mem s'.proc.mm.mem := by
      rw [is'.mem]
      refine (hwT.frame.mono fun x hx => .inl (hx.elim (fun ⟨a1, a2⟩ => .inl ⟨by omega, by omega⟩) (fun ⟨h, _⟩ => Bool.noConfusion h))).trans
        ((frC.mono fun x hx => by
            unfold FastW StackBelow oracleEnv X64Abi.stackSpan at hx; dsimp only at hx
            exact hx.elim (fun ⟨a1, a2⟩ => .inl (.inl ⟨a1, by omega⟩)) (fun h => .inr (.inr h))).trans
          (fr'.mono fun _ hx => .inr (.inl hx)))
    have hwr : Wrote (CallW a (q + 88) D n) s0 s' := ⟨is'.pkru.trans hwT.pkru, hF⟩
    have hret_sT : rd64 sT.proc.mm.mem (Addr.add (oracleEnv a).stack.base (q + 104)) = a.codeBase.add kR :=
      hfactT (.w64 (.stk (q + 104)) (a.codeBase.add kR)) (by kmem)
    rw [hret_sT] at is'
    let vm' := { st.vm.setReg 0 (st.vm.getReg 1) with cu := st.vm.cu - 15, mem := m', pc := st.vm.pc + 1 }
    have hlay_m : ExtMemLayoutEq st.vm.mem m' := extMemLayoutEq_setSlice blit_size
    obtain ⟨hsz_m, hwr_m⟩ := setSlice_flat_sizes (m := st.vm.mem) (d := d) (data := blitBytesSlice (d.region st.vm.mem).data off_d buf so n) blit_size
    have hLive' : Live arch.profile a img ver cfg vmE bias ret thunk kR { vm := vm' } 0 s' :=
      answered_live hwf hroom himg hb0 ha0 hI0 hsp hp1 hEC hmC wD hwr hm' is'.tf is'.ac
        (is'.df.trans (hdfT.trans hB.df)) is'.shstk is'.rip (by rw [is'.gpr]; exact hsp')
        (by rw [is'.gpr, kg' rbp (by decide), hrbpT])
        (fun i => by
          match i with
          | ⟨0, _⟩ =>
            show s'.cpu.gpr.get rbx = (vm'.getReg 0).toBitVec
            rw [is'.gpr, hr0', show vm'.getReg 0 = st.vm.getReg 1 from
              vmState_getReg_setReg_self st.vm 0 _ (by show 0 < _; have := hB.rel.1.1.2.1; omega)]
          | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ | ⟨7, _⟩ | ⟨8, _⟩ | ⟨9, _⟩ =>
            rw [is'.gpr, kg' (hostReg _) (by decide +revert), hregT _]
            show _ = ((st.vm.setReg 0 _).getReg _).toBitVec
            rw [vmState_getReg_setReg_ne st.vm 0 _ _ (by decide +revert)])
        (by rw [is'.gpr, h15', hcuT]; exact r15_sub_eq st.vm.cu 14 (by decide))
        ⟨by show 11 ≤ (st.vm.setReg 0 _).regs.size; simp only [VmState.setReg, Array.set!_eq_setIfInBounds, Array.size_setIfInBounds]; exact hB.rel.1.1.2.1, rfl,
         vmState_getReg_setReg_ne st.vm 0 10 _ (by decide)⟩
        hlay_m
    exact ExecReach.refl (.inr (.inr ⟨5, vm', by decide, hgp, rfl, rfl, rfl, hsz_m .stack, hwr_m, hLive'⟩))
  | filled hk sC D n hlv hdep_lt hcu_ok hn0 hn_lt hr3 frC hpkC hmC hEC wD
      g' mem' vec' cf' zf' is' fr' hv' kg' hsp' hr0' hr2' h15' =>
    have hlv0 : (oracleEnv a).field64 s0.proc.mm.mem 0xC0 = memLeaveWord := by
      have hctx_eq : rd64 sT.proc.mm.mem (a.ctx.add 0xC0) = rd64 s0.proc.mm.mem (a.ctx.add 0xC0) :=
        refW_load_ctx hwf (by omega) (hwT.mono fun _ => zone_sub_refW (Nat.le_refl _)) (by decide)
      exact hctx_eq.symm.trans hlv
    obtain ⟨c, hcv, hsys⟩ := hmem (hI0.mapped.leave hlv0)
    have hcu16 : (16 : Int) ≤ st.vm.cu.toInt := cu_of_r15 hcu (by rw [← hcuT]; exact hcu_ok) (by decide)
    have hr1T : sT.cpu.gpr.get rdi = (st.vm.getReg 1).toBitVec := hregT ⟨1, by decide⟩
    have hr2T : sT.cpu.gpr.get rsi = (st.vm.getReg 2).toBitVec := hregT ⟨2, by decide⟩
    have hr3T : sT.cpu.gpr.get r8 = (st.vm.getReg 3).toBitVec := hregT ⟨3, by decide⟩
    rw [hr1T] at wD hr0'
    rw [hr2T] at hv' hr2'
    rw [hr3T] at hr3
    have hr3' : (st.vm.getReg 3).toNat = n := hr3
    obtain ⟨d, off_d, L_d, hwr_d, hoff_d, hv_d, hD_eq, hfit_d⟩ := write_slice hmC hgap wD hn0 hr3'
    let m' := st.vm.mem.setSlice d (fillBytes (d.region st.vm.mem).data off_d n (st.vm.getReg 2).toUInt8)
    let vm2 : VmState := { ((calledVm ir st k.callee.toNat).setReg 6 (st.vm.getReg 1)).setReg 2 (st.vm.getReg 2 &&& 255) with
      cu := st.vm.cu - 4, pc := k.callee.toNat + 3 }
    have hvm2_regs : vm2.getReg 1 = st.vm.getReg 1 ∧ vm2.getReg 2 = (st.vm.getReg 2 &&& 255) ∧ vm2.getReg 3 = st.vm.getReg 3 := by
      refine ⟨?_, ?_, ?_⟩
      · exact (vmState_getReg_setReg_ne _ 2 1 _ (by decide)).trans
          ((vmState_getReg_setReg_ne _ 6 1 _ (by decide)).trans (vmState_getReg_setReg_ne st.vm 10 1 _ (by decide)))
      · exact vmState_getReg_setReg_self _ 2 _ (by simp [calledVm, VmState.setReg, Array.set!_eq_setIfInBounds, Array.size_setIfInBounds]; have := hB.rel.1.1.2.1; omega)
      · exact (vmState_getReg_setReg_ne _ 2 3 _ (by decide)).trans
          ((vmState_getReg_setReg_ne _ 6 3 _ (by decide)).trans (vmState_getReg_setReg_ne st.vm 10 3 _ (by decide)))
    have hbyte_eq : (st.vm.getReg 2 &&& 255).toUInt8 = (st.vm.getReg 2).toUInt8 := by
      apply UInt8.eq_of_toBitVec_eq
      show ((st.vm.getReg 2).toBitVec &&& (255 : UInt64).toBitVec).setWidth 8 = (st.vm.getReg 2).toBitVec.setWidth 8
      apply BitVec.eq_of_toNat_eq
      have h255 : (255 : UInt64).toBitVec.toNat = 2 ^ 8 - 1 := rfl
      simp only [BitVec.toNat_setWidth, BitVec.toNat_and, h255, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod]
    have hu2 : consumeCu vm2 (memOpCuCost (vm2.getReg 3)) = some { vm2 with cu := vm2.cu - 10 } :=
      units_ok (by show 0 ≤ (st.vm.cu - Int64.ofInt (4 : Nat)).toInt; rw [int64_sub_toInt (d := 4) (by omega) (by decide)]; omega)
        (by show 10 ≤ (st.vm.cu - Int64.ofInt (4 : Nat)).toUInt64.toNat; rw [int64_sub_toUInt64_toNat (d := 4) (by omega) (by decide)]; omega)
        (by rw [hvm2_regs.2.2, hr3']; exact hn_lt)
    have hne3 : (vm2.getReg 3 == 0) = false := by
      rw [hvm2_regs.2.2, beq_eq_false_iff_ne]; intro e; rw [e] at hr3'; simp at hr3'; omega
    have hfill : fillGuestSlice c.vm vm2.mem (vm2.getReg 1) (vm2.getReg 3) (vm2.getReg 2).toUInt8 = some m' := by
      unfold fillGuestSlice
      rw [hcv, hne3, show vm2.mem = st.vm.mem from rfl, hvm2_regs.1, hvm2_regs.2.1, hvm2_regs.2.2, hbyte_eq, L_d]
      simp only [Bool.false_eq_true, ↓reduceIte, hwr_d, hr3']
      rfl
    have hsol : solanaBuiltinSyscallHandler c SYS_SOL_MEMSET vm2 = .cont (answer vm2 m') := by
      simp only [solanaBuiltinSyscallHandler, show (SYS_SOL_MEMSET == SYS_ABORT) = false by decide,
        show (SYS_SOL_MEMSET == SYS_SOL_PANIC) = false by decide, show (SYS_SOL_MEMSET == SYS_SOL_LOG) = false by decide,
        show (SYS_SOL_MEMSET == SYS_SOL_LOG_64) = false by decide, show (SYS_SOL_MEMSET == SYS_SOL_MEMCPY) = false by decide,
        show (SYS_SOL_MEMSET == SYS_SOL_MEMMOVE) = false by decide, show (SYS_SOL_MEMSET == SYS_SOL_LOG_COMPUTE_UNITS) = false by decide,
        BEq.rfl, Bool.or_self, Bool.false_eq_true, ↓reduceIte, hu2, hfill]; rfl
    have hgp := wrapper_set_goes hcold hB.rel.1.1.2.1 hpc hop (by rwa [hk] at hshape) (by rw [hcfg]; exact hdep_lt) hcu16
      (hsys SYS_SOL_MEMSET (by decide) vm2 _ hsol)
    have hm' : GuestMapped ver arch.profile.feat (oracleEnv a) HL m' s' := by
      subst hD_eq
      refine mapped_setSlice (V := fun _ => (st.vm.getReg 2).toBitVec.setWidth 8) hmC hEC hv_d hfit_d
        (fillBytes_size _ off_d n (st.vm.getReg 2).toUInt8)
        (fun i hi => by rw [fill_get hoff_d, ite_eq_left (by omega)]; rfl)
        (fun j hj ho => by rw [fill_get hoff_d, ite_eq_right (by omega)])
        (is'.pkru.trans hpkC.symm) (by rw [is'.mem]; exact fr') (fun i hi => by rw [is'.mem]; exact hv' i hi)
    have hF : MemFrame (CallW a (q + 88) D n) s0.proc.mm.mem s'.proc.mm.mem := by
      rw [is'.mem]
      refine (hwT.frame.mono fun x hx => .inl (hx.elim (fun ⟨a1, a2⟩ => .inl ⟨by omega, by omega⟩) (fun ⟨h, _⟩ => Bool.noConfusion h))).trans
        ((frC.mono fun x hx => by
            unfold FastW StackBelow oracleEnv X64Abi.stackSpan at hx; dsimp only at hx
            exact hx.elim (fun ⟨a1, a2⟩ => .inl (.inl ⟨a1, by omega⟩)) (fun h => .inr (.inr h))).trans
          (fr'.mono fun _ hx => .inr (.inl hx)))
    have hwr : Wrote (CallW a (q + 88) D n) s0 s' := ⟨is'.pkru.trans hwT.pkru, hF⟩
    have hret_sT : rd64 sT.proc.mm.mem (Addr.add (oracleEnv a).stack.base (q + 104)) = a.codeBase.add kR :=
      hfactT (.w64 (.stk (q + 104)) (a.codeBase.add kR)) (by kmem)
    rw [hret_sT] at is'
    let vm' := { (st.vm.setReg 2 (st.vm.getReg 2 &&& 255)).setReg 0 (st.vm.getReg 1) with
      cu := st.vm.cu - 16, mem := m', pc := st.vm.pc + 1 }
    have hlay_m : ExtMemLayoutEq st.vm.mem m' := extMemLayoutEq_setSlice (fillBytes_size _ _ _ _)
    obtain ⟨hsz_m, hwr_m⟩ := setSlice_flat_sizes (m := st.vm.mem) (d := d) (data := fillBytes (d.region st.vm.mem).data off_d n (st.vm.getReg 2).toUInt8) (fillBytes_size _ _ _ _)
    have hLive' : Live arch.profile a img ver cfg vmE bias ret thunk kR { vm := vm' } 0 s' :=
      answered_live hwf hroom himg hb0 ha0 hI0 hsp hp1 hEC hmC wD hwr hm' is'.tf is'.ac
        (is'.df.trans (hdfT.trans hB.df)) is'.shstk is'.rip (by rw [is'.gpr]; exact hsp')
        (by rw [is'.gpr, kg' rbp (by decide), hrbpT])
        (fun i => by
          match i with
          | ⟨0, _⟩ =>
            show s'.cpu.gpr.get rbx = (vm'.getReg 0).toBitVec
            rw [is'.gpr, hr0', show vm'.getReg 0 = st.vm.getReg 1 from
              vmState_getReg_setReg_self _ 0 _ (by simp [VmState.setReg, Array.set!_eq_setIfInBounds, Array.size_setIfInBounds]; have := hB.rel.1.1.2.1; omega)]
          | ⟨2, _⟩ =>
            show s'.cpu.gpr.get rsi = (vm'.getReg 2).toBitVec
            rw [is'.gpr, hr2']
            have e2 : vm'.getReg 2 = st.vm.getReg 2 &&& 255 :=
              (vmState_getReg_setReg_ne _ 0 2 _ (by decide)).trans (vmState_getReg_setReg_self st.vm 2 _ (by show 2 < _; have := hB.rel.1.1.2.1; omega))
            rw [e2]; rfl
          | ⟨1, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ | ⟨7, _⟩ | ⟨8, _⟩ | ⟨9, _⟩ =>
            rw [is'.gpr, kg' (hostReg _) (by decide +revert), hregT _]
            show _ = (((st.vm.setReg 2 _).setReg 0 _).getReg _).toBitVec
            rw [vmState_getReg_setReg_ne _ 0 _ _ (by decide +revert), vmState_getReg_setReg_ne st.vm 2 _ _ (by decide +revert)])
        (by rw [is'.gpr, h15', hcuT]; exact r15_sub_eq st.vm.cu 15 (by decide))
        ⟨by show 11 ≤ ((st.vm.setReg 2 _).setReg 0 _).regs.size; simp only [VmState.setReg, Array.set!_eq_setIfInBounds, Array.size_setIfInBounds]; exact hB.rel.1.1.2.1, rfl,
         (vmState_getReg_setReg_ne _ 0 10 _ (by decide)).trans (vmState_getReg_setReg_ne st.vm 2 10 _ (by decide))⟩
        hlay_m
    exact ExecReach.refl (.inr (.inr ⟨6, vm', by decide, hgp, rfl, rfl, rfl, hsz_m .stack, hwr_m, hLive'⟩))
  | compared hk sC A B D_res n r hlv hdep_lt hcu_ok halign hn0 hn_lt hr3
      frC hpkC hmC hEC wA wB wR g' mem1 mem2 mem3 vec' cf' zf'
      fr1 hz1 hdiff fr2 hv2 fr3 is' kg' hsp' hr0' hr4' h15' =>
    have hlv0 : (oracleEnv a).field64 s0.proc.mm.mem 0xC0 = memLeaveWord := by
      have hctx_eq : rd64 sT.proc.mm.mem (a.ctx.add 0xC0) = rd64 s0.proc.mm.mem (a.ctx.add 0xC0) :=
        refW_load_ctx hwf (by omega) (hwT.mono fun _ => zone_sub_refW (Nat.le_refl _)) (by decide)
      exact hctx_eq.symm.trans hlv
    obtain ⟨c, hcv, hsys⟩ := hmem (hI0.mapped.leave hlv0)
    have hcu19 : (19 : Int) ≤ st.vm.cu.toInt := cu_of_r15 hcu (by rw [← hcuT]; exact hcu_ok) (by decide)
    have hr1T : sT.cpu.gpr.get rdi = (st.vm.getReg 1).toBitVec := hregT ⟨1, by decide⟩
    have hr2T : sT.cpu.gpr.get rsi = (st.vm.getReg 2).toBitVec := hregT ⟨2, by decide⟩
    have hr3T : sT.cpu.gpr.get r8 = (st.vm.getReg 3).toBitVec := hregT ⟨3, by decide⟩
    rw [hr1T] at wA; rw [hr2T] at wB; rw [hr3T] at hr3
    have hr3' : (st.vm.getReg 3).toNat = n := hr3
    -- 1. Zero-store at [r10 + 4092]: `storeWithCfg = some mem1_g` and `GuestMapped ... mem1_g s1`
    obtain ⟨mem1_g, sp1, o1, hclear_cfg, hD_sp, hS1⟩ :=
      wR.store hmC hEC hgap (δ := 0) (w := .b4) (addr := st.vm.getReg 10 + 4092) (by decide) (by omega) (0 : UInt64)
    have hD_sp' : D_res = Addr.add sp1.base o1 := by simpa [addr_add_zero] using hD_sp
    let s1_ref : State := sC.withMem (writeBytes sC.proc.mm.mem (Addr.add sp1.base o1) (toBytesLE (0 : UInt64).toBitVec 4))
    have hm1_ref : GuestMapped ver arch.profile.feat (oracleEnv a) HL mem1_g s1_ref :=
      hS1.done s1_ref rfl rfl
    let s1 : State := sC.withMem mem1
    have hcan1 : sp1.canonicalLa48 := hmC.owned_canon sp1 hS1.owns
    have hfits1 : o1 + 4 ≤ sp1.len := hS1.fits
    have hnw1 : D_res.toNat + 4 ≤ 2 ^ 47 := by
      rw [hD_sp', span_add_toNat hcan1 (by omega)]
      unfold HostSpan.canonicalLa48 la48UserLimit at hcan1; omega
    have hmap1 : ∀ j, j < 4 → (sC.proc.mm.mem.map (pageOf (D_res.add j))).isSome = true := fun j hj => by
      rw [hD_sp', addr_add_add]
      exact x86_mapped_of_check_none ((hmC.owned_read sp1 hS1.owns) (o1 + j) (by omega)).2
    have hlen4 : (toBytesLE (0 : UInt64).toBitVec 4).length = 4 := zellicX86_toBytesLE_length _ 4
    have hmem1_eq : ∀ x, mem1.readByte x = s1_ref.proc.mm.mem.readByte x := fun x => by
      by_cases hx : InBuf D_res 4 x
      · obtain ⟨i, hi, rfl⟩ := hx
        rw [hz1 i hi]
        show 0 = (writeBytes sC.proc.mm.mem (Addr.add sp1.base o1) (toBytesLE (0 : UInt64).toBitVec 4)).readByte (D_res.add i)
        rw [← hD_sp', x86_readByte_writeBytes_hit _ _ _ i (by omega) hEC.noalias (by rw [hlen4]; omega) (hmap1 i hi)]
        have h0s : toBytesLE (0 : UInt64).toBitVec 4 = [0#8, 0#8, 0#8, 0#8] := rfl
        simp only [h0s]
        match i, hi with | 0, _ | 1, _ | 2, _ | 3, _ => rfl
      · rw [fr1.read x hx]
        symm
        show (writeBytes sC.proc.mm.mem (Addr.add sp1.base o1) (toBytesLE (0 : UInt64).toBitVec 4)).readByte x = _
        rw [← hD_sp']
        exact x86_readByte_writeBytes_other _ _ _ _ hEC.noalias fun i hi heq =>
          hx ⟨i, by rw [hlen4] at hi; exact hi, heq⟩
    have hW1 : X64StoreFaultGuest.WroteIn sC s1_ref sp1 o1 (toBytesLE (0 : UInt64).toBitVec 4) :=
      ⟨rfl, rfl, by rw [hlen4]; exact hfits1⟩
    have hEC1_ref : EnvOk arch.profile.feat (oracleEnv a) s1_ref :=
      X64StoreFaultGuest.WroteIn.envOk hW1 hEC
    have hm1 : GuestMapped ver arch.profile.feat (oracleEnv a) HL mem1_g s1 :=
      hm1_ref.frame hEC1_ref rfl (fun f pk acc x => by
        show mem1.check f pk acc x = s1_ref.proc.mm.mem.check f pk acc x
        rw [fr1.check, hW1.check hEC.noalias])
        (fun x _ => hmem1_eq x)
    have hEC1 : EnvOk arch.profile.feat (oracleEnv a) s1 :=
      { hEC1_ref with
        noalias := fr1.noalias
        ctx_read := fun i hi => ⟨(hEC1_ref.ctx_read i hi).1, by
          show mem1.check _ _ _ _ = none; rw [fr1.check]; exact (hEC.ctx_read i hi).2⟩
        ctx_write := fun i hi => ⟨(hEC1_ref.ctx_write i hi).1, by
          show mem1.check _ _ _ _ = none; rw [fr1.check]; exact (hEC.ctx_write i hi).2⟩
        stack_read := fun i hi => ⟨(hEC1_ref.stack_read i hi).1, by
          show mem1.check _ _ _ _ = none; rw [fr1.check]; exact (hEC.stack_read i hi).2⟩
        stack_write := fun i hi => ⟨(hEC1_ref.stack_write i hi).1, by
          show mem1.check _ _ _ _ = none; rw [fr1.check]; exact (hEC.stack_write i hi).2⟩ }
    -- 2. Compare `A` vs `B` in `mem1_g`, write `r` to `[r10 + 4092]` -> `mem2_g`
    have wA1 : WinPtr HL mem1_g (st.vm.getReg 1).toNat n false A := wA.layout hS1.layout
    have wB1 : WinPtr HL mem1_g (st.vm.getReg 2).toNat n false B := wB.layout hS1.layout
    have wR1 : WinPtr HL mem1_g (st.vm.getReg 10 + 4092).toNat 4 true D_res := wR.layout hS1.layout
    obtain ⟨b1, oA, R1, -, q1⟩ := read_slice hm1 hgap wA1 hn0 hr3'
    obtain ⟨b2, oB, R2, -, q2⟩ := read_slice hm1 hgap wB1 hn0 hr3'
    obtain ⟨d_r, off_r, L_r, hwr_r, hoff_r, hv_r, hD_r, hfit_r⟩ := write_slice (len := 4) hm1 hgap wR1 (by omega) rfl
    have hr_cmp := diff_is hdiff q1 q2
    let mem2_g := mem1_g.setSlice d_r (blitBytesSlice (d_r.region mem1_g).data off_r
      (le32Bytes (compareBytesDiffAt b1 oA b2 oB n).toUInt32) 0 4)
    let vm2 : VmState := { (calledVm ir st k.callee.toNat).setReg 4 (st.vm.getReg 10 + 4092) with
      cu := st.vm.cu - 5, mem := mem1_g, pc := k.callee.toNat + 4 }
    have hvm2_regs : vm2.getReg 1 = st.vm.getReg 1 ∧ vm2.getReg 2 = st.vm.getReg 2 ∧
        vm2.getReg 3 = st.vm.getReg 3 ∧ vm2.getReg 4 = st.vm.getReg 10 + 4092 := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · exact (vmState_getReg_setReg_ne _ 4 1 _ (by decide)).trans (vmState_getReg_setReg_ne st.vm 10 1 _ (by decide))
      · exact (vmState_getReg_setReg_ne _ 4 2 _ (by decide)).trans (vmState_getReg_setReg_ne st.vm 10 2 _ (by decide))
      · exact (vmState_getReg_setReg_ne _ 4 3 _ (by decide)).trans (vmState_getReg_setReg_ne st.vm 10 3 _ (by decide))
      · exact vmState_getReg_setReg_self _ 4 _ (by simp [calledVm, VmState.setReg, Array.set!_eq_setIfInBounds, Array.size_setIfInBounds]; have := hB.rel.1.1.2.1; omega)
    have hu2 : consumeCu vm2 (memOpCuCost (vm2.getReg 3)) = some { vm2 with cu := vm2.cu - 10 } :=
      units_ok (by show 0 ≤ (st.vm.cu - Int64.ofInt (5 : Nat)).toInt; rw [int64_sub_toInt (d := 5) (by omega) (by decide)]; omega)
        (by show 10 ≤ (st.vm.cu - Int64.ofInt (5 : Nat)).toUInt64.toNat; rw [int64_sub_toUInt64_toNat (d := 5) (by omega) (by decide)]; omega)
        (by rw [hvm2_regs.2.2.1, hr3']; exact hn_lt)
    have hs4 : (le32Bytes (compareBytesDiffAt b1 oA b2 oB n).toUInt32).size = 4 := rfl
    have hwrite : writeGuestSlice c.vm vm2.mem (vm2.getReg 4)
        (le32Bytes (compareBytesDiffAt b1 oA b2 oB (vm2.getReg 3).toNat).toUInt32) = some mem2_g := by
      rw [hcv, show vm2.mem = mem1_g from rfl, hvm2_regs.2.2.2, hvm2_regs.2.2.1, hr3']
      unfold writeGuestSlice blitGuestSliceFrom
      rw [hs4]
      simp only [show ((4 : Nat) == 0) = false by decide, show ¬ (4 ≥ UInt64.size) by decide,
        show (UInt64.ofNat 4 == 0) = false by decide, show UInt64.ofNat 4 = (4 : UInt64) from rfl,
        show ((4 : UInt64) == 0) = false by decide, L_r, Bool.false_eq_true, ↓reduceIte, hwr_r,
        show (4 : UInt64).toNat = 4 from rfl]
      rfl
    have hal : hostAligned c vm2.mem (vm2.getReg 4) 4 4 = true := by
      unfold hostAligned hostOffset
      rw [hcv, show vm2.mem = mem1_g from rfl, hvm2_regs.2.2.2]
      obtain ⟨_, _, _, hlo_s, hhi_s⟩ := nextFrame_bounds hbum hgap_ir hfs_ir (hFS hbum) hsysWf hregs0 hfr0 hcov' hreach
        hstk.1 (by rw [hcfg]; exact hdep_lt) (hver ▸ hI0.mapped)
      obtain ⟨⟨hvs, hss_eq, _⟩, _⟩ := hS1.layout
      have hstk_bounds : mem1_g.stack.vaddr.toNat ≤ (st.vm.getReg 10 + 4092).toNat ∧
          (st.vm.getReg 10 + 4092).toNat - mem1_g.stack.vaddr.toNat + 4 ≤ mem1_g.stack.data.size := by
        rw [← hvs, ← hss_eq]; exact ⟨hlo_s, hhi_s⟩
      have hsv : mem1_g.stack.vaddr.toNat = 2 * 2 ^ 32 := by
        rw [show mem1_g.stack.vaddr = _ from hm1.flat_vaddr .stack (by decide)]; rfl
      rw [slice_flat hgap, offset_hit (r := mem1_g.stack) (len := 4) hstk_bounds.1 hstk_bounds.2]
      simp only [Bool.or_eq_true, beq_iff_eq]
      refine .inr ?_
      have h4092_mod : (st.vm.getReg 10 + 4092).toNat % 4 = 0 := by
        rw [UInt64.toNat_add]
        have : (4092 : UInt64).toNat = 4092 := rfl
        rw [this]
        have := Nat.mod_mod_of_dvd ((st.vm.getReg 10).toNat + 4092) (show 4 ∣ 2 ^ 64 by decide)
        omega
      omega
    have hsol : solanaBuiltinSyscallHandler c SYS_SOL_MEMCMP vm2 = .cont (answer vm2 mem2_g) := by
      have hR1' : resolveReadSlice c.vm vm2.mem (vm2.getReg 1) (vm2.getReg 3) = some (b1, oA) := by
        rw [hcv, hvm2_regs.1, hvm2_regs.2.2.1]; exact R1
      have hR2' : resolveReadSlice c.vm vm2.mem (vm2.getReg 2) (vm2.getReg 3) = some (b2, oB) := by
        rw [hcv, hvm2_regs.2.1, hvm2_regs.2.2.1]; exact R2
      simp only [solanaBuiltinSyscallHandler, show (SYS_SOL_MEMCMP == SYS_ABORT) = false by decide,
        show (SYS_SOL_MEMCMP == SYS_SOL_PANIC) = false by decide, show (SYS_SOL_MEMCMP == SYS_SOL_LOG) = false by decide,
        show (SYS_SOL_MEMCMP == SYS_SOL_LOG_64) = false by decide, show (SYS_SOL_MEMCMP == SYS_SOL_MEMCPY) = false by decide,
        show (SYS_SOL_MEMCMP == SYS_SOL_MEMMOVE) = false by decide, show (SYS_SOL_MEMCMP == SYS_SOL_MEMSET) = false by decide,
        show (SYS_SOL_MEMCMP == SYS_SOL_LOG_COMPUTE_UNITS) = false by decide,
        BEq.rfl, Bool.or_self, Bool.false_eq_true, ↓reduceIte, hu2, hR1', hR2', hwrite, hal, Bool.not_true]; rfl
    -- 3. `GuestMapped` for `mem2_g` at `s2 := sC.withMem mem2` and then at `s'` across `fr3`
    let s2 : State := sC.withMem mem2
    have hm2 : GuestMapped ver arch.profile.feat (oracleEnv a) HL mem2_g s2 := by
      have hD_r' : D_res = Addr.add (span HL mem1_g (ownerOf d_r)).base off_r := hD_r
      refine mapped_setSlice (s := s1) (s' := s2) (V := fun i => (r >>> (8 * i)).setWidth 8) hm1 hEC1 hv_r hfit_r blit_size
        (fun i hi => by rw [blit_in (by rw [hs4]; omega) hoff_r hi, Nat.zero_add, le32_get _ hi, hr_cmp])
        (fun j hj ho => blit_out (by rw [hs4]; omega) hoff_r (by rw [blit_size] at hj; exact hj) ho)
        rfl (by rw [← hD_r']; exact fr2) (fun i hi => by rw [← hD_r']; exact hv2 i hi)
    have hEC2 : EnvOk arch.profile.feat (oracleEnv a) s2 :=
      { hEC1 with
        noalias := fr2.noalias
        ctx_read := fun i hi => ⟨(hEC1.ctx_read i hi).1, by show mem2.check _ _ _ _ = none; rw [fr2.check]; exact (hEC1.ctx_read i hi).2⟩
        ctx_write := fun i hi => ⟨(hEC1.ctx_write i hi).1, by show mem2.check _ _ _ _ = none; rw [fr2.check]; exact (hEC1.ctx_write i hi).2⟩
        stack_read := fun i hi => ⟨(hEC1.stack_read i hi).1, by show mem2.check _ _ _ _ = none; rw [fr2.check]; exact (hEC1.stack_read i hi).2⟩
        stack_write := fun i hi => ⟨(hEC1.stack_write i hi).1, by show mem2.check _ _ _ _ = none; rw [fr2.check]; exact (hEC1.stack_write i hi).2⟩ }
    have hm3 : GuestMapped ver arch.profile.feat (oracleEnv a) HL mem2_g s' :=
      hm2.frame hEC2 (is'.pkru.trans hpkC.symm) (by rw [is'.mem]; exact fr3.check) fun x hx => by
        rw [is'.mem]
        exact fr3.read x fun hfw => refW_not_mapped (p := q + 104) hwf (by omega) hEC2 hm2 hx (fastW_sub_refW (by omega) hfw)
    -- 4. Load result word `r` from `mem2_g` via `WinPtr.load`
    have hex2 : ExtMemLayoutEq mem1_g mem2_g := extMemLayoutEq_setSlice blit_size
    have wR2 : WinPtr HL mem2_g (st.vm.getReg 10 + 4092).toNat 4 true D_res := wR1.layout hex2
    obtain ⟨v_res, hload_cfg, -, hv_res⟩ := wR2.load hm2 hgap (δ := 0) (w := .b4) (addr := st.vm.getReg 10 + 4092) (by decide) (by omega)
    rw [addr_add_zero] at hv_res
    change (ofBytesLE 32 (readBytes s2.proc.mm.mem D_res 4)).setWidth 64 = v_res.toBitVec at hv_res
    have hv_eq : v_res = (Int32.ofUInt32 (UInt32.ofBitVec r)).toUInt32.toUInt64 := by
      apply UInt64.eq_of_toBitVec_eq
      rw [← hv_res]
      show (ofBytesLE 32 (readBytes mem2 D_res 4)).setWidth 64 = _
      rw [ofBytesLE_4_bytes r hv2]
      rfl
    rw [hv_eq] at hload_cfg
    obtain ⟨steps, hgp⟩ := wrapper_cmp_goes hcold hB.rel.1.1.2.1 hpc hop (by rwa [hk] at hshape) hbum hgap_ir hfs_ir
      (by rw [hcfg]; exact hdep_lt) hcu19 (by rw [hcfg]; exact hclear_cfg)
      (hsys SYS_SOL_MEMCMP (by decide) vm2 _ hsol) (by rw [hcfg]; exact hload_cfg)
    have hsteps_pos : 1 ≤ steps := by
      by_cases h0 : steps = 0
      · subst h0
        have h_eq := gpath_zero_eq hgp
        have hcu_eq := congrArg (fun x : PackedIrState => x.vm.cu.toInt) h_eq
        dsimp only [PackedIrState.clearWins] at hcu_eq
        rw [show (st.vm.cu - 19).toInt = (st.vm.cu - Int64.ofInt (19 : Nat)).toInt from rfl,
            int64_sub_toInt (d := 19) (by omega) (by decide)] at hcu_eq
        omega
      · omega
    -- 5. Combine frames into `CallW a (q + 88) D_res 4` and construct `Live`
    have hF : MemFrame (CallW a (q + 88) D_res 4) s0.proc.mm.mem s'.proc.mm.mem := by
      rw [is'.mem]
      refine (hwT.frame.mono fun x hx => .inl (hx.elim (fun ⟨a1, a2⟩ => .inl ⟨by omega, by omega⟩) (fun ⟨h, _⟩ => Bool.noConfusion h))).trans
        ((frC.mono fun x hx => by
            unfold FastW StackBelow oracleEnv X64Abi.stackSpan at hx; dsimp only at hx
            exact hx.elim (fun ⟨a1, a2⟩ => .inl (.inl ⟨a1, by omega⟩)) (fun h => .inr (.inr h))).trans
          (((fr1.trans fr2).mono fun _ hx => .inr (.inl hx)).trans
            (fr3.mono fun x hx => by
              unfold FastW StackBelow oracleEnv X64Abi.stackSpan at hx; dsimp only at hx
              exact hx.elim (fun ⟨a1, a2⟩ => .inl (.inl ⟨a1, by omega⟩)) (fun h => .inr (.inr h)))))
    have hwr : Wrote (CallW a (q + 88) D_res 4) s0 s' := ⟨is'.pkru.trans hwT.pkru, hF⟩
    have hret_sT : rd64 sT.proc.mm.mem (Addr.add (oracleEnv a).stack.base (q + 104)) = a.codeBase.add kR :=
      hfactT (.w64 (.stk (q + 104)) (a.codeBase.add kR)) (by kmem)
    rw [hret_sT] at is'
    let vm' := { (st.vm.setReg 4 (st.vm.getReg 10 + 4092)).setReg 0 (sext32To64 (Int32.ofUInt32 (UInt32.ofBitVec r))) with
      cu := st.vm.cu - 19, mem := mem2_g, pc := st.vm.pc + 1 }
    have hex_all : ExtMemLayoutEq st.vm.mem mem2_g := extMemLayoutEq_trans hS1.layout hex2
    have ⟨⟨_, hsz_s, hwr_s, _, hsz_i, _, _, hsz_h, _, _, hsz_r, _⟩, _⟩ := hex_all
    have hsz_m : ∀ rid, (getRegion mem2_g rid).data.size = (getRegion st.vm.mem rid).data.size :=
      fun rid => by cases rid <;> simp [getRegion, hsz_s, hsz_i, hsz_h, hsz_r]
    have hwr_m : mem2_g.stack.writable = st.vm.mem.stack.writable := hwr_s.symm
    have hLive' : Live arch.profile a img ver cfg vmE bias ret thunk kR { vm := vm' } 0 s' :=
      answered_live hwf hroom himg hb0 ha0 hI0 hsp hp1 hEC hmC wR hwr hm3 is'.tf is'.ac
        (is'.df.trans (hdfT.trans hB.df)) is'.shstk is'.rip (by rw [is'.gpr]; exact hsp')
        (by rw [is'.gpr, kg' rbp (by decide), hrbpT])
        (fun i => by
          match i with
          | ⟨0, _⟩ =>
            show s'.cpu.gpr.get rbx = (vm'.getReg 0).toBitVec
            rw [is'.gpr, hr0', show vm'.getReg 0 = sext32To64 (Int32.ofUInt32 (UInt32.ofBitVec r)) from
              vmState_getReg_setReg_self _ 0 _ (by simp [VmState.setReg, Array.set!_eq_setIfInBounds, Array.size_setIfInBounds]; have := hB.rel.1.1.2.1; omega), sext32To64_of_bv]
          | ⟨4, _⟩ =>
            show s'.cpu.gpr.get r9 = (vm'.getReg 4).toBitVec
            rw [is'.gpr, hr4']
            have e4 : vm'.getReg 4 = st.vm.getReg 10 + 4092 :=
              (vmState_getReg_setReg_ne _ 0 4 _ (by decide)).trans (vmState_getReg_setReg_self st.vm 4 _ (by show 4 < _; have := hB.rel.1.1.2.1; omega))
            rw [e4]
          | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ | ⟨7, _⟩ | ⟨8, _⟩ | ⟨9, _⟩ =>
            rw [is'.gpr, kg' (hostReg _) (by decide +revert), hregT _]
            show _ = (((st.vm.setReg 4 _).setReg 0 _).getReg _).toBitVec
            rw [vmState_getReg_setReg_ne _ 0 _ _ (by decide +revert), vmState_getReg_setReg_ne st.vm 4 _ _ (by decide +revert)])
        (by rw [is'.gpr, h15', hcuT]; exact r15_sub_eq st.vm.cu 18 (by decide))
        ⟨by show 11 ≤ ((st.vm.setReg 4 _).setReg 0 _).regs.size; simp only [VmState.setReg, Array.set!_eq_setIfInBounds, Array.size_setIfInBounds]; exact hB.rel.1.1.2.1, rfl,
         (vmState_getReg_setReg_ne _ 0 10 _ (by decide)).trans (vmState_getReg_setReg_ne st.vm 4 10 _ (by decide))⟩
        hex_all
    exact ExecReach.refl (.inr (.inr ⟨steps, vm', hsteps_pos, hgp, rfl, rfl, rfl, hsz_m .stack, hwr_m, hLive'⟩))

end Sim

#trjitt_verify_axioms nextFrame_winPtr
#trjitt_verify_axioms memCall_live

end Trjitt.Backend.X64MemCall
