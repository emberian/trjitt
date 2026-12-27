import Trjitt.Backend.X64OpSimLatch
import Trjitt.Ir.OperandWf

/-!
# `fusedCmpBranch` on x86-64

`fused_emitX64Op` is the simulation of a fused ALU-and-branch, for every ALU op an
operand-well-formed program can put in one, both widths, immediate and register operands,
sources in `r0..r10`, any spill flags and any signed outstanding debit. A completed span consumes two guest units.

A writing op runs its ALU half first. The slot theorems of `X64OpSimAluAll` and
`X64OpSimDivMacro` are about a program whose slot is that ALU op, so the half is read off the
one-slot program `aluIr`. The branch then reads the compare that follows, or, when
`fusedFlagsExact` holds, the flags of the ALU instruction (`exact_dec`). The test `and` writes no
guest register. A dividing half can also trap, at the first unit, to either of its stubs.
-/

namespace Trjitt.Backend.X64OpSimFused

open ZellicX86
open Trjitt.Sbpf
open Trjitt.Ir
open Trjitt.Tactics
open Trjitt.Tactics.ZellicX86Sim
open Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Encoder
open Trjitt.Emit.X64Step
open Trjitt.Emit.X64Stepper
open Trjitt.Emit.MemAndCallSim
open Trjitt.Backend
open Trjitt.Backend.BitVecBridges
open Trjitt.Backend.X64IsaLemmas
open Trjitt.Backend.X64CodeBuf
open Trjitt.Backend.X64EmitOps
open Trjitt.Backend.X64Emit
open Trjitt.Backend.X64Proofs
open Trjitt.Backend.X64Adequacy (load64)
open Trjitt.Backend.TargetCfgSim
open Trjitt.Backend.CodeSep
open Trjitt.Backend.X64Rel
open Trjitt.Backend.X64XmmProofs
open Trjitt.Backend.CfgTraceSim
open Trjitt.Backend.X64SliceSim
open Trjitt.Backend.X64BranchSites
open Trjitt.Backend.X64OpSim
open Trjitt.Backend.X64OpSimMacro
open Trjitt.Backend.X64OpSimTrap
open Trjitt.Backend.X64OpSimAlu32
open Trjitt.Backend.X64RunKit
open Trjitt.Backend.X64ConstDivSeq
open Trjitt.Backend.X64OpSimDivMacro
open Trjitt.Backend.X64OpSimAluAll
open Trjitt.Backend.X64CondBranch
open Trjitt.Backend.X64OpSimLatch
open Trjitt.Backend.X64FusedTest (low32_toUInt64)
open Trjitt.Emit.ConstDiv
open Trjitt.Ir (alu32OpOk alu64RegOpOk)
open Trjitt.Backend.Arm64OpSim (stepPackedIr_alu64Reg)
open Trjitt.Backend.Arm64SliceSim (wrote charged stepPackedIr_hot guest_alu64Imm)

/-! ## A program whose slot is the ALU half -/

/-- The ALU half of a fused op as a slot of its own. -/
def aluView (w32 isImm : Bool) (op : AluOp) (dst src : Sbpf.Reg) (imm : Int32) : IrOpView :=
  if w32 then (if isImm then .alu32Imm op dst imm else .alu32Reg op dst src)
  else (if isImm then .alu64Imm op dst imm else .alu64Reg op dst src)

/-- A program of version `ver` whose slot `pc` is `op`. -/
def aluIr (ver : Version) (pc : Nat) (op : IrOpView) : PackedIrProg :=
  PackedIrProg.setSlot
    { version := ver, entryPc := 0, numSlots := pc + 1
      slots := ⟨Array.replicate (16 * (pc + 1)) 0⟩
      leaders := default, rawText := ByteArray.empty } pc op

theorem aluIr_spec (ver : Version) (pc : Nat) (w32 isImm : Bool) (op : AluOp) (dst src : Sbpf.Reg)
    (imm : Int32) : let ir := aluIr ver pc (aluView w32 isImm op dst src imm)
    ir.version = ver ∧ ir.numSlots = pc + 1 ∧ ir.getSlot pc = aluView w32 isImm op dst src imm := by
  refine ⟨PackedIrProg.setSlot_version _ _ _, PackedIrProg.setSlot_numSlots _ _ _,
    PackedIrProg.getSlot_setSlot_self _ _ _ ?_ ?_⟩
  · show 16 * pc + 16 ≤ (Array.replicate (16 * (pc + 1)) (0 : UInt8)).size
    rw [Array.size_replicate]
    omega
  · unfold aluView
    cases w32 <;> cases isImm <;> trivial

/-- The two units a fused op charges, one after the other. -/
theorem cu_two (cu : Int64) : cu - 1 - 1 = cu - Int64.ofInt ((2 : Nat) : Int) := by
  apply Int64.toBitVec_inj.mp
  show cu.toBitVec - 1#64 - 1#64 = cu.toBitVec - 2#64
  rw [BitVec.sub_sub]
  rfl

/-! ## The guest step -/

/-- The operand a fused op's ALU half reads besides `dst`. -/
def fusedArg (vm : VmState) (isImm : Bool) (src : Sbpf.Reg) (imm : Int32) : UInt64 :=
  if isImm then sext32To64 imm else vm.getReg src

/-- The result of the ALU half. -/
def fusedVal (ver : Version) (vm : VmState) (w32 isImm : Bool) (op : AluOp) (dst src : Sbpf.Reg)
    (imm : Int32) : Option UInt64 :=
  if w32 then evalAlu32 ver op isImm (vm.getReg dst) (fusedArg vm isImm src imm)
  else evalAlu64 ver op isImm (vm.getReg dst) (fusedArg vm isImm src imm)

/-- The guest state after a fused op with result `v`. -/
def fusedNext (st : PackedIrState) (op : AluOp) (dst : Sbpf.Reg) (v : UInt64) (tgt : Nat) :
    PackedIrState :=
  PackedIrState.clearWins
    { st.vm with regs := if fusedWritesDst op then (st.vm.setReg dst v).regs else st.vm.regs,
                 cu := st.vm.cu - 1 - 1, pc := tgt } false

theorem guest_fused_cont {ir : PackedIrProg} {sys : SyscallHandler} {st : PackedIrState}
    {w32 isImm : Bool} {op : AluOp} {cond : JmpCond} {dst src : Sbpf.Reg} {brOff : Int16}
    {aluImm cmpImm : Int32} {v : UInt64}
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hop : ir.getSlot st.vm.pc = .fusedCmpBranch w32 isImm op cond dst src brOff aluImm cmpImm)
    (hv : fusedVal ir.version st.vm w32 isImm op dst src aluImm = some v)
    (hfund : (2 : Int) ≤ st.vm.cu.toInt) :
    ∃ short, stepPackedIr ir sys st = .contSpan 1 (fusedNext st op dst v
      (if jccW w32 cond v (sext32To64 cmpImm) then jumpTargetPc (st.vm.pc + 1) brOff
       else st.vm.pc + 2)) short :=
  guest_fused hcu hpc hcold hop hv hfund

theorem guest_fused_trap {ir : PackedIrProg} {sys : SyscallHandler} {st : PackedIrState}
    {w32 isImm : Bool} {op : AluOp} {cond : JmpCond} {dst src : Sbpf.Reg} {brOff : Int16}
    {aluImm cmpImm : Int32}
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hop : ir.getSlot st.vm.pc = .fusedCmpBranch w32 isImm op cond dst src brOff aluImm cmpImm)
    (hv : fusedVal ir.version st.vm w32 isImm op dst src aluImm = none) :
    stepPackedIr ir sys st = .halt .divByZeroOrOverflow { st.vm with
      cu := st.vm.cu - 1
      faultKind := if w32
        then divFaultKind32 op (st.vm.getReg dst) (fusedArg st.vm isImm src aluImm)
        else divFaultKind64 op (st.vm.getReg dst) (fusedArg st.vm isImm src aluImm) } := by
  have hv' : (if w32 then evalAlu32 ir.version op isImm
        (VmState.getReg { st.vm with cu := st.vm.cu - 1 } dst)
        (if isImm then sext32To64 aluImm
         else VmState.getReg { st.vm with cu := st.vm.cu - 1 } src)
      else evalAlu64 ir.version op isImm
        (VmState.getReg { st.vm with cu := st.vm.cu - 1 } dst)
        (if isImm then sext32To64 aluImm
         else VmState.getReg { st.vm with cu := st.vm.cu - 1 } src)) = none := hv
  rw [stepPackedIr_hot hcu hpc hcold hop]
  simp only [stepOpView, hv']
  rfl

/-- The step of the one-slot program is the ALU half of the fused step. -/
theorem guest_alu {ir : PackedIrProg} {sys : SyscallHandler} {st : PackedIrState}
    {w32 isImm : Bool} {op : AluOp} {dst src : Sbpf.Reg} {imm : Int32}
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hop : ir.getSlot st.vm.pc = aluView w32 isImm op dst src imm) :
    (∀ v, fusedVal ir.version st.vm w32 isImm op dst src imm = some v →
      stepPackedIr ir sys st = .cont (wrote st dst v (st.vm.pc + 1))) ∧
    (fusedVal ir.version st.vm w32 isImm op dst src imm = none →
      stepPackedIr ir sys st = .halt .divByZeroOrOverflow { st.vm with
        cu := st.vm.cu - 1
        faultKind := if w32
          then divFaultKind32 op (st.vm.getReg dst) (fusedArg st.vm isImm src imm)
          else divFaultKind64 op (st.vm.getReg dst) (fusedArg st.vm isImm src imm) }) := by
  cases w32 <;> cases isImm
  · exact ⟨fun v hv => stepPackedIr_alu64Reg hcu hpc hcold hop hv,
      fun hv => guest_alu64Reg_trap hcu hpc hcold hop hv⟩
  · exact ⟨fun v hv => guest_alu64Imm hcu hpc hcold hop hv,
      fun hv => guest_alu64Imm_trap hcu hpc hcold hop hv⟩
  · exact ⟨fun v hv => guest_alu32Reg hcu hpc hcold hop hv,
      fun hv => guest_alu32Reg_trap hcu hpc hcold hop hv⟩
  · exact ⟨fun v hv => guest_alu32Imm hcu hpc hcold hop hv,
      fun hv => guest_alu32Imm_trap hcu hpc hcold hop hv⟩

/-! ## Instructions that write a register and decide a condition -/

/-- The flags of an instruction with result `res`. A logic operation clears `CF` and `OF`. -/
def ResFlags {w : Nat} (logic : Bool) (res : BitVec w) (f : Rflags) : Prop :=
  ∃ (f0 : Rflags) (c o af : Bool), (logic = true → c = false ∧ o = false) ∧
    f = f0.arith res c o af

/-- Those flags decide equality with zero, and after a logic operation every comparison with
    zero. -/
theorem resFlags_cond64 {logic : Bool} {v : UInt64} {res : BitVec 64} {f : Rflags} {c : JmpCond}
    (h : ResFlags logic res f) (hr : res = v.toBitVec) (hns : c ≠ .set)
    (hc : logic = true ∨ c = .eq ∨ c = .ne) :
    f.cond (jmpCondToX64 c).code = evalJcc64 c v 0 := by
  obtain ⟨f0, cf, o, af, hl, rfl⟩ := h
  subst hr
  rcases hc with hc | rfl | rfl
  · obtain ⟨rfl, rfl⟩ := hl hc
    exact X64FusedTest.test64_cond c hns v f0 af _ rfl
  · simp only [jmpCondToX64, X64Cond.code, Rflags.cond, Rflags.arith, evalJcc64]
    exact u64_beq_bv v 0
  · simp only [jmpCondToX64, X64Cond.code, Rflags.cond, Rflags.arith, evalJcc64]
    exact congrArg (!·) (u64_beq_bv v 0)

theorem resFlags_cond32 {logic : Bool} {v : UInt64} {res : BitVec 32} {f : Rflags} {c : JmpCond}
    (h : ResFlags logic res f) (hr : res = v.toUInt32.toBitVec) (hns : c ≠ .set)
    (hc : logic = true ∨ c = .eq ∨ c = .ne) :
    f.cond (jmpCondToX64 c).code = evalJcc32 c v 0 := by
  obtain ⟨f0, cf, o, af, hl, rfl⟩ := h
  subst hr
  rcases hc with hc | rfl | rfl
  · obtain ⟨rfl, rfl⟩ := hl hc
    exact X64FusedTest.test32_cond c hns v f0 af _ rfl
  · simp only [jmpCondToX64, X64Cond.code, Rflags.cond, Rflags.arith, evalJcc32]
    exact u32_beq_bv v.toUInt32 0
  · simp only [jmpCondToX64, X64Cond.code, Rflags.cond, Rflags.arith, evalJcc32]
    exact congrArg (!·) (u32_beq_bv v.toUInt32 0)

def isLogic : X64AluOp → Bool
  | .or | .xor | .and => true
  | _ => false

theorem step_alu64rr_fl (prof : Profile) (s : State) (op : X64AluOp) (hop : op ≠ .cmp)
    (dst src : X64Reg) (htf : s.cpu.rflags.tf = false)
    (hcode : BytesAt prof.feat s s.cpu.rip (alu64rr op dst src)) :
    ExecSteps prof 1 s (fun s' => StateAtFlags s s' (s.cpu.rip.add 3)
      (s.cpu.gpr.set dst (evalX64Alu op (s.cpu.gpr.get dst) (s.cpu.gpr.get src)))
      (ResFlags (isLogic op) (evalX64Alu op (s.cpu.gpr.get dst) (s.cpu.gpr.get src)))) := by
  refine ExecSteps.one_of_bytesAt htf hcode (fun f => decode_alu64rr prof.feat f op dst src) ?_
  cases op with
  | cmp => exact absurd rfl hop
  | add | sub | and | or | xor =>
    simp only [X64AluOp.toMn, evalX64Alu]
    trjitt_x86_req
    refine ⟨_, rfl, ⟨⟨rfl, rfl, rfl, by simp [Rflags.arith, htf], ?_, rfl, rfl, rfl⟩, ?_⟩⟩
    · simp
    · simp only [setWidth_64_self, bitvec_add_zero_bool, bitvec_sub_zero_bool]
      exact ⟨_, _, _, _, fun h => (by cases h <;> exact ⟨rfl, rfl⟩), rfl⟩

theorem step_alu64ri_fl (prof : Profile) (s : State) (op : X64AluOp) (hop : op ≠ .cmp)
    (dst : X64Reg) (imm : Int32) (htf : s.cpu.rflags.tf = false)
    (hcode : BytesAt prof.feat s s.cpu.rip (alu64ri32 op dst imm)) :
    ExecSteps prof 1 s (fun s' => StateAtFlags s s' (s.cpu.rip.add (alu64ri32 op dst imm).length)
      (s.cpu.gpr.set dst (evalX64Alu op (s.cpu.gpr.get dst) (imm.toBitVec.signExtend 64)))
      (ResFlags (isLogic op)
        (evalX64Alu op (s.cpu.gpr.get dst) (imm.toBitVec.signExtend 64)))) := by
  refine ExecSteps.one_of_bytesAt htf hcode (fun f => decode_alu64ri32 prof.feat f op dst imm) ?_
  have hsext := decode_sext32_64_toNat imm.toUInt32
  have heq : imm.toUInt32.toBitVec = imm.toBitVec := rfl
  cases op with
  | cmp => exact absurd rfl hop
  | add | sub | and | or | xor =>
    simp only [X64AluOp.toMn, evalX64Alu]
    trjitt_x86_req
    refine ⟨_, rfl, ⟨⟨rfl, rfl, rfl, by simp [Rflags.arith, htf], ?_, rfl, rfl, rfl⟩, ?_⟩⟩
    · simp [hsext]
    · simp only [hsext, heq, setWidth_64_self, bitvec_add_zero_bool, bitvec_sub_zero_bool]
      exact ⟨_, _, _, _, fun h => (by cases h <;> exact ⟨rfl, rfl⟩), rfl⟩

theorem step_alu32rr_fl (prof : Profile) (s : State) (op : X64AluOp) (hop : op ≠ .cmp)
    (dst src : X64Reg) (htf : s.cpu.rflags.tf = false)
    (hcode : BytesAt prof.feat s s.cpu.rip (alu32rr op dst src)) :
    ExecSteps prof 1 s (fun s' => StateAtFlags s s' (s.cpu.rip.add (alu32rr op dst src).length)
      (s.cpu.gpr.set dst ((evalX64Alu op ((s.cpu.gpr.get dst).setWidth 32)
        ((s.cpu.gpr.get src).setWidth 32)).setWidth 64))
      (ResFlags (isLogic op) (evalX64Alu op ((s.cpu.gpr.get dst).setWidth 32)
        ((s.cpu.gpr.get src).setWidth 32)))) := by
  refine ExecSteps.one_of_bytesAt htf hcode (fun f => decode_alu32rr prof.feat f op dst src) ?_
  cases op with
  | cmp => exact absurd rfl hop
  | add | sub | and | or | xor =>
    simp only [X64AluOp.toMn, evalX64Alu]
    trjitt_x86_req
    refine ⟨_, rfl, ⟨⟨rfl, rfl, rfl, by simp [Rflags.arith, htf], ?_, rfl, rfl, rfl⟩, ?_⟩⟩
    · simp
    · simp only [bitvec_add_zero_bool, bitvec_sub_zero_bool]
      exact ⟨_, _, _, _, fun h => (by cases h <;> exact ⟨rfl, rfl⟩), rfl⟩

theorem step_alu32ri_fl (prof : Profile) (s : State) (op : X64AluOp) (hop : op ≠ .cmp)
    (dst : X64Reg) (imm : Int32) (htf : s.cpu.rflags.tf = false)
    (hcode : BytesAt prof.feat s s.cpu.rip (alu32ri32 op dst imm)) :
    ExecSteps prof 1 s (fun s' => StateAtFlags s s' (s.cpu.rip.add (alu32ri32 op dst imm).length)
      (s.cpu.gpr.set dst ((evalX64Alu op ((s.cpu.gpr.get dst).setWidth 32)
        imm.toBitVec).setWidth 64))
      (ResFlags (isLogic op) (evalX64Alu op ((s.cpu.gpr.get dst).setWidth 32) imm.toBitVec))) := by
  refine ExecSteps.one_of_bytesAt htf hcode (fun f => decode_alu32ri32 prof.feat f op dst imm) ?_
  have himm : BitVec.ofNat 32 imm.toUInt32.toNat = imm.toBitVec := by
    apply BitVec.eq_of_toNat_eq
    have : imm.toUInt32.toNat = imm.toBitVec.toNat := rfl
    simp [this]
  cases op with
  | cmp => exact absurd rfl hop
  | add | sub | and | or | xor =>
    simp only [X64AluOp.toMn, evalX64Alu]
    trjitt_x86_req
    refine ⟨_, rfl, ⟨⟨rfl, rfl, rfl, by simp [Rflags.arith, htf], ?_, rfl, rfl, rfl⟩, ?_⟩⟩
    · simp [himm]
    · simp only [himm, bitvec_add_zero_bool, bitvec_sub_zero_bool]
      exact ⟨_, _, _, _, fun h => (by cases h <;> exact ⟨rfl, rfl⟩), rfl⟩

theorem step_neg32_fl (prof : Profile) (s : State) (dst : X64Reg) (htf : s.cpu.rflags.tf = false)
    (hcode : BytesAt prof.feat s s.cpu.rip (neg32 dst)) :
    ExecSteps prof 1 s (fun s' => StateAtFlags s s' (s.cpu.rip.add (neg32 dst).length)
      (s.cpu.gpr.set dst ((0 - (s.cpu.gpr.get dst).setWidth 32).setWidth 64))
      (ResFlags false (0 - (s.cpu.gpr.get dst).setWidth 32))) := by
  refine ExecSteps.one_of_bytesAt htf hcode (fun f => decode_neg32 prof.feat f dst) ?_
  trjitt_x86_req
  refine ⟨_, rfl, ⟨⟨rfl, rfl, rfl, by simp [Rflags.arith, htf], ?_, rfl, rfl, rfl⟩, ?_⟩⟩
  · simp
  · simp only [bitvec_sub_zero_bool]
    exact ⟨_, _, _, _, fun h => (by cases h), rfl⟩

/-- A register move keeps every condition. -/
theorem step_mov64rr_keep (prof : Profile) (s : State) (dst src : X64Reg)
    (htf : s.cpu.rflags.tf = false) (hcode : BytesAt prof.feat s s.cpu.rip (mov64rr dst src)) :
    ExecSteps prof 1 s (fun s' => StateAtFlags s s' (s.cpu.rip.add (mov64rr dst src).length)
      (s.cpu.gpr.set dst (s.cpu.gpr.get src))
      (fun f => ∀ cc : X64Cond, f.cond cc.code = s.cpu.rflags.cond cc.code)) := by
  refine ExecSteps.one_of_bytesAt htf hcode (fun f => decode_mov64rr prof.feat f dst src) ?_
  trjitt_x86_req
  refine ⟨_, rfl, ⟨⟨rfl, rfl, rfl, htf, ?_, rfl, rfl, rfl⟩, fun cc => ?_⟩⟩
  · simp
  · exact rflags_cond_rf_false _ cc

theorem step_mov32rr_keep (prof : Profile) (s : State) (dst src : X64Reg)
    (htf : s.cpu.rflags.tf = false) (hcode : BytesAt prof.feat s s.cpu.rip (mov32rr dst src)) :
    ExecSteps prof 1 s (fun s' => StateAtFlags s s' (s.cpu.rip.add (mov32rr dst src).length)
      (s.cpu.gpr.set dst (((s.cpu.gpr.get src).setWidth 32).setWidth 64))
      (fun f => ∀ cc : X64Cond, f.cond cc.code = s.cpu.rflags.cond cc.code)) := by
  refine ExecSteps.one_of_bytesAt htf hcode (fun f => decode_mov32rr prof.feat f dst src) ?_
  trjitt_x86_req
  exact ⟨_, rfl, ⟨⟨rfl, rfl, rfl, htf, rfl, rfl, rfl, rfl⟩,
    fun cc => rflags_cond_rf_false _ cc⟩⟩

/-! ## The ALU half that needs no compare -/

/-- The buffer of an ALU half that cannot trap. -/
def aluBuf (ver : Version) (b : CodeBuf) (w32 isImm : Bool) (op : AluOp) (dst src : Sbpf.Reg)
    (imm : Int32) (w0 w1 : Bool) : CodeBuf :=
  if w32 then (if isImm then emitX64Alu32ImmToBuf ver b op dst imm 0 0 w0 w1
    else emitX64Alu32RegToBuf ver b op dst src 0 0 w0 w1)
  else (if isImm then emitX64Alu64ImmToBuf ver b op dst imm 0 0 w0 w1
    else emitX64Alu64RegToBuf b op dst src 0 0 w0 w1)

/-- The registers an exact half leaves: the result in the destination, nothing else changed
    outside `rax`. -/
def ExactPost (d : Fin 10) (v : UInt64) (G G' : Gprs) : Prop :=
  G'.get (hostReg d) = v.toBitVec ∧ ∀ r, r ≠ rax → r ≠ hostReg d → G'.get r = G.get r

/-- One flag-setting instruction that writes the destination, after the operand load. -/
theorem DecBuf.one {prof : Profile} {vm : VmState} {b b3 : CodeBuf} {rho : Sbpf.Reg}
    {cc : X64Cond} {tkn : Bool} {d : Fin 10} {v : UInt64} (bs : List Byte)
    (val : Gprs → BitVec 64)
    (hb : b3.bytes = CodeBuf.pushBytes (resolveGuestSrc b rho rax).1.bytes (bs.map byteToU8))
    (hf : b3.fixups = (resolveGuestSrc b rho rax).1.fixups)
    (h : ∀ G, Reads vm rho G → val G = v.toBitVec ∧
      FlagUpd prof 1 bs G (G.set (hostReg d) (val G)) cc tkn) :
    DecBuf prof vm b b3 rho cc tkn (ExactPost d v) := by
  refine ⟨_, [], 1, bs, Emits.nil _, hb, hf, fun G hG => ⟨trivial, _, (h G hG).2, ?_, ?_⟩⟩
  · rw [gprs_get_set_self]
    exact (h G hG).1
  · exact fun r _ hr => gprs_get_set_ne _ (Ne.symm hr) _

theorem reads_src {vm : VmState} {src : Sbpf.Reg} {G : Gprs} (h : Reads vm src G) :
    G.get (srcReg src rax) = (vm.getReg src).toBitVec :=
  h.src (by by_cases h : src.toNat < 10 <;> simp [h])

/-- The x86 operation of an exact half. -/
def exactOp : AluOp → X64AluOp
  | .or => .or
  | .xor => .xor
  | .add => .add
  | _ => .sub

theorem exactOp_ne (op : AluOp) : exactOp op ≠ .cmp := by cases op <;> decide

/-- What `fusedFlagsExact` says. -/
theorem flagsExact_spec {ver : Version} {w32 isImm : Bool} {op : AluOp} {cond : JmpCond}
    {dst : Sbpf.Reg} {aluImm cmpImm : Int32}
    (h : fusedFlagsExact ver w32 isImm op cond dst aluImm cmpImm = true) :
    cmpImm = 0 ∧ cond ≠ .set ∧ (op = .or ∨ op = .xor ∨ op = .add ∨ op = .sub) ∧
    (isLogic (exactOp op) = true ∨ cond = .eq ∨ cond = .ne) ∧
    (w32 = true → ver.explicitSignExt = true) ∧
    (w32 = false → isImm = true → aluImm ≠ 0) := by
  unfold fusedFlagsExact at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, -⟩, h3⟩, h4⟩, h5⟩ := h
  refine ⟨beq_iff_eq.mp h1, fun hc => (by subst hc; cases h2), ?_, ?_,
    fun hw => ?_, fun hw hi h0 => ?_⟩
  · cases op <;> first | (simp; done) | exact absurd h3 (by cases cond <;> decide)
  · cases op <;> cases cond <;> first
      | exact Or.inl rfl
      | exact Or.inr (Or.inl rfl)
      | exact Or.inr (Or.inr rfl)
      | exact absurd h3 (by decide)
  · subst hw
    simpa using h4
  · subst hw
    subst hi
    subst h0
    exact absurd h5 (by decide)

theorem FlagUpd.of {prof : Profile} {bs : List Byte} {G G' : Gprs} {cc : X64Cond} {taken : Bool}
    {R : Rflags → Prop}
    (h : ∀ s : State, s.cpu.rflags.tf = false → s.cpu.gpr = G → BytesAt prof.feat s s.cpu.rip bs →
      ExecSteps prof 1 s (fun s' => StateAtFlags s s' (s.cpu.rip.add bs.length) G' R))
    (hr : ∀ f, R f → f.cond cc.code = taken) : FlagUpd prof 1 bs G G' cc taken :=
  fun s htf hg hb => (h s htf hg hb).mono (fun _ h => ⟨h.base, hr _ h.flags⟩)

/-- A flag-setting instruction, then a register move that keeps the flags. -/
theorem FlagUpd.mov {prof : Profile} {bs bs' : List Byte} {G G1 G2 : Gprs} {cc : X64Cond}
    {taken : Bool} (h : FlagUpd prof 1 bs G G1 cc taken)
    (hm : ∀ s : State, s.cpu.rflags.tf = false → s.cpu.gpr = G1 →
      BytesAt prof.feat s s.cpu.rip bs' →
      ExecSteps prof 1 s (fun s' => StateAtFlags s s' (s.cpu.rip.add bs'.length) G2
        (fun f => ∀ cc : X64Cond, f.cond cc.code = s.cpu.rflags.cond cc.code))) :
    FlagUpd prof (1 + 1) (bs ++ bs') G G2 cc taken := by
  intro s htf hg hb
  refine ExecSteps.trans (h s htf hg hb.append_left) (fun s1 h1 => ?_)
  refine (hm s1 h1.base.tf_false h1.base.gprs_eq ?_).mono (fun s2 h2 => ⟨?_, ?_⟩)
  · rw [h1.base.rip_eq]
    exact h1.base.bytesAt hb.append_right
  · have h3 := h1.base.trans h2.base
    rw [h1.base.rip_eq, addr_add_add, ← List.length_append] at h3
    exact h3
  · exact (h2.flags cc).trans h1.flags

theorem alu64RegToBuf_eq (b : CodeBuf) (op : AluOp) (dst src : Sbpf.Reg) (z o : UInt32)
    (w0 w1 : Bool) : emitX64Alu64RegToBuf b op dst src z o w0 w1 =
      withReload (emitX64Alu64Reg b op dst src z o) w0 w1 := rfl

/-- **An ALU half whose own flags decide the branch.** Its last flag-setting instruction holds
    the result the guest writes, so the branch condition is the guest's comparison of that
    result with zero. -/
theorem exact_dec (prof : Profile) (ver : Version) (vm : VmState) (b : CodeBuf) (w32 isImm : Bool)
    (op : AluOp) (cond : JmpCond) (d : Fin 10) (src : Sbpf.Reg) (aluImm cmpImm : Int32)
    (w0 w1 : Bool) {v : UInt64}
    (hex : fusedFlagsExact ver w32 isImm op cond d.val.toUInt8 aluImm cmpImm = true)
    (hv : fusedVal ver vm w32 isImm op d.val.toUInt8 src aluImm = some v) :
    DecBuf prof vm b (aluBuf ver b w32 isImm op d.val.toUInt8 src aluImm w0 w1)
      (if isImm then d.val.toUInt8 else src) (jmpCondToX64 cond)
      (jccW w32 cond v (sext32To64 cmpImm)) (ExactPost d v) := by
  obtain ⟨rfl, hns, hop, hlog, hsx, hnz⟩ := flagsExact_spec hex
  rw [sext32_zero]
  have hdl := fin10_lt10 d
  have hid := resolve_id (b := b) hdl rax
  have hD : ∀ {rho G}, Reads vm rho G → G.get (hostReg d) = (vm.getReg d.val.toUInt8).toBitVec :=
    fun h => h.1 d
  have n0 := (hostReg_ne_rax d).symm
  cases w32
  · -- 64-bit
    simp only [fusedVal, Bool.false_eq_true, ↓reduceIte] at hv
    cases isImm
    · -- register
      simp only [fusedArg, Bool.false_eq_true, ↓reduceIte] at hv ⊢
      have hform : aluBuf ver b false false op d.val.toUInt8 src aluImm w0 w1 =
          emitAlu64rr (resolveGuestSrc b src rax).1 (exactOp op) (hostReg d) (srcReg src rax) := by
        simp only [aluBuf, Bool.false_eq_true, ↓reduceIte]
        rcases hop with rfl | rfl | rfl | rfl <;>
          (rw [alu64RegToBuf_eq, alu64Reg_form b (by trivial) (by rfl) d src 0 0]
           rfl)
      have hval : evalX64Alu (exactOp op) (vm.getReg d.val.toUInt8).toBitVec
          (vm.getReg src).toBitVec = v.toBitVec := by
        rcases hop with rfl | rfl | rfl | rfl <;>
          (have h := Option.some.inj hv; rw [← h]; rfl)
      rw [hform]
      refine DecBuf.one _ (fun G => evalX64Alu (exactOp op) (G.get (hostReg d)) (G.get (srcReg src rax)))
        (emitAlu64rr_bytes _ _ _ _) rfl (fun G hG => ?_)
      have hvG : evalX64Alu (exactOp op) (G.get (hostReg d)) (G.get (srcReg src rax)) =
          v.toBitVec := by rw [hD hG, reads_src hG, hval]
      refine ⟨hvG, FlagUpd.of (fun s htf hg hb => ?_) (fun f hf => resFlags_cond64 hf hvG hns hlog)⟩
      have h := step_alu64rr_fl prof s (exactOp op) (exactOp_ne op) (hostReg d) (srcReg src rax)
        htf hb
      rw [hg] at h
      exact h
    · -- immediate, not zero
      have hi := hnz rfl rfl
      have hi' : (aluImm == 0) = false := beq_eq_false_iff_ne.mpr hi
      simp only [fusedArg, ↓reduceIte] at hv ⊢
      by_cases hsw : op = .sub ∧ ver.swapSubImm = true
      · -- `rax := imm - dst`, moved to the destination
        obtain ⟨rfl, hsw⟩ := hsw
        have hform : aluBuf ver b false true .sub d.val.toUInt8 src aluImm w0 w1 =
            emitMov64rr (emitAlu64rr (emitSext32Compact b rax aluImm) .sub rax (hostReg d))
              (hostReg d) rax := by
          simp only [aluBuf, Bool.false_eq_true, ↓reduceIte, emitX64Alu64ImmToBuf, emitX64Alu64Imm,
            emitX64Alu64ImmPure, fin10_not_ge10 d, hostRegOf_fin10, hsw, hi', reload_ff]
        have hv' : some (sext32To64 aluImm - vm.getReg d.val.toUInt8) = some v := by
          simpa [evalAlu64, hsw] using hv
        have hv'' := Option.some.inj hv'
        rw [hform]
        refine ⟨emitSext32Compact b rax aluImm, sext32Seq prof rax aluImm, 1 + 1,
          alu64rr .sub rax (hostReg d) ++ mov64rr (hostReg d) rax,
          by rw [hid]; exact emits_sext32 prof b rax aluImm,
          by rw [emitMov64rr_bytes, emitAlu64rr_bytes, List.map_append, CodeBuf.pushBytes_append],
          rfl, fun G hG => ⟨pre_sext32 prof rax aluImm G, ?_⟩⟩
        rw [sext32Seq_run]
        have hr : evalX64Alu .sub ((G.set rax (sext32To64 aluImm).toBitVec).get rax)
            ((G.set rax (sext32To64 aluImm).toBitVec).get (hostReg d)) = v.toBitVec := by
          rw [gprs_get_set_self, gprs_get_set_ne _ n0, hD hG, ← hv'']
          rfl
        refine ⟨((G.set rax (sext32To64 aluImm).toBitVec).set rax v.toBitVec).set (hostReg d)
          v.toBitVec, FlagUpd.mov (G1 := (G.set rax (sext32To64 aluImm).toBitVec).set rax
            v.toBitVec) (FlagUpd.of (fun s htf hg hb => ?_) (fun f hf => resFlags_cond64 (logic := false) hf hr hns
              (Or.elim hlog (fun h => absurd h (by decide)) Or.inr)))
            (fun s htf hg hb => ?_), gprs_get_set_self _ _ _, fun r h0 h1 => ?_⟩
        · have h := step_alu64rr_fl prof s .sub (by decide) rax (hostReg d) htf hb
          rw [hg, hr] at h
          rw [hr]
          exact h
        · have h := step_mov64rr_keep prof s (hostReg d) rax htf hb
          rw [hg, gprs_get_set_self] at h
          exact h
        · rw [gprs_get_set_ne _ h1.symm, gprs_get_set_ne _ h0.symm, gprs_get_set_ne _ h0.symm]
      · have hform : aluBuf ver b false true op d.val.toUInt8 src aluImm w0 w1 =
            emitAlu64ri32 b (exactOp op) (hostReg d) aluImm := by
          simp only [aluBuf, Bool.false_eq_true, ↓reduceIte, emitX64Alu64ImmToBuf]
          rcases hop with rfl | rfl | rfl | rfl
          · simp only [emitX64Alu64Imm, emitX64Alu64ImmPure, fin10_not_ge10 d, ↓reduceIte,
              hostRegOf_fin10, hi', Bool.false_eq_true, reload_ff, exactOp]
          · simp only [emitX64Alu64Imm, emitX64Alu64ImmPure, fin10_not_ge10 d, ↓reduceIte,
              hostRegOf_fin10, hi', Bool.false_eq_true, reload_ff, exactOp]
          · simp only [emitX64Alu64Imm, emitX64Alu64ImmPure, fin10_not_ge10 d, ↓reduceIte,
              hostRegOf_fin10, hi', Bool.false_eq_true, reload_ff, exactOp]
          · have hsw' : ver.swapSubImm = false := by simpa using hsw
            simp only [emitX64Alu64Imm, emitX64Alu64ImmPure, fin10_not_ge10 d, ↓reduceIte,
              hostRegOf_fin10, hi', hsw', Bool.false_eq_true, reload_ff, exactOp]
        have hval : evalX64Alu (exactOp op) (vm.getReg d.val.toUInt8).toBitVec
            (aluImm.toBitVec.signExtend 64) = v.toBitVec := by
          rw [← sext32To64_toBitVec]
          rcases hop with rfl | rfl | rfl | rfl
          · have h := Option.some.inj hv; rw [← h]; rfl
          · have h := Option.some.inj hv; rw [← h]; rfl
          · have h := Option.some.inj hv; rw [← h]; rfl
          · have hsw' : ver.swapSubImm = false := by simpa using hsw
            have h : some (vm.getReg d.val.toUInt8 - sext32To64 aluImm) = some v := by
              simpa [evalAlu64, hsw'] using hv
            rw [← Option.some.inj h]
            rfl
        rw [hform]
        refine DecBuf.one (rho := d.val.toUInt8) _ (fun G => evalX64Alu (exactOp op) (G.get (hostReg d))
          (aluImm.toBitVec.signExtend 64)) (by rw [hid]; exact emitAlu64ri32_bytes _ _ _ _)
          (by rw [hid]; rfl) (fun G hG => ?_)
        have hvG : evalX64Alu (exactOp op) (G.get (hostReg d)) (aluImm.toBitVec.signExtend 64) =
            v.toBitVec := by rw [hD hG, hval]
        refine ⟨hvG, FlagUpd.of (fun s htf hg hb => ?_) (fun f hf => resFlags_cond64 hf hvG hns hlog)⟩
        have h := step_alu64ri_fl prof s (exactOp op) (exactOp_ne op) (hostReg d) aluImm htf hb
        rw [hg] at h
        exact h
  · -- 32-bit, zero-extending
    have hx := hsx rfl
    simp only [fusedVal, ↓reduceIte] at hv
    -- the host leaves the zero-extended result, which is the guest value
    have hzx : ∀ {r : BitVec 32}, r.setWidth 64 = v.toBitVec → r = v.toUInt32.toBitVec :=
      fun h => by rw [UInt64.toBitVec_toUInt32, ← h, bv32_rt]
    cases isImm
    · simp only [fusedArg, Bool.false_eq_true, ↓reduceIte] at hv ⊢
      have hform : aluBuf ver b true false op d.val.toUInt8 src aluImm w0 w1 =
          emitAlu32rr (resolveGuestSrc b src rax).1 (exactOp op) (hostReg d) (srcReg src rax) := by
        obtain ⟨-, -, h3⟩ := resolve_emits b src rax
        simp only [aluBuf, ↓reduceIte, Bool.false_eq_true, emitX64Alu32RegToBuf]
        rcases hop with rfl | rfl | rfl | rfl <;>
          simp only [emitX64Alu32Reg, fin10_not_ge10 d, ↓reduceIte, hostRegOf_fin10, h3, hx,
            reload_ff, exactOp]
      have hval : (evalX64Alu (exactOp op) (vm.getReg d.val.toUInt8).toUInt32.toBitVec
          (vm.getReg src).toUInt32.toBitVec).setWidth 64 = v.toBitVec := by
        rcases hop with rfl | rfl | rfl | rfl
        · have h := Option.some.inj hv
          rw [← h, uint32_toUInt64_toBitVec, UInt32.toBitVec_or]; rfl
        · have h := Option.some.inj hv
          rw [← h, uint32_toUInt64_toBitVec, UInt32.toBitVec_xor]; rfl
        · rw [eval32_add] at hv
          have h := Option.some.inj hv
          rw [← h, ext32_bv, hx, UInt32.toBitVec_add]; rfl
        · rw [eval32_sub] at hv
          have h := Option.some.inj hv
          rw [← h, ext32_bv, hx]
          simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, UInt32.toBitVec_sub]; rfl
      rw [hform]
      refine DecBuf.one _ (fun G => (evalX64Alu (exactOp op) ((G.get (hostReg d)).setWidth 32)
        ((G.get (srcReg src rax)).setWidth 32)).setWidth 64)
        (emitAlu32rr_bytes _ _ _ _) rfl (fun G hG => ?_)
      have hvG : (evalX64Alu (exactOp op) ((G.get (hostReg d)).setWidth 32)
          ((G.get (srcReg src rax)).setWidth 32)).setWidth 64 = v.toBitVec := by
        rw [low_of (hD hG), low_of (reads_src hG), hval]
      refine ⟨hvG, FlagUpd.of (fun s htf hg hb => ?_)
        (fun f hf => resFlags_cond32 hf (hzx hvG) hns hlog)⟩
      have h := step_alu32rr_fl prof s (exactOp op) (exactOp_ne op) (hostReg d) (srcReg src rax)
        htf hb
      rw [hg] at h
      exact h
    · simp only [fusedArg, ↓reduceIte] at hv ⊢
      by_cases hsw : op = .sub ∧ ver.swapSubImm = true
      · obtain ⟨rfl, hsw⟩ := hsw
        have hcz : isLogic (exactOp .sub) = true ∨ cond = .eq ∨ cond = .ne := hlog
        have hv0 : ((sext32To64 aluImm).toUInt32 - (vm.getReg d.val.toUInt8).toUInt32).toUInt64 =
            v := by
          rw [eval32_sub] at hv
          have h := Option.some.inj hv
          simpa [hsw, extRes32, hx] using h
        by_cases h0 : aluImm = 0
        · -- `neg`
          subst h0
          have hform : aluBuf ver b true true .sub d.val.toUInt8 src 0 w0 w1 =
              emitNeg32 b (hostReg d) := by
            simp only [aluBuf, ↓reduceIte, emitX64Alu32ImmToBuf, emitX64Alu32Imm,
              fin10_not_ge10 d, hostRegOf_fin10, hsw, hx, beq_self_eq_true, reload_ff]
          rw [hform]
          refine DecBuf.one (rho := d.val.toUInt8) _
            (fun G => (0 - (G.get (hostReg d)).setWidth 32).setWidth 64)
            (by rw [hid]; exact bytes_neg32 _ _) (by rw [hid]; rfl) (fun G hG => ?_)
          have hvG : (0 - (G.get (hostReg d)).setWidth 32).setWidth 64 = v.toBitVec := by
            rw [low_of (hD hG), ← hv0, uint32_toUInt64_toBitVec, UInt32.toBitVec_sub, sext32_zero]
            rfl
          refine ⟨hvG, FlagUpd.of (fun s htf hg hb => ?_) (fun f hf => resFlags_cond32 (logic := false) hf (hzx hvG) hns
            (Or.elim hcz (fun h => absurd h (by decide)) Or.inr))⟩
          have h := step_neg32_fl prof s (hostReg d) htf hb
          rw [hg] at h
          exact h
        · have h0' : (aluImm == 0) = false := beq_eq_false_iff_ne.mpr h0
          have hform : aluBuf ver b true true .sub d.val.toUInt8 src aluImm w0 w1 =
              emitMov32rr (emitAlu32rr (emitMov32ri b rax aluImm.toUInt32) .sub rax (hostReg d))
                (hostReg d) rax := by
            simp only [aluBuf, ↓reduceIte, emitX64Alu32ImmToBuf, emitX64Alu32Imm,
              fin10_not_ge10 d, hostRegOf_fin10, hsw, hx, h0', Bool.false_eq_true, reload_ff]
          rw [hform]
          refine ⟨emitMov32ri b rax aluImm.toUInt32, [iMov32ri prof rax aluImm.toUInt32], 1 + 1,
            alu32rr .sub rax (hostReg d) ++ mov32rr (hostReg d) rax,
            by rw [hid]; exact emits_mov32ri prof b rax _,
            by rw [emitMov32rr_bytes, emitAlu32rr_bytes, List.map_append, CodeBuf.pushBytes_append],
            rfl, fun G hG => ⟨⟨trivial, trivial⟩, ?_⟩⟩
          show ∃ G', FlagUpd prof (1 + 1) _ (G.set rax (aluImm.toUInt32.toBitVec.setWidth 64)) G'
            _ _ ∧ _
          have hr : (evalX64Alu .sub (((G.set rax (aluImm.toUInt32.toBitVec.setWidth 64)).get
              rax).setWidth 32) (((G.set rax (aluImm.toUInt32.toBitVec.setWidth 64)).get
              (hostReg d)).setWidth 32)).setWidth 64 = v.toBitVec := by
            rw [gprs_get_set_self, gprs_get_set_ne _ n0, bv32_rt, low_of (hD hG), ← hv0,
              uint32_toUInt64_toBitVec, UInt32.toBitVec_sub, sext32_toUInt32]
            rfl
          have hvv : ((v.toBitVec).setWidth 32).setWidth 64 = v.toBitVec := by rw [← hr, bv32_rt]
          refine ⟨((G.set rax (aluImm.toUInt32.toBitVec.setWidth 64)).set rax v.toBitVec).set
            (hostReg d) v.toBitVec, FlagUpd.mov (G1 := (G.set rax
              (aluImm.toUInt32.toBitVec.setWidth 64)).set rax v.toBitVec)
              (FlagUpd.of (fun s htf hg hb => ?_) (fun f hf => resFlags_cond32 (logic := false) hf (hzx hr) hns
                (Or.elim hcz (fun h => absurd h (by decide)) Or.inr)))
              (fun s htf hg hb => ?_), gprs_get_set_self _ _ _, fun r h0 h1 => ?_⟩
          · have h := step_alu32rr_fl prof s .sub (by decide) rax (hostReg d) htf hb
            rw [hg, hr] at h
            exact h
          · have h := step_mov32rr_keep prof s (hostReg d) rax htf hb
            rw [hg, gprs_get_set_self, hvv] at h
            exact h
          · rw [gprs_get_set_ne _ h1.symm, gprs_get_set_ne _ h0.symm, gprs_get_set_ne _ h0.symm]
      · have hform : aluBuf ver b true true op d.val.toUInt8 src aluImm w0 w1 =
            emitAlu32ri32 b (exactOp op) (hostReg d) aluImm := by
          simp only [aluBuf, ↓reduceIte, emitX64Alu32ImmToBuf]
          rcases hop with rfl | rfl | rfl | rfl
          · simp only [emitX64Alu32Imm, fin10_not_ge10 d, ↓reduceIte, hostRegOf_fin10, reload_ff,
              exactOp]
          · simp only [emitX64Alu32Imm, fin10_not_ge10 d, ↓reduceIte, hostRegOf_fin10, reload_ff,
              exactOp]
          · simp only [emitX64Alu32Imm, fin10_not_ge10 d, ↓reduceIte, hostRegOf_fin10, hx,
              reload_ff, exactOp]
          · have hsw' : ver.swapSubImm = false := by simpa using hsw
            simp only [emitX64Alu32Imm, fin10_not_ge10 d, ↓reduceIte, hostRegOf_fin10, hx, hsw',
              Bool.false_eq_true, reload_ff, exactOp]
        have hi32 : aluImm.toBitVec = (sext32To64 aluImm).toUInt32.toBitVec :=
          (sext32_low aluImm).symm
        have hval : (evalX64Alu (exactOp op) (vm.getReg d.val.toUInt8).toUInt32.toBitVec
            aluImm.toBitVec).setWidth 64 = v.toBitVec := by
          rw [hi32]
          rcases hop with rfl | rfl | rfl | rfl
          · have h := Option.some.inj hv
            rw [← h, uint32_toUInt64_toBitVec, UInt32.toBitVec_or]; rfl
          · have h := Option.some.inj hv
            rw [← h, uint32_toUInt64_toBitVec, UInt32.toBitVec_xor]; rfl
          · rw [eval32_add] at hv
            have h := Option.some.inj hv
            rw [← h, ext32_bv, hx, UInt32.toBitVec_add]; rfl
          · have hsw' : ver.swapSubImm = false := by simpa using hsw
            rw [eval32_sub] at hv
            have h := Option.some.inj hv
            rw [← h, ext32_bv, hx]
            simp only [hsw', Bool.and_false, Bool.false_eq_true, ↓reduceIte, UInt32.toBitVec_sub]
            rfl
        rw [hform]
        refine DecBuf.one (rho := d.val.toUInt8) _ (fun G => (evalX64Alu (exactOp op)
          ((G.get (hostReg d)).setWidth 32) aluImm.toBitVec).setWidth 64)
          (by rw [hid]; exact emitAlu32ri32_bytes _ _ _ _)
          (by rw [hid]; exact alu32ri_fix _ _ _ _) (fun G hG => ?_)
        have hvG : (evalX64Alu (exactOp op) ((G.get (hostReg d)).setWidth 32)
            aluImm.toBitVec).setWidth 64 = v.toBitVec := by rw [low_of (hD hG), hval]
        refine ⟨hvG, FlagUpd.of (fun s htf hg hb => ?_)
          (fun f hf => resFlags_cond32 hf (hzx hvG) hns hlog)⟩
        have h := step_alu32ri_fl prof s (exactOp op) (exactOp_ne op) (hostReg d) aluImm htf hb
        rw [hg] at h
        exact h

/-! ## The ALU half as a run -/

/-- **The host has run a slot's prefix and decided its branch.** Guest registers are those of
    `vm'`, the meter is untouched, and the last run ends at image offset `off` with the condition
    `cc` equal to `tkn`. -/
def HalfRun (a : X64Arch) (base : Addr) (img : ByteArray) (ms : X64Arch.MachineState)
    (vm' : VmState) (off : Nat) (cc : X64Cond) (tkn : Bool) : Prop :=
  ∃ (m1 : X64Arch.MachineState) (k1 k : Nat) (G : Gprs), StepN a.machine k1 ms m1 ∧
    CodeBuf.LoadedX64 a.profile.feat m1.1 base img ∧
    X64Frame a.profile.feat defaultZoneMap hotMask 0 ms.1 m1.1 ∧
    CondRun a.profile base m1.1 k off G cc tkn ∧ 11 ≤ vm'.regs.size ∧
    (∀ i : Fin 10, G.get (hostReg i) = (vm'.getReg i.val.toUInt8).toBitVec) ∧
    G.get x64Cu = ms.1.cpu.gpr.get x64Cu ∧
    ∀ r : X64Reg, ((hotMask &&& FrameSpec.regBit r.val) == 0) = true →
      G.get r = m1.1.cpu.gpr.get r

/-- What a slot's host steps leave, whatever the guest step is. -/
structure HostEnd (feat : Features) (base : Addr) (img : ByteArray) (vm' : VmState) (s : State)
    (off back : Nat) (t : State) : Prop where
  at_   : X64At feat base img off t
  sim   : X64SimRel vm' t
  meter : t.cpu.gpr.get x64Cu = s.cpu.gpr.get x64Cu + BitVec.ofNat 64 back
  frame : X64Frame feat defaultZoneMap hotMask 0 s t

theorem HalfRun.finish {a : X64Arch} {base : Addr} {img : ByteArray} {ms : X64Arch.MachineState}
    {vm' : VmState} {off off' back : Nat} {cc : X64Cond} {tkn : Bool}
    (h : HalfRun a base img ms vm' off cc tkn)
    (hbr : ∀ {s0 : State} {k : Nat} {G : Gprs}, CodeBuf.LoadedX64 a.profile.feat s0 base img →
      CondRun a.profile base s0 k off G cc tkn → ∃ k' G', Run a.profile base s0 k' off' G' ∧
        (∀ r, r ≠ x64Cu → G'.get r = G.get r) ∧
        G'.get x64Cu = G.get x64Cu + BitVec.ofNat 64 back) :
    ∃ mt k, StepN a.machine k ms mt ∧
      HostEnd a.profile.feat base img vm' ms.1 off' back mt.1 := by
  obtain ⟨m1, k1, k, G, hs1, hload, hf1, hrun, hsz, hregs, hcu, hkeep⟩ := h
  obtain ⟨k', G', r', hk', hcu'⟩ := hbr hload hrun
  obtain ⟨mt, hstep, hst⟩ := a.of_execSteps r' m1.2
  refine ⟨mt, _, hs1.trans hstep, ⟨hst.rip_eq,
    loadedX64_of_same_mem_pkru hload (by rw [hst.proc_eq]) hst.pkru_eq⟩,
    ⟨hst.tf_false, hsz, fun i => ?_⟩, by rw [hst.gprs_eq, hcu', hcu], ?_⟩
  · rw [hst.gprs_eq, hk' _ (hostReg_ne_x64Cu i)]
    exact hregs i
  · refine (hf1.trans (x64Frame_of_stateAt_mask (m := hotMask) hst (fun r hr => ?_)
      (by decide))).weaken (by decide) (by decide)
    rw [hk' r (hotMask_ne_cu r hr).symm]
    exact hkeep r hr

/-- What `emitX64Op` appends for a fused op before its branch. -/
def fusedPrefix (ir : PackedIrProg) (tk : EmitTasks) (b : CodeBuf) (pc : Nat) (paid : Int) (cuB : Nat)
    (w0 w1 w32 isImm : Bool) (op : AluOp) (cond : JmpCond) (dst src : Sbpf.Reg)
    (aluImm cmpImm : Int32) : CodeBuf :=
  if fusedWritesDst op then
    let bA := (emitAluAt ⟨tk, b⟩ ir.version pc.toUInt32 (paid - (cuB + 1)) w0 w1 w32 isImm
      op dst src aluImm).cb
    if fusedFlagsExact ir.version w32 isImm op cond dst aluImm cmpImm then bA
    else if w32 then emitX64Cmp32Imm bA cond dst cmpImm else emitX64Cmp64Imm bA cond dst cmpImm
  else emitX64FusedAndTest b w32 isImm cond dst src aluImm cmpImm

theorem withCb_cb' (st : EmitState) (f : CodeBuf → CodeBuf) : (st.withCb f).cb = f st.cb := by
  cases st; rfl

theorem fused_emit {ir : PackedIrProg} {plan : MachPlan} {tk : EmitTasks} {b : CodeBuf}
    {pc : Nat} {paid : Int} {cuB : Nat} {w0 w1 slow w32 isImm : Bool} {op : AluOp} {cond : JmpCond}
    {dst src : Sbpf.Reg} {brOff : Int16} {aluImm cmpImm : Int32}
    {redirect : Option (UInt32 × Bool)} :
    (emitX64Op ir plan ⟨tk, b⟩ pc (.fusedCmpBranch w32 isImm op cond dst src brOff aluImm cmpImm)
      paid cuB w0 w1 slow redirect).cb =
    (match redirect with
      | none => emitLocalBranch
          (fusedPrefix ir tk b pc paid cuB w0 w1 w32 isImm op cond dst src aluImm cmpImm)
          (some (jmpCondToX64 cond))
          (resolveJumpTarget tk.targets (jumpTargetPc (pc + 1) brOff))
          (boundOffset ⟨tk, b⟩ (resolveJumpTarget tk.targets (jumpTargetPc (pc + 1) brOff)))
      | some (dest, inv) => emitJccRelaxFixup
          (fusedPrefix ir tk b pc paid cuB w0 w1 w32 isImm op cond dst src aluImm cmpImm)
          (if inv then invertCond (jmpCondToX64 cond) else jmpCondToX64 cond) dest) := by
  unfold emitX64Op fusedPrefix
  dsimp only
  split
  · rw [withCb_cb']
    cases redirect with
    | none => rfl
    | some p => obtain ⟨dest, inv⟩ := p; rfl
  · rw [withCb_cb']
    cases redirect with
    | none => rfl
    | some p => obtain ⟨dest, inv⟩ := p; rfl

/-- An immediate ALU half does not depend on the source register. -/
theorem emitAluAt_imm (st : EmitState) (ver : Version) (pc : UInt32) (r : Int) (w0 w1 w32 : Bool)
    (op : AluOp) (dst src : Sbpf.Reg) (imm : Int32) :
    emitAluAt st ver pc r w0 w1 w32 true op dst src imm =
      emitAluAt st ver pc r w0 w1 w32 true op dst 0 imm := by
  unfold emitAluAt
  simp only [↓reduceIte]

/-- A register ALU half does not depend on the immediate. -/
theorem emitAluAt_reg (st : EmitState) (ver : Version) (pc : UInt32) (r : Int) (w0 w1 w32 : Bool)
    (op : AluOp) (dst src : Sbpf.Reg) (imm : Int32) :
    emitAluAt st ver pc r w0 w1 w32 false op dst src imm =
      emitAluAt st ver pc r w0 w1 w32 false op dst src 0 := by
  unfold emitAluAt
  simp only [Bool.false_eq_true, ↓reduceIte]

/-- The ALU half of a fused op is emitted as the slot of the one-slot program is. -/
theorem emitAluAt_view (ver : Version) (plan : MachPlan) (tk : EmitTasks) (b : CodeBuf)
    (pc : Nat) (paid : Int) (cuB : Nat) (w0 w1 w32 isImm : Bool) (op : AluOp) (dst src : Sbpf.Reg) (imm : Int32)
    {irA : PackedIrProg} (hver : irA.version = ver) :
    emitAluAt ⟨tk, b⟩ ver pc.toUInt32 (paid - (cuB + 1)) w0 w1 w32 isImm op dst src imm =
      emitX64Op irA plan ⟨tk, b⟩ pc (aluView w32 isImm op dst src imm) paid cuB w0 w1 false
        none := by
  subst hver
  cases isImm
  · rw [emitAluAt_reg]
    cases w32 <;> (unfold emitX64Op; rfl)
  · rw [emitAluAt_imm]
    cases w32 <;> (unfold emitX64Op; rfl)

/-- The ALU ops an operand-well-formed fused op holds. -/
def fusedOpOk (w32 isImm : Bool) (op : AluOp) : Bool :=
  if w32 then alu32OpOk op else (isImm || alu64RegOpOk op)

theorem aluView_cases {w32 isImm : Bool} {op : AluOp} (h : fusedOpOk w32 isImm op = true)
    (d : Fin 10) (src : Sbpf.Reg) (imm : Int32) :
    (NoTrap op ∧ AluSlot (aluView w32 isImm op d.val.toUInt8 src imm)) ∨
      (¬ NoTrap op ∧ DivSlot (aluView w32 isImm op d.val.toUInt8 src imm)) := by
  have ex : NoTrap op ∨ ∃ sg q, op = divOp sg q := by
    cases op <;> first
      | exact Or.inl trivial
      | exact Or.inr ⟨false, true, rfl⟩
      | exact Or.inr ⟨false, false, rfl⟩
      | exact Or.inr ⟨true, true, rfl⟩
      | exact Or.inr ⟨true, false, rfl⟩
  rcases ex with hn | ⟨sg, q, rfl⟩
  · left
    refine ⟨hn, ?_⟩
    have h64 : isImm = false → w32 = false → IsPureAlu64Reg op := by
      intro h1 h2
      subst h1
      subst h2
      cases op <;> first | trivial | exact absurd h (by decide) | exact hn.elim
    have h32 : w32 = true → Alu32Pure op := by
      intro h2
      subst h2
      cases op <;> first | trivial | exact absurd h (by cases isImm <;> decide) | exact hn.elim
    cases w32 <;> cases isImm
    · exact .reg64 op d src (h64 rfl rfl)
    · exact .imm64 op d imm hn
    · exact .reg32 op d src (h32 rfl)
    · exact .imm32 op d imm (h32 rfl)
  · right
    refine ⟨divOp_trap sg q, ?_⟩
    cases w32 <;> cases isImm
    · exact .reg64 sg q d src
    · exact .imm64 sg q d imm
    · exact .reg32 sg q d src
    · exact .imm32 sg q d imm

theorem noTrap_val {ver : Version} {vm : VmState} {w32 isImm : Bool} {op : AluOp}
    (h : fusedOpOk w32 isImm op = true) (hn : NoTrap op) (dst src : Sbpf.Reg) (imm : Int32) :
    ∃ v, fusedVal ver vm w32 isImm op dst src imm = some v := by
  unfold fusedVal
  cases w32
  · exact noTrap64_some ver hn isImm _ _
  · refine alu32Pure_some ver ?_ isImm _ _
    cases op <;> first | trivial | exact absurd h (by cases isImm <;> decide) | exact hn.elim

/-- The two trap edges of a dividing half, for a guest program `ir`. -/
def FusedTraps (op : AluOp) (a : X64Arch) (base : Addr) (cb : CodeBuf) (offs : Array UInt32) (ptid : UInt32)
    (tk : EmitTasks) (ir : PackedIrProg) (sys : SyscallHandler) (st : PackedIrState)
    (ms : X64Arch.MachineState) (n : Int) : Prop :=
  TrapStep a base (finalizeX64CodeBuf cb offs ptid).1 ir sys st ms .divByZeroOrOverflow
    { st.vm with cu := st.vm.cu - 1, faultKind := FAULT_DIV_BY_ZERO } n
    (x64RemapOff cb offs offs[(stubZero tk).toNat]!.toNat) ∨
  TrapStep a base (finalizeX64CodeBuf cb offs ptid).1 ir sys st ms .divByZeroOrOverflow
    { st.vm with cu := st.vm.cu - 1, faultKind := FAULT_DIV_OVERFLOW } n
    (x64RemapOff cb offs offs[(divOverflowId tk op).toNat]!.toNat)

/-- A decided condition reached from the slot's own start. -/
theorem HalfRun.of_dec {a : X64Arch} {base : Addr} {b b3 cb : CodeBuf} {offs : Array UInt32}
    {ptid : UInt32} {rho : Sbpf.Reg} {cc : X64Cond} {tkn : Bool} {st : PackedIrState}
    {ms m1 : X64Arch.MachineState} {n : Int} {k1 : Nat} {post : Gprs → Gprs → Prop} {vm' : VmState}
    (h : DecBuf a.profile st.vm b b3 rho cc tkn post)
    (hs1 : StepN a.machine k1 ms m1)
    (hf1 : X64Frame a.profile.feat defaultZoneMap hotMask 0 ms.1 m1.1)
    (hcu1 : m1.1.cpu.gpr.get x64Cu = ms.1.cpu.gpr.get x64Cu)
    (hsrc : SrcOk a.profile.feat m1.1 st.vm rho) (hrel : X64Boundary m1.1 st n)
    (hw : CodeBufFixupsWf b) (wf : X64RelaxFixupsWf cb) (ext : X64Ext b3 cb)
    (hat : X64At a.profile.feat base (finalizeX64CodeBuf cb offs ptid).1
      (x64RemapOff cb offs b.bytes.size) m1.1)
    (hsz : 11 ≤ vm'.regs.size)
    (hpost : ∀ G0 G, (∀ r, r ≠ rax → G0.get r = m1.1.cpu.gpr.get r) → post G0 G →
      (∀ i : Fin 10, G.get (hostReg i) = (vm'.getReg i.val.toUInt8).toBitVec) ∧
      ∀ r, r ≠ rax → (∀ i, r ≠ hostReg i) → G.get r = G0.get r) :
    HalfRun a base (finalizeX64CodeBuf cb offs ptid).1 ms vm'
      (x64RemapOff cb offs b3.bytes.size) cc tkn := by
  obtain ⟨k, G0, G, r, hk0, hp⟩ := h.run hsrc hrel hw wf ext hat
  obtain ⟨p1, p2⟩ := hpost G0 G hk0 hp
  refine ⟨m1, k1, k, G, hs1, hat.2, hf1, r, hsz, p1, ?_, fun r hr => ?_⟩
  · rw [p2 _ (by decide) (fun i => (hostReg_ne_x64Cu i).symm), hk0 _ (by decide), hcu1]
  · have hh : ∀ r : X64Reg, ((hotMask &&& FrameSpec.regBit r.val) == 0) = true →
        r ≠ rax ∧ ∀ i, r ≠ hostReg i := by decide
    rw [p2 r (hh r hr).1 (hh r hr).2, hk0 r (hh r hr).1]

theorem setReg_get {vm : VmState} (hsz : 11 ≤ vm.regs.size) (d i : Fin 10) (v : UInt64) :
    (vm.setReg d.val.toUInt8 v).getReg i.val.toUInt8 =
      if i = d then v else vm.getReg i.val.toUInt8 := by
  split
  · rename_i h
    subst h
    exact vmState_getReg_setReg_self vm _ v (by rw [fin10_toUInt8_toNat]; omega)
  · rename_i h
    refine vmState_getReg_setReg_ne vm _ _ v (fun he => h ?_)
    have := congrArg UInt8.toNat he
    rw [fin10_toUInt8_toNat, fin10_toUInt8_toNat] at this
    exact Fin.ext this

/-- **Everything a fused op does before its branch**: the ALU half and the condition, or the
    trap of a dividing half to its stub. -/
theorem fused_half (a : X64Arch) (base : Addr) {b cb : CodeBuf} {offs : Array UInt32}
    {ptid : UInt32} {tk : EmitTasks} (plan : MachPlan) {paid : Int} {cuB : Nat} {n : Int}
    {w0 w1 w32 isImm : Bool} {op : AluOp}
    {cond : JmpCond} {d : Fin 10} {src : Sbpf.Reg} {aluImm cmpImm : Int32} {ir : PackedIrProg}
    {st : PackedIrState} {ms : X64Arch.MachineState} (sys : SyscallHandler)
    (hok : fusedOpOk w32 isImm op = true)
    (hsrc : isImm = false → SrcOk a.profile.feat ms.1 st.vm src)
    (hcu : ¬ st.vm.cu ≤ 0) (hcold : st.coldMidBlock = false)
    (hrel : X64Boundary ms.1 st (n + 1 + 1))
    (hw : CodeBufFixupsWf b) (wf : X64RelaxFixupsWf cb)
    (ext : CodeBufFixupsWf (fusedPrefix ir tk b st.vm.pc paid cuB w0 w1 w32 isImm op cond
        d.val.toUInt8 src aluImm cmpImm) →
      X64Ext (fusedPrefix ir tk b st.vm.pc paid cuB w0 w1 w32 isImm op cond d.val.toUInt8 src
        aluImm cmpImm) cb)
    (hwA : fusedWritesDst op = true → CodeBufFixupsWf (emitAluAt ⟨tk, b⟩ ir.version
      st.vm.pc.toUInt32 (paid - (cuB + 1)) w0 w1 w32 isImm op d.val.toUInt8 src
      aluImm).cb)
    (stubs : ¬ NoTrap op → StubsOk cb offs ptid (stubZero tk) (divOverflowId tk op))
    (hat : X64At a.profile.feat base (finalizeX64CodeBuf cb offs ptid).1
      (x64RemapOff cb offs b.bytes.size) ms.1) :
    CodeBufFixupsWf (fusedPrefix ir tk b st.vm.pc paid cuB w0 w1 w32 isImm op cond d.val.toUInt8
      src aluImm cmpImm) ∧
    ((∃ v, fusedVal ir.version st.vm w32 isImm op d.val.toUInt8 src aluImm = some v ∧
      HalfRun a base (finalizeX64CodeBuf cb offs ptid).1 ms
        { st.vm with regs := if fusedWritesDst op then (st.vm.setReg d.val.toUInt8 v).regs
          else st.vm.regs }
        (x64RemapOff cb offs (fusedPrefix ir tk b st.vm.pc paid cuB w0 w1 w32 isImm op cond
          d.val.toUInt8 src aluImm cmpImm).bytes.size)
        (jmpCondToX64 cond) (jccW w32 cond v (sext32To64 cmpImm))) ∨
     FusedTraps op a base cb offs ptid tk
      (aluIr ir.version st.vm.pc (aluView w32 isImm op d.val.toUInt8 src aluImm)) sys st ms
      (n + 1)) := by
  have hsz11 := hrel.1.2.1
  have hregOk : isImm = false → RegOk src := fun h => (hsrc h).imp id (fun h => h.1)
  have hsrcRho : SrcOk a.profile.feat ms.1 st.vm (if isImm then d.val.toUInt8 else src) := by
    cases isImm
    · exact hsrc rfl
    · exact Or.inl (fin10_lt10 d)
  cases hwr : fusedWritesDst op with
  | false =>
    -- `and`: the test
    have hop : op = .and := by cases op <;> first | rfl | exact absurd hwr (by decide)
    subst hop
    simp only [fusedPrefix, hwr, Bool.false_eq_true, ↓reduceIte] at ext ⊢
    have hc := (condBuf_and a.profile st.vm b w32 isImm cond d aluImm cmpImm hregOk).dec
    have hw3 := hc.ext.2 hw
    refine ⟨hw3, Or.inl ⟨andW w32 (st.vm.getReg d.val.toUInt8)
      (if isImm then sext32To64 aluImm else st.vm.getReg src), ?_, ?_⟩⟩
    · cases w32 <;> rfl
    · refine HalfRun.of_dec hc (.zero ms) (X64Frame.refl _ _ _ hrel.1.1 |>.weaken
        (u32_zero_subset _) (by decide)) rfl hsrcRho hrel hw wf (ext hw3) hat hsz11
        (fun G0 G h0 hp => ⟨fun i => ?_, fun r h1 _ => hp r h1⟩)
      rw [hp _ (hostReg_ne_rax i), h0 _ (hostReg_ne_rax i)]
      exact hrel.1.2.2 i
  | true =>
    obtain ⟨hver, hnum, hget⟩ := aluIr_spec ir.version st.vm.pc w32 isImm op d.val.toUInt8 src
      aluImm
    generalize hirA : aluIr ir.version st.vm.pc (aluView w32 isImm op d.val.toUInt8 src aluImm) =
      irA at hver hnum hget ⊢
    have hbA := emitAluAt_view ir.version plan tk b st.vm.pc paid cuB w0 w1 w32 isImm op
      d.val.toUInt8 src aluImm hver
    have hwA' := hwA hwr
    simp only [fusedPrefix, hwr, ↓reduceIte] at ext ⊢
    cases hex : fusedFlagsExact ir.version w32 isImm op cond d.val.toUInt8 aluImm cmpImm with
    | true =>
      -- the ALU instruction's own flags
      simp only [hex, ↓reduceIte] at ext ⊢
      obtain ⟨-, -, hopE, -⟩ := flagsExact_spec hex
      have hn : NoTrap op := by rcases hopE with rfl | rfl | rfl | rfl <;> trivial
      obtain ⟨v, hv⟩ := noTrap_val (ver := ir.version) (vm := st.vm) hok hn d.val.toUInt8 src aluImm
      have hbuf : (emitAluAt ⟨tk, b⟩ ir.version st.vm.pc.toUInt32 (paid - (cuB + 1)) w0 w1
          w32 isImm op d.val.toUInt8 src aluImm).cb =
          aluBuf ir.version b w32 isImm op d.val.toUInt8 src aluImm w0 w1 := by
        cases w32 <;> cases isImm <;> rcases hopE with rfl | rfl | rfl | rfl <;> rfl
      rw [hbuf] at ext hwA' ⊢
      refine ⟨hwA', Or.inl ⟨v, hv, HalfRun.of_dec (exact_dec a.profile ir.version st.vm b w32 isImm
        op cond d src aluImm cmpImm w0 w1 hex hv) (.zero ms) (X64Frame.refl _ _ _ hrel.1.1 |>.weaken
        (u32_zero_subset _) (by decide)) rfl hsrcRho hrel hw wf (ext hwA') hat
        (by simpa [VmState.setReg] using hsz11) (fun G0 G h0 hp => ⟨fun i => ?_,
          fun r h1 h2 => hp.2 r h1 (h2 d)⟩)⟩⟩
      show _ = ((st.vm.setReg d.val.toUInt8 v).getReg i.val.toUInt8).toBitVec
      rw [setReg_get hsz11]
      split
      · rename_i h
        subst h
        exact hp.1
      · rename_i h
        rw [hp.2 _ (hostReg_ne_rax i) (hostReg_ne_of_ne h), h0 _ (hostReg_ne_rax i)]
        exact hrel.1.2.2 i
    | false =>
      simp only [hex, Bool.false_eq_true, ↓reduceIte] at ext ⊢
      -- the ALU half as a slot
      have hview : ∀ {vm : VmState} (bA : CodeBuf), CondBuf a.profile vm bA
          (if w32 then emitX64Cmp32Imm bA cond d.val.toUInt8 cmpImm
            else emitX64Cmp64Imm bA cond d.val.toUInt8 cmpImm) d.val.toUInt8 (jmpCondToX64 cond)
          (jccW w32 cond (vm.getReg d.val.toUInt8) (sext32To64 cmpImm)) := by
        intro vm bA
        cases w32
        · exact condBuf_cmp64Imm a.profile vm bA cond _ cmpImm
        · exact condBuf_cmp32Imm a.profile vm bA cond _ cmpImm
      have hw3 := (hview (vm := st.vm) _).dec.ext.2 hwA'
      have x3 := ext hw3
      have xA := (hview (vm := st.vm) _).dec.ext.1.trans x3
      refine ⟨hw3, ?_⟩
      have hguest := guest_alu (sys := sys) (ir := irA) hcu (by rw [hnum]; omega) hcold hget
      rw [hver] at hguest
      have finish : ∀ {E : Effect}, (∀ st s st' t, E st s st' t → Quiet a.profile.feat st s st' t) →
          SlotStep a E base (finalizeX64CodeBuf cb offs ptid).1 irA sys st ms (n + 1)
            (st.vm.pc + 1) (x64RemapOff cb offs (emitAluAt ⟨tk, b⟩ ir.version st.vm.pc.toUInt32
              (paid - (cuB + 1)) w0 w1 w32 isImm op d.val.toUInt8 src
              aluImm).cb.bytes.size) →
          ∃ v, fusedVal ir.version st.vm w32 isImm op d.val.toUInt8 src aluImm = some v ∧
            HalfRun a base (finalizeX64CodeBuf cb offs ptid).1 ms
              { st.vm with regs := (st.vm.setReg d.val.toUInt8 v).regs }
              (x64RemapOff cb offs (if w32 then emitX64Cmp32Imm (emitAluAt ⟨tk, b⟩ ir.version
                st.vm.pc.toUInt32 (paid - (cuB + 1)) w0 w1 w32 isImm op d.val.toUInt8 src
                aluImm).cb cond d.val.toUInt8 cmpImm else emitX64Cmp64Imm (emitAluAt ⟨tk, b⟩
                ir.version st.vm.pc.toUInt32 (paid - (cuB + 1)) w0 w1 w32 isImm op
                d.val.toUInt8 src aluImm).cb cond d.val.toUInt8 cmpImm).bytes.size)
              (jmpCondToX64 cond) (jccW w32 cond v (sext32To64 cmpImm)) := by
        intro E hE hs
        obtain ⟨st1, m1, k1, h1, -, -, -, -, h6, h7, h8, h9⟩ := hs
        cases hv : fusedVal ir.version st.vm w32 isImm op d.val.toUInt8 src aluImm with
        | none =>
          rw [hguest.2 hv] at h1
          cases h1
        | some v =>
          rw [hguest.1 v hv] at h1
          cases h1
          refine ⟨v, rfl, ?_⟩
          have hvv : (wrote st d.val.toUInt8 v (st.vm.pc + 1)).vm.getReg d.val.toUInt8 = v := by
            show (st.vm.setReg d.val.toUInt8 v).getReg d.val.toUInt8 = v
            rw [setReg_get hsz11, ite_eq_left rfl]
          have hc := (hview (vm := (wrote st d.val.toUInt8 v (st.vm.pc + 1)).vm)
            (emitAluAt ⟨tk, b⟩ ir.version st.vm.pc.toUInt32 (paid - (cuB + 1)) w0 w1 w32
              isImm op d.val.toUInt8 src aluImm).cb).dec
          rw [hvv] at hc
          refine HalfRun.of_dec hc h6 (hE _ _ _ _ h9).1 ?_ (Or.inl (fin10_lt10 d)) h7 hwA' wf x3 h8
            h7.1.2.1 (fun G0 G h0 hp => ⟨fun i => ?_, fun r h1 _ => hp r h1⟩)
          · rw [h7.2, hrel.2]
            exact (cu_debit_step st.vm.cu (n + 1)).symm
          · rw [hp _ (hostReg_ne_rax i), h0 _ (hostReg_ne_rax i)]
            exact h7.1.2.2 i
      rcases aluView_cases hok d src aluImm with ⟨hn, hs⟩ | ⟨hn, hs⟩
      · left
        have hsl := alu_emitX64Op a base (plan := plan) (paid := paid) (cuB := cuB) (w0 := w0)
          (w1 := w1) (slow := false) (redirect := none) (tk := tk) (sys := sys) (ir := irA) hs hcu
          (by rw [hnum]; omega) hcold hget (fun s hs' => by
            cases w32 <;> cases isImm <;> first
              | (cases hs'; exact hsrc rfl)
              | cases hs') hrel hw wf (by rw [← hbA]; exact xA) hat
        rw [← hbA] at hsl
        have hspan : (aluView w32 isImm op d.val.toUInt8 src aluImm).slotSpan = 1 := by
          cases w32 <;> cases isImm <;> rfl
        rw [hspan] at hsl
        exact finish (fun _ _ _ _ h => h.quiet) hsl
      · have ha : divAlu (aluView w32 isImm op d.val.toUInt8 src aluImm) = op := by
          cases w32 <;> cases isImm <;> rfl
        have hd := div_emitX64Op a base (plan := plan) (paid := paid) (cuB := cuB) (w0 := w0)
          (w1 := w1) (slow := false) (redirect := none) (tk := tk) (sys := sys) (ir := irA) hs hcu
          (by rw [hnum]; omega) hcold hget (fun s hs' => by
            cases w32 <;> cases isImm <;> first
              | (cases hs'; exact hsrc rfl)
              | cases hs') hrel hw wf (by rw [← hbA]; exact xA) (by rw [ha]; exact stubs hn) hat
        rw [ha, ← hbA] at hd
        rcases hd with hsl | ht | ht
        · exact Or.inl (finish (fun _ _ _ _ h => h.quiet) hsl)
        · exact Or.inr (Or.inl ht)
        · exact Or.inr (Or.inr ht)

/-! ## The whole slot -/

/-- A trap of the ALU half is the fused op's trap. -/
theorem fusedTraps_ir {a : X64Arch} {base : Addr} {cb : CodeBuf} {offs : Array UInt32}
    {ptid : UInt32} {tk : EmitTasks} {ir : PackedIrProg} {sys : SyscallHandler}
    {st : PackedIrState} {ms : X64Arch.MachineState} {n : Int} {w32 isImm : Bool} {op : AluOp}
    {cond : JmpCond} {dst src : Sbpf.Reg} {brOff : Int16} {aluImm cmpImm : Int32}
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hop : ir.getSlot st.vm.pc = .fusedCmpBranch w32 isImm op cond dst src brOff aluImm cmpImm)
    (h : FusedTraps op a base cb offs ptid tk
      (aluIr ir.version st.vm.pc (aluView w32 isImm op dst src aluImm)) sys st ms n) :
    FusedTraps op a base cb offs ptid tk ir sys st ms n := by
  obtain ⟨hver, hnum, hget⟩ := aluIr_spec ir.version st.vm.pc w32 isImm op dst src aluImm
  have hg := guest_alu (sys := sys) hcu (by rw [hnum]; omega) hcold hget
  rw [hver] at hg
  have key : ∀ {code : ExitCode} {vm' : VmState},
      stepPackedIr (aluIr ir.version st.vm.pc (aluView w32 isImm op dst src aluImm)) sys st =
        .halt code vm' → stepPackedIr ir sys st = .halt code vm' := by
    intro code vm' h1
    cases hv : fusedVal ir.version st.vm w32 isImm op dst src aluImm with
    | some v =>
      rw [hg.1 v hv] at h1
      cases h1
    | none =>
      rw [hg.2 hv] at h1
      rw [guest_fused_trap hcu hpc hcold hop hv]
      exact h1
  rcases h with ⟨mt, k, h1, h2⟩ | ⟨mt, k, h1, h2⟩
  · exact Or.inl ⟨mt, k, key h1, h2⟩
  · exact Or.inr ⟨mt, k, key h1, h2⟩

/-- The guest and host sides of a completed fused step. -/
theorem span_of_end {a : X64Arch} {base : Addr} {img : ByteArray} {ir : PackedIrProg}
    {sys : SyscallHandler} {st : PackedIrState} {ms mt : X64Arch.MachineState}
    {op : AluOp} {dst : Sbpf.Reg} {v : UInt64} {tgt k : Nat} {r : Int} {back off : Nat}
    (h10 : dst.toNat ≠ 10)
    (hguest : ∃ short, stepPackedIr ir sys st = .contSpan 1 (fusedNext st op dst v tgt) short)
    (hrel : X64Boundary ms.1 st (r + 2))
    (hstep : StepN a.machine k ms mt)
    (he : HostEnd a.profile.feat base img { st.vm with regs := if fusedWritesDst op
      then (st.vm.setReg dst v).regs else st.vm.regs } ms.1 off back mt.1) :
    SpanStep a (Quiet a.profile.feat) base img ir sys st ms 2 (r - back) tgt off := by
  obtain ⟨short, hg⟩ := hguest
  refine ⟨_, mt, k, Or.inr ⟨short, hg, by decide⟩, rfl, cu_two _, ?_, rfl, hstep,
    ⟨x64SimRel_of_regs he.sim rfl, ?_⟩, he.at_, ⟨he.frame, rfl, rfl, ?_⟩⟩
  · show (if fusedWritesDst op then (st.vm.setReg dst v).regs else st.vm.regs).size = _
    split
    · simp [VmState.setReg]
    · rfl
  · rw [he.meter, hrel.2, show r + 2 = r + ((2 : Nat) : Int) from rfl, meter_back st.vm.cu 2 r back]
    show _ = (st.vm.cu - 1 - 1).toBitVec - _
    rw [cu_two]
  · show VmState.getReg { st.vm with regs := if fusedWritesDst op then (st.vm.setReg dst v).regs
      else st.vm.regs } 10 = _
    split
    · exact vmState_getReg_setReg_ne st.vm dst 10 v (fun h => h10 (by rw [← h]; rfl))
    · rfl

/-- **`fusedCmpBranch` at the bytes `emitX64Op` emits for it, without a redirect.** With the
    ALU half's result `v`, the guest charges two units and branches on the comparison of `v`; the
    host reaches the bound target when taken and the end of the slot otherwise.
    Both edges carry `n` outstanding from `n + 2` at entry. Neither refunds it.
    A division trap consumes one guest unit and reaches its stub with `n + 1`
    outstanding. -/
theorem fused_emitX64Op (a : X64Arch) (base : Addr) {b cb : CodeBuf} {offs : Array UInt32}
    {ptid : UInt32} {tk : EmitTasks} {plan : MachPlan} {paid : Int} {cuB : Nat} {n : Int} {w0 w1 slow : Bool}
    {w32 isImm : Bool} {op : AluOp} {cond : JmpCond} {d : Fin 10} {src : Sbpf.Reg}
    {brOff : Int16} {aluImm cmpImm : Int32} {ir : PackedIrProg} {sys : SyscallHandler}
    {st : PackedIrState} {ms : X64Arch.MachineState}
    (hok : fusedOpOk w32 isImm op = true)
    (hsrc : isImm = false → SrcOk a.profile.feat ms.1 st.vm src)
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hop : ir.getSlot st.vm.pc =
      .fusedCmpBranch w32 isImm op cond d.val.toUInt8 src brOff aluImm cmpImm)
    (hfund : (2 : Int) ≤ st.vm.cu.toInt)
    (hrel : X64Boundary ms.1 st (n + 2))
    (hw : CodeBufFixupsWf b) (wf : X64RelaxFixupsWf cb) (hsize : cb.bytes.size < 2 ^ 31)
    (hwA : fusedWritesDst op = true → CodeBufFixupsWf (emitAluAt ⟨tk, b⟩ ir.version
      st.vm.pc.toUInt32 (paid - (cuB + 1)) w0 w1 w32 isImm op d.val.toUInt8 src
      aluImm).cb)
    (ext : X64Ext (emitX64Op ir plan ⟨tk, b⟩ st.vm.pc (.fusedCmpBranch w32 isImm op cond
      d.val.toUInt8 src brOff aluImm cmpImm) paid cuB w0 w1 slow none).cb cb)
    (stubs : ¬ NoTrap op → StubsOk cb offs ptid (stubZero tk) (divOverflowId tk op))
    (ht : TargetOk cb offs ptid (resolveJumpTarget tk.targets (jumpTargetPc (st.vm.pc + 1) brOff))
      (boundOffset ⟨tk, b⟩ (resolveJumpTarget tk.targets (jumpTargetPc (st.vm.pc + 1) brOff))))
    (hnext : x64RemapOff cb offs (emitX64Op ir plan ⟨tk, b⟩ st.vm.pc (.fusedCmpBranch w32 isImm op
      cond d.val.toUInt8 src brOff aluImm cmpImm) paid cuB w0 w1 slow none).cb.bytes.size <
      (finalizeX64CodeBuf cb offs ptid).1.size)
    (hat : X64At a.profile.feat base (finalizeX64CodeBuf cb offs ptid).1
      (x64RemapOff cb offs b.bytes.size) ms.1) :
    (∃ v tkn, fusedVal ir.version st.vm w32 isImm op d.val.toUInt8 src aluImm = some v ∧
      tkn = jccW w32 cond v (sext32To64 cmpImm) ∧
      SpanStep a (Quiet a.profile.feat) base (finalizeX64CodeBuf cb offs ptid).1 ir sys st ms 2 n
        (if tkn then jumpTargetPc (st.vm.pc + 1) brOff else st.vm.pc + 2)
        (if tkn then x64RemapOff cb offs offs[(resolveJumpTarget tk.targets
            (jumpTargetPc (st.vm.pc + 1) brOff)).toNat]!.toNat
         else x64RemapOff cb offs (emitX64Op ir plan ⟨tk, b⟩ st.vm.pc (.fusedCmpBranch w32 isImm op
          cond d.val.toUInt8 src brOff aluImm cmpImm) paid cuB w0 w1 slow none).cb.bytes.size)) ∨
    FusedTraps op a base cb offs ptid tk ir sys st ms (n + 1) := by
  rw [fused_emit] at ext hnext ⊢
  dsimp only at ext hnext ⊢
  obtain ⟨hw3, h⟩ := fused_half a base (n := n) plan sys hok hsrc hcu hcold
    (by rwa [show n + 1 + 1 = n + 2 by omega]) hw wf (fun hw3 => ext_condBranch (refund := 0) offs ptid hw3 wf hsize ext ht) hwA stubs hat
  rcases h with ⟨v, hv, hrun⟩ | h
  · left
    refine ⟨v, _, hv, rfl, ?_⟩
    obtain ⟨mt, k, hstep, he⟩ := hrun.finish (back := 0) (fun hl hr => by
      have hcr := condBranch_run (refund := 0) hw3 wf hl hr (by decide) hsize ext ht hnext
      simpa only [ite_self] using hcr)
    have hsp := span_of_end (back := 0) (sys := sys) (fin10_ne10 d)
      (guest_fused_cont hcu hpc hcold hop hv hfund) hrel hstep he
    simp only [Int.ofNat_zero, Int.sub_zero] at hsp
    exact hsp
  · exact Or.inr (fusedTraps_ir hcu hpc hcold hop h)

/-- **`fusedCmpBranch` with a redirect**: the same half, then one relaxable branch to the
    redirect's label on the condition or its inverse. The debit stays held on both edges. -/
theorem fused_emitX64Op_redirect (a : X64Arch) (base : Addr) {b cb : CodeBuf}
    {offs : Array UInt32} {ptid : UInt32} {tk : EmitTasks} {plan : MachPlan} {paid : Int} {cuB : Nat} {n : Int}
    {w0 w1 slow : Bool} {dest : UInt32} {inv : Bool}
    {w32 isImm : Bool} {op : AluOp} {cond : JmpCond} {d : Fin 10} {src : Sbpf.Reg}
    {brOff : Int16} {aluImm cmpImm : Int32} {ir : PackedIrProg} {sys : SyscallHandler}
    {st : PackedIrState} {ms : X64Arch.MachineState}
    (hok : fusedOpOk w32 isImm op = true)
    (hsrc : isImm = false → SrcOk a.profile.feat ms.1 st.vm src)
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hop : ir.getSlot st.vm.pc =
      .fusedCmpBranch w32 isImm op cond d.val.toUInt8 src brOff aluImm cmpImm)
    (hfund : (2 : Int) ≤ st.vm.cu.toInt)
    (hrel : X64Boundary ms.1 st (n + 2))
    (hw : CodeBufFixupsWf b) (wf : X64RelaxFixupsWf cb) (hsize : cb.bytes.size < 2 ^ 31)
    (hwA : fusedWritesDst op = true → CodeBufFixupsWf (emitAluAt ⟨tk, b⟩ ir.version
      st.vm.pc.toUInt32 (paid - (cuB + 1)) w0 w1 w32 isImm op d.val.toUInt8 src
      aluImm).cb)
    (ext : X64Ext (emitX64Op ir plan ⟨tk, b⟩ st.vm.pc (.fusedCmpBranch w32 isImm op cond
      d.val.toUInt8 src brOff aluImm cmpImm) paid cuB w0 w1 slow (some (dest, inv))).cb cb)
    (stubs : ¬ NoTrap op → StubsOk cb offs ptid (stubZero tk) (divOverflowId tk op))
    (hlt : dest.toNat < offs.size) (hv : ValidX64TargetOff cb offs[dest.toNat]!.toNat)
    (hin : x64RemapOff cb offs offs[dest.toNat]!.toNat <
      (finalizeX64CodeBuf cb offs ptid).1.size)
    (hat : X64At a.profile.feat base (finalizeX64CodeBuf cb offs ptid).1
      (x64RemapOff cb offs b.bytes.size) ms.1) :
    (∃ v tkn, fusedVal ir.version st.vm w32 isImm op d.val.toUInt8 src aluImm = some v ∧
      tkn = jccW w32 cond v (sext32To64 cmpImm) ∧
      SpanStep a (Quiet a.profile.feat) base (finalizeX64CodeBuf cb offs ptid).1 ir sys st ms 2 n
        (if tkn then jumpTargetPc (st.vm.pc + 1) brOff else st.vm.pc + 2)
        (if (tkn != inv) then x64RemapOff cb offs offs[dest.toNat]!.toNat
         else x64RemapOff cb offs (emitX64Op ir plan ⟨tk, b⟩ st.vm.pc (.fusedCmpBranch w32 isImm op
          cond d.val.toUInt8 src brOff aluImm cmpImm) paid cuB w0 w1 slow
          (some (dest, inv))).cb.bytes.size)) ∨
    FusedTraps op a base cb offs ptid tk ir sys st ms (n + 1) := by
  rw [fused_emit] at ext ⊢
  dsimp only at ext ⊢
  generalize hcc : (if inv then invertCond (jmpCondToX64 cond) else jmpCondToX64 cond) = cc' at ext ⊢
  have hle := jccRelax_size (fusedPrefix ir tk b st.vm.pc paid cuB w0 w1 w32 isImm op cond
    d.val.toUInt8 src aluImm cmpImm) cc' dest
  have hb2 := ext.bytes.1
  have x3 := (X64Ext.emitJccRelaxFixup (fusedPrefix ir tk b st.vm.pc paid cuB w0 w1 w32 isImm op
    cond d.val.toUInt8 src aluImm cmpImm) cc' dest (by omega)).trans ext
  obtain ⟨hw3, h⟩ := fused_half a base (n := n) plan sys hok hsrc hcu hcold
    (by rwa [show n + 1 + 1 = n + 2 by omega]) hw wf (fun _ => x3) hwA stubs hat
  rcases h with ⟨v, hv', hrun⟩ | h
  · left
    refine ⟨v, _, hv', rfl, ?_⟩
    have site := jccSite (ptid := ptid) cc' hw3 wf ext hlt hv
    have small : ∀ o, x64RemapOff cb offs o ≤ o := fun o => x64RemapOff_le_self _ _ _
    obtain ⟨mt, k, hstep, he⟩ := hrun.finish (back := 0)
      (off' := if (jccW w32 cond v (sext32To64 cmpImm) != inv)
        then x64RemapOff cb offs offs[dest.toNat]!.toNat
        else x64RemapOff cb offs (emitJccRelaxFixup (fusedPrefix ir tk b st.vm.pc paid cuB w0 w1
          w32 isImm op cond d.val.toUInt8 src aluImm cmpImm) cc' dest).bytes.size)
      (fun {s0 k G} hl hr => ⟨k + 1, G, by
        refine ExecSteps.trans hr (fun t h => ?_)
        have hl' := loadedX64_of_same_mem_pkru hl (by rw [h.1.proc_eq]) h.1.pkru_eq
        refine (jcc_either_rel8_or_rel32_spec a.profile t base _ _ _ _ _ hl' h.1.rip_eq
          h.1.tf_false (fun _ => (hl' _ hin).1)
          (Nat.lt_of_le_of_lt (Nat.le_trans (small _) hb2) hsize)
          (Nat.lt_of_le_of_lt (Nat.le_trans (small _) hv.1) hsize) site).mono (fun t' h2 => ?_)
        have h3 := h.1.trans h2
        have hc' : ({ t.cpu.rflags with rf := false } : Rflags).cond cc'.code =
            (jccW w32 cond v (sext32To64 cmpImm) != inv) := by
          rw [rflags_cond_rf_false, ← hcc]
          cases inv
          · simp [h.2]
          · simp [rflags_cond_invertCond, h.2]
        rw [hc', h.1.gprs_eq] at h3
        cases hx : (jccW w32 cond v (sext32To64 cmpImm) != inv) <;> (rw [hx] at h3; exact h3),
        fun _ _ => rfl, (BitVec.add_zero _).symm⟩)
    simpa only [Int.ofNat_zero, Int.sub_zero] using
      span_of_end (back := 0) (fin10_ne10 d) (guest_fused_cont hcu hpc hcold hop hv' hfund)
        hrel hstep he
  · exact Or.inr (fusedTraps_ir hcu hpc hcold hop h)

/-- Both successors of a direct fused branch retain exactly the same signed
    debit. The host meter does not change as the guest consumes two units.
    This is an equality of register bits, so it also covers negative debits. -/
theorem fused_meter {a : X64Arch} {base : Addr} {img : ByteArray} {ir : PackedIrProg}
    {sys : SyscallHandler} {st : PackedIrState} {ms : X64Arch.MachineState} {n : Int} {next off : Nat}
    (entry : X64Boundary ms.1 st (n + 2))
    (span : SpanStep a (Quiet a.profile.feat) base img ir sys st ms 2 n next off) :
    ∃ st' mt k, (∃ short, stepPackedIr ir sys st = .contSpan 1 st' short) ∧
      st'.vm.pc = next ∧ st'.vm.cu = st.vm.cu - 2 ∧ StepN a.machine k ms mt ∧
      X64At a.profile.feat base img off mt.1 ∧ X64Boundary mt.1 st' n ∧
      mt.1.cpu.gpr.get x64Cu = ms.1.cpu.gpr.get x64Cu := by
  obtain ⟨st', mt, k, guest, pc, cu, _, _, run, rel, atEnd, _⟩ := span
  rcases guest with ⟨_, h⟩ | ⟨short, step, _⟩
  · cases h
  refine ⟨st', mt, k, ⟨short, step⟩, pc, cu, run, atEnd, rel, ?_⟩
  rw [entry.2, rel.2, cu]
  exact (cu_debit_steps st.vm.cu n 2).symm

namespace BackEdge
open X64Machine

def slot : IrOpView := .fusedCmpBranch false true .and .eq 0 0 (-2) 1 0
def prog : PackedIrProg := aluIr .v0 0 slot
def start : CodeBuf := emitNop {}
def tasks : EmitTasks := { (default : EmitTasks) with targets := mkFixedTargets 1, targetOffs := #[1] }
def body : CodeBuf := (emitX64Op prog default ⟨tasks, start⟩ 0 slot 5 0 false false false none).cb
def buf : CodeBuf := emitRet body
def image : ByteArray := (finalizeX64CodeBuf buf #[1] 0).1
def guest : PackedIrState := { vm := { (default : VmState) with regs := Array.replicate 11 0, pc := 0, cu := 6 } }
def initial : X64Arch.MachineState :=
  let s := loadImage image ByteArray.empty ByteArray.empty
  ({ s with cpu := { s.cpu with rip := x64CodeBase.add 1, gpr := { s.cpu.gpr with rdi := 0, r15 := 1 } } }, 0)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
/-- A taken TEST/JE back edge in an emitted image. The guest has four
    units left, the meter holds one, and the division-trap alternative
    is impossible. Refunding the three outstanding units would give four. -/
theorem taken_keeps_three :
    X64Boundary initial.1 guest (3 + 2) ∧
    ¬ FusedTraps .and X64Target.arch x64CodeBase buf #[1] 0 tasks prog defaultSyscallHandler guest initial 4 ∧
    ∃ st' mt k, (∃ short, stepPackedIr prog defaultSyscallHandler guest = .contSpan 1 st' short) ∧
      st'.vm.pc = 0 ∧ st'.vm.cu = 4 ∧ StepN X64Target.arch.machine k initial mt ∧
      X64At X64Target.arch.profile.feat x64CodeBase image 1 mt.1 ∧
      X64Boundary mt.1 st' 3 ∧ mt.1.cpu.gpr.get x64Cu = 1 ∧ ¬ X64Boundary mt.1 st' 0 := by
  have rel : X64Boundary initial.1 guest (3 + 2) := by
    refine ⟨⟨rfl, Nat.le_refl _, ?_⟩, rfl⟩
    decide +kernel
  have here : X64At X64Target.arch.profile.feat x64CodeBase image 1 initial.1 := by
    refine ⟨rfl, fun i hi => ?_⟩
    rw [show image.size = 11 by decide +kernel] at hi
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10)
      with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  have wf : X64RelaxFixupsWf buf :=
    ⟨by decide +kernel, fun i h => absurd h (Nat.not_lt_zero i), fun i h => absurd h (Nat.not_lt_zero _)⟩
  have ext : X64Ext body buf := .of_pure (X64Proofs.isPrefix_emitRet body) rfl
  have target : TargetOk buf #[1] 0 0 1 :=
    ⟨by decide, ⟨by decide +kernel, fun i h => absurd h (Nat.not_lt_zero i)⟩,
      fun _ _ => rfl, by decide +kernel⟩
  have op : prog.getSlot guest.vm.pc = .fusedCmpBranch false true .and .eq 0 0 (-2) 1 0 := rfl
  have value : fusedVal prog.version guest.vm false true .and 0 0 1 = some 0 := rfl
  have noTrap : ¬ FusedTraps .and X64Target.arch x64CodeBase buf #[1] 0 tasks prog defaultSyscallHandler guest initial 4 := by
    obtain ⟨_, step⟩ := guest_fused_cont (sys := defaultSyscallHandler) (by decide) (by decide +kernel) rfl op value (by decide)
    rintro (⟨_, _, halt, _⟩ | ⟨_, _, halt, _⟩) <;> rw [step] at halt <;> cases halt
  have res := fused_emitX64Op X64Target.arch x64CodeBase (n := 3) (b := start) (cb := buf)
    (offs := #[1]) (ptid := 0) (tk := tasks) (plan := default) (paid := 5) (cuB := 0)
    (w0 := false) (w1 := false) (slow := false) (d := 0) (ir := prog) (sys := defaultSyscallHandler)
    (st := guest) (ms := initial) (w32 := false) (isImm := true) (op := .and) (cond := .eq)
    (src := 0) (brOff := -2) (aluImm := 1) (cmpImm := 0)
    rfl (fun h => nomatch h) (by decide) (by decide +kernel) rfl op (by decide) rel
    ⟨fun _ h => absurd h List.not_mem_nil, CodeBufFixupsWf.empty.sorted⟩ wf (by decide +kernel)
    (fun h => nomatch h) ext (fun h => absurd trivial h) target (by decide +kernel) here
  obtain ⟨v, take, val, rfl, span⟩ := res.resolve_right noTrap
  obtain rfl := Option.some.inj (val.symm.trans value)
  have actual : SpanStep X64Target.arch (Quiet X64Target.arch.profile.feat) x64CodeBase image
      prog defaultSyscallHandler guest initial 2 3 0 1 := span
  obtain ⟨st', mt, k, step, pc, cu, run, atEnd, last, same⟩ := fused_meter rel actual
  have four : st'.vm.cu = 4 := cu
  have one : mt.1.cpu.gpr.get x64Cu = 1 := same
  refine ⟨rel, noTrap, st', mt, k, step, pc, four, run, atEnd, last, one, fun h => ?_⟩
  have bad := h.2
  rw [one, four] at bad
  exact absurd bad (by decide)

#trjitt_verify_axioms taken_keeps_three
end BackEdge
#trjitt_verify_axioms fused_meter

#trjitt_verify_axioms exact_dec
#trjitt_verify_axioms fused_emit
#trjitt_verify_axioms fused_half
#trjitt_verify_axioms fused_emitX64Op
#trjitt_verify_axioms fused_emitX64Op_redirect

end Trjitt.Backend.X64OpSimFused
