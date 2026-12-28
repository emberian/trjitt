import Trjitt.Backend.X64PubkeySlowRounds
import Trjitt.Backend.X64PubkeySlowEmit
import Trjitt.Backend.X64JumpRun

/-!
# `pubkeyEqBranch` outside a guarded slice on x86-64

The native replay loads the eight words of the two keys through `translateLoad`, in the order the
replaced instructions load them, and branches once after the last.

`sim_slowPubkey` covers every outcome: the branch either way, and a fault at any of the eight loads
with the guest pc, cost and refund of the replaced load. With `sim_pubkey` for guarded slices this
is the whole of the macro.
-/

set_option linter.unusedSimpArgs false

namespace Trjitt.Backend.X64OpSimWinMacro
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

open ZellicX86
open Trjitt.Sbpf Trjitt.Ir
open Trjitt.Tactics Trjitt.Tactics.ZellicX86Sim Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Encoder Trjitt.Emit.X64Step Trjitt.Emit.X64Stepper Trjitt.Emit.MemAndCallSim
open Trjitt.Backend Trjitt.Backend.BitVecBridges Trjitt.Backend.X64IsaLemmas
open Trjitt.Backend.X64CodeBuf Trjitt.Backend.X64EmitOps Trjitt.Backend.X64Emit
open Trjitt.Backend.X64Proofs Trjitt.Backend.TargetCfgSim Trjitt.Backend.CodeSep
open Trjitt.Backend.X64Rel Trjitt.Backend.X64SliceSim Trjitt.Backend.X64XmmProofs
open Trjitt.Backend.X64BranchSites Trjitt.Backend.X64RunKit Trjitt.Backend.X64CondBranch
open Trjitt.Backend.X64OpSim Trjitt.Backend.X64OpSimMacro
open Trjitt.Backend.X64OpSimTrap (FaultStubEntry)
open Trjitt.Backend.X64HostOracle Trjitt.Backend.X64OpSimMem
open Trjitt.Backend.X64SlowSite Trjitt.Backend.X64SlowExec Trjitt.Backend.X64OpSimSlow
open Trjitt.Backend.X64OpSimRaw Trjitt.Backend.X64ScratchRun
open Trjitt.Backend.X64StoreFault (Is St Keep)
open Trjitt.Backend.Arm64SliceSim (wrote stepPackedIr_hot)

theorem pkAddr_even (X Y : UInt64) (k : Nat) : pkAddr X Y (2 * k) = X + UInt64.ofNat (8 * k) := by
  unfold pkAddr
  rw [ite_eq_left (by omega), show 2 * k / 2 = k by omega]

theorem pkAddr_odd (X Y : UInt64) (k : Nat) :
    pkAddr X Y (2 * k + 1) = Y + UInt64.ofNat (8 * k) := by
  unfold pkAddr
  rw [ite_eq_right (by omega), show (2 * k + 1) / 2 = k by omega]

theorem int16_range (x : Int16) : -32768 ≤ x.toInt ∧ x.toInt < 32768 := ⟨x.le_toInt, x.toInt_lt⟩

theorem addr_offA (st : PackedIrState) (bA : Sbpf.Reg) (off : Int16) (Y : UInt64) {k : Nat}
    (hk : k < 4) : guestAddr st bA (pkOffA off k) =
      pkAddr (st.vm.getReg bA + sextInt64 (off.toInt - 8)) Y (2 * k) := by
  obtain ⟨h1, h2⟩ := int16_range off
  rw [pkAddr_even, ← sext_add]
  unfold guestAddr pkOffA
  rw [BitVecBridges.sext32To64_eq_sextInt64, Int32.toInt_ofInt_of_le (by omega) (by omega)]

theorem addr_offB (st : PackedIrState) (bB : Sbpf.Reg) (off : Int16) (X : UInt64) {k : Nat}
    (hk : k < 4) : guestAddr st bB (pkOffB off k) =
      pkAddr X (st.vm.getReg bB + sextInt64 off.toInt) (2 * k + 1) := by
  obtain ⟨h1, h2⟩ := int16_range off
  rw [pkAddr_odd, ← sext_add]
  unfold guestAddr pkOffB
  rw [BitVecBridges.sext32To64_eq_sextInt64, Int32.toInt_ofInt_of_le (by omega) (by omega)]

theorem or_beq_zero (x y : BitVec 64) : (x ||| y == 0) = ((x == 0) && (y == 0)) := by
  rw [Bool.eq_iff_iff, Bool.and_eq_true, beq_iff_eq, beq_iff_eq, beq_iff_eq]
  exact BitVec.or_eq_zero_iff

theorem xor_beq_zero (x y : UInt64) : (x.toBitVec ^^^ y.toBitVec == 0) = (x == y) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
  exact BitVec.xor_eq_zero_iff.trans UInt64.toBitVec_inj

/-- No accumulated difference is equality of all four pairs. -/
theorem pkAcc_zero (x y : Nat → UInt64) : (pkAcc x y 4 == 0) =
    ((x 0 == y 0) && (x 1 == y 1) && (x 2 == y 2) && (x 3 == y 3)) := by
  simp only [pkAcc, or_beq_zero, xor_beq_zero, beq_self_eq_true, Bool.and_true]
  cases x 0 == y 0 <;> cases x 1 == y 1 <;> cases x 2 == y 2 <;> cases x 3 == y 3 <;> rfl

/-- The effect of the replay: the invariant under a widened layout, every general register but the
    scratch registers and the meter, and the low half of every vector register but `xmm5` and `xmm6`. -/
def ReplayEff (ver : Version) (cfg : AgaveConfig) (feat : Features) (env : HostEnv)
    (HL : HostLayout) (L : X64Site) (top : Nat) (policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop := by table_policy) : Effect := fun _ s st' t =>
  (∃ HL', HL.Wider HL' ∧ MemInv ver cfg feat env HL' L top st' t) ∧ Keep [rax, rcx, rdx, x64Cu] s.cpu.gpr t.cpu.gpr ∧
    ∀ y, y ≠ 5 → y ≠ 6 → xmmLo t y = xmmLo s y

/-- `SpanStep` on the oracle machine (the eight checked loads may call the lazy-read host). -/
def OPubkeyStep (a : X64Arch) {ver : Version} {env : HostEnv} {sys : SyscallHandler}
    (H : HostCallContract ver a.profile env sys) (E : Effect) (img : ByteArray) (ir : PackedIrProg)
    (st : PackedIrState) (ms : X64Arch.MachineState) (g : HostSide) (c : Nat) (n : Int) (next off' : Nat) : Prop :=
  ∃ (st' : PackedIrState) (mt : X64Arch.MachineState) (k : Nat),
    ((stepPackedIr ir sys st = .cont st' ∧ c = 1) ∨
      ∃ short, stepPackedIr ir sys st = .contSpan (c - 1) st' short ∧ 1 < c) ∧ st'.vm.pc = next ∧
    st'.vm.cu = st.vm.cu - Int64.ofInt (c : Int) ∧ st'.vm.regs.size = st.vm.regs.size ∧
    st'.coldMidBlock = false ∧ StepN (a.oracleMachine H) k (ms, g) (mt, g) ∧
    X64Boundary mt.1 st' n ∧ X64At a.profile.feat env.code.base img off' mt.1 ∧ E st ms.1 st' mt.1

/-- The guest halts at slot `pc + i` of the macro at `addr`, and the host stands at the fault stub at
    image offset `F` with `refund` units of the block debit outstanding. -/
def PkTrap (a : X64Arch) {ver : Version} {env : HostEnv} {sys : SyscallHandler}
    (H : HostCallContract ver a.profile env sys) (cfg : AgaveConfig) (HL : HostLayout)
    (L : X64Site) (top : Nat) (img : ByteArray) (ir : PackedIrProg)
    (st : PackedIrState) (ms : X64Arch.MachineState) (g : HostSide) (i : Nat) (addr : UInt64)
    (refund : Int) (F : Nat) : Prop :=
  let vm' := loadFaultVm cfg
    { st.vm with cu := st.vm.cu - Int64.ofInt (i + 1 : Nat), pc := st.vm.pc + i } .b8 addr
  ((stepPackedIr ir sys st = .halt .accessViolation vm' ∧ i = 0) ∨
    ∃ short, stepPackedIr ir sys st = .haltSpan i .accessViolation vm' short) ∧
  ∃ (mt : X64Arch.MachineState) (k : Nat) (HL' : HostLayout),
    StepN (a.oracleMachine H) k (ms, g) (mt, g) ∧
    HL'.flatPtr = HL.flatPtr ∧
    FaultStubEntry a.profile.feat env.code.base img F refund vm' mt.1 ∧
    MemInv ver cfg a.profile.feat env HL' L top st mt.1 ∧
    env.faultVaddr mt.1.proc.mm.mem = addr.toBitVec

section Slot

variable {a : X64Arch} {ver : Version} {env : HostEnv} {HL : HostLayout} {L : X64Site} {top : Nat}
  {st : PackedIrState} {ms : X64Arch.MachineState} {ir : PackedIrProg} {sys : SyscallHandler}
  {b cb : CodeBuf} {offs : Array UInt32} {tid tl : UInt32}

/-- With the window of a word's side cached, the guest load succeeds. -/
theorem side_none {wf : WinFact} {ws : UInt8} {off : Int} {δ k : Nat}
    (hE : WinExpectHolds st ws (.exact wf)) (hV : PackedIrStateValid st)
    (hg : ir.cfg.enableStackFrameGaps = false) (ho : wf.minOff.toInt + (δ : Int) = off)
    (hs : δ + 32 ≤ wf.span.toNat) (hk : k < 4)
    (hbad : st.vm.mem.loadWithCfg ir.cfg .b8
      (st.vm.getReg wf.baseReg + sextInt64 off + UInt64.ofNat (8 * k)) = none) :
    st.getWin ws = none := by
  cases hw : st.getWin ws with
  | none => rfl
  | some lw =>
    have := hit_loads (ir := ir) hE hV hg (k := δ + 8 * k) (off := off + ((8 * k : Nat) : Int))
      (by omega) (by omega) lw hw
    rw [sext_add, hbad] at this
    cases this

/-- With the window of a side cached, its words are the bytes of the window. -/
theorem side_words {wf : WinFact} {ws : UInt8} {off : Int} {δ : Nat} {x : Nat → UInt64}
    (hE : WinExpectHolds st ws (.exact wf)) (hV : PackedIrStateValid st)
    (hg : ir.cfg.enableStackFrameGaps = false) (ho : wf.minOff.toInt + (δ : Int) = off)
    (hs : δ + 32 ≤ wf.span.toNat)
    (hx : ∀ k, k < 4 → st.vm.mem.loadWithCfg ir.cfg .b8
      (st.vm.getReg wf.baseReg + sextInt64 off + UInt64.ofNat (8 * k)) = some (x k)) :
    ∀ lw, st.getWin ws = some lw → δ + 32 ≤ lw.span ∧ ∀ k, k < 4 →
      readRegionBytes (getRegion st.vm.mem lw.region) .b8 (lw.hostOff + δ + 8 * k) = x k := by
  intro lw hw
  refine ⟨by rw [(hE lw hw).2.2.1]; exact hs, fun k hk => ?_⟩
  have := hit_loads (ir := ir) hE hV hg (k := δ + 8 * k) (off := off + ((8 * k : Nat) : Int))
    (by omega) (by omega) lw hw
  rw [sext_add, hx k hk] at this
  rw [Nat.add_assoc]
  exact (Option.some.inj this).symm

theorem sim_slowPubkey {H : HostCallContract ver a.profile env sys} {g : HostSide}
    {span cuT cuA wsA wsB r2 r3 wa wb ta tb : UInt8} {a0 a1 : UInt32}
    {offA offB : Int16} {dA dB : UInt16} {wfA wfB : WinFact} {av : Nat → UInt32}
    {diff cont tgt target : UInt32} {n : Int}
    (hsp : (span == 0) = false)
    (hop : ir.getSlot st.vm.pc = .macroOp .pubkeyEqBranch span cuT cuA wsA wsB r2 r3 a0 a1)
    (hinA : ir.getSlot (st.vm.pc + 3) = .fastWinLoad wa .b8 ta wfA.baseReg offA dA)
    (hinB : ir.getSlot (st.vm.pc + 1) = .fastWinLoad wb .b8 tb wfB.baseReg offB dB)
    (hg : ir.cfg.enableStackFrameGaps = false) (hV : PackedIrStateValid st)
    (hEA : WinExpectHolds st wsA (.exact wfA)) (hEB : WinExpectHolds st wsB (.exact wfB))
    (oA : wfA.minOff.toInt + ((a0 &&& 0xFFFF).toNat : Int) + 8 = offA.toInt)
    (oB : wfB.minOff.toInt + ((a0 >>> 16).toNat : Int) = offB.toInt)
    (sA : (a0 &&& 0xFFFF).toNat + 32 ≤ wfA.span.toNat) (sB : (a0 >>> 16).toNat + 32 ≤ wfB.span.toNat)
    (hbA : wfA.baseReg.toNat < 11) (hbB : wfB.baseReg.toNat < 11)
    (hI : MemInv ver ir.cfg a.profile.feat env HL L top st ms.1)
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hfund : (max (Ir.decodeMacroCu cuT) (Ir.decodeMacroCu cuA) : Nat) ≤ st.vm.cu.toInt)
    (h13 : 13 ≤ max (Ir.decodeMacroCu cuT) (Ir.decodeMacroCu cuA))
    (hrel : X64Boundary ms.1 st (n + (max (Ir.decodeMacroCu cuT) (Ir.decodeMacroCu cuA) : Nat)))
    (hw : CodeBufFixupsWf b) (wf : X64RelaxFixupsWf cb) (hsize : cb.bytes.size < 2 ^ 31)
    (ext : X64Ext (slowPubkeyBuf b wfA.baseReg wfB.baseReg (pkOffA offA) (pkOffB offB) tl av diff
      (r2 != 0) (max (Ir.decodeMacroCu cuT) (Ir.decodeMacroCu cuA) - Ir.decodeMacroCu cuA)
      (max (Ir.decodeMacroCu cuT) (Ir.decodeMacroCu cuA) - Ir.decodeMacroCu cuT)
      cont tgt target) cb)
    (T : ∀ j, j < 8 → Targets env cb offs tid tl (av j))
    (ht : TargetOk cb offs tid tgt target) (hc : TargetOk cb offs tid cont 0)
    (hdlt : diff.toNat < offs.size)
    (hdiff : offs[diff.toNat]!.toNat = (slowPubkeyHead b wfA.baseReg wfB.baseReg (pkOffA offA)
      (pkOffB offB) tl av diff (r2 != 0)
      (max (Ir.decodeMacroCu cuT) (Ir.decodeMacroCu cuA) - Ir.decodeMacroCu cuA)
      (max (Ir.decodeMacroCu cuT) (Ir.decodeMacroCu cuA) - Ir.decodeMacroCu cuT)
      cont tgt target).bytes.size)
    (hdin : x64RemapOff cb offs offs[diff.toNat]!.toNat < (finalizeX64CodeBuf cb offs tid).1.size)
    (hat : X64At a.profile.feat env.code.base (finalizeX64CodeBuf cb offs tid).1
      (x64RemapOff cb offs b.bytes.size) ms.1)
    (hT : LoadsAt a H ir.cfg (finalizeX64CodeBuf cb offs tid).1
      (x64RemapOff cb offs offs[tl.toNat]!.toNat)) :
    (∃ tkn : Bool, OPubkeyStep a H (ReplayEff ver ir.cfg a.profile.feat env HL L top)
      (finalizeX64CodeBuf cb offs tid).1 ir st ms g
      (if tkn then Ir.decodeMacroCu cuT else Ir.decodeMacroCu cuA)
      n
      (if tkn then pkTarget st.vm.pc span a1 else st.vm.pc + span.toNat)
      (if tkn then x64RemapOff cb offs offs[tgt.toNat]!.toNat
       else if r2 != 0 then x64RemapOff cb offs offs[cont.toNat]!.toNat
       else x64RemapOff cb offs (slowPubkeyBuf b wfA.baseReg wfB.baseReg (pkOffA offA) (pkOffB offB) tl av diff
          (r2 != 0) (max (Ir.decodeMacroCu cuT) (Ir.decodeMacroCu cuA) - Ir.decodeMacroCu cuA)
          (max (Ir.decodeMacroCu cuT) (Ir.decodeMacroCu cuA) - Ir.decodeMacroCu cuT)
          cont tgt target).bytes.size)) ∨
    ∃ j, j < 8 ∧ PkTrap a H ir.cfg HL L top (finalizeX64CodeBuf cb offs tid).1 ir st ms g
      (pkIdx j) (pkAddr (st.vm.getReg wfA.baseReg + sextInt64 (offA.toInt - 8))
        (st.vm.getReg wfB.baseReg + sextInt64 offB.toInt) j)
      (n + (max (Ir.decodeMacroCu cuT) (Ir.decodeMacroCu cuA) : Nat) - (pkIdx j + 1 : Nat))
      (x64RemapOff cb offs offs[(av j).toNat]!.toNat) := by
  have hct := macroCu_lt cuT
  have hca := macroCu_lt cuA
  have hmT := Nat.le_max_left (Ir.decodeMacroCu cuT) (Ir.decodeMacroCu cuA)
  have hmA := Nat.le_max_right (Ir.decodeMacroCu cuT) (Ir.decodeMacroCu cuA)
  have hpos := fun t => macroCost_pos cuT cuA t
  generalize hmx : max (Ir.decodeMacroCu cuT) (Ir.decodeMacroCu cuA) = mx at *
  -- the layout
  have hszb := ext.bytes.1
  have hcb := wf.sizeLt
  generalize hr4 : pkRounds b wfA.baseReg wfB.baseReg (pkOffA offA) (pkOffB offB) tl av 4 = c0
  have g0 : X64DriverWalk.Grew b c0 := by rw [← hr4]; exact grew_pkRounds 4
  unfold slowPubkeyBuf at ext hszb ⊢
  unfold slowPubkeyHead at ext hszb hdiff ⊢
  rw [hr4] at ext hszb hdiff ⊢
  generalize hcj : emitJccFixup c0 .ne diff = cj at ext hszb hdiff ⊢
  have g1 : X64DriverWalk.Grew c0 cj := by rw [← hcj]; infer_instance
  generalize hce : pkEqArm cj (r2 != 0) (mx - Ir.decodeMacroCu cuA)
    (mx - Ir.decodeMacroCu cuT) cont tgt target = ce at ext hszb hdiff ⊢
  have g2 : X64DriverWalk.Grew cj ce := by
    rw [← hce]; unfold pkEqArm addMeter; infer_instance
  have g3 : X64DriverWalk.Grew ce (pkDiffArm ce (r2 != 0) (mx - Ir.decodeMacroCu cuA)
      (mx - Ir.decodeMacroCu cuT) tgt target) := by
    unfold pkDiffArm addMeter; infer_instance
  have l1 := g1.le; have l2 := g2.le; have l3 := g3.le
  have w0 := (g0.ext (by omega) hw).2
  obtain ⟨x1, w1⟩ := g1.ext (by omega) w0
  obtain ⟨x2, w2⟩ := g2.ext (by omega) w1
  obtain ⟨x3, -⟩ := g3.ext (by omega) w2
  have ye := x3.trans ext
  have yj := x2.trans ye
  have y0 := x1.trans yj
  -- the eight loads
  have hRnds := rounds_run (H := H) (g := g) (av := av) (tl := tl)
    (X := st.vm.getReg wfA.baseReg + sextInt64 (offA.toInt - 8))
    (Y := st.vm.getReg wfB.baseReg + sextInt64 offB.toInt) hbA hbB
    (fun k hk => addr_offA st _ offA _ hk) (fun k hk => addr_offB st _ offB _ hk) T hI hrel hw wf hat hT
    4 (Nat.le_refl _) (by rw [hr4]; exact y0)
  rw [hr4] at hRnds
  rcases hRnds with ⟨ok, m, m1, HL1, run1, hwid1, hI1, hrel1, hat1, hk1, hx1, -, hzf⟩ |
    ⟨j, hj, old, hbad, k, mt, HL', run, hflat, hI2, hrel2, hat2, hfv⟩
  rotate_left
  · -- a fault
    right
    have hwin : st.getWin wsA = none ∨ st.getWin wsB = none := by
      have hc : (∃ k, k < 4 ∧ j = 2 * k) ∨ ∃ k, k < 4 ∧ j = 2 * k + 1 := by
        rcases Nat.mod_two_eq_zero_or_one j with h | h
        · exact .inl ⟨j / 2, by omega, by omega⟩
        · exact .inr ⟨j / 2, by omega, by omega⟩
      rcases hc with
        ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩
      · rw [pkAddr_even] at hbad
        exact .inl (side_none hEA hV hg (δ := (a0 &&& 0xFFFF).toNat) (by omega) sA hk hbad)
      · rw [pkAddr_odd] at hbad
        exact .inr (side_none hEB hV hg (δ := (a0 >>> 16).toNat) oB sB hk hbad)
    have guest := guest_pubkey_fault (sys := sys) hj hcu hpc hcold hop hinA hinB hg hwin _ old hbad
    have hi := pkIdx_lt hj
    refine ⟨j, hj, ?_, mt, k, HL', run, hflat, ⟨hat2, x64SimRel_of_regs hrel2.1 rfl, ?_⟩, hI2, hfv⟩
    · unfold stepMacroFaultAt at guest
      rw [ite_eq_right (show ¬ st.vm.cu.toInt < ((pkIdx j + 1 : Nat) : Int) by omega)] at guest
      cases h0 : (pkIdx j == 0)
      · rw [h0, ite_eq_right (by decide)] at guest
        exact .inr ⟨_, guest⟩
      · rw [h0, ite_eq_left rfl] at guest
        exact .inl ⟨guest, beq_iff_eq.mp h0⟩
    · rw [hrel2.2]
      exact (congrArg (fun z => st.vm.cu.toBitVec - BitVec.ofInt 64 z) (show n + (mx : Int) = n + mx - (pkIdx j + 1 : Nat) + (pkIdx j + 1 : Nat)
        by omega)).trans (cu_debit_steps st.vm.cu _ (pkIdx j + 1))
  -- the branch
  left
  let x := fun i => pkWord st.vm.mem ir.cfg (st.vm.getReg wfA.baseReg + sextInt64 (offA.toInt - 8))
    (st.vm.getReg wfB.baseReg + sextInt64 offB.toInt) (2 * i)
  let y := fun i => pkWord st.vm.mem ir.cfg (st.vm.getReg wfA.baseReg + sextInt64 (offA.toInt - 8))
    (st.vm.getReg wfB.baseReg + sextInt64 offB.toInt) (2 * i + 1)
  have lx : ∀ k, k < 4 → st.vm.mem.loadWithCfg ir.cfg .b8 (st.vm.getReg wfA.baseReg +
      sextInt64 (offA.toInt - 8) + UInt64.ofNat (8 * k)) = some (x k) := fun k hk => by
    rw [← pkAddr_even _ (st.vm.getReg wfB.baseReg + sextInt64 offB.toInt)]; exact ok _ (by omega)
  have ly : ∀ k, k < 4 → st.vm.mem.loadWithCfg ir.cfg .b8 (st.vm.getReg wfB.baseReg +
      sextInt64 offB.toInt + UInt64.ofNat (8 * k)) = some (y k) := fun k hk => by
    rw [← pkAddr_odd (st.vm.getReg wfA.baseReg + sextInt64 (offA.toInt - 8))]; exact ok _ (by omega)
  have guest := guest_pubkey (sys := sys) hcu hpc hcold hop hinA hinB hg lx ly
    (side_words hEA hV hg (by omega) sA lx) (side_words hEB hV hg oB sB ly)
  have hz : m1.1.cpu.rflags.zf = ((x 0 == y 0) && (x 1 == y 1) && (x 2 == y 2) && (x 3 == y 3)) :=
    hzf.trans (pkAcc_zero x y)
  generalize hzE : ((x 0 == y 0) && (x 1 == y 1) && (x 2 == y 2) && (x 3 == y 3)) = z at hz
  have htk : pkTaken (r2 != 0) x y = if r2 != 0 then !z else z := by
    unfold pkTaken; rw [hzE]
  generalize pkTaken (r2 != 0) x y = tkn at guest htk
  rw [hsp] at guest
  have hcost : (if tkn then Ir.decodeMacroCu cuT else Ir.decodeMacroCu cuA) ≤ mx := by
    cases tkn <;> assumption
  have gstep := guest_cond_of_eq guest (hpos tkn) (Int.le_trans (Int.ofNat_le.mpr hcost) hfund)
  have hp1 := hI1.inv.proc
  have small : ∀ o, x64RemapOff cb offs o ≤ o := fun o => x64RemapOff_le_self _ _ _
  have run2 := jneFixup_run hrel1.1.1 hz hat1.1 hat1.2 w0 wf (by rw [hcj]; exact yj) hsize hdlt
    (by rw [hdiff]; exact ye.bytes.1) hdin
  rw [hcj, hdiff] at run2
  -- the end of the slot, from any run after the loads that moves only the meter
  have fin : ∀ {k off' : Nat} {next back c : Nat} {G : Gprs},
      X64RunKit.Run a.profile env.code.base m1.1 k off' G →
      (∀ r, r ≠ x64Cu → G.get r = m1.1.cpu.gpr.get r) →
      G.get x64Cu = m1.1.cpu.gpr.get x64Cu + BitVec.ofNat 64 back → back + c = mx →
      (if tkn then Ir.decodeMacroCu cuT else Ir.decodeMacroCu cuA) = c →
      (if tkn then pkTarget st.vm.pc span a1
        else st.vm.pc + (if false then 1 else span.toNat)) = next →
      OPubkeyStep a H (ReplayEff ver ir.cfg a.profile.feat env HL L top)
        (finalizeX64CodeBuf cb offs tid).1 ir st ms g c n next off' := by
    intro k off' next back c G hrun hG hcuG hback hcost' hnext'
    rw [hcost', hnext'] at gstep
    obtain ⟨mt, run3, h2⟩ := a.of_execSteps hrun m1.2
    have hmem : mt.1.proc.mm.mem = m1.1.proc.mm.mem := by rw [h2.proc_eq]
    have hgp : ∀ r, r ≠ x64Cu → mt.1.cpu.gpr.get r = m1.1.cpu.gpr.get r := fun r hr => by
      rw [h2.gprs_eq]; exact hG r hr
    refine ⟨_, mt, m + k, gstep, rfl, rfl, rfl, rfl,
      run1.trans (X64Arch.stepN_oracle_of_machine a H g run3),
      ⟨⟨h2.tf_false, hrel1.1.2.1, fun i => ?_⟩, ?_⟩,
      ⟨h2.rip_eq, loadedX64_of_same_mem_pkru hat1.2 hmem h2.pkru_eq⟩, ⟨HL1, hwid1, ?_⟩, ?_, ?_⟩
    · rw [hgp _ (hostReg_ne_x64Cu i)]
      exact hrel1.1.2.2 i
    · rw [h2.gprs_eq, hcuG, hrel1.2, show n + (mx : Int) = n + back + c by omega]
      exact (X64OpSimLatch.meter_back st.vm.cu c (n + back) back).trans (by rw [Int.add_sub_cancel]; rfl)
    · refine hI1.sameMem hmem h2.pkru_eq (hgp _ (by decide)) (hgp _ (by decide)) (h2.ac_eq.trans hp1.ac) ?_
        (by rw [h2.thread_eq]; exact hp1.shstk) rfl rfl rfl
      exact (congrArg Prod.snd h2.acdf_eq).trans hI1.df
    · intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      rw [hgp r hr.2.2.2]
      exact hk1 r (by simp [hr.1, hr.2.1, hr.2.2.1])
    · intro y h5 h6
      rw [xmmLo_of_vec h2.vec_eq]
      exact hx1 y h5 h6
  refine ⟨tkn, ?_⟩
  subst htk
  generalize (r2 != 0) = isNe at hce ext fin ⊢
  cases isNe <;> cases z
  · -- `jeq`, different keys
    simp only [Bool.false_eq_true, ↓reduceIte] at run2 fin ⊢
    obtain ⟨k3, G3, run3, hG3, hc3⟩ := addMeter_run (offs := offs) (tid := tid) w2 wf ext hat1.2
      (by omega) run2
    exact fin (back := mx - Ir.decodeMacroCu cuA) run3 hG3 hc3 (by omega) rfl rfl
  · -- `jeq`, equal keys
    simp only [Bool.false_eq_true, ↓reduceIte] at run2 fin ⊢
    obtain ⟨k3, G3, run3, hG3, hc3⟩ := localJmp_run run2 hat1.2 w1 wf
      (by rw [← hce] at ye; exact ye) (by omega) hsize ht
    exact fin (back := mx - Ir.decodeMacroCu cuT) run3 hG3 hc3 (by omega) rfl rfl
  · -- `jne`, different keys
    simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte] at run2 fin ⊢
    obtain ⟨k3, G3, run3, hG3, hc3⟩ := localJmp_run run2 hat1.2 w2 wf ext (by omega) hsize ht
    exact fin (back := mx - Ir.decodeMacroCu cuT) run3 hG3 hc3 (by omega) rfl rfl
  · -- `jne`, equal keys
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at run2 fin ⊢
    have ye' : X64Ext (emitJmpFixup (addMeter cj (mx - Ir.decodeMacroCu cuA)) cont) cb := by
      rw [← hce] at ye; exact ye
    have gm : X64DriverWalk.Grew cj (addMeter cj (mx - Ir.decodeMacroCu cuA)) := by
      unfold addMeter; infer_instance
    have gj : X64DriverWalk.Grew (addMeter cj (mx - Ir.decodeMacroCu cuA))
      (emitJmpFixup (addMeter cj (mx - Ir.decodeMacroCu cuA)) cont) := inferInstance
    have hle := ye'.bytes.1
    have hle2 := gj.le
    have wm := (gm.ext (by omega) w1).2
    obtain ⟨k3, G3, run3, hG3, hc3⟩ := addMeter_run (offs := offs) (tid := tid) w1 wf
      ((gj.ext (by omega) wm).1.trans ye') hat1.2 (by omega) run2
    exact fin (back := mx - Ir.decodeMacroCu cuA) (jmpFixup_run run3 hat1.2 wm wf ye' hsize hc) hG3 hc3
      (by omega) rfl rfl

end Slot

#trjitt_verify_axioms sim_slowPubkey

end Trjitt.Backend.X64OpSimWinMacro
