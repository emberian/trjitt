import Trjitt.Backend.Arm64SliceSim
import Trjitt.Backend.Arm64WholeSim

/-!
# The full block-boundary relation and the lift of register-only slots

`Boundary` relates the meter and the eleven guest registers. `HostInv` adds everything else a
block boundary must maintain: context metadata, byte-synced guest regions, call depth, the
pinned frame pointer against guest `r10`, the host frame base and stack pointer, and the saved
caller frames against `vm.frames`. `Arm64Rel` is their conjunction.

Every slot whose effect is `Quiet` preserves `HostInv`, so a `SlotSim Quiet` fragment, its
slices and its blocks are simulations at `Arm64Rel` level with no further proof. `trace_run`,
`trace_exit` and `trace_block_small` turn a funded block (header, slice, terminator) into the
`Arm64CfgTrace` that `Arm64CfgSim` consumes, for any fragment, effect and invariant.
-/

namespace Trjitt.Backend.Arm64Rel

open BitVec
open Trjitt.Sbpf
open Trjitt.Ir
open Trjitt.Tactics
open Trjitt.Tactics.LnsymSim
open Trjitt.Tactics.FrameSpec
open Trjitt.Emit.Arm64Encoder
open Trjitt.Emit.Arm64Stepper
open Trjitt.Emit.Arm64BranchFrames
open Trjitt.Emit.MemAndCallSim
open Trjitt.Backend.Arm64IsaLemmas
open Trjitt.Backend.Arm64Emit
open Trjitt.Backend.Arm64ExtStepper
open Trjitt.Backend.Arm64ProofBase
open Trjitt.Backend.Arm64MemCallProofs
open Trjitt.Backend.TargetCfgSim
open Trjitt.Backend.Arm64OpSim
open Trjitt.Backend.Arm64SliceSim
open Trjitt.Backend.Arm64WholeSim

/-! ## Host state outside the boundary -/

theorem read_mem_bytes_of_mem_eq {s t : ArmState} (h : t.mem = s.mem) (n : Nat) (a : BitVec 64) :
    read_mem_bytes n a t = read_mem_bytes n a s := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    unfold read_mem_bytes
    simp only [read_mem, h, ih]

/-- The host address the pinned frame register holds when guest `r10` is `r10`: the stack
    region's host pointer plus the offset of `r10` in the guest stack, less the 4 KiB bias of
    the fixed-frame ABI. -/
def hostFrameTop (arena : NativeArena) (fixed : Bool) (r10 : UInt64) : BitVec 64 :=
  arena.stackPtr + (r10.toBitVec - 0x200000000#64) - (if fixed then 4096#64 else 0#64)

/-- A caller frame pushed by `emitCallPushToBuf` at host address `p` holds the guest frame
    `cf`: `r6..r9`, the caller's `r10`, and the caller's pinned frame pointer. -/
structure FrameSaved (arena : NativeArena) (fixed : Bool) (p : BitVec 64) (cf : CallFrame)
    (s : ArmState) : Prop where
  r6  : read_mem_bytes 8 p s = cf.savedR6.toBitVec
  r7  : read_mem_bytes 8 (p + 8#64) s = cf.savedR7.toBitVec
  r8  : read_mem_bytes 8 (p + 16#64) s = cf.savedR8.toBitVec
  r9  : read_mem_bytes 8 (p + 24#64) s = cf.savedR9.toBitVec
  r10 : read_mem_bytes 8 (p + 32#64) s = cf.savedR10.toBitVec
  top : read_mem_bytes 8 (p + 40#64) s = hostFrameTop arena fixed cf.savedR10

/-- Host address of the `j`-th caller frame below the frame base `fb`. -/
def frameAt (fb : BitVec 64) (j : Nat) : BitVec 64 := fb - BitVec.ofNat 64 (64 * (j + 1))

/-- Everything a block boundary maintains besides the meter and the guest registers, against
    the guest memory `mem`, call stack `frames` and frame pointer `r10`.
    `calls` is the plan's internal-call flag: the prologue initialises the call-depth register
    only when it is set. `ret pc` is the host address a callee returns to for guest return pc
    `pc`. The live link register holds it for the innermost frame; each deeper frame's
    saved-link slot holds it for the frame below. -/
structure HostInv (arena : NativeArena) (fixed calls : Bool) (fb : BitVec 64) (ret : Nat → BitVec 64)
    (mem : GuestMem) (frames : Array CallFrame) (r10 : UInt64) (s : ArmState) : Prop where
  ctx   : CtxMetadataLoaded arena s
  gmem  : GuestMemMapped arena mem s
  depth : calls = true → r (.GPR xCallDepth) s = BitVec.ofNat 64 frames.size
  top   : r (.GPR xFrameTop) s = hostFrameTop arena fixed r10
  fp    : r (.GPR 29#5) s = fb
  sp    : r (.GPR 31#5) s = fb - BitVec.ofNat 64 (64 * frames.size)
  saved : ∀ (j : Nat) (hj : j < frames.size), FrameSaved arena fixed (frameAt fb j) frames[j] s
  link  : ∀ (j : Nat) (hj : j < frames.size),
            (if j + 1 = frames.size then r (.GPR 30#5) s
             else read_mem_bytes 8 (frameAt fb (j + 1) + 48#64) s) = ret frames[j].returnPc

/-- The host half of `Quiet` preserves the invariant: it reads only registers outside the
    scratch footprint and memory. -/
theorem HostInv.of_frame {arena : NativeArena} {fixed calls : Bool} {fb : BitVec 64}
    {ret : Nat → BitVec 64} {mem : GuestMem} {frames : Array CallFrame} {r10 : UInt64}
    {s t : ArmState} (hf : Arm64Frame defaultZoneMap scratchMask 0 s t)
    (h : HostInv arena fixed calls fb ret mem frames r10 s) :
    HostInv arena fixed calls fb ret mem frames r10 t := by
  have hmem : t.mem = s.mem := hf.mem_eq_of_pure
  have rd : ∀ (n : Nat) (a : BitVec 64), read_mem_bytes n a t = read_mem_bytes n a s :=
    read_mem_bytes_of_mem_eq hmem
  have sync : ∀ (p : BitVec 64) (reg : MemRegion), RegionBytesSynced p reg s →
      RegionBytesSynced p reg t :=
    fun p reg hb i hi => (congrFun hmem _).trans (hb i hi)
  obtain ⟨⟨c0, c1, c2, c3, c4, c5, c6, c7, c8⟩,
    ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12⟩, hdepth, htop, hfp, hsp, hsaved, hlink⟩ := h
  refine ⟨⟨(hf.gpr 0#5 (by decide)).trans c0, (rd _ _).trans c1, (rd _ _).trans c2,
      (rd _ _).trans c3, (rd _ _).trans c4, (rd _ _).trans c5, (rd _ _).trans c6,
      (rd _ _).trans c7, (rd _ _).trans c8⟩,
    ⟨g1, g2, sync _ _ g3, g4, g5, sync _ _ g6, g7, g8, sync _ _ g9, g10, g11, sync _ _ g12⟩,
    fun hc => (hf.gpr xCallDepth (by decide)).trans (hdepth hc),
    (hf.gpr xFrameTop (by decide)).trans htop,
    (hf.gpr 29#5 (by decide)).trans hfp, hf.sp.trans hsp, fun j hj => ?_, fun j hj => ?_⟩
  · obtain ⟨a6, a7, a8, a9, a10, atop⟩ := hsaved j hj
    exact ⟨(rd _ _).trans a6, (rd _ _).trans a7, (rd _ _).trans a8, (rd _ _).trans a9,
      (rd _ _).trans a10, (rd _ _).trans atop⟩
  · have hl := hlink j hj
    rw [rd, hf.gpr 30#5 (by decide)]
    exact hl

/-- The invariant as a predicate on a guest and a host state. -/
def Inv (arena : NativeArena) (fixed calls : Bool) (fb : BitVec 64) (ret : Nat → BitVec 64) :
    PackedIrState → ArmState → Prop :=
  fun st s => HostInv arena fixed calls fb ret st.vm.mem st.vm.frames (st.vm.getReg 10) s

/-- **The lift.** A `Quiet` slot preserves the invariant. -/
theorem inv_quiet (arena : NativeArena) (fixed calls : Bool) (fb : BitVec 64) (ret : Nat → BitVec 64)
    (st : PackedIrState) (s : ArmState) (st' : PackedIrState) (t : ArmState)
    (hq : Quiet st s st' t) (h : Inv arena fixed calls fb ret st s) : Inv arena fixed calls fb ret st' t := by
  obtain ⟨hf, hm, hfr, h10⟩ := hq
  unfold Inv at h ⊢
  rw [hm, hfr, h10]
  exact h.of_frame hf

theorem inv_frame (arena : NativeArena) (fixed calls : Bool) (fb : BitVec 64) (ret : Nat → BitVec 64)
    (st : PackedIrState) (s t : ArmState)
    (hf : Arm64Frame defaultZoneMap scratchMask 0 s t) (h : Inv arena fixed calls fb ret st s) :
    Inv arena fixed calls fb ret st t :=
  HostInv.of_frame hf h

/-- The full block-boundary relation with `n` units of the block debit still to consume. -/
def Arm64Rel (arena : NativeArena) (fixed calls : Bool) (fb : BitVec 64) (ret : Nat → BitVec 64)
    (s : ArmState) (st : PackedIrState) (n : Nat) : Prop :=
  Boundary s st n ∧ Inv arena fixed calls fb ret st s

/-! ## Slices and blocks at `Arm64Rel` level -/

/-- **Slice induction at `Arm64Rel` level**, for any fragment with a `Quiet` slot simulation. -/
theorem rel_run {arena : NativeArena} {fixed calls : Bool} {fb : BitVec 64} {ret : Nat → BitVec 64}
    {base : BitVec 64} {frag : Frag} (hsim : SlotSim Quiet base frag)
    {ir : PackedIrProg} {env : EmitEnv} {cb : CodeBuf} (offs : Array UInt32)
    (sys : SyscallHandler) {pc i pcEnd iEnd len : Nat}
    (lay : Laid frag ir env cb pc i pcEnd iEnd len)
    (n : Nat) (st : PackedIrState) (s : ArmState)
    (hpc : st.vm.pc = pc) (hsize : st.vm.regs.size = 11) (hcold : st.coldMidBlock = false)
    (hfund : ((n + len : Nat) : Int) ≤ st.vm.cu.toInt)
    (hrel : Arm64Rel arena fixed calls fb ret s st (n + len))
    (hat : AtWord base (applyArm64Fixups cb offs) i s) :
    ∃ (st' : PackedIrState) (t : ArmState) (k : Nat),
      ContPath ir sys (fun q => frag ir env q (ir.getSlot q)) len st st' ∧
      st'.vm.pc = pcEnd ∧ st'.vm.regs.size = 11 ∧ st'.coldMidBlock = false ∧
      st'.vm.cu.toInt = st.vm.cu.toInt - len ∧
      StepN arm64HostMachine k s t ∧ Arm64Rel arena fixed calls fb ret t st' n ∧
      AtWord base (applyArm64Fixups cb offs) iEnd t := by
  obtain ⟨st', t, k, hpath, h1, h2, h3, h4, hrun, hb, hatE, hI⟩ :=
    sim_run (inv_quiet arena fixed calls fb ret) hsim offs sys lay n st s hpc hsize hcold hfund
      hrel.1 hat hrel.2
  exact ⟨st', t, k, hpath, h1, h2, h3, h4, hrun, ⟨hb, hI⟩, hatE⟩

/-- **A funded block prefix at `Arm64Rel` level**, debit below 4096. -/
theorem rel_block_small {arena : NativeArena} {fixed calls : Bool} {fb : BitVec 64}
    {ret : Nat → BitVec 64} {base : BitVec 64} {frag : Frag}
    (hsim : SlotSim Quiet base frag) {ir : PackedIrProg} {env : EmitEnv} {b cb : CodeBuf}
    {offs : Array UInt32} (sys : SyscallHandler) {i j pcEnd iEnd len n : Nat} {tgt : UInt32}
    {st : PackedIrState} {s : ArmState}
    (cost : UInt32) (hcost : cost.toNat = n + len) (pos : 0 < cost.toNat)
    (small : cost.toNat < 4096) (hw : CodeBufFixupsWf b)
    (site : BranchSite (b.emitArm64Word (encodeSubsImm64 xCu xCu (BitVec.ofNat 12 cost.toNat)))
      cb offs tgt (i + 1) j 18)
    (ext : CodeBufExtends (emitBlockHeaderToBuf b cost tgt) cb)
    (lay : Laid frag ir env cb st.vm.pc (i + 2) pcEnd iEnd len)
    (hsize : st.vm.regs.size = 11) (hcold : st.coldMidBlock = false)
    (hfund : (cost.toNat : Int) ≤ st.vm.cu.toInt)
    (hrel : Arm64Rel arena fixed calls fb ret s st 0)
    (hat : AtWord base (applyArm64Fixups cb offs) i s) :
    ∃ (st' : PackedIrState) (t : ArmState) (k : Nat),
      ContPath ir sys (fun q => frag ir env q (ir.getSlot q)) len st st' ∧
      st'.vm.pc = pcEnd ∧ st'.vm.regs.size = 11 ∧ st'.coldMidBlock = false ∧
      st'.vm.cu.toInt = st.vm.cu.toInt - len ∧
      StepN arm64HostMachine k s t ∧ Arm64Rel arena fixed calls fb ret t st' n ∧
      AtWord base (applyArm64Fixups cb offs) iEnd t := by
  obtain ⟨st', t, k, hpath, h1, h2, h3, h4, hrun, hb, hatE, hI⟩ :=
    sim_block_small (inv_quiet arena fixed calls fb ret) (inv_frame arena fixed calls fb ret) hsim sys cost
      hcost pos small hw site ext lay hsize hcold hfund hrel.1 hat hrel.2
  exact ⟨st', t, k, hpath, h1, h2, h3, h4, hrun, ⟨hb, hI⟩, hatE⟩

/-! ## From a funded block to the CFG trace -/

/-- **Interior of a block as a trace.** A laid-out slice of slots that do not end an emission
    unit is a run of `step_cont` constructors in front of whatever trace the state after the
    slice has. -/
theorem trace_run {E : Effect} {I : PackedIrState → ArmState → Prop}
    (hE : ∀ st s st' t, E st s st' t → I st s → I st' t)
    {base : BitVec 64} {frag : Frag} (hsim : SlotSim E base frag)
    {ir : PackedIrProg} {plan : MachPlan} {env : EmitEnv} {cb : CodeBuf} (offs : Array UInt32)
    (sys : SyscallHandler) {entry : PackedIrState → ArmState → Prop}
    {halt : ExitCode → VmState → ArmState → Prop}
    (hmid : ∀ q, frag ir env q (ir.getSlot q) → machPlanEndsUnit ir plan q = false)
    {pc i pcEnd iEnd len : Nat} (lay : Laid frag ir env cb pc i pcEnd iEnd len) :
    ∀ (n : Nat) (st : PackedIrState) (s : ArmState),
      st.vm.pc = pc → st.vm.regs.size = 11 → st.coldMidBlock = false →
      ((n + len : Nat) : Int) ≤ st.vm.cu.toInt →
      Boundary s st (n + len) → AtWord base (applyArm64Fixups cb offs) i s → I st s →
      (∀ (st' : PackedIrState) (t : ArmState), st'.vm.pc = pcEnd → st'.vm.regs.size = 11 →
        st'.coldMidBlock = false → st'.vm.cu.toInt = st.vm.cu.toInt - len →
        Boundary t st' n → AtWord base (applyArm64Fixups cb offs) iEnd t → I st' t →
        Arm64CfgTrace ir plan sys entry halt n st' t) →
      Arm64CfgTrace ir plan sys entry halt (n + len) st s := by
  induction lay with
  | nil pc i =>
    intro n st s hpc hsize hcold _ hrel hat hI kont
    exact kont st s hpc hsize hcold (by simp) hrel hat hI
  | @cons b pc i pcEnd iEnd len hfrag hlt hw hsz ext _ ih =>
    intro n st s hpc hsize hcold hfund hrel hat hI kont
    subst hpc
    have hcu : ¬ st.vm.cu ≤ 0 := cu_pos_of_funded (m := n + len) hfund
    obtain ⟨st1, t1, k1, hstep, hpc1, hcu1, hsize1, hcold1, hrun1, hrel1, hat1, heff⟩ :=
      hsim b cb offs env i (n + len) ir sys st s hfrag hsize hcu hlt hcold hrel hw hsz ext hat
    have hcuInt : st1.vm.cu.toInt = st.vm.cu.toInt - 1 := by
      rw [hcu1]; exact cu_pred_toInt (by omega)
    exact .step_cont hrel (hmid _ hfrag) hstep hrun1
      (ih n st1 t1 hpc1 (hsize1.trans hsize) hcold1 (by omega) hrel1 hat1 (hE _ _ _ _ heff hI)
        (fun st' t h1 h2 h3 h4 h5 h6 h7 => kont st' t h1 h2 h3 (by omega) h5 h6 h7))

/-- **A terminator as the end of a trace.** A slot that ends its emission unit and consumes
    the last unit of the block debit hands over to the entry relation. -/
theorem trace_exit {E : Effect} {I : PackedIrState → ArmState → Prop}
    (hE : ∀ st s st' t, E st s st' t → I st s → I st' t)
    {base : BitVec 64} {img : ByteArray} {ir : PackedIrProg} {plan : MachPlan}
    {sys : SyscallHandler} {entry : PackedIrState → ArmState → Prop}
    {halt : ExitCode → VmState → ArmState → Prop}
    {st : PackedIrState} {s : ArmState} {next j : Nat}
    (hrel : Boundary s st 1) (hend : machPlanEndsUnit ir plan st.vm.pc = true) (hI : I st s)
    (hstep : SlotStep E base img ir sys st s 0 next j)
    (hentry : ∀ (st' : PackedIrState) (t : ArmState), st'.vm.pc = next →
      st'.vm.cu = st.vm.cu - 1 → st'.vm.regs.size = st.vm.regs.size →
      st'.coldMidBlock = false → Boundary t st' 0 → AtWord base img j t → I st' t →
      entry st' t) :
    Arm64CfgTrace ir plan sys entry halt 1 st s := by
  obtain ⟨st', t, k, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hstep
  exact .exit_cont hrel hend h1 h6 (hentry st' t h2 h3 h4 h5 h7 h8 (hE _ _ _ _ h9 hI))

/-- **A funded block as a trace**, debit below 4096: header, a slice of `len` interior slots,
    and a terminator simulated by `hterm`. This is the shape `Arm64CfgSim.enter_fast` asks
    for. The fragment, the effect, the invariant and the entry relation are parameters. -/
theorem trace_block_small {E : Effect} {I : PackedIrState → ArmState → Prop}
    (hE : ∀ st s st' t, E st s st' t → I st s → I st' t)
    (hQ : ∀ st s t, Arm64Frame defaultZoneMap scratchMask 0 s t → I st s → I st t)
    {base : BitVec 64} {frag : Frag} (hsim : SlotSim E base frag)
    {ir : PackedIrProg} {plan : MachPlan} {env : EmitEnv} {b cb : CodeBuf}
    {offs : Array UInt32} (sys : SyscallHandler) {entry : PackedIrState → ArmState → Prop}
    {halt : ExitCode → VmState → ArmState → Prop}
    {i j pcEnd iEnd len : Nat} {tgt : UInt32} {st : PackedIrState} {s : ArmState}
    (cost : UInt32) (hcost : cost.toNat = 1 + len) (small : cost.toNat < 4096)
    (hw : CodeBufFixupsWf b)
    (site : BranchSite (b.emitArm64Word (encodeSubsImm64 xCu xCu (BitVec.ofNat 12 cost.toNat)))
      cb offs tgt (i + 1) j 18)
    (ext : CodeBufExtends (emitBlockHeaderToBuf b cost tgt) cb)
    (hmid : ∀ q, frag ir env q (ir.getSlot q) → machPlanEndsUnit ir plan q = false)
    (lay : Laid frag ir env cb st.vm.pc (i + 2) pcEnd iEnd len)
    (hend : machPlanEndsUnit ir plan pcEnd = true)
    (hsize : st.vm.regs.size = 11) (hcold : st.coldMidBlock = false)
    (hfund : (cost.toNat : Int) ≤ st.vm.cu.toInt)
    (hrel : Boundary s st 0) (hat : AtWord base (applyArm64Fixups cb offs) i s) (hI : I st s)
    (hterm : ∀ (st1 : PackedIrState) (t1 : ArmState), st1.vm.pc = pcEnd →
      st1.vm.regs.size = 11 → st1.coldMidBlock = false → ¬ st1.vm.cu ≤ 0 →
      Boundary t1 st1 1 → AtWord base (applyArm64Fixups cb offs) iEnd t1 → I st1 t1 →
      ∃ next j', SlotStep E base (applyArm64Fixups cb offs) ir sys st1 t1 0 next j' ∧
        ∀ (st' : PackedIrState) (t : ArmState), st'.vm.pc = next → st'.vm.regs.size = 11 →
          st'.coldMidBlock = false → Boundary t st' 0 →
          AtWord base (applyArm64Fixups cb offs) j' t → I st' t → entry st' t) :
    ∃ k t, StepN arm64HostMachine k s t ∧
      Arm64CfgTrace ir plan sys entry halt cost.toNat st t := by
  obtain ⟨t0, hrun0, hrel0, hat0, hq0⟩ :=
    sim_header_small base cost (by omega) small hw site ext hrel hat
  rw [ite_eq_right (by omega)] at hat0
  rw [hcost] at hrel0 hfund ⊢
  refine ⟨2, t0, hrun0, trace_run hE hsim offs sys hmid lay 1 st t0 rfl hsize hcold hfund hrel0
    hat0 (hQ _ _ _ hq0 hI) (fun st1 t1 hp hs hc hcu hb ha hi => ?_)⟩
  obtain ⟨next, j', hss, hen⟩ :=
    hterm st1 t1 hp hs hc (cu_pos_of_funded (m := 0) (by omega)) hb ha hi
  exact trace_exit hE hb (by rw [hp]; exact hend) hi hss
    (fun st' t h1 _ h3 h4 h5 h6 h7 => hen st' t h1 (h3.trans hs) h4 h5 h6 h7)

/-- The covered straight-line slots that do not end an emission unit of `plan`. -/
def interior (plan : MachPlan) : Frag :=
  fun ir env pc op => Covered ir env op ∧ machPlanEndsUnit ir plan pc = false

theorem slotSim_interior (base : BitVec 64) (plan : MachPlan) :
    SlotSim Quiet base (interior plan) :=
  (slotSim_covered base).mono (fun _ _ _ _ h => h.1)

/-- **A funded block of covered slots ending in `ja`, as a trace at `Arm64Rel` level.**
    For every program and plan: if the block's header, its interior slots and its `ja` are laid
    out in the relocated image, then from the full boundary relation at the header of a guest
    that can pay the block, the host reaches a trace of the whole block whose exit hands the
    full relation at the jump target's word to `entry`. -/
theorem rel_block_ja {arena : NativeArena} {fixed calls : Bool} {fb : BitVec 64}
    {ret : Nat → BitVec 64} {base : BitVec 64}
    {ir : PackedIrProg} {plan : MachPlan} {env : EmitEnv} {b bj cb : CodeBuf}
    {offs : Array UInt32} (sys : SyscallHandler) {entry : PackedIrState → ArmState → Prop}
    {halt : ExitCode → VmState → ArmState → Prop}
    {i j jT pcEnd iEnd len : Nat} {tgt : UInt32} {off : Int16}
    {st : PackedIrState} {s : ArmState}
    (cost : UInt32) (hcost : cost.toNat = 1 + len) (small : cost.toNat < 4096)
    (hw : CodeBufFixupsWf b)
    (site : BranchSite (b.emitArm64Word (encodeSubsImm64 xCu xCu (BitVec.ofNat 12 cost.toNat)))
      cb offs tgt (i + 1) j 18)
    (ext : CodeBufExtends (emitBlockHeaderToBuf b cost tgt) cb)
    (lay : Laid (interior plan) ir env cb st.vm.pc (i + 2) pcEnd iEnd len)
    (hend : machPlanEndsUnit ir plan pcEnd = true) (hpcEnd : pcEnd < ir.numSlots)
    (hop : ir.getSlot pcEnd = .ja off)
    (siteJ : BranchSite bj cb offs (env.pcToBlockId (jumpPcOf pcEnd off)) iEnd jT 25)
    (extJ : CodeBufExtends (emitOpToBuf bj env pcEnd (.ja off)) cb)
    (hsize : st.vm.regs.size = 11) (hcold : st.coldMidBlock = false)
    (hfund : (cost.toNat : Int) ≤ st.vm.cu.toInt)
    (hrel : Arm64Rel arena fixed calls fb ret s st 0)
    (hat : AtWord base (applyArm64Fixups cb offs) i s)
    (hentry : ∀ (st' : PackedIrState) (t : ArmState), st'.vm.pc = jumpPcOf pcEnd off →
      st'.vm.regs.size = 11 → st'.coldMidBlock = false → Arm64Rel arena fixed calls fb ret t st' 0 →
      AtWord base (applyArm64Fixups cb offs) jT t → entry st' t) :
    ∃ k t, StepN arm64HostMachine k s t ∧
      Arm64CfgTrace ir plan sys entry halt cost.toNat st t := by
  refine trace_block_small (inv_quiet arena fixed calls fb ret) (inv_frame arena fixed calls fb ret)
    (slotSim_interior base plan) sys cost hcost small hw site ext (fun _ h => h.2) lay hend hsize
    hcold hfund hrel.1 hat hrel.2 (fun st1 t1 hp hs hc hcu hb ha hi => ?_)
  subst hp
  exact ⟨_, _, sim_ja base hcu hpcEnd hc hop hb siteJ extJ ha,
    fun st' t h1 h2 h3 h4 h5 h6 => hentry st' t h1 h2 h3 ⟨h4, h6⟩ h5⟩

/-! ## The relation is inhabited

A joint inhabitant of `Boundary` and `HostInv`, for either frame ABI and either call flag:
context at host address 0, empty guest regions, no call frames, and guest `r10` at the base of
the guest stack (plus the bias under the fixed-frame ABI). The inhabitant a compiled program
starts from is the state after the prologue. -/

def zeroArena : NativeArena :=
  { codeBase := 0, codeBytes := 0, ctxBase := 0, spBase := 0, spSize := 0, rodataPtr := 0,
    rodataLen := 0, stackPtr := 0, stackLen := 0, heapPtr := 0, heapLen := 0, inputPtr := 0,
    inputLen := 0 }

def witnessR10 (fixed : Bool) : UInt64 := if fixed then 0x200001000 else 0x200000000

def witnessVm (fixed : Bool) : VmState :=
  { regs := (Array.replicate 11 0).set! 10 (witnessR10 fixed), pc := 0, cu := 0, frames := #[],
    mem := canonicalEmptyGuestMem .v3 }

def witnessHost (fixed : Bool) : ArmState :=
  w (.GPR (sbpfGpr 10)) (witnessR10 fixed).toBitVec ArmState.default

theorem arm64Rel_inhabited (fixed calls : Bool) (ret : Nat → BitVec 64) :
    (witnessVm fixed).regs.size = 11 ∧
    Arm64Rel zeroArena fixed calls 0#64 ret (witnessHost fixed) { vm := witnessVm fixed } 0 := by
  refine ⟨by cases fixed <;> decide +kernel, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, fun _ => ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · cases fixed <;> decide +kernel
  · cases fixed <;> decide +kernel
  · cases fixed <;> decide +kernel
  · unfold CtxMetadataLoaded
    cases fixed <;> decide +kernel
  · refine ⟨rfl, rfl, ?_, rfl, rfl, ?_, rfl, rfl, ?_, rfl, rfl, ?_⟩ <;>
      exact fun i hi => absurd hi (Nat.not_lt_zero i)
  · cases fixed <;> decide +kernel
  · cases fixed <;> decide +kernel
  · cases fixed <;> decide +kernel
  · cases fixed <;> decide +kernel
  · exact fun j hj => absurd hj (Nat.not_lt_zero j)
  · exact fun j hj => absurd hj (Nat.not_lt_zero j)

#trjitt_verify_axioms read_mem_bytes_of_mem_eq
#trjitt_verify_axioms HostInv.of_frame
#trjitt_verify_axioms inv_quiet
#trjitt_verify_axioms inv_frame
#trjitt_verify_axioms rel_run
#trjitt_verify_axioms rel_block_small
#trjitt_verify_axioms trace_run
#trjitt_verify_axioms trace_exit
#trjitt_verify_axioms trace_block_small
#trjitt_verify_axioms slotSim_interior
#trjitt_verify_axioms rel_block_ja
#trjitt_verify_axioms arm64Rel_inhabited

end Trjitt.Backend.Arm64Rel
