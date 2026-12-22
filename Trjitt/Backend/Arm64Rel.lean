import Trjitt.Backend.Arm64OpSimAlu
import Trjitt.Backend.Arm64WholeSim

/-!
# The full block-boundary relation and the lift of register-only slots

`Boundary` relates the meter and the eleven guest registers. `HostInv` adds everything else a
block boundary must maintain: context metadata, byte-synced guest regions, call depth, the
pinned frame pointer against guest `r10`, the host frame base and stack pointer, and the saved
caller frames against `vm.frames`. `Arm64Rel` is their conjunction.

Every slot whose effect is `Quiet` preserves `HostInv`, so a `SlotSim Quiet` fragment is a
simulation relative to it with no further proof. `trace_run`,
`trace_exit` and `trace_block_small` turn a funded block (header, slice, terminator) into the
`Arm64CfgTrace` that `Arm64CfgSim` consumes, for any fragment and invariant.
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
open Trjitt.Backend.Arm64OpSimAlu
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

/-- **How the native stack holds the guest's call chain.** A call of compiled code returns to the word `site pc` behind it, and its
    frame takes 64 bytes. A call the cold stepper makes returns into the stepper, at `step`, and takes 16 bytes more, for the caller's
    link and the slot to go on from. `out j` tells the two kinds apart. -/
structure Stk where
  site : Nat → BitVec 64
  step : BitVec 64 := 0#64
  out  : Nat → Bool := fun _ => false

namespace Stk

/-- The bytes frame `j` takes. -/
def span (k : Stk) (j : Nat) : Nat := if k.out j then 80 else 64

/-- The bytes the first `j` frames take. -/
def off (k : Stk) : Nat → Nat
  | 0 => 0
  | j + 1 => k.off j + k.span j

/-- Where frame `j` holds its caller's link. -/
def linkAt (k : Stk) (j : Nat) : Nat := if k.out j then 64 else 48

/-- The host address the callee of frame `j` returns to, for guest return pc `pc`. -/
def addr (k : Stk) (j pc : Nat) : BitVec 64 := if k.out j then k.step else k.site pc

/-- The next frame, number `n`, is of kind `b`. -/
def mark (k : Stk) (n : Nat) (b : Bool) : Stk := { k with out := fun j => if j = n then b else k.out j }

variable (k : Stk)

theorem span_ge (j : Nat) : 64 ≤ k.span j ∧ k.span j ≤ 80 := by unfold span; split <;> omega

theorem linkAt_le (j : Nat) : k.linkAt j + 8 ≤ k.span j := by unfold linkAt span; split <;> omega

theorem off_bound (j : Nat) : 64 * j ≤ k.off j ∧ k.off j ≤ 80 * j := by
  induction j with
  | zero => exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  | succ j ih => have := k.span_ge j; unfold off; omega

theorem off_lt {j n : Nat} (h : j < n) : k.off (j + 1) ≤ k.off n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases e : j = n
    · subst e; exact Nat.le_refl _
    · exact Nat.le_trans (ih (by omega)) (Nat.le_add_right _ _)

theorem off_mod (j : Nat) : k.off j % 16 = 0 := by
  induction j with
  | zero => rfl
  | succ j ih => unfold off span; split <;> omega

theorem off_mark (n : Nat) (b : Bool) : ∀ j, j ≤ n → (k.mark n b).off j = k.off j
  | 0, _ => rfl
  | j + 1, h => by
    unfold off
    rw [off_mark n b j (by omega), show (k.mark n b).span j = k.span j from by unfold span; rw [show (k.mark n b).out j = k.out j from ite_eq_right (by omega)]]

theorem mark_out (n : Nat) (b : Bool) : (k.mark n b).out n = b := ite_eq_left rfl

theorem mark_old {n j : Nat} (b : Bool) (h : j < n) : (k.mark n b).out j = k.out j := ite_eq_right (by omega)

end Stk

/-- Host address of the `j`-th caller frame below the frame base `fb`. -/
def frameAt (k : Stk) (fb : BitVec 64) (j : Nat) : BitVec 64 := fb - BitVec.ofNat 64 (k.off (j + 1))

theorem frameAt_nat {k : Stk} {fb : BitVec 64} {j : Nat} (hj : k.off (j + 1) ≤ fb.toNat) : (frameAt k fb j).toNat = fb.toNat - k.off (j + 1) := by
  have hf := fb.isLt
  have hmod : k.off (j + 1) % 2 ^ 64 = k.off (j + 1) := Nat.mod_eq_of_lt (by omega)
  unfold frameAt
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, hmod]
  omega

/-- **The call chain on the native stack.** The innermost frame's return address is in the link register, that of each other
    frame in the saved link of the frame it called. Behind a frame the stepper pushed lies the slot it goes on from. -/
structure Chain (arena : NativeArena) (fixed : Bool) (fb : BitVec 64) (ret : Stk) (frames : Array CallFrame) (s : ArmState) : Prop where
  saved : ∀ (j : Nat) (hj : j < frames.size), FrameSaved arena fixed (frameAt ret fb j) frames[j] s
  link  : ∀ (j : Nat) (hj : j < frames.size),
            (if j + 1 = frames.size then r (.GPR 30#5) s
             else read_mem_bytes 8 (frameAt ret fb (j + 1) + BitVec.ofNat 64 (ret.linkAt (j + 1))) s) = ret.addr j frames[j].returnPc
  slot  : ∀ (j : Nat) (hj : j < frames.size), ret.out j = true →
            read_mem_bytes 8 (frameAt ret fb j + 72#64) s = BitVec.ofNat 64 frames[j].returnPc

/-- Everything a block boundary maintains besides the meter and the guest registers, against
    the guest memory `mem`, call stack `frames` and frame pointer `r10`.
    `calls` is the plan's internal-call flag: the prologue initialises the call-depth register
    only when it is set. `ret` lays out the call chain. The live link register holds the return address
    of the innermost frame; each deeper frame's saved-link slot holds it for the frame below. -/
structure HostInv (arena : NativeArena) (fixed calls : Bool) (fb : BitVec 64) (ret : Stk)
    (mem : GuestMem) (frames : Array CallFrame) (r10 : UInt64) (s : ArmState) : Prop where
  ctx   : CtxMetadataLoaded arena s
  gmem  : GuestMemMapped arena mem s
  depth : calls = true → r (.GPR xCallDepth) s = BitVec.ofNat 64 frames.size
  top   : r (.GPR xFrameTop) s = hostFrameTop arena fixed r10
  fp    : r (.GPR 29#5) s = fb
  sp    : r (.GPR 31#5) s = fb - BitVec.ofNat 64 (ret.off frames.size)
  chain : Chain arena fixed fb ret frames s

/-- What the call chain holds is a matter of the link register and the bytes of its frames. -/
theorem Chain.congr {arena arena' : NativeArena} {fixed : Bool} {fb : BitVec 64} {ret : Stk} {frames : Array CallFrame} {s t : ArmState}
    (h : Chain arena fixed fb ret frames s)
    (rd : ∀ j, j < frames.size → ∀ d, d + 8 ≤ ret.span j → read_mem_bytes 8 (frameAt ret fb j + BitVec.ofNat 64 d) t = read_mem_bytes 8 (frameAt ret fb j + BitVec.ofNat 64 d) s)
    (lk : 0 < frames.size → r (.GPR 30#5) t = r (.GPR 30#5) s)
    (top : ∀ x, hostFrameTop arena' fixed x = hostFrameTop arena fixed x) : Chain arena' fixed fb ret frames t := by
  refine ⟨fun j hj => ?_, fun j hj => ?_, fun j hj ho => ?_⟩
  · obtain ⟨a6, a7, a8, a9, a10, atop⟩ := h.saved j hj
    have sp := (ret.span_ge j).1
    have s0 := rd j hj 0 (by omega)
    simp only [BitVec.add_zero] at s0
    exact ⟨s0.trans a6, (rd j hj 8 (by omega)).trans a7, (rd j hj 16 (by omega)).trans a8, (rd j hj 24 (by omega)).trans a9,
      (rd j hj 32 (by omega)).trans a10, ((rd j hj 40 (by omega)).trans atop).trans (top _).symm⟩
  · have hl := h.link j hj
    by_cases hlast : j + 1 = frames.size
    · rw [ite_eq_left hlast] at hl ⊢
      exact (lk (by omega)).trans hl
    · rw [ite_eq_right hlast] at hl ⊢
      exact (rd (j + 1) (by omega) _ (ret.linkAt_le _)).trans hl
  · exact (rd j hj 72 (by unfold Stk.span; rw [ho]; decide)).trans (h.slot j hj ho)

/-- The kind of a frame to come does not matter. -/
theorem Chain.mark {arena : NativeArena} {fixed : Bool} {fb : BitVec 64} {ret : Stk} {frames : Array CallFrame} {s : ArmState}
    (h : Chain arena fixed fb ret frames s) (b : Bool) : Chain arena fixed fb (ret.mark frames.size b) frames s := by
  have ef : ∀ j, j < frames.size → frameAt (ret.mark frames.size b) fb j = frameAt ret fb j := fun j hj => by
    unfold frameAt; rw [ret.off_mark _ _ _ hj]
  refine ⟨fun j hj => by rw [ef j hj]; exact h.saved j hj, fun j hj => ?_, fun j hj ho => ?_⟩
  · have hl := h.link j hj
    rw [show (ret.mark frames.size b).addr j = ret.addr j from by unfold Stk.addr; rw [ret.mark_old b hj]; rfl]
    by_cases hlast : j + 1 = frames.size
    · rw [ite_eq_left hlast] at hl ⊢; exact hl
    · rw [ite_eq_right hlast] at hl ⊢
      rw [ef _ (by omega), show (ret.mark frames.size b).linkAt (j + 1) = ret.linkAt (j + 1) from by unfold Stk.linkAt; rw [ret.mark_old b (by omega)]]
      exact hl
  · rw [ret.mark_old b hj] at ho
    rw [ef j hj]; exact h.slot j hj ho

/-- The host half of `Quiet` preserves the invariant: it reads only registers outside the
    scratch footprint and memory. -/
theorem HostInv.of_frame {arena : NativeArena} {fixed calls : Bool} {fb : BitVec 64}
    {ret : Stk} {mem : GuestMem} {frames : Array CallFrame} {r10 : UInt64}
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
    ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12⟩, hdepth, htop, hfp, hsp, hchain⟩ := h
  refine ⟨⟨(hf.gpr 0#5 (by decide)).trans c0, (rd _ _).trans c1, (rd _ _).trans c2,
      (rd _ _).trans c3, (rd _ _).trans c4, (rd _ _).trans c5, (rd _ _).trans c6,
      (rd _ _).trans c7, (rd _ _).trans c8⟩,
    ⟨g1, g2, sync _ _ g3, g4, g5, sync _ _ g6, g7, g8, sync _ _ g9, g10, g11, sync _ _ g12⟩,
    fun hc => (hf.gpr xCallDepth (by decide)).trans (hdepth hc),
    (hf.gpr xFrameTop (by decide)).trans htop,
    (hf.gpr 29#5 (by decide)).trans hfp, hf.sp.trans hsp,
    hchain.congr (fun _ _ _ _ => rd _ _) (fun _ => hf.gpr 30#5 (by decide)) fun _ => rfl⟩

/-- The invariant as a predicate on a guest and a host state. -/
def Inv (arena : NativeArena) (fixed calls : Bool) (fb : BitVec 64) (ret : Stk) :
    PackedIrState → ArmState → Prop :=
  fun st s => HostInv arena fixed calls fb ret st.vm.mem st.vm.frames (st.vm.getReg 10) s

/-- **The lift.** A `Quiet` slot preserves the invariant. -/
theorem inv_quiet (arena : NativeArena) (fixed calls : Bool) (fb : BitVec 64) (ret : Stk)
    (st : PackedIrState) (s : ArmState) (st' : PackedIrState) (t : ArmState)
    (hq : Quiet st s st' t) (h : Inv arena fixed calls fb ret st s) : Inv arena fixed calls fb ret st' t := by
  obtain ⟨hf, hm, hfr, h10⟩ := hq
  unfold Inv at h ⊢
  rw [hm, hfr, h10]
  exact h.of_frame hf

theorem inv_frame (arena : NativeArena) (fixed calls : Bool) (fb : BitVec 64) (ret : Stk)
    (st : PackedIrState) (s t : ArmState)
    (hf : Arm64Frame defaultZoneMap scratchMask 0 s t) (h : Inv arena fixed calls fb ret st s) :
    Inv arena fixed calls fb ret st t :=
  HostInv.of_frame hf h

/-- The full block-boundary relation with `n` units of the block debit still to consume. -/
def Arm64Rel (arena : NativeArena) (fixed calls : Bool) (fb : BitVec 64) (ret : Stk)
    (s : ArmState) (st : PackedIrState) (n : Nat) : Prop :=
  Boundary s st n ∧ Inv arena fixed calls fb ret st s

/-! ## Slices and blocks at `Arm64Rel` level -/

/-- **Slice induction at `Arm64Rel` level**, for any fragment simulated relative to `Inv`. -/
theorem rel_run {arena : NativeArena} {fixed calls : Bool} {fb : BitVec 64} {ret : Stk}
    {base : BitVec 64} {frag : Frag} (hsim : InvSim (Inv arena fixed calls fb ret) base frag)
    {ir : PackedIrProg} {env : EmitEnv} {cb : CodeBuf} (offs : Array UInt32)
    (sys : SyscallHandler) {pc i pcEnd iEnd len : Nat}
    (lay : Laid frag ir env cb pc i pcEnd iEnd len)
    (n : Nat) (st : PackedIrState) (s : ArmState)
    (hpc : st.vm.pc = pc) (hsize : 11 ≤ st.vm.regs.size) (hcold : st.coldMidBlock = false)
    (hfund : ((n + len : Nat) : Int) ≤ st.vm.cu.toInt)
    (hrel : Arm64Rel arena fixed calls fb ret s st (n + len))
    (hat : AtWord base (applyArm64Fixups cb offs) i s) :
    ∃ (st' : PackedIrState) (t : ArmState) (k : Nat),
      ContPath ir sys (fun q => frag ir env q (ir.getSlot q)) len st st' ∧
      st'.vm.pc = pcEnd ∧ 11 ≤ st'.vm.regs.size ∧ st'.coldMidBlock = false ∧
      st'.vm.cu.toInt = st.vm.cu.toInt - len ∧
      StepN arm64HostMachine k s t ∧ Arm64Rel arena fixed calls fb ret t st' n ∧
      AtWord base (applyArm64Fixups cb offs) iEnd t := by
  obtain ⟨st', t, k, hpath, h1, h2, h3, h4, hrun, hb, hatE, hI⟩ :=
    sim_run hsim offs sys lay n st s hpc hsize hcold hfund
      hrel.1 hat hrel.2
  exact ⟨st', t, k, hpath, h1, h2, h3, h4, hrun, ⟨hb, hI⟩, hatE⟩

/-- **A funded block prefix at `Arm64Rel` level**, debit below 4096. -/
theorem rel_block_small {arena : NativeArena} {fixed calls : Bool} {fb : BitVec 64}
    {ret : Stk} {base : BitVec 64} {frag : Frag}
    (hsim : InvSim (Inv arena fixed calls fb ret) base frag) {ir : PackedIrProg} {env : EmitEnv} {b cb : CodeBuf}
    {offs : Array UInt32} (sys : SyscallHandler) {i j pcEnd iEnd len n : Nat} {tgt : UInt32}
    {st : PackedIrState} {s : ArmState}
    (cost : UInt32) (hcost : cost.toNat = n + len) (pos : 0 < cost.toNat)
    (small : cost.toNat < 4096) (hw : CodeBufFixupsWf b)
    (site : BranchSite (b.emitArm64Word (encodeSubsImm64 xCu xCu (BitVec.ofNat 12 cost.toNat)))
      cb offs tgt (i + 1) j 18)
    (ext : CodeBufExtends (emitBlockHeaderToBuf b cost tgt) cb)
    (lay : Laid frag ir env cb st.vm.pc (i + 2) pcEnd iEnd len)
    (hsize : 11 ≤ st.vm.regs.size) (hcold : st.coldMidBlock = false)
    (hfund : (cost.toNat : Int) ≤ st.vm.cu.toInt)
    (hrel : Arm64Rel arena fixed calls fb ret s st 0)
    (hat : AtWord base (applyArm64Fixups cb offs) i s) :
    ∃ (st' : PackedIrState) (t : ArmState) (k : Nat),
      ContPath ir sys (fun q => frag ir env q (ir.getSlot q)) len st st' ∧
      st'.vm.pc = pcEnd ∧ 11 ≤ st'.vm.regs.size ∧ st'.coldMidBlock = false ∧
      st'.vm.cu.toInt = st.vm.cu.toInt - len ∧
      StepN arm64HostMachine k s t ∧ Arm64Rel arena fixed calls fb ret t st' n ∧
      AtWord base (applyArm64Fixups cb offs) iEnd t := by
  obtain ⟨st', t, k, hpath, h1, h2, h3, h4, hrun, hb, hatE, hI⟩ :=
    sim_block_small (inv_frame arena fixed calls fb ret) hsim sys cost
      hcost pos small hw site ext lay hsize hcold hfund hrel.1 hat hrel.2
  exact ⟨st', t, k, hpath, h1, h2, h3, h4, hrun, ⟨hb, hI⟩, hatE⟩

/-! ## From a funded block to the CFG trace -/

/-- **Interior of a block as a trace.** A laid-out slice of slots that do not end an emission
    unit is a run of `step_cont` constructors in front of whatever trace the state after the
    slice has. -/
theorem trace_run {I : PackedIrState → ArmState → Prop}
    {base : BitVec 64} {frag : Frag} (hsim : InvSim I base frag)
    {ir : PackedIrProg} {plan : MachPlan} {env : EmitEnv} {cb : CodeBuf} (offs : Array UInt32)
    (sys : SyscallHandler) {entry : PackedIrState → ArmState → Prop}
    {halt : ExitCode → VmState → ArmState → Prop}
    (hmid : ∀ q, frag ir env q (ir.getSlot q) → machPlanEndsUnit ir plan q = false)
    {pc i pcEnd iEnd len : Nat} (lay : Laid frag ir env cb pc i pcEnd iEnd len) :
    ∀ (n : Nat) (st : PackedIrState) (s : ArmState),
      st.vm.pc = pc → 11 ≤ st.vm.regs.size → st.coldMidBlock = false →
      ((n + len : Nat) : Int) ≤ st.vm.cu.toInt →
      Boundary s st (n + len) → AtWord base (applyArm64Fixups cb offs) i s → I st s →
      (∀ (st' : PackedIrState) (t : ArmState), st'.vm.pc = pcEnd → 11 ≤ st'.vm.regs.size →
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
      hsim b cb offs env i (n + len) ir sys st s hfrag hsize hcu hlt hcold hrel hw hsz ext hat hI
    have hcuInt : st1.vm.cu.toInt = st.vm.cu.toInt - 1 := by
      rw [hcu1]; exact cu_pred_toInt (by omega)
    exact .step_cont hrel (hmid _ hfrag) hstep hrun1
      (ih n st1 t1 hpc1 (Nat.le_trans hsize (Nat.le_of_eq hsize1.symm)) hcold1 (by omega) hrel1 hat1 heff
        (fun st' t h1 h2 h3 h4 h5 h6 h7 => kont st' t h1 h2 h3 (by omega) h5 h6 h7))

/-- **A terminator as the end of a trace.** A step that ends its emission unit and consumes
    the last `c` units of the block debit hands over to the entry relation. -/
theorem trace_exit {I : PackedIrState → ArmState → Prop}
    {base : BitVec 64} {img : ByteArray} {ir : PackedIrProg} {plan : MachPlan}
    {sys : SyscallHandler} {entry : PackedIrState → ArmState → Prop}
    {halt : ExitCode → VmState → ArmState → Prop}
    {st : PackedIrState} {s : ArmState} {c next j : Nat}
    (hrel : Boundary s st c) (hend : machPlanEndsUnit ir plan st.vm.pc = true)
    (hstep : SpanStep (Keep I) base img ir sys st s c 0 next j)
    (hentry : ∀ (st' : PackedIrState) (t : ArmState), st'.vm.pc = next →
      st'.vm.regs.size = st.vm.regs.size → st'.coldMidBlock = false → Boundary t st' 0 →
      AtWord base img j t → I st' t → entry st' t) :
    Arm64CfgTrace ir plan sys entry halt c st s := by
  obtain ⟨st', t, k, h1, h2, _, h4, h5, h6, h7, h8, h9⟩ := hstep
  have he := hentry st' t h2 h4 h5 h7 h8 h9
  rcases h1 with ⟨h1, _⟩ | ⟨short, h1, _⟩
  · exact .exit_cont hrel hend h1 h6 he
  · exact .exit_span hrel h1 h6 he

/-- **A funded block as a trace**, debit below 4096: header, a slice of `len` interior slots,
    and a terminator consuming the remaining `c` units, given as a trace of its own. This is the
    shape `Arm64CfgSim.enter_fast` asks for. The fragment, the invariant and the entry relation
    are parameters. -/
theorem trace_block_small {I : PackedIrState → ArmState → Prop}
    (hQ : ∀ st s t, Arm64Frame defaultZoneMap scratchMask 0 s t → I st s → I st t)
    {base : BitVec 64} {frag : Frag} (hsim : InvSim I base frag)
    {ir : PackedIrProg} {plan : MachPlan} {env : EmitEnv} {b cb : CodeBuf}
    {offs : Array UInt32} (sys : SyscallHandler) {entry : PackedIrState → ArmState → Prop}
    {halt : ExitCode → VmState → ArmState → Prop}
    {i j pcEnd iEnd len c : Nat} {tgt : UInt32} {st : PackedIrState} {s : ArmState}
    (cost : UInt32) (hcost : cost.toNat = c + len) (hc : 0 < c) (small : cost.toNat < 4096)
    (hw : CodeBufFixupsWf b)
    (site : BranchSite (b.emitArm64Word (encodeSubsImm64 xCu xCu (BitVec.ofNat 12 cost.toNat)))
      cb offs tgt (i + 1) j 18)
    (ext : CodeBufExtends (emitBlockHeaderToBuf b cost tgt) cb)
    (hmid : ∀ q, frag ir env q (ir.getSlot q) → machPlanEndsUnit ir plan q = false)
    (lay : Laid frag ir env cb st.vm.pc (i + 2) pcEnd iEnd len)
    (hsize : 11 ≤ st.vm.regs.size) (hcold : st.coldMidBlock = false)
    (hfund : (cost.toNat : Int) ≤ st.vm.cu.toInt)
    (hrel : Boundary s st 0) (hat : AtWord base (applyArm64Fixups cb offs) i s) (hI : I st s)
    (hterm : ∀ (st1 : PackedIrState) (t1 : ArmState), st1.vm.pc = pcEnd →
      11 ≤ st1.vm.regs.size → st1.coldMidBlock = false → (c : Int) ≤ st1.vm.cu.toInt →
      Boundary t1 st1 c → AtWord base (applyArm64Fixups cb offs) iEnd t1 → I st1 t1 →
      Arm64CfgTrace ir plan sys entry halt c st1 t1) :
    ∃ k t, StepN arm64HostMachine k s t ∧
      Arm64CfgTrace ir plan sys entry halt cost.toNat st t := by
  obtain ⟨t0, hrun0, hrel0, hat0, hq0⟩ :=
    sim_header_small base cost (by omega) small hw site ext hrel hat
  rw [ite_eq_right (by omega)] at hat0
  rw [hcost] at hrel0 hfund ⊢
  exact ⟨2, t0, hrun0, trace_run hsim offs sys hmid lay c st t0 rfl hsize hcold hfund hrel0
    hat0 (hQ _ _ _ hq0 hI) (fun st1 t1 hp hs hc hcu hb ha hi =>
      hterm st1 t1 hp hs hc (by omega) hb ha hi)⟩

/-- The ALU slots relative to the boundary invariant. -/
theorem invSim_alu (arena : NativeArena) (fixed calls : Bool) (fb : BitVec 64)
    (ret : Stk) (base : BitVec 64) :
    InvSim (Inv arena fixed calls fb ret) base aluFrag :=
  (slotSim_alu base).toInv (inv_quiet arena fixed calls fb ret)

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

theorem arm64Rel_inhabited (fixed calls : Bool) (ret : Stk) :
    (witnessVm fixed).regs.size = 11 ∧
    Arm64Rel zeroArena fixed calls 0#64 ret (witnessHost fixed) { vm := witnessVm fixed } 0 := by
  refine ⟨by cases fixed <;> decide +kernel, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, fun _ => ?_, ?_, ?_, ?_, ?_⟩⟩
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
  · show _ = 0#64 - BitVec.ofNat 64 0
    cases fixed <;> decide +kernel
  · exact ⟨fun j hj => absurd hj (Nat.not_lt_zero j), fun j hj => absurd hj (Nat.not_lt_zero j), fun j hj => absurd hj (Nat.not_lt_zero j)⟩

#trjitt_verify_axioms read_mem_bytes_of_mem_eq
#trjitt_verify_axioms Chain.congr
#trjitt_verify_axioms Chain.mark
#trjitt_verify_axioms HostInv.of_frame
#trjitt_verify_axioms inv_quiet
#trjitt_verify_axioms inv_frame
#trjitt_verify_axioms rel_run
#trjitt_verify_axioms rel_block_small
#trjitt_verify_axioms trace_run
#trjitt_verify_axioms trace_exit
#trjitt_verify_axioms trace_block_small
#trjitt_verify_axioms invSim_alu
#trjitt_verify_axioms arm64Rel_inhabited

end Trjitt.Backend.Arm64Rel
