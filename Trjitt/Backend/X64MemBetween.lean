import Trjitt.Backend.X64RunSlots
import Trjitt.Backend.X64OpSimCall
import Trjitt.Backend.X64CallImage
import Trjitt.Backend.X64DriverStubs
import Trjitt.Backend.X64CompiledHelpers
import Trjitt.Backend.X64ProgramMem

/-!
# One invariant for memory slots, calls and returns

`MemInv` is what memory slots keep; `Between` is what calls, returns and the way back to the C caller
start from. `between_of_memInv` and `memInv_of_between` say that they are the same state, seen with
the host's layout of guest memory and without it. `Live` is that state at an image offset.

* `callImm_live`, `callReg_live`, `exit_live`, `debit_live`, `callSyscall_live`: calls, returns and
  syscalls from `Live` to `Live`, so they chain with `run_slots` in either order.
* `runHalt_haltRel`: a slot that halts, a faulting memory access included, returns to the C caller
  with its registers restored and the guest's exit code, pc and meter.
* `compiled_run`: a run of straight-line slots of a compiled program, memory accesses included, ends in
  `Live` behind the run or back in the C caller.
-/

set_option linter.unusedSimpArgs false

namespace Trjitt.Backend.X64MemBetween
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

open Trjitt.Backend.X64ProgramMem (HostReads hostReads_of_mapped)
open ZellicX86
open Trjitt.Sbpf Trjitt.Ir
open Trjitt.Tactics Trjitt.Tactics.ZellicX86Sim Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Encoder Trjitt.Emit.X64Stepper Trjitt.Emit.MemAndCallSim
open Trjitt.Backend Trjitt.Backend.X64IsaLemmas Trjitt.Backend.X64CodeBuf
open Trjitt.Backend.X64EmitOps Trjitt.Backend.X64Emit Trjitt.Backend.X64Proofs Trjitt.Backend.X64ColdStepper
open Trjitt.Backend.TargetCfgSim Trjitt.Backend.CodeSep Trjitt.Backend.X64SliceSim
open Trjitt.Backend.X64HostOracle (HostLayout GuestMapped EnvOk HostCallContract HostSide TrampOk rd64
  flatPtrOff flatLenOff flatWptrOff flatWlenOff mappedBytes_not_scratch spanPerm_frame)
open Trjitt.Backend.X64StoreFault (TablesHold)
open Trjitt.Backend.X64Adequacy Trjitt.Backend.X64Rel Trjitt.Backend.X64CallKit
open Trjitt.Backend.X64OpSimMem (MemInv)
open Trjitt.Backend.X64OpSimSlow Trjitt.Backend.X64OpSimCall Trjitt.Backend.X64RunSlots
open Trjitt.Backend.X64DriverTotal Trjitt.Backend.X64ColdOoc

/-! ## The two invariants are one -/

section Bridge

variable {prof : Profile} {a : X64Abi} {img : ByteArray} {ver : Version} {cfg : AgaveConfig}
  {vmE : VmState} {bias : Nat} {ret : Nat → Addr → Prop} {thunk : CallKind → Addr → Prop}
  {k : Nat} {n : Int} {st : PackedIrState} {s : State} {HL : HostLayout}

/-- `rsp` offset of the entry frame. -/
abbrev entryTop (a : X64Abi) : Nat := a.stackDepth - 264

/-- A site depends on the guest state through the sizes and permissions of its regions. -/
theorem site_eq {mem : GuestMem} {pm : ZellicX86.Memory} (h : X86GuestMemMapped (a.arena vmE.mem) mem pm)
    {vm : VmState} (hm : vm.mem = mem) :
    a.site vm bias ret thunk = a.site vmE bias ret thunk := by
  obtain ⟨g1, _, _, g4, g5, _, g7, g8, _, g10, g11, _⟩ := h
  subst hm
  unfold X64Abi.site
  congr 1
  unfold X64Abi.arena at *
  dsimp only at g1 g4 g5 g7 g8 g10 g11
  simp only [g1, g4, g5, g7, g8, g10, g11]

/-- The seven words above the entry frame are the C caller's. -/
theorem callerWords_iff (hwf : AbiWf a) {m : ZellicX86.Memory} :
    SavedFrame a m ↔ ∀ i, i < 7 → rd64 m (Addr.add (oracleEnv a).stack.base (entryTop a + (216 + 8 * i))) =
      a.callerWord i := by
  have hD := hwf.stackRoom
  have e : ∀ i d, a.stackDepth - 48 + 8 * i = d →
      rd64 m (Addr.add (oracleEnv a).stack.base (entryTop a + (216 + 8 * i))) = load64 m (a.stackBase.add d) := by
    intro i d hd
    rw [← hd, show a.stackDepth - 48 + 8 * i = entryTop a + (216 + 8 * i) by unfold entryTop; omega]; rfl
  constructor
  · intro h i hi
    have hc : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (e 0 _ (by omega)).trans h.r15
    · exact (e 1 (a.stackDepth - 40) (by omega)).trans h.r14
    · exact (e 2 (a.stackDepth - 32) (by omega)).trans h.r13
    · exact (e 3 (a.stackDepth - 24) (by omega)).trans h.r12
    · exact (e 4 (a.stackDepth - 16) (by omega)).trans h.rbp
    · exact (e 5 (a.stackDepth - 8) (by omega)).trans h.rbx
    · exact (e 6 a.stackDepth (by omega)).trans h.ret
  · intro h
    exact ⟨(e 0 _ (by omega)).symm.trans (h 0 (by decide)), (e 1 _ (by omega)).symm.trans (h 1 (by decide)),
      (e 2 _ (by omega)).symm.trans (h 2 (by decide)), (e 3 _ (by omega)).symm.trans (h 3 (by decide)),
      (e 4 _ (by omega)).symm.trans (h 4 (by decide)), (e 5 _ (by omega)).symm.trans (h 5 (by decide)),
      (e 6 _ (by omega)).symm.trans (h 6 (by decide))⟩

/-- **A state between slots keeps what memory slots need**, once the host can say where guest memory
    lies and serve its store faults. -/
theorem memInv_of_between (hwf : AbiWf a) (hroom : StackRoom a cfg) (himg : img.size ≤ a.codeLen)
    (h : Between prof a img ver cfg vmE bias ret thunk k st n s) (hL : LayoutOf a HL)
    (hgm : GuestMapped ver prof.feat (oracleEnv a) HL st.vm.mem s)
    (hsv : HL.Servable prof.feat (oracleEnv a) st.vm.mem s) (htr : TrampOk prof.feat (oracleEnv a) s.proc.mm.mem) :
    MemInv ver cfg prof.feat (oracleEnv a) HL (a.site vmE bias ret thunk) (entryTop a) st s := by
  have hi : X64HostInv prof.feat (a.site vmE bias ret thunk) st.vm.mem st.vm.frames (st.vm.getReg 10) s := h.rel.2
  obtain ⟨p, hp, h1, h2, _⟩ := h.sp hroom
  have hd := h.depth
  have hD := hwf.stackRoom
  have hal := hwf.stackAligned
  have hst := hwf.stack_lt
  have hfb := X64Abi.frameBase_toNat hwf
  unfold StackRoom at hroom
  have hm : 112 * st.vm.frames.size ≤ 112 * cfg.maxCallDepth := Nat.mul_le_mul_left _ hd
  have h16 := framesMapped_aligned hi.frames (show 112 * st.vm.frames.size ≤ a.frameBase.toNat by omega)
  have h16' : (s.cpu.gpr.get rsp).toNat % 16 = a.frameBase.toNat % 16 := h16
  rw [hp, addr_add_toNat _ _ (by omega), hfb] at h16'
  refine
    { inv := hi
      ctx := rfl
      code := rfl
      stack := rfl
      env_ok := envOk_of_hostEnv hwf (h.env himg)
      df := h.df
      entry := rfl
      topIn := by show a.stackDepth - 264 + 272 ≤ a.stackDepth + 8; omega
      rsp := ⟨p, hp, by unfold X64OpSimMem.helperRoom; omega, by unfold entryTop; omega, by
        show (a.stackBase.toNat + p) % 16 = 0; omega⟩
      depth := by unfold entryTop; omega
      flat := by
        obtain ⟨l1, l2, l3, l4⟩ := hL
        funext rid
        cases rid with
        | rodata => exact l1
        | stack => exact l2
        | heap => exact l3
        | input => exact l4
      serv := hsv
      mapped := hgm
      tables := fun j hj => h.tables j hj
      tramp := htr
      saved := (callerWords_iff hwf).mp h.saved
      codeR := h.codeR
      calls := hd }

/-- **The memory invariant is a state between slots**: the C caller's saved registers, the window
    tables and the call stack are all there. -/
theorem between_of_memInv (hwf : AbiWf a)
    (hI : MemInv ver cfg prof.feat (oracleEnv a) HL (a.site vmE bias ret thunk) (entryTop a) st s)
    (hrel : X64Boundary s st n) (hat : X64At prof.feat a.codeBase img k s) :
    LayoutOf a HL ∧ Between prof a img ver cfg st.vm bias ret thunk k st n s := by
  have hi : X64HostInv prof.feat (a.site vmE bias ret thunk) st.vm.mem st.vm.frames (st.vm.getReg 10) s := hI.inv
  have hL : LayoutOf a HL := by
    have hf := hI.flat
    exact ⟨congrFun hf .rodata, congrFun hf .stack, congrFun hf .heap, congrFun hf .input⟩
  have hs : a.site st.vm bias ret thunk = a.site vmE bias ret thunk := site_eq hi.gmem rfl
  refine ⟨hL, ⟨hrel, ?_⟩, hat.1, hat.2, (callerWords_iff hwf).mpr hI.saved, fun j hj => hI.tables j hj, hI.calls, hI.df,
    hI.codeR, rfl⟩
  rw [hs]; exact hi

/-- A layout that agrees with the placement moves nothing. -/
theorem movedAbi_self (hL : LayoutOf a HL) : movedAbi a HL = a := by
  obtain ⟨l1, l2, l3, l4⟩ := hL
  unfold movedAbi
  rw [l1, l2, l3, l4]

/-- **The state between two slots.** The host stands at image offset `k` with `n` units of the block
    debit outstanding, and the invariant of the memory slots holds, for some layout of guest memory. -/
def Live (prof : Profile) (a : X64Abi) (img : ByteArray) (ver : Version) (cfg : AgaveConfig) (vmE : VmState)
    (bias : Nat) (ret : Nat → Addr → Prop) (thunk : CallKind → Addr → Prop) (k : Nat) (st : PackedIrState)
    (n : Int) (s : State) (policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop := by table_policy) : Prop :=
  X64Boundary s st n ∧ X64At prof.feat a.codeBase img k s ∧
    ∃ HL, MemInv ver cfg prof.feat (oracleEnv a) HL (a.site vmE bias ret thunk) (entryTop a) st s

theorem Live.between (hwf : AbiWf a) (h : Live prof a img ver cfg vmE bias ret thunk k st n s) :
    Between prof a img ver cfg st.vm bias ret thunk k st n s :=
  let ⟨h1, h2, _, h3⟩ := h; (between_of_memInv hwf h3 h1 h2).2

/-- The guest may have other units, with as many more or fewer outstanding. -/
theorem Live.recu {cu' : Int64} {n' : Int} (h : Live prof a img ver cfg vmE bias ret thunk k st n s)
    (hc : cu'.toBitVec - BitVec.ofInt 64 n' = st.vm.cu.toBitVec - BitVec.ofInt 64 n) :
    Live prof a img ver cfg vmE bias ret thunk k { st with vm := { st.vm with cu := cu' } } n' s :=
  let ⟨h1, h2, HL, h3⟩ := h
  ⟨boundary_shift h1 rfl hc, h2, HL, h3.sameMem rfl rfl rfl rfl h3.inv.proc.ac h3.df h3.inv.proc.shstk rfl rfl rfl⟩

/-- Back in the C caller the host still holds the guest's memory. -/
theorem Live.reads {t : State} (hwf : AbiWf a) (h : Live prof a img ver cfg vmE bias ret thunk k st n s) (kept : EndKept a s t) : HostReads a st.vm.mem t :=
  let ⟨_, _, _, h3⟩ := h; hostReads_of_mapped hwf h3.mapped kept

/-- Guest memory lies in the placement. -/
theorem Live.placed (hwf : AbiWf a) (h : Live prof a img ver cfg vmE bias ret thunk k st n s) :
    Placed a (.ofMem st.vm.mem) := by
  obtain ⟨h1, h2, HL, h3⟩ := h
  have hp := placed_of_mapped hwf h3.mapped
  rwa [movedAbi_self (between_of_memInv hwf h3 h1 h2).1] at hp

/-- A run that wrote only the native stack below the entry frame's end, and left guest memory alone,
    ends in `Live` when it ends between slots. -/
theorem Live.of_wrote (hwf : AbiWf a) (hroom : StackRoom a cfg) (himg : img.size ≤ a.codeLen) {k0 : Nat} {n0 : Int} {hi : Nat}
    {st0 : PackedIrState} {s0 : State} (h0 : Live prof a img ver cfg vmE bias ret thunk k0 st0 n0 s0)
    (h : Between prof a img ver cfg st0.vm bias ret thunk k st n s) (hm : st.vm.mem = st0.vm.mem)
    (hhi : hi ≤ a.stackDepth + 8) (hw : Wrote (Zone a 0 hi false) s0 s) :
    Live prof a img ver cfg vmE bias ret thunk k st n s := by
  obtain ⟨hb0, ha0, HL, hI⟩ := h0
  have hL := (between_of_memInv hwf hI hb0 ha0).1
  have henv := hI.env_ok
  have hst := hwf.stack_lt
  have hcs := hwf.ctx_stack_nat
  have hct := hwf.ctx_lt
  have hgm : GuestMapped ver prof.feat (oracleEnv a) HL st.vm.mem s := by
    rw [hm]
    refine hI.mapped.frame henv hw.pkru hw.frame.check fun x hx => hw.frame.read x ?_
    have h3 : ¬ (a.stackBase.toNat ≤ x.toNat ∧ x.toNat < a.stackBase.toNat + (a.stackDepth + 8)) :=
      (mappedBytes_not_scratch hI.mapped henv hx).2.2
    unfold Zone
    rintro (hz | hz)
    · omega
    · exact absurd hz.1 (by decide)
  have htr : TrampOk prof.feat (oracleEnv a) s.proc.mm.mem := by
    refine X64StoreFault.TrampOk.of_eq ?_ hI.tramp
    exact ctx_load (o := 0xB0) hwf hhi hw (by decide)
  have h1 := memInv_of_between hwf hroom himg h hL hgm
    (hI.serv.frame hw.pkru hw.frame.check (fun rid => by rw [hm]) (by rw [hm]) (fun _ _ => by rw [hm])) htr
  rw [site_eq hI.inv.gmem rfl] at h1
  exact ⟨h.rel.1, ⟨h.rip, h.loaded⟩, HL, h1⟩

end Bridge

/-! ## Calls and returns from the joint state -/

section Calls

variable {arch : X64Arch} {a : X64Abi} {img : ByteArray} {ver : Version} {cfg : AgaveConfig}
  {vmE : VmState} {bias : Nat} {ret : Nat → Addr → Prop} {thunk : CallKind → Addr → Prop}
  {ir : PackedIrProg} {st : PackedIrState} {off : UInt32 → Nat} {sys : SyscallHandler}

/-- **`callImm` to a valid target**, from the state memory slots leave to the state they start from. -/
theorem callImm_live {n kS : Nat} {refund β : Int} {s0 : State} {t pc32 stub fault tested ooc epi : UInt32}
    {bE : CodeBuf} (hwf : AbiWf a) (hroom : StackRoom a cfg)
    (himg : img.size ≤ a.codeLen) (hcfg : ir.cfg = cfg) (hver : ir.version = ver)
    (hmax : cfg.maxCallDepth < 2 ^ 31) (hfs : (if cfg.enableStackFrameGaps then 2 * cfg.stackFrameSize else cfg.stackFrameSize) < 2 ^ 31)
    (hrefund : refund.natAbs < 2 ^ 31)
    (hv : -2 ^ 62 < st.vm.cu.toInt - 1 - β ∧ st.vm.cu.toInt - 1 - β < 2 ^ 62) (hcu2 : st.vm.cu.toInt < 2 ^ 62)
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hop : ir.getSlot st.vm.pc = .callImm t) (hpc32 : st.vm.pc = pc32.toNat)
    (htgt : (decide (t.toNat ≥ ir.numSlots) || ir.getSlot t.toNat == .empty) = false)
    (h : Live arch.profile a img ver cfg vmE bias ret thunk kS st (refund + β + 1) s0)
    (hsite : ItemsAt img off kS (callSiteItems pc32 refund stub))
    (hpro : ItemsAt img off (off stub) (proItems n
      (Int32.ofInt ((cfg.maxCallDepth - 1 : Nat) : Int)) (x64CallFrameStep ver cfg) fault))
    (hpad : ItemsAt img off (off fault) (depthFaultItems tested))
    (hstub : off stub < img.size) (hfault : off fault < img.size)
    (hret : ret (st.vm.pc + 1) (a.codeBase.add (kS + itemsLen (callSiteItems pc32 refund stub))))
    (hth : thunk (.direct n (st.vm.pc + 1))
      (a.codeBase.add (kS + itemsLen (callSiteItems pc32 refund stub))))
    (hT : TestedEpiAt img off tested ooc epi bE) :
    (stepPackedIr ir sys st = .halt .callDepthExceeded { st.vm with cu := st.vm.cu - 1 } ∧
      ExecReach arch.profile s0 (if 0 ≤ st.vm.cu.toInt - 1 - β
        then HaltRel a .callDepthExceeded { st.vm with cu := Int64.ofInt (st.vm.cu.toInt - 1 - β) }
        else HaltRel a .outOfCompute { st.vm with cu := 0, pc := 0 })) ∨
    (stepPackedIr ir sys st = .cont (PackedIrState.clearWins (calledVm ir st t.toNat)) ∧
      ExecReach arch.profile s0
        (Live arch.profile a img ver cfg vmE bias ret thunk (off stub + itemsLen (proItems n
          (Int32.ofInt ((cfg.maxCallDepth - 1 : Nat) : Int)) (x64CallFrameStep ver cfg) fault)) { vm := calledVm ir st t.toNat } β)) := by
  rcases callImm_slot (sys := sys) hwf hroom (h.placed hwf) himg hcfg hver hmax hfs hrefund hv hcu2 hcu hpc hcold hop hpc32
    htgt (h.between hwf) hsite hpro hpad hstub hfault hret hth hT with ⟨-, h1, h2⟩ | ⟨-, h1, h2⟩
  · exact Or.inl ⟨h1, h2⟩
  · refine Or.inr ⟨h1, h2.mono ?_⟩
    rintro s ⟨hB, p, -, hp, hw⟩
    exact Live.of_wrote hwf hroom himg h hB rfl (by omega) hw

/-- **`callReg` to a slot of the text**, in either landing: the callee's first slot when the target is a
    leader, the shared cold entry otherwise. -/
theorem callReg_live {kS tgt K : Nat} {refund β : Int} {s0 : State}
    {reg : Sbpf.Reg} {pc32 stub depthFault table coldMid epi : UInt32} {e : BitVec 32}
    (hwf : AbiWf a) (hroom : StackRoom a cfg) (himg : img.size ≤ a.codeLen)
    (hcfg : ir.cfg = cfg) (hver : ir.version = ver)
    (hmax : cfg.maxCallDepth < 2 ^ 31) (hfs : (if cfg.enableStackFrameGaps then 2 * cfg.stackFrameSize else cfg.stackFrameSize) < 2 ^ 31)
    (hrefund : refund.natAbs < 2 ^ 31) (hslots : ir.numSlots < 2 ^ 31) (hreg : reg.toNat < 11)
    (h : Live arch.profile a img ver cfg vmE bias ret thunk kS st (refund + β + 1) s0)
    (hdepth : ¬ st.vm.frames.size + 1 ≥ cfg.maxCallDepth)
    (hlo : ¬ st.vm.getReg reg < cfg.textVaddr)
    (htgt : tgt = (st.vm.getReg reg - cfg.textVaddr).toNat / 8) (hhi : tgt < ir.numSlots)
    (hsite : ItemsAt img off kS (callxSite reg pc32 refund stub))
    (hstub : ItemsAt img off (off stub) (callxStub (x64CallFrameStep ver cfg)
      (Int32.ofInt ((cfg.maxCallDepth - 1 : Nat) : Int)) cfg.textVaddr ir.numSlots.toUInt64 depthFault table coldMid epi))
    (hentry : PcEntry img (off table) tgt e)
    (hleader : e.msb = true → K < img.size ∧ e.signExtend 64 + a.codeBase.add (off table) = a.codeBase.add K)
    (hst : off stub < img.size) (hdf : off depthFault < img.size) (hepi : off epi < img.size)
    (htt : off table < img.size) (hct : off coldMid < img.size)
    (hret : ret (st.vm.pc + 1) (a.codeBase.add (kS + itemsLen (callxSite reg pc32 refund stub) + (popTail .indirect).flatten.length)))
    (hth : thunk .indirect (a.codeBase.add (kS + itemsLen (callxSite reg pc32 refund stub)))) :
    ExecReach arch.profile s0 (fun s =>
      (e.msb = true ∧ Live arch.profile a img ver cfg vmE bias ret thunk K { vm := calledVm ir st tgt } β s) ∨
      (e.msb = false ∧ Live arch.profile a img ver cfg vmE bias ret thunk (off coldMid) { vm := calledVm ir st tgt } β s ∧
        load64 s.proc.mm.mem (Addr.add (s.cpu.gpr.get rsp) 16) = ((e &&& 0x3FFFFFFF#32).setWidth 64) <<< 3 ∧
        load64 s.proc.mm.mem (Addr.add (s.cpu.gpr.get rsp) 24) = BitVec.ofNat 64 tgt)) := by
  refine (callx_called (prof := arch.profile) hwf hroom (h.placed hwf) himg hcfg hver hmax hfs hrefund hslots hreg
    (Between.fewer (h.between hwf)) hdepth hlo htgt hhi hsite hstub hentry hleader hst hdf hepi htt hct hret hth).mono ?_
  rintro s ⟨⟨h1, h2⟩, p, -, hp, hw⟩
  have back : ∀ {k}, Between arch.profile a img ver cfg st.vm bias ret thunk k
      { vm := calledVm ir { st with vm := { st.vm with cu := st.vm.cu - Int64.ofInt β } } tgt } 0 s →
      Between arch.profile a img ver cfg st.vm bias ret thunk k { vm := calledVm ir st tgt } β s := fun b =>
    Between.more (vm := calledVm ir st tgt) (by rw [calledVm_recu]; exact b)
  cases he : e.msb with
  | true =>
    obtain ⟨k1, k2⟩ := hleader he
    exact Or.inl ⟨rfl, Live.of_wrote hwf hroom himg h (back (h1 he K k1 k2)) rfl (by omega) hw⟩
  | false =>
    obtain ⟨b, r⟩ := h2 he
    exact Or.inr ⟨rfl, Live.of_wrote hwf hroom himg h (back b) rfl (by omega) hw, r⟩

/-- **`exit` at every call depth**: back to the C caller from the outermost frame, or to a return address
    of the caller's call site, ready for its next memory slot. -/
theorem exit_live {n kX : Nat} {refund β : Int} {last : Bool} {s0 : State} {pc32 exitTop tested ooc epi : UInt32} {bE : CodeBuf}
    (hwf : AbiWf a) (hroom : StackRoom a cfg) (himg : img.size ≤ a.codeLen) (hrefund : refund.natAbs < 2 ^ 31)
    (hfs : (if cfg.enableStackFrameGaps then 2 * cfg.stackFrameSize else cfg.stackFrameSize) < 2 ^ 31)
    (hv : -2 ^ 62 < st.vm.cu.toInt - 1 - β ∧ st.vm.cu.toInt - 1 - β < 2 ^ 62) (hcu2 : st.vm.cu.toInt < 2 ^ 62)
    (hsites : RetSites a img off ret thunk) (hlast : last = false → st.vm.frames.size > 0)
    (hleft : st.vm.frames.size > 0 → LeftAlone thunk (callFrameBump ver cfg) st.vm n)
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hop : ir.getSlot st.vm.pc = .exit) (hpc32 : st.vm.pc = pc32.toNat)
    (h : Live arch.profile a img ver cfg vmE bias ret thunk kX st (refund + β + 1) s0)
    (hcode : ItemsAt img off kX (exitItems last n (x64CallFrameStep ver cfg) refund exitTop))
    (hstub : last = true → ItemsAt img off (off exitTop) (exitTopItems pc32 refund tested))
    (htop : last = true → off exitTop < img.size) (hT : TestedEpiAt img off tested ooc epi bE) :
    (st.vm.frames.size = 0 ∧ stepPackedIr ir sys st = .halt .ok { st.vm with cu := st.vm.cu - 1 } ∧
      ExecReach arch.profile s0 (if 0 ≤ st.vm.cu.toInt - 1 - β
        then (fun t => HaltRel a .ok { st.vm with cu := Int64.ofInt (st.vm.cu.toInt - 1 - β) } t ∧ HostReads a st.vm.mem t)
        else HaltRel a .outOfCompute { st.vm with cu := 0, pc := 0 })) ∨
    (st.vm.frames.size > 0 ∧
      stepPackedIr ir sys st = .cont (PackedIrState.clearWins (returnedVm st st.vm.frames.back!)) ∧
      ExecReach arch.profile s0 (fun s => ∃ kR,
        Back a ret thunk st.vm.frames.back!.returnPc kR s ∧
        Live arch.profile a img ver cfg vmE bias ret thunk kR { vm := returnedVm st st.vm.frames.back! } β s)) := by
  rcases exit_slot (sys := sys) hwf hroom (h.placed hwf) himg hrefund hfs hv hcu2 hsites hlast hleft hcu hpc hcold hop hpc32 (h.between hwf)
    hcode hstub htop hT with h1 | ⟨h1, h2, h3⟩
  · refine Or.inl ⟨h1.1, h1.2.1, ?_⟩
    have h3 := h1.2.2
    split at h3 <;> rename_i hs
    · rw [ite_eq_left hs]; exact h3.mono fun t ht => ⟨ht.1, h.reads hwf ht.2⟩
    · rw [ite_eq_right hs]; exact h3
  · refine Or.inr ⟨h1, h2, h3.mono ?_⟩
    rintro s ⟨kR, r1, hB, hw⟩
    exact ⟨kR, r1, Live.of_wrote hwf hroom himg h hB rfl (Nat.zero_le _) hw⟩

/-- The call site takes its block's outstanding debit again. -/
theorem debit_live {kR : Nat} {refund β : Int} {s : State} (hwf : AbiWf a) (hroom : StackRoom a cfg)
    (himg : img.size ≤ a.codeLen) (hrefund : refund.natAbs < 2 ^ 31)
    (h : Live arch.profile a img ver cfg vmE bias ret thunk kR st β s)
    (hcode : ItemsAt img off kR (callBackItems refund)) :
    ExecReach arch.profile s
      (Live arch.profile a img ver cfg vmE bias ret thunk (kR + itemsLen (callBackItems refund)) st (refund + β)) := by
  have e : ∀ m : Int, (st.vm.cu - Int64.ofInt β).toBitVec - BitVec.ofInt 64 m = st.vm.cu.toBitVec - BitVec.ofInt 64 (m + β) := fun m => by
    rw [Int64.toBitVec_sub, BitVec.ofInt_add, BitVec.sub_sub, BitVec.add_comm]; rfl
  have h0 := (h.between hwf).recu (cu' := st.vm.cu - Int64.ofInt β) (n' := 0) (by rw [e, Int.zero_add])
  refine (h0.debit hwf hroom (h.placed hwf) himg hrefund hcode).mono fun _ ⟨hB, hw⟩ => ?_
  exact Live.of_wrote hwf hroom himg h (hB.recu (cu' := st.vm.cu) (n' := refund + β) (e refund).symm) rfl (Nat.zero_le _) hw

/-- **`callSyscall`.** A continuing syscall ends in the joint state for the placement with the regions where
    the host put them; a halting one has returned to the C caller. -/
theorem callSyscall_live {H : HostCallContract ver arch.profile (oracleEnv a) sys}
    {kS : Nat} {refund : Int} {s0 : State} {hash pc32 tramp ooc refresh epi l s : UInt32} {bR bE : CodeBuf}
    (hwf : AbiWf a) (hroom : StackRoom a cfg) (himg : img.size ≤ a.codeLen)
    (hrefund : refund.natAbs < 2 ^ 31) (hbias : bias < 2 ^ 31)
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hop : ir.getSlot st.vm.pc = .callSyscall hash) (hpc32 : st.vm.pc = pc32.toNat)
    (hkeeps : SyscallKeeps sys) (hgap : cfg.enableStackFrameGaps = false) (hmem : a.answers = true → AnswersMem sys cfg)
    (h : Live arch.profile a img ver cfg vmE bias ret thunk kS st (refund + 1) s0)
    (hsite : ItemsAt img off kS (sysSiteItems hash pc32 refund tramp))
    {tl : UInt32} (LK : LookAt img off (off tramp) ooc) (FR : FrontAt arch H cfg img off (off tramp + 5) bias refresh epi l s tl)
    (hkR : kS + itemsLen (sysSiteItems hash pc32 refund tramp) < img.size)
    (hrf : off refresh < img.size) (hepi : off epi < img.size)
    (hemR : EmittedAt bR (emitRet (emitX64InitRegionTables ver cfg bR rdi
      frameOffRoWinTbl frameOffWrWinTbl rsi)) img (off refresh))
    (hemE : EmittedAt bE (emitX64EpilogueCommon bE) img (off epi)) :
    stepPackedIr ir sys st = (match sys hash (syscallVm st) with
      | .cont vm' => .cont (PackedIrState.clearWins vm')
      | .halt ec vm' => .halt ec { vm' with pc := st.vm.pc }) ∧
    arch.OReachSide H s0 (.of st.vm) (fun s g => match sys hash (syscallVm st) with
      | .cont vm' => g = .of vm' ∧ ∃ HL', HL'.flatPtr .stack = a.stackPtr ∧
          AbiWf (movedAbi a HL') ∧
          Live arch.profile (movedAbi a HL') img ver cfg vm' bias ret thunk
            (kS + itemsLen (sysSiteItems hash pc32 refund tramp)) { vm := vm' } 0 s
      | .halt ec vm' => ec ≠ .ok ∧ HaltRel a ec { vm' with pc := st.vm.pc } s) := by
  have hB := h.between hwf
  obtain ⟨hb0, ha0, HL, hI⟩ := h
  obtain ⟨g1, g2⟩ := callSyscall_slot (sys := sys) (H := H) hwf hroom himg hrefund hbias hcu hpc hcold hop hpc32
    hkeeps hgap hmem hB (between_of_memInv hwf hI hb0 ha0).1 hI.mapped hI.serv hI.tramp hsite LK FR hkR hrf hepi hemR hemE
  refine ⟨g1, g2.mono fun s g hd => ?_⟩
  unfold SyscallDone at hd
  cases hs : sys hash (syscallVm st) with
  | halt ec vm' => rw [hs] at hd; exact hd
  | cont vm' =>
    rw [hs] at hd
    obtain ⟨d1, HL', d2, d3, d4, d5, d6, d7, d8, -⟩ := hd
    exact ⟨d1, HL', d7, d3, d2.rel.1, ⟨d2.rip, d2.loaded⟩, HL',
      memInv_of_between (a := movedAbi a HL') d3 hroom himg d2 (layoutOf_moved a HL') d5 (d6 hI.serv) d8⟩

/-- **`callSyscall` without the units for it**: the host is not called, and the C caller is told that the guest is out of units. -/
theorem callSyscall_live_lost {kS : Nat} {refund β : Int} {s0 : State} {hash pc32 tramp tested ooc epi : UInt32} {bE : CodeBuf}
    (hwf : AbiWf a) (hroom : StackRoom a cfg) (himg : img.size ≤ a.codeLen) (hrefund : refund.natAbs < 2 ^ 31)
    (hv : -2 ^ 62 < st.vm.cu.toInt - 1 - β ∧ st.vm.cu.toInt - 1 - β < 0)
    (h : Live arch.profile a img ver cfg vmE bias ret thunk kS st (refund + β + 1) s0)
    (hsite : ItemsAt img off kS (sysSiteItems hash pc32 refund tramp))
    (LK : LookAt img off (off tramp) ooc) (hT : TestedEpiAt img off tested ooc epi bE) :
    ExecReach arch.profile s0 (HaltRel a .outOfCompute { st.vm with cu := 0, pc := 0 }) :=
  callSyscall_lost hwf hroom himg hrefund hv (h.between hwf) hsite LK hT

end Calls

/-! ## A halting slot returns to the C caller -/

section Halt

variable {arch : X64Arch} {a : X64Abi} {ver : Version} {cfg : AgaveConfig} {vmE : VmState} {bias : Nat}
  {ret : Nat → Addr → Prop} {thunk : CallKind → Addr → Prop} {ir : PackedIrProg} {plan : MachPlan}
  {sys : SyscallHandler} {H : HostCallContract ver arch.profile (oracleEnv a) sys} {st : PackedIrState}
  {ms : X64Arch.MachineState} {g : HostSide} {E : EmitState}

/-- The C caller sees the guest's registers, pc and meter. -/
theorem haltRel_of_regs {code : ExitCode} {vm vm' : VmState} {t : State} (h : HaltRel a code vm t) (hr : vm'.regs = vm.regs)
    (hp : vm'.pc = vm.pc) (hc : vm'.cu = vm.cu) : HaltRel a code vm' t :=
  { h with
    regs := fun k hk => (h.regs k hk).trans (by unfold VmState.getReg; rw [hr])
    cu := by rw [hc]; exact h.cu
    haltPc := by rw [hp]; exact h.haltPc }

/-- **From a trap stub to the C caller.** The host stands at the stub of a halt at `pc` with `code`, in the registers and the memory of
    `st` and with `refund + 1 + β` units outstanding. It returns with that code, pc and meter if the meter is not below 0 without the `β`
    units, and out of units otherwise. -/
theorem trap_haltRel (h : DriverFits ir plan) (hwf : AbiWf a) (hroom : StackRoom a cfg)
    (himg : (compileX64 ir plan).code.size ≤ a.codeLen) (hE : TasksLe E (sExit ir (drvInp plan))) {id : UInt32} {refund β : Int} {pc : Nat}
    {code : ExitCode} {vm' : VmState} (hT : TrapOf E id pc.toUInt32 refund code) (hrf : refund.natAbs < 2 ^ 30) (hec : code ≠ .syscallAbort)
    (hpc : pc ≤ ir.numSlots) (v1 : vm'.regs = st.vm.regs) (v2 : vm'.pc = pc) (v3 : vm'.cu = st.vm.cu - 1)
    (hv : -2 ^ 62 < vm'.cu.toInt - β ∧ vm'.cu.toInt - β < 2 ^ 62)
    (hb : X64Boundary ms.1 st (refund + 1 + β))
    (hat : X64At arch.profile.feat (oracleEnv a).code.base (compileX64 ir plan).code (finalAt ir plan id.toNat) ms.1) {HL : HostLayout}
    (hI : MemInv ver cfg arch.profile.feat (oracleEnv a) HL (a.site vmE bias ret thunk) (entryTop a) st ms.1) :
    ∃ (mt : X64Arch.MachineState) (k : Nat), StepN arch.machine k ms mt ∧
      (if 0 ≤ vm'.cu.toInt - β then HaltRel a code { vm' with cu := Int64.ofInt (vm'.cu.toInt - β) } mt.1
        else HaltRel a .outOfCompute { st.vm with cu := 0, pc := 0 } mt.1) := by
  obtain ⟨s0, len, kind, rfl, hle⟩ := hT
  obtain ⟨hi, idx, lo, aux, T⟩ := trapAt_of_alloc h s0 pc.toUInt32 refund code len kind hrf (hle.trans hE)
  have hB := (between_of_memInv (n := refund + β + 1) hwf hI (by rwa [show refund + β + 1 = refund + 1 + β by omega]) hat).2
  obtain ⟨p, hp1, hp2, x⟩ := hB.exitSite hroom himg
  have h3 := (compiled_faultShared h).inside
  have hn : ir.numSlots < 2 ^ 32 := by have := fixedIds_lt h; unfold fixedIds at this; omega
  obtain ⟨j, t, ht, hhalt⟩ := of_execReach arch (faultStub_tested_haltRel (idx := idx) (aux := aux) (vm := vm') hwf hB.codeR
    (exitSite_congr x v1 v3) (by omega) (by omega) hat.1 T.sum hv hec
    (by rw [v2]; exact (toUInt32_toNat_of_lt (by omega)).symm) T.stub (compiled_faultShared_items h) T.desc
    (by rw [land_fixed h (by decide)]; exact h3) T.table (testedEpi_compiled h)) ms.2
  refine ⟨t, j, ht, ?_⟩
  split at hhalt <;> rename_i hs
  · rw [ite_eq_left hs]; exact hhalt
  · rw [ite_eq_right hs]; exact haltRel_of_regs hhalt v1.symm rfl rfl

/-- What a guest with `β` units more than the meter is worth at a slot it pays one unit for. -/
theorem pred_toInt {cu : Int64} (h : 1 ≤ cu.toInt) : (cu - 1).toInt = cu.toInt - 1 := by
  have e1 : (1 : Int64).toInt = 1 := by decide
  have := cu.toInt_lt
  rw [Int64.toInt_sub, e1, Int.bmod_eq_of_le (by omega) (by omega)]

/-- **From a halting slot of a compiled program to the C caller.** Whatever the slot was, a memory access
    that faults after a host callback included, the guest halts and the host returns to its caller with
    the caller's registers and stack pointer restored, and the guest's exit code, pc and meter
    (`HaltRel`). Nothing about the image is assumed beyond `DriverFits`. The guest may run a program `ir1` of the same length that has
    another operation in the slot. If it could only pay with the `β` units the meter does not have, the caller is told that it ran out. -/
theorem runHalt_haltRel (h : DriverFits ir plan) (hwf : AbiWf a) (hroom : StackRoom a cfg)
    (himg : (compileX64 ir plan).code.size ≤ a.codeLen) (hE : TasksLe E (sExit ir (drvInp plan))) {ir1 : PackedIrProg} {β : Int}
    (hcu : 1 ≤ st.vm.cu.toInt) (hv : -2 ^ 62 < st.vm.cu.toInt - 1 - β ∧ st.vm.cu.toInt - 1 - β < 2 ^ 62)
    (hh : RunHalt arch H cfg (a.site vmE bias ret thunk) (entryTop a) E (compileX64CodeBuf ir plan).1
      (compileX64CodeBuf ir plan).2 (mkFixedTargets ir.numSlots).pcTable ir1 β st ms g) (hn : ir1.numSlots = ir.numSlots := by rfl) :
    ∃ (code : ExitCode) (vm' : VmState) (mt : X64Arch.MachineState) (k : Nat),
      stepPackedIr ir1 sys st = .halt code vm' ∧ StepN (arch.oracleMachine H) k (ms, g) (mt, g) ∧
      (if 0 ≤ st.vm.cu.toInt - 1 - β then HaltRel a code { vm' with cu := Int64.ofInt (st.vm.cu.toInt - 1 - β) } mt.1
        else HaltRel a .outOfCompute { st.vm with cu := 0, pc := 0 } mt.1) := by
  obtain ⟨code, vm', refund, id, m1, k, hg, hrun, ⟨hT, hrf, hec⟩, hpc, ⟨v1, v2, v3⟩, hb, hat, HL, hI⟩ := hh
  have e : vm'.cu.toInt = st.vm.cu.toInt - 1 := by rw [v3, pred_toInt hcu]
  obtain ⟨t, j, ht, hhalt⟩ := trap_haltRel h hwf hroom himg hE hT hrf hec (Nat.le_of_lt (hn ▸ hpc)) v1 v2 v3 (by rw [e]; exact hv) hb hat hI
  rw [e] at hhalt
  exact ⟨code, vm', t, k + j, hg, hrun.trans (X64Arch.stepN_oracle_of_machine arch H g ht), hhalt⟩

/-- **From a store the host refused to the C caller**, which is told that the guest ran out. -/
theorem runLost_haltRel (h : DriverFits ir plan) (hwf : AbiWf a) (hroom : StackRoom a cfg)
    (himg : (compileX64 ir plan).code.size ≤ a.codeLen) (hE : TasksLe E (sExit ir (drvInp plan))) {ir1 : PackedIrProg} {β : Int}
    (hv : -2 ^ 62 < st.vm.cu.toInt - 1 - β ∧ st.vm.cu.toInt - 1 - β < 2 ^ 62)
    (hh : RunLost arch H cfg (a.site vmE bias ret thunk) (entryTop a) E (compileX64CodeBuf ir plan).1
      (compileX64CodeBuf ir plan).2 (mkFixedTargets ir.numSlots).pcTable ir1 β st ms g) :
    st.vm.cu.toInt - 1 - β < 0 ∧ ∃ (mt : X64Arch.MachineState) (k : Nat), StepN (arch.oracleMachine H) k (ms, g) (mt, g) ∧
      HaltRel a .outOfCompute { st.vm with cu := 0, pc := 0 } mt.1 := by
  obtain ⟨code, haltPc, refund, id, m1, k, hrun, ⟨hT, hrf, hec⟩, hb, hcu, hlow, hat, HL, hI⟩ := hh
  obtain ⟨s0, len, kind, rfl, hle⟩ := hT
  obtain ⟨hi, idx, lo, aux, T⟩ := trapAt_of_alloc h s0 haltPc refund code len kind hrf (hle.trans hE)
  have hB := (between_of_memInv (n := refund + β + 1) hwf hI (by rwa [show refund + β + 1 = refund + 1 + β by omega]) hat).2
  obtain ⟨p, hp1, hp2, x⟩ := hB.exitSite hroom himg
  have h3 := (compiled_faultShared h).inside
  obtain ⟨j, t, ht, hhalt⟩ := of_execReach arch (faultStub_lost_haltRel (idx := idx) (aux := aux) (ec := code)
    (vm := { st.vm with cu := st.vm.cu - 1 }) hwf hB.codeR x (by omega) (by omega) hat.1 T.sum hlow T.stub (compiled_faultShared_items h) T.desc
    (by rw [land_fixed h (by decide)]; exact h3) T.table (testedEpi_compiled h)) m1.2
  refine ⟨?_, t, k + j, hrun.trans (X64Arch.stepN_oracle_of_machine arch H g ht), hhalt⟩
  rw [hb.2, show refund + 1 + β = refund + (1 + β) by omega, meter_back, BitVec.toInt_ofInt, Int.bmod_eq_of_le (by omega) (by omega)] at hlow
  omega

/-- **A run of straight-line slots of a compiled program, from joint state to joint state.** Either the guest
    takes all `len` slots and the host is `Live` behind them, where a call, a return or the next run starts,
    or the guest halts at one of them, at a fault of a load or a store or at a division, and the host is back
    in the C caller; so it is, out of units, where only the `β` units pay that the meter does not have. The code of the slots and of every helper and stub they use comes from the emitter. -/
theorem compiled_run {H : HostCallContract ir.version arch.profile (oracleEnv a) sys} (h : DriverFits ir plan)
    (hS : X64StoreFault.ServesFaults H) (hcfg : plan.cfg = ir.cfg) (hwfOp : OperandWf ir)
    (hg : ir.cfg.enableStackFrameGaps = false) (hwf : AbiWf a) (hroom : StackRoom a ir.cfg)
    (himg : (compileX64 ir plan).code.size ≤ a.codeLen) (hbias : bias = x64FrameBias ir plan.cfg)
    {N : Nat} (hN : N ≤ (sOocPure ir (drvInp plan)).targetOffs.size) (hE : TasksLe E (sExit ir (drvInp plan)))
    {fast w0 w1 : Bool} {F cuB pc off pcEnd offEnd len : Nat} {paid n β : Int} (hpaid : paid.natAbs + cuB + len < 2 ^ 30)
    (lay : Straight fast F ir plan (compileX64CodeBuf ir plan).1 (compileX64CodeBuf ir plan).2
      (drvTargets ir (drvInp plan)) (fixedIds ir (drvInp plan)) N E paid w0 w1 pc cuB off pcEnd offEnd len)
    (hsum : (cuB : Int) + len + n = paid) (hpc : st.vm.pc = pc) (hcold : st.coldMidBlock = false)
    (hfund : (len : Int) ≤ st.vm.cu.toInt)
    (hv : -2 ^ 62 < st.vm.cu.toInt - len - β ∧ st.vm.cu.toInt - β < 2 ^ 62) (hframe : fast = true → X64OpSimMem.FramePos F st)
    (hL : Live arch.profile a (compileX64 ir plan).code ir.version ir.cfg vmE bias ret thunk
      (x64RemapOff (compileX64CodeBuf ir plan).1 (compileX64CodeBuf ir plan).2 off) st (n + len + β) ms.1) :
    ∃ (j : Nat) (st' : PackedIrState) (mt : X64Arch.MachineState) (k : Nat),
      Arm64SliceSim.ContPath ir sys (fun q => RunOp fast F (ir.getSlot q)) j st st' ∧
      StepN (arch.oracleMachine H) k (ms, g) (mt, g) ∧
      ((j = len ∧ st'.vm.pc = pcEnd ∧ st'.coldMidBlock = false ∧ st'.vm.cu.toInt = st.vm.cu.toInt - len ∧
          (fast = true → X64OpSimMem.FramePos F st') ∧
          Live arch.profile a (compileX64 ir plan).code ir.version ir.cfg vmE bias ret thunk
            (x64RemapOff (compileX64CodeBuf ir plan).1 (compileX64CodeBuf ir plan).2 offEnd) st' (n + β) mt.1) ∨
        (∃ (code : ExitCode) (vm' : VmState), stepPackedIr ir sys st' = .halt code vm' ∧ 0 ≤ st'.vm.cu.toInt - 1 - β ∧
          HaltRel a code { vm' with cu := Int64.ofInt (st'.vm.cu.toInt - 1 - β) } mt.1) ∨
        (st'.vm.cu.toInt - 1 - β < 0 ∧ HaltRel a .outOfCompute { st'.vm with cu := 0, pc := 0 } mt.1)) := by
  have I := X64CompiledHelpers.compiled_imageOk (env := oracleEnv a) h hS hcfg hg himg hN
  obtain ⟨hb, hat, HL, hI⟩ := hL
  obtain ⟨j, st', mt, k, p1, p2, p3⟩ := run_slots (g := g) (L := a.site vmE bias ret thunk) (top := entryTop a) I hwfOp
    hg rfl hbias.symm (by rw [show (a.site vmE bias ret thunk).bias = bias from rfl, hbias]; exact Nat.min_le_right _ _)
    lay n β st ms hpaid hsum hpc hcold hfund hb hat ⟨⟨HL, hI⟩, hframe⟩
  rcases p3 with ⟨q1, q2, q3, q4, q5, q6, q7⟩ | ⟨q1, q2, hh | hh⟩
  · exact ⟨j, st', mt, k, p1, p2, Or.inl ⟨q1, q2, q3, q4, q7.frame, q5, q6, q7.mem⟩⟩
  · obtain ⟨code, vm', m2, k2, r1, r2, r3⟩ := runHalt_haltRel h hwf hroom himg hE (by omega) (by omega) hh
    refine ⟨j, st', m2, k + k2, p1, p2.trans r2, Or.inr ?_⟩
    split at r3 <;> rename_i hs
    · exact .inl ⟨code, vm', r1, hs, r3⟩
    · exact .inr ⟨by omega, r3⟩
  · obtain ⟨r0, m2, k2, r2, r3⟩ := runLost_haltRel h hwf hroom himg hE (by omega) hh
    exact ⟨j, st', m2, k + k2, p1, p2.trans r2, Or.inr (.inr ⟨r0, r3⟩)⟩

end Halt

#trjitt_verify_axioms memInv_of_between
#trjitt_verify_axioms between_of_memInv
#trjitt_verify_axioms Live.of_wrote
#trjitt_verify_axioms callImm_live
#trjitt_verify_axioms callReg_live
#trjitt_verify_axioms exit_live
#trjitt_verify_axioms debit_live
#trjitt_verify_axioms callSyscall_live
#trjitt_verify_axioms trap_haltRel
#trjitt_verify_axioms runHalt_haltRel
#trjitt_verify_axioms compiled_run

end Trjitt.Backend.X64MemBetween
