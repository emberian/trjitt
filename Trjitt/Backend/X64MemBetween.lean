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

/-! ## The window tables, in both forms -/

section Tables

variable {a : X64Abi} {ver : Version} {cfg : AgaveConfig} {vm : VmState} {m : ZellicX86.Memory}

/-- The words of the read and the write entry of a tag. -/
theorem entry_words (ver : Version) (cfg : AgaveConfig) (a : X64Abi) (vm : VmState) (tag : Nat) (ht : tag < 5) :
    (roEntry a ver cfg vm tag = (tblFinal a ver cfg vm (2 * tag), tblFinal a ver cfg vm (2 * tag + 1))) ∧
    (wrEntry a cfg vm tag = (tblFinal a ver cfg vm (10 + 2 * tag), tblFinal a ver cfg vm (10 + 2 * tag + 1))) := by
  have hc : tag = 0 ∨ tag = 1 ∨ tag = 2 ∨ tag = 3 ∨ tag = 4 := by omega
  unfold tblFinal tblWords roEntry wrEntry
  constructor <;> cases hl : ver.lowerRodataVaddr <;> cases hg : cfg.enableStackFrameGaps <;>
    rcases hc with rfl | rfl | rfl | rfl | rfl <;> simp [upd, rodataTagOf, hl, hg, ctxWord]

/-- `winTables_of_tbl`, read backwards. -/
theorem tbl_of_winTables (hwf : AbiWf a) (h : WinTables a ver cfg vm m) : Tbl a (tblFinal a ver cfg vm) m := by
  have hD := hwf.stackRoom
  have w : ∀ (d j : Nat), d = 56 + 8 * j → rd64 m (tblWord a j) = load64 m (a.frameBase.add d) := by
    intro d j hd
    unfold X64Abi.frameBase tblWord
    rw [addr_add_add, hd]; rfl
  intro j hj
  rcases Nat.lt_or_ge j 10 with h1 | h1
  · obtain ⟨e, _⟩ := entry_words ver cfg a vm (j / 2) (by omega)
    obtain ⟨r1, r2⟩ := h.ro (j / 2) (by omega)
    rw [e] at r1 r2
    rcases Nat.mod_two_eq_zero_or_one j with hm | hm
    · rw [w (56 + 16 * (j / 2)) j (by omega), r1]; exact congrArg (tblFinal a ver cfg vm) (by omega : 2 * (j / 2) = j)
    · rw [w (56 + 16 * (j / 2) + 8) j (by omega), r2]; exact congrArg (tblFinal a ver cfg vm) (by omega : 2 * (j / 2) + 1 = j)
  · obtain ⟨_, e⟩ := entry_words ver cfg a vm ((j - 10) / 2) (by omega)
    obtain ⟨r1, r2⟩ := h.wr ((j - 10) / 2) (by omega)
    rw [e] at r1 r2
    rcases Nat.mod_two_eq_zero_or_one j with hm | hm
    · rw [w (136 + 16 * ((j - 10) / 2)) j (by omega), r1]; exact congrArg (tblFinal a ver cfg vm) (by omega : 10 + 2 * ((j - 10) / 2) = j)
    · rw [w (136 + 16 * ((j - 10) / 2) + 8) j (by omega), r2]; exact congrArg (tblFinal a ver cfg vm) (by omega : 10 + 2 * ((j - 10) / 2) + 1 = j)

/-- The context of a mapped guest memory holds the words the tables are made of. -/
theorem tblWords_of_mapped {feat : Features} {HL : HostLayout} {s : State} (hL : LayoutOf a HL)
    (h : GuestMapped ver feat (oracleEnv a) HL vm.mem s) :
    tblWords ver cfg (fun k => (oracleEnv a).field64 s.proc.mm.mem (8 * k)) = tblFinal a ver cfg vm := by
  obtain ⟨l1, l2, l3, l4⟩ := hL
  refine X64StoreFault.tblWords_congr ver cfg (fun k hk => ?_) (fun hl => ?_)
  · have hk' : k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 25 ∨ k = 26 ∨
        k = 27 ∨ k = 28 ∨ k = 29 ∨ k = 30 := by omega
    rcases hk' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (h.flat_ptr .rodata).trans l1
    · exact h.flat_len .rodata
    · exact (h.flat_ptr .stack).trans l2
    · exact h.flat_len .stack
    · exact (h.flat_ptr .heap).trans l3
    · exact h.flat_len .heap
    · exact (h.flat_ptr .input).trans l4
    · exact h.flat_len .input
    · exact (h.flat_wptr .stack (by decide)).trans l2
    · exact h.flat_wlen .stack (by decide)
    · exact (h.flat_wptr .heap (by decide)).trans l3
    · exact h.flat_wlen .heap (by decide)
    · exact (h.flat_wptr .input (by decide)).trans l4
    · exact h.flat_wlen .input (by decide)
  · have h1 := h.rodata_vaddr
    rw [hl] at h1
    exact h1

end Tables

/-! ## The two invariants are one -/

section Bridge

variable {prof : Profile} {a : X64Abi} {img : ByteArray} {ver : Version} {cfg : AgaveConfig}
  {vmE : VmState} {bias : Nat} {ret : Nat → Addr → Prop} {thunk : CallKind → Addr → Prop}
  {k n : Nat} {st : PackedIrState} {s : State} {HL : HostLayout}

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
  obtain ⟨p, hp, h1, h2, _⟩ := h.sp hwf hroom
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
  -- the tables speak of `vmE`, whose regions are those of `st`
  have htab : WinTables a ver cfg st.vm s.proc.mm.mem := by
    obtain ⟨g1, _, _, g4, g5, _, g7, g8, _, g10, g11, _⟩ := hi.gmem
    refine winTables_congr h.tables ⟨rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩ (fun rid => ?_) (Or.inr h.rodata)
    cases rid with
    | rodata => exact ⟨g1, fun hn => absurd rfl hn⟩
    | stack => exact ⟨g4, fun _ => g5⟩
    | heap => exact ⟨g7, fun _ => g8⟩
    | input => exact ⟨g10, fun _ => g11⟩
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
      tables := fun j hj => ?_
      tramp := htr
      saved := (callerWords_iff hwf).mp h.saved
      codeR := h.codeR
      calls := hd }
  rw [tblWords_of_mapped hL hgm]
  exact tbl_of_winTables hwf htab j hj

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
  refine ⟨hL, ⟨hrel, ?_⟩, hat.1, hat.2, (callerWords_iff hwf).mpr hI.saved, winTables_of_tbl hwf ?_, hI.calls, hI.df,
    hI.codeR, rfl⟩
  · rw [hs]; exact hi
  · intro j hj
    have h1 := hI.tables j hj
    rw [tblWords_of_mapped hL hI.mapped] at h1
    exact h1

/-- A layout that agrees with the placement moves nothing. -/
theorem movedAbi_self (hL : LayoutOf a HL) : movedAbi a HL = a := by
  obtain ⟨l1, l2, l3, l4⟩ := hL
  unfold movedAbi
  rw [l1, l2, l3, l4]

/-- **The state between two slots.** The host stands at image offset `k` with `n` units of the block
    debit outstanding, and the invariant of the memory slots holds, for some layout of guest memory. -/
def Live (prof : Profile) (a : X64Abi) (img : ByteArray) (ver : Version) (cfg : AgaveConfig) (vmE : VmState)
    (bias : Nat) (ret : Nat → Addr → Prop) (thunk : CallKind → Addr → Prop) (k : Nat) (st : PackedIrState)
    (n : Nat) (s : State) : Prop :=
  X64Boundary s st n ∧ X64At prof.feat a.codeBase img k s ∧
    ∃ HL, MemInv ver cfg prof.feat (oracleEnv a) HL (a.site vmE bias ret thunk) (entryTop a) st s

theorem Live.between (hwf : AbiWf a) (h : Live prof a img ver cfg vmE bias ret thunk k st n s) :
    Between prof a img ver cfg st.vm bias ret thunk k st n s :=
  let ⟨h1, h2, _, h3⟩ := h; (between_of_memInv hwf h3 h1 h2).2

/-- Back in the C caller the host still holds the guest's memory. -/
theorem Live.reads {t : State} (hwf : AbiWf a) (h : Live prof a img ver cfg vmE bias ret thunk k st n s) (kept : EndKept a s t) : HostReads a st.vm.mem t :=
  let ⟨_, _, _, h3⟩ := h; hostReads_of_mapped hwf h3.mapped h3.serv.fixed kept

/-- Guest memory lies in the placement. -/
theorem Live.placed (hwf : AbiWf a) (h : Live prof a img ver cfg vmE bias ret thunk k st n s) :
    Placed a (.ofMem st.vm.mem) := by
  obtain ⟨h1, h2, HL, h3⟩ := h
  have hp := placed_of_mapped hwf h3.mapped
  rwa [movedAbi_self (between_of_memInv hwf h3 h1 h2).1] at hp

/-- A run that wrote only the native stack below the entry frame's end, and left guest memory alone,
    ends in `Live` when it ends between slots. -/
theorem Live.of_wrote (hwf : AbiWf a) (hroom : StackRoom a cfg) (himg : img.size ≤ a.codeLen) {k0 n0 hi : Nat}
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
    (hI.serv.frame hw.pkru hw.frame.check (fun rid => by rw [hm]) (by rw [hm])) htr
  rw [site_eq hI.inv.gmem rfl] at h1
  exact ⟨h.rel.1, ⟨h.rip, h.loaded⟩, HL, h1⟩

end Bridge

/-! ## Calls and returns from the joint state -/

section Calls

variable {arch : X64Arch} {a : X64Abi} {img : ByteArray} {ver : Version} {cfg : AgaveConfig}
  {vmE : VmState} {bias : Nat} {ret : Nat → Addr → Prop} {thunk : CallKind → Addr → Prop}
  {ir : PackedIrProg} {st : PackedIrState} {off : UInt32 → Nat} {sys : SyscallHandler}

/-- **`callImm` to a valid target**, from the state memory slots leave to the state they start from. -/
theorem callImm_live {kS refund : Nat} {s0 : State} {t pc32 stub fault callee epi : UInt32}
    {bE : CodeBuf} (hwf : AbiWf a) (hroom : StackRoom a cfg)
    (himg : img.size ≤ a.codeLen) (hcfg : ir.cfg = cfg) (hver : ir.version = ver)
    (hmax : cfg.maxCallDepth < 2 ^ 31) (hfs : (if cfg.enableStackFrameGaps then 2 * cfg.stackFrameSize else cfg.stackFrameSize) < 2 ^ 31)
    (hrefund : refund < 2 ^ 31)
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hop : ir.getSlot st.vm.pc = .callImm t) (hpc32 : st.vm.pc = pc32.toNat)
    (htgt : (decide (t.toNat ≥ ir.numSlots) || ir.getSlot t.toNat == .empty) = false)
    (h : Live arch.profile a img ver cfg vmE bias ret thunk kS st (refund + 1) s0)
    (hsite : ItemsAt img off kS (callSiteItems pc32 refund stub))
    (hthunk : ItemsAt img off (off stub) (thunkItems
      (Int32.ofInt ((cfg.maxCallDepth - 1 : Nat) : Int)) (x64CallFrameStep ver cfg) fault callee))
    (hpad : ItemsAt img off (off fault) (depthFaultItems epi))
    (hstub : off stub < img.size) (hfault : off fault < img.size) (hcallee : off callee < img.size)
    (hepi : off epi < img.size)
    (hret : ret (st.vm.pc + 1) (a.codeBase.add (kS + itemsLen (callSiteItems pc32 refund stub))))
    (hth : thunk .direct (a.codeBase.add (off stub + itemsLen (thunkItems
      (Int32.ofInt ((cfg.maxCallDepth - 1 : Nat) : Int)) (x64CallFrameStep ver cfg) fault callee))))
    (hemE : EmittedAt bE (emitX64EpilogueCommon bE) img (off epi)) :
    (stepPackedIr ir sys st = .halt .callDepthExceeded { st.vm with cu := st.vm.cu - 1 } ∧
      ExecReach arch.profile s0 (HaltRel a .callDepthExceeded { st.vm with cu := st.vm.cu - 1 })) ∨
    (stepPackedIr ir sys st = .cont (PackedIrState.clearWins (calledVm ir st t.toNat)) ∧
      ExecReach arch.profile s0
        (Live arch.profile a img ver cfg vmE bias ret thunk (off callee) { vm := calledVm ir st t.toNat } 0)) := by
  rcases callImm_slot (sys := sys) hwf hroom (h.placed hwf) himg hcfg hver hmax hfs hrefund hcu hpc hcold hop hpc32
    htgt (h.between hwf) hsite hthunk hpad hstub hfault hcallee hepi hret hth hemE with ⟨-, h1, h2⟩ | ⟨-, h1, h2⟩
  · exact Or.inl ⟨h1, h2⟩
  · refine Or.inr ⟨h1, h2.mono ?_⟩
    rintro s ⟨hB, p, -, hp, hw⟩
    exact Live.of_wrote hwf hroom himg h hB rfl (by omega) hw

/-- **`callReg` to a slot of the text**, in either landing: the callee's first slot when the target is a
    leader, the shared cold entry otherwise. -/
theorem callReg_live {kS refund tgt K : Nat} {s0 : State}
    {reg : Sbpf.Reg} {depth inv table coldMid : UInt32} {e : BitVec 32}
    (hwf : AbiWf a) (hroom : StackRoom a cfg) (himg : img.size ≤ a.codeLen)
    (hcfg : ir.cfg = cfg) (hver : ir.version = ver)
    (hmax : cfg.maxCallDepth < 2 ^ 31) (hfs : (if cfg.enableStackFrameGaps then 2 * cfg.stackFrameSize else cfg.stackFrameSize) < 2 ^ 31)
    (hrefund : refund < 2 ^ 31) (hslots : ir.numSlots < 2 ^ 31) (hreg : reg.toNat < 11)
    (h : Live arch.profile a img ver cfg vmE bias ret thunk kS st (refund + 1) s0)
    (hdepth : ¬ st.vm.frames.size + 1 ≥ cfg.maxCallDepth)
    (hlo : ¬ st.vm.getReg reg < cfg.textVaddr)
    (htgt : tgt = (st.vm.getReg reg - cfg.textVaddr).toNat / 8) (hhi : tgt < ir.numSlots)
    (hcode : ItemsAt img off kS (callRegHead (Int32.ofInt ((cfg.maxCallDepth - 1 : Nat) : Int))
      (x64CallFrameStep ver cfg) reg cfg.textVaddr ir.numSlots.toUInt64 refund depth inv table coldMid))
    (hentry : PcEntry img (off table) tgt e)
    (hleader : e.msb = true → K < img.size ∧ e.signExtend 64 + a.codeBase.add (off table) = a.codeBase.add K)
    (hdt : off depth < img.size) (hit : off inv < img.size) (htt : off table < img.size)
    (hct : off coldMid < img.size)
    (hret : ret (st.vm.pc + 1) (a.codeBase.add (kS + itemsLen (callRegHead
      (Int32.ofInt ((cfg.maxCallDepth - 1 : Nat) : Int)) (x64CallFrameStep ver cfg) reg
      cfg.textVaddr ir.numSlots.toUInt64 refund depth inv table coldMid) + (popTail .indirect).flatten.length)))
    (hth : thunk .indirect (a.codeBase.add (kS + itemsLen (callRegHead
      (Int32.ofInt ((cfg.maxCallDepth - 1 : Nat) : Int)) (x64CallFrameStep ver cfg) reg
      cfg.textVaddr ir.numSlots.toUInt64 refund depth inv table coldMid)))) :
    ExecReach arch.profile s0 (fun s =>
      (e.msb = true ∧ Live arch.profile a img ver cfg vmE bias ret thunk K { vm := calledVm ir st tgt } 0 s) ∨
      (e.msb = false ∧ Live arch.profile a img ver cfg vmE bias ret thunk (off coldMid) { vm := calledVm ir st tgt } 0 s ∧
        load64 s.proc.mm.mem (Addr.add (s.cpu.gpr.get rsp) 16) = ((e &&& 0x3FFFFFFF#32).setWidth 64) <<< 3 ∧
        load64 s.proc.mm.mem (Addr.add (s.cpu.gpr.get rsp) 24) = BitVec.ofNat 64 tgt)) := by
  refine (callReg_called (prof := arch.profile) hwf hroom (h.placed hwf) himg hcfg hver hmax hfs hrefund hslots hreg
    (h.between hwf) hdepth hlo htgt hhi hcode hentry hleader hdt hit htt hct hret hth).mono ?_
  rintro s ⟨⟨h1, h2⟩, p, -, hp, hw⟩
  cases he : e.msb with
  | true =>
    obtain ⟨k1, k2⟩ := hleader he
    exact Or.inl ⟨rfl, Live.of_wrote hwf hroom himg h (h1 he K k1 k2) rfl (by omega) hw⟩
  | false =>
    obtain ⟨b, r⟩ := h2 he
    exact Or.inr ⟨rfl, Live.of_wrote hwf hroom himg h b rfl (by omega) hw, r⟩

/-- **`exit` at every call depth**: back to the C caller from the outermost frame, or to a return address
    of the caller's call site, ready for its next memory slot. -/
theorem exit_live {kX refund : Nat} {s0 : State} {pc32 exitTop epi : UInt32} {bE : CodeBuf}
    (hwf : AbiWf a) (hroom : StackRoom a cfg) (himg : img.size ≤ a.codeLen) (hrefund : refund < 2 ^ 31)
    (hsites : RetSites a img off ret thunk)
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hop : ir.getSlot st.vm.pc = .exit) (hpc32 : st.vm.pc = pc32.toNat)
    (h : Live arch.profile a img ver cfg vmE bias ret thunk kX st (refund + 1) s0)
    (hcode : ItemsAt img off kX (exitNestedItems refund exitTop))
    (hstub : ItemsAt img off (off exitTop) (exitTopItems pc32 refund epi))
    (htop : off exitTop < img.size) (hepi : off epi < img.size)
    (hemE : EmittedAt bE (emitX64EpilogueCommon bE) img (off epi)) :
    (st.vm.frames.size = 0 ∧ stepPackedIr ir sys st = .halt .ok { st.vm with cu := st.vm.cu - 1 } ∧
      ExecReach arch.profile s0 (fun t => HaltRel a .ok { st.vm with cu := st.vm.cu - 1 } t ∧ HostReads a st.vm.mem t)) ∨
    (st.vm.frames.size > 0 ∧
      stepPackedIr ir sys st = .cont (PackedIrState.clearWins (returnedVm st st.vm.frames.back!)) ∧
      ExecReach arch.profile s0 (fun s => ∃ kR,
        Back a ret thunk st.vm.frames.back!.returnPc kR s ∧
        Live arch.profile a img ver cfg vmE bias ret thunk kR { vm := returnedVm st st.vm.frames.back! } 0 s)) := by
  rcases exit_slot (sys := sys) hwf hroom (h.placed hwf) himg hrefund hsites hcu hpc hcold hop hpc32 (h.between hwf)
    hcode hstub htop hepi hemE with h1 | ⟨h1, h2, h3⟩
  · exact Or.inl ⟨h1.1, h1.2.1, h1.2.2.mono fun t ht => ⟨ht.1, h.reads hwf ht.2⟩⟩
  · refine Or.inr ⟨h1, h2, h3.mono ?_⟩
    rintro s ⟨kR, r1, hB, hw⟩
    exact ⟨kR, r1, Live.of_wrote hwf hroom himg h hB rfl (Nat.zero_le _) hw⟩

/-- The call site takes its block's outstanding debit again. -/
theorem debit_live {kR refund : Nat} {s : State} (hwf : AbiWf a) (hroom : StackRoom a cfg)
    (himg : img.size ≤ a.codeLen) (hrefund : refund < 2 ^ 31)
    (h : Live arch.profile a img ver cfg vmE bias ret thunk kR st 0 s)
    (hcode : ItemsAt img off kR (callBackItems refund)) :
    ExecReach arch.profile s
      (Live arch.profile a img ver cfg vmE bias ret thunk (kR + itemsLen (callBackItems refund)) st refund) :=
  ((h.between hwf).debit hwf hroom (h.placed hwf) himg hrefund hcode).mono fun _ ⟨hB, hw⟩ =>
    Live.of_wrote hwf hroom himg h hB rfl (Nat.zero_le _) hw

/-- **`callSyscall`.** A continuing syscall ends in the joint state for the placement with the regions where
    the host put them; a halting one has returned to the C caller. -/
theorem callSyscall_live {H : HostCallContract ver arch.profile (oracleEnv a) sys}
    {kS refund : Nat} {s0 : State} {hash pc32 tramp refresh epi : UInt32} {bR bE : CodeBuf}
    (hwf : AbiWf a) (hroom : StackRoom a cfg) (himg : img.size ≤ a.codeLen)
    (hrefund : refund < 2 ^ 31) (hbias : bias < 2 ^ 31)
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hop : ir.getSlot st.vm.pc = .callSyscall hash) (hpc32 : st.vm.pc = pc32.toNat)
    (hkeeps : SyscallKeeps sys)
    (h : Live arch.profile a img ver cfg vmE bias ret thunk kS st (refund + 1) s0)
    (hsite : ItemsAt img off kS (sysSiteItems hash pc32 refund tramp))
    (htramp : TrampAt img off (off tramp) bias refresh epi)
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
    hkeeps hB (between_of_memInv hwf hI hb0 ha0).1 hI.mapped hI.serv hI.tramp hsite htramp hkR hrf hepi hemR hemE
  refine ⟨g1, g2.mono fun s g hd => ?_⟩
  unfold SyscallDone at hd
  cases hs : sys hash (syscallVm st) with
  | halt ec vm' => rw [hs] at hd; exact hd
  | cont vm' =>
    rw [hs] at hd
    obtain ⟨d1, HL', d2, d3, d4, d5, d6, d7, d8, -⟩ := hd
    exact ⟨d1, HL', d7, d3, d2.rel.1, ⟨d2.rip, d2.loaded⟩, HL',
      memInv_of_between (a := movedAbi a HL') d3 hroom himg d2 (layoutOf_moved a HL') d5 (d6 hI.serv) d8⟩

end Calls

/-! ## A halting slot returns to the C caller -/

section Halt

variable {arch : X64Arch} {a : X64Abi} {ver : Version} {cfg : AgaveConfig} {vmE : VmState} {bias : Nat}
  {ret : Nat → Addr → Prop} {thunk : CallKind → Addr → Prop} {ir : PackedIrProg} {plan : MachPlan}
  {sys : SyscallHandler} {H : HostCallContract ver arch.profile (oracleEnv a) sys} {st : PackedIrState}
  {ms : X64Arch.MachineState} {g : HostSide} {E : EmitState}

/-- **From a trap stub to the C caller.** The host stands at the stub of a halt at `pc` with `code`, in the registers and the memory of
    `st` and with `refund + 1` units outstanding. It returns with that code, pc and meter. -/
theorem trap_haltRel (h : DriverFits ir plan) (hwf : AbiWf a) (hroom : StackRoom a cfg)
    (himg : (compileX64 ir plan).code.size ≤ a.codeLen) (hE : TasksLe E (sExit ir (drvInp plan))) {id : UInt32} {refund pc : Nat}
    {code : ExitCode} {vm' : VmState} (hT : TrapOf E id pc.toUInt32 refund code) (hrf : refund < 2 ^ 31) (hec : code ≠ .syscallAbort)
    (hpc : pc ≤ ir.numSlots) (v1 : vm'.regs = st.vm.regs) (v2 : vm'.pc = pc) (v3 : vm'.cu = st.vm.cu - 1)
    (hb : X64Boundary ms.1 st (refund + 1))
    (hat : X64At arch.profile.feat (oracleEnv a).code.base (compileX64 ir plan).code (finalAt ir plan id.toNat) ms.1) {HL : HostLayout}
    (hI : MemInv ver cfg arch.profile.feat (oracleEnv a) HL (a.site vmE bias ret thunk) (entryTop a) st ms.1) :
    ∃ (mt : X64Arch.MachineState) (k : Nat), StepN arch.machine k ms mt ∧ HaltRel a code vm' mt.1 := by
  obtain ⟨s0, len, kind, rfl, hle⟩ := hT
  obtain ⟨hi, idx, lo, aux, T⟩ := trapAt_of_alloc h s0 pc.toUInt32 refund code len kind (by omega) (hle.trans hE)
  have hB := (between_of_memInv (n := refund + 1) hwf hI hb hat).2
  obtain ⟨p, hp1, hp2, x⟩ := hB.exitSite hwf hroom himg
  have h3 := (compiled_faultShared h).inside
  have h0 := (compiled_epilogue h).inside
  have hn : ir.numSlots < 2 ^ 32 := by have := fixedIds_lt h; unfold fixedIds at this; omega
  obtain ⟨j, t, ht, hhalt⟩ := of_execReach arch (faultStub_haltRel (idx := idx) (aux := aux) (vm := vm') hwf hB.codeR
    (exitSite_congr x v1 v3) (by omega) (by omega) hat.1 hrf T.sum hec
    (by rw [v2]; exact (toUInt32_toNat_of_lt (by omega)).symm) T.stub (compiled_faultShared_items h) T.desc
    (by rw [land_fixed h (by decide)]; exact h3) T.table (by rw [land_fixed h (by decide)]; exact h0)
    (epilogueAt_compiled h)) ms.2
  exact ⟨t, j, ht, hhalt⟩

/-- **From a halting slot of a compiled program to the C caller.** Whatever the slot was, a memory access
    that faults after a host callback included, the guest halts and the host returns to its caller with
    the caller's registers and stack pointer restored, and the guest's exit code, pc and meter
    (`HaltRel`). Nothing about the image is assumed beyond `DriverFits`. The guest may run a program `ir1` of the same length that has
    another operation in the slot. -/
theorem runHalt_haltRel (h : DriverFits ir plan) (hwf : AbiWf a) (hroom : StackRoom a cfg)
    (himg : (compileX64 ir plan).code.size ≤ a.codeLen) (hE : TasksLe E (sExit ir (drvInp plan))) {ir1 : PackedIrProg}
    (hh : RunHalt arch H cfg (a.site vmE bias ret thunk) (entryTop a) E (compileX64CodeBuf ir plan).1
      (compileX64CodeBuf ir plan).2 (mkFixedTargets ir.numSlots).pcTable ir1 st ms g) (hn : ir1.numSlots = ir.numSlots := by rfl) :
    ∃ (code : ExitCode) (vm' : VmState) (mt : X64Arch.MachineState) (k : Nat),
      stepPackedIr ir1 sys st = .halt code vm' ∧ StepN (arch.oracleMachine H) k (ms, g) (mt, g) ∧
      HaltRel a code vm' mt.1 := by
  obtain ⟨code, vm', refund, id, m1, k, hg, hrun, ⟨hT, hrf, hec⟩, hpc, ⟨v1, v2, v3⟩, hb, hat, HL, hI⟩ := hh
  obtain ⟨t, j, ht, hhalt⟩ := trap_haltRel h hwf hroom himg hE hT hrf hec (Nat.le_of_lt (hn ▸ hpc)) v1 v2 v3 hb hat hI
  exact ⟨code, vm', t, k + j, hg, hrun.trans (X64Arch.stepN_oracle_of_machine arch H g ht), hhalt⟩

/-- **A run of straight-line slots of a compiled program, from joint state to joint state.** Either the guest
    takes all `len` slots and the host is `Live` behind them, where a call, a return or the next run starts,
    or the guest halts at one of them, at a fault of a load or a store or at a division, and the host is back
    in the C caller. The code of the slots and of every helper and stub they use comes from the emitter. -/
theorem compiled_run {H : HostCallContract ir.version arch.profile (oracleEnv a) sys} (h : DriverFits ir plan)
    (hS : X64StoreFault.ServesFaults H) (hcfg : plan.cfg = ir.cfg) (hwfOp : OperandWf ir)
    (hg : ir.cfg.enableStackFrameGaps = false) (hwf : AbiWf a) (hroom : StackRoom a ir.cfg)
    (himg : (compileX64 ir plan).code.size ≤ a.codeLen) (hbias : bias = x64FrameBias ir plan.cfg)
    {N : Nat} (hN : N ≤ (sOocPure ir (drvInp plan)).targetOffs.size) (hE : TasksLe E (sExit ir (drvInp plan)))
    {fast w0 w1 : Bool} {F bmax cuB pc off pcEnd offEnd len n : Nat} (hbmax : bmax < 2 ^ 31)
    (lay : Straight fast F ir plan (compileX64CodeBuf ir plan).1 (compileX64CodeBuf ir plan).2
      (drvTargets ir (drvInp plan)) (fixedIds ir (drvInp plan)) N E bmax w0 w1 pc cuB off pcEnd offEnd len)
    (hsum : cuB + len + n = bmax) (hpc : st.vm.pc = pc) (hcold : st.coldMidBlock = false)
    (hfund : ((n + len : Nat) : Int) ≤ st.vm.cu.toInt) (hframe : fast = true → X64OpSimMem.FramePos F st)
    (hL : Live arch.profile a (compileX64 ir plan).code ir.version ir.cfg vmE bias ret thunk
      (x64RemapOff (compileX64CodeBuf ir plan).1 (compileX64CodeBuf ir plan).2 off) st (n + len) ms.1) :
    ∃ (j : Nat) (st' : PackedIrState) (mt : X64Arch.MachineState) (k : Nat),
      Arm64SliceSim.ContPath ir sys (fun q => RunOp fast F (ir.getSlot q)) j st st' ∧
      StepN (arch.oracleMachine H) k (ms, g) (mt, g) ∧
      ((j = len ∧ st'.vm.pc = pcEnd ∧ st'.coldMidBlock = false ∧ st'.vm.cu.toInt = st.vm.cu.toInt - len ∧
          (fast = true → X64OpSimMem.FramePos F st') ∧
          Live arch.profile a (compileX64 ir plan).code ir.version ir.cfg vmE bias ret thunk
            (x64RemapOff (compileX64CodeBuf ir plan).1 (compileX64CodeBuf ir plan).2 offEnd) st' n mt.1) ∨
        ∃ (code : ExitCode) (vm' : VmState), stepPackedIr ir sys st' = .halt code vm' ∧ HaltRel a code vm' mt.1) := by
  have I := X64CompiledHelpers.compiled_imageOk (env := oracleEnv a) h hS hcfg hg himg hN
  obtain ⟨hb, hat, HL, hI⟩ := hL
  obtain ⟨j, st', mt, k, p1, p2, p3⟩ := run_slots (g := g) (L := a.site vmE bias ret thunk) (top := entryTop a) I hwfOp
    hg rfl hbias.symm (by rw [show (a.site vmE bias ret thunk).bias = bias from rfl, hbias]; exact Nat.min_le_right _ _)
    hbmax lay n st ms hsum hpc hcold hfund hb hat ⟨⟨HL, hI⟩, hframe⟩
  rcases p3 with ⟨q1, q2, q3, q4, q5, q6, q7⟩ | ⟨_, hh⟩
  · exact ⟨j, st', mt, k, p1, p2, Or.inl ⟨q1, q2, q3, q4, q7.frame, q5, q6, q7.mem⟩⟩
  · obtain ⟨code, vm', m2, k2, r1, r2, r3⟩ := runHalt_haltRel h hwf hroom himg hE hh
    exact ⟨j, st', m2, k + k2, p1, p2.trans r2, Or.inr ⟨code, vm', r1, r3⟩⟩

end Halt

#trjitt_verify_axioms tbl_of_winTables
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
