import Trjitt.Backend.X64RefreshProofs

/-!
# Guest `exit` at call depth 0, to the C caller

In a program without internal calls `emitX64Op` lowers `exit` to a refund of the unspent block
debit, `mov ecx, pc`, `xor eax, eax` and a jump to the shared epilogue. From the block-boundary
relation at such a slot the emitted code reaches `EpilogueEntry` for exactly the guest's halt
state, and `epilogue_haltRel` takes it to `HaltRel`.
-/

set_option linter.unusedSimpArgs false

namespace Trjitt.Backend.X64Adequacy

open BitVec ZellicX86 ZellicX86.Decode Trjitt.Sbpf Trjitt.Ir
open Trjitt.Tactics Trjitt.Tactics.ZellicX86Sim Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Encoder Trjitt.Emit.X64Step Trjitt.Emit.X64Stepper
open Trjitt.Emit.MemAndCallSim
open Trjitt.Backend Trjitt.Backend.BitVecBridges Trjitt.Backend.X64IsaLemmas
open Trjitt.Backend.X64CodeBuf Trjitt.Backend.X64EmitOps Trjitt.Backend.X64Emit
open Trjitt.Backend.X64Proofs
open Trjitt.Backend.X64HostOracle (rd64 rd32 rd64_congr rd32_congr span_add_toNat)
open Trjitt.Backend.X64StoreFault
open Trjitt.Backend.X64Rel (cu_debit_step)
open Trjitt.Backend.Arm64SliceSim (stepPackedIr_hot)

/-! ## What the leaf `exit` arm emits -/

/-- The fixup-free part of the leaf `exit` lowering: refund, halt pc, exit code. -/
def exitLeafPure (b : CodeBuf) (refund : Int) (pc : Nat) : CodeBuf :=
  let b := if refund == 0 then b else emitAlu64ri32 b .add x64Cu (Int32.ofInt refund)
  let b := emitMov32ri b rcx pc.toUInt32
  emitAlu32rr b .xor rax rax

/-- Without internal calls, `emitX64Op` lowers `exit` to `exitLeafPure` and a jump to
    `epilogueTested`; the refund is the block debit left after this slot. -/
theorem emitX64Op_exit_leaf {ir : PackedIrProg} {plan : MachPlan} {tk : EmitTasks} {b : CodeBuf}
    {pc : Nat} {paid : Int} {cuB : Nat} {w0 w1 slow : Bool} {redirect : Option (UInt32 × Bool)}
    (hleaf : plan.hasInternalCalls = false) :
    emitX64Op ir plan ⟨tk, b⟩ pc .exit paid cuB w0 w1 slow redirect =
      ⟨tk, emitJmpFixup (exitLeafPure b (paid - (cuB + 1)) pc)
        tk.targets.epilogueTested⟩ := by
  show (if (!plan.hasInternalCalls) = true then _ else _) = _
  rw [hleaf]
  rfl

def exitRefundInsns (refund : Int) : List (List Byte) :=
  if refund == 0 then [] else [alu64ri32 .add x64Cu (Int32.ofInt refund)]

def exitTailInsns (pc32 : UInt32) : List (List Byte) :=
  [Trjitt.Emit.X64Encoder.mov32ri rcx pc32, alu32rr .xor rax rax]

theorem exitLeafPure_bytes (b : CodeBuf) (refund : Int) (pc : Nat) :
    (exitLeafPure b refund pc).bytes = CodeBuf.pushBytes b.bytes
      ((exitRefundInsns refund ++ exitTailInsns pc.toUInt32).flatten.map byteToU8) := by
  unfold exitLeafPure exitRefundInsns exitTailInsns
  by_cases h : refund = 0
  · subst h
    simp only [emitMov32ri_bytes, emitAlu32rr_bytes, beq_self_eq_true, ↓reduceIte,
      List.nil_append, List.flatten_cons, List.flatten_nil, List.append_nil, List.map_append,
      CodeBuf.pushBytes_append]
  · have hb : (refund == 0) = false := by simpa using h
    simp only [emitMov32ri_bytes, emitAlu32rr_bytes, emitAlu64ri32_bytes, hb,
      Bool.false_eq_true, ↓reduceIte, List.cons_append, List.nil_append, List.flatten_cons,
      List.flatten_nil, List.append_nil, List.map_append, CodeBuf.pushBytes_append]

/-! ## The guest step -/

/-- `exit` with an empty call stack halts with `.ok` and the state after the unit charge. -/
theorem guest_exit_top {ir : PackedIrProg} {sys : SyscallHandler} {st : PackedIrState}
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hop : ir.getSlot st.vm.pc = .exit) (hfr : st.vm.frames.size = 0) :
    stepPackedIr ir sys st = .halt .ok { st.vm with cu := st.vm.cu - 1 } := by
  rw [stepPackedIr_hot hcu hpc hcold hop]
  simp [stepOpView, hfr]

/-! ## Host steps -/

theorem sext_ofInt (n : Int) (h : n.natAbs < 2 ^ 31) :
    (Int32.ofInt n).toBitVec.signExtend 64 = BitVec.ofInt 64 n := by
  have h32 : (Int32.ofInt n).toBitVec.toInt = n := by
    change (BitVec.ofInt 32 n).toInt = _
    rw [BitVec.toInt_ofInt]
    exact Int.bmod_eq_of_le (by omega) (by omega)
  rw [← BitVec.ofInt_toInt (x := (Int32.ofInt n).toBitVec.signExtend 64),
      BitVec.toInt_signExtend_of_le (by omega), h32]

theorem sext_ofInt_nat (n : Nat) (h : n < 2 ^ 31) :
    (Int32.ofInt (n : Int)).toBitVec.signExtend 64 = BitVec.ofNat 64 n :=
  (sext_ofInt n (by omega)).trans (BitVec.ofInt_natCast 64 n)

theorem zext_pc32 (pc : Nat) (h : pc < 2 ^ 32) :
    pc.toUInt32.toBitVec.setWidth 64 = BitVec.ofNat 64 pc := by
  show (BitVec.ofNat 32 pc).setWidth 64 = BitVec.ofNat 64 pc
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

section Tail

variable {prof : Profile} {a : X64Abi} {img : ByteArray} {X : Act} {s : State}
  {k : Nat} {g : Gprs} {mem : ZellicX86.Memory} {vec : VecRegs} {cf zf : Bool}

/-- `mov ecx, pc; xor eax, eax; jmp rel32`. -/
theorem exit_tail_run (hwf : AbiWf a) (hX : ActIn prof a img X) (pc32 : UInt32) (rel : Int32)
    (offE : Nat)
    (hsl : SlicesAt img k (exitTailInsns pc32))
    (hj : CodeBuf.SliceAt img (k + (exitTailInsns pc32).flatten.length)
      ((jmpRel32 rel).map byteToU8))
    (hrel : a.codeBase.add (k + (exitTailInsns pc32).flatten.length + 5) +
      rel.toBitVec.signExtend 64 = a.codeBase.add offE)
    (hoffE : offE < a.codeLen)
    (h : Trk X s ⟨a.codeBase.add k, g, mem, vec, cf, zf⟩) :
    ExecSteps prof 3 s (fun s' => ∃ cf' zf', Trk X s'
      ⟨a.codeBase.add offE, (g.set rcx (pc32.toBitVec.setWidth 64)).set rax 0#64, mem, vec,
        cf', zf'⟩) := by
  obtain ⟨c1, c2, -⟩ := hsl
  refine ExecSteps.step (h.reg (KX.mov32ri h.is rcx pc32 _ (h.code (hX.code hwf c1)) rfl))
    fun s1 h1 => ?_
  have st2 := K.xor32rr h1.is rax rax _ (h1.code (hX.code hwf c2)) rfl
  have hx0 : ∀ v : BitVec 64, ((v.setWidth 32 ^^^ v.setWidth 32).setWidth 64) = 0#64 := by
    intro v; simp
  rw [hx0] at st2
  refine ExecSteps.step (h1.reg st2) fun s2 h2 => ?_
  have h2' := h2.cast (y := a.codeBase.add (k + (exitTailInsns pc32).flatten.length))
    (by rw [← endOff_eq]; rfl)
  exact (h2'.reg (K.jmp32 h2'.is rel _ offE (h2'.code (hX.code hwf hj)) hrel
    (HostSpan.canonicalLa48_implies_x86_canonical hwf.codeCanon prof.feat.la57 hoffE) rfl)).mono
    fun s3 h3 => ⟨_, _, h3⟩

end Tail

/-- What the leaf `exit` lowering needs at its first instruction for final guest state `vm`:
    `EpilogueEntry` without the exit code and halt pc, and with `refund` units of the block
    debit still to be returned to the meter. -/
structure ExitSite (prof : Profile) (a : X64Abi) (img : ByteArray) (vm : VmState)
    (refund : Int) (spOff : Nat) (s : State) : Prop where
  env       : HostEnv prof a img s
  regs      : ∀ i : Fin 10, s.cpu.gpr.get (hostReg i) = (vm.getReg i.val.toUInt8).toBitVec
  cu        : s.cpu.gpr.get r15 = vm.cu.toBitVec - BitVec.ofInt 64 refund
  sp        : s.cpu.gpr.get rsp = a.stackBase.add spOff
  spFits    : spOff + 56 ≤ a.stackDepth + 8
  slotCtx   : load64 s.proc.mm.mem (a.stackBase.add (spOff + 8)) = a.ctx
  slotR10   : load64 s.proc.mm.mem (a.stackBase.add (spOff + 32)) = (vm.getReg 10).toBitVec
  slotEntry : load64 s.proc.mm.mem (a.stackBase.add (spOff + 48)) = a.frameBase
  saved     : SavedFrame a s.proc.mm.mem

/-- **Leaf `exit`, host side.** The refund, `mov ecx, pc`, `xor eax, eax` and the jump (resolved
    to `rel`) reach the first instruction of the epilogue at image offset `offE` in
    `EpilogueEntry` for exit code `.ok`, in three steps, or four when there is a refund. -/
theorem exitLeaf_epilogueEntry (prof : Profile) (a : X64Abi) (img : ByteArray) (b : CodeBuf)
    (refund : Int) (pc off offE spOff : Nat) (rel : Int32) (vm : VmState) (s : State)
    (hwf : AbiWf a) (hrefund : refund.natAbs < 2 ^ 31) (hpc : pc < 2 ^ 32) (hvpc : vm.pc = pc)
    (hem : EmittedAt b (exitLeafPure b refund pc) img off)
    (hj : CodeBuf.SliceAt img
      (off + (exitRefundInsns refund ++ exitTailInsns pc.toUInt32).flatten.length)
      ((jmpRel32 rel).map byteToU8))
    (hrel : a.codeBase.add
      (off + (exitRefundInsns refund ++ exitTailInsns pc.toUInt32).flatten.length + 5) +
      rel.toBitVec.signExtend 64 = a.codeBase.add offE)
    (hoffE : offE < a.codeLen)
    (hrip : s.cpu.rip = a.codeBase.add off)
    (hpre : ExitSite prof a img vm refund spOff s) :
    ExecSteps prof (if refund = 0 then 3 else 4) s (fun s' =>
      EpilogueEntry prof a img .ok vm spOff s' ∧ s'.cpu.rip = a.codeBase.add offE) := by
  have hsl := slicesAt_of_flatten img _ off (hem.to_sliceAt (exitLeafPure_bytes b refund pc)).1
  obtain ⟨hs1, hs2⟩ := slicesAt_append _ _ _ _ hsl
  have hX : ActIn prof a img ⟨s, fun _ => False, a.stackSpan⟩ :=
    ⟨hpre.env, fun _ hx => hx.elim⟩
  have h0 := Trk.start (W := fun _ => False) (stack := a.stackSpan) hpre.env.tf hpre.env.ac
    hpre.env.shstk hpre.env.noAlias hrip
  have fin : ∀ (s1 : State) (g1 : Gprs) (cf1 zf1 : Bool),
      (∀ r, r ≠ r15 → g1.get r = s.cpu.gpr.get r) → g1.get r15 = vm.cu.toBitVec →
      Trk ⟨s, fun _ => False, a.stackSpan⟩ s1
        ⟨a.codeBase.add (off + (exitRefundInsns refund).flatten.length), g1, s.proc.mm.mem,
          s.cpu.vec, cf1, zf1⟩ →
      ExecSteps prof 3 s1 (fun s' =>
        EpilogueEntry prof a img .ok vm spOff s' ∧ s'.cpu.rip = a.codeBase.add offE) := by
    intro s1 g1 cf1 zf1 hk1 hcu1 h1
    have hlen : off + (exitRefundInsns refund ++ exitTailInsns pc.toUInt32).flatten.length =
        off + (exitRefundInsns refund).flatten.length +
          (exitTailInsns pc.toUInt32).flatten.length := by
      rw [List.flatten_append, List.length_append, Nat.add_assoc]
    rw [hlen] at hj hrel
    refine (exit_tail_run hwf hX pc.toUInt32 rel offE hs2 hj hrel hoffE h1).mono ?_
    rintro s3 ⟨cf3, zf3, h3⟩
    have hg : s3.cpu.gpr =
        (g1.set rcx (pc.toUInt32.toBitVec.setWidth 64)).set rax 0#64 := h3.is.gpr
    have hm : s3.proc.mm.mem = s.proc.mm.mem := h3.is.mem
    have keep : ∀ r, r ≠ rax → r ≠ rcx → r ≠ r15 → s3.cpu.gpr.get r = s.cpu.gpr.get r := by
      intro r h1 h2 h3'
      rw [hg, gprs_get_set_ne _ (Ne.symm h1), gprs_get_set_ne _ (Ne.symm h2)]
      exact hk1 r h3'
    refine ⟨{
      env := h3.env hwf hX
      regs := fun i => (keep _ (hostReg_ne_rax i) (hostReg_ne_rcx i) (hostReg_ne_r15 i)).trans
        (hpre.regs i)
      cu := by
        rw [hg, gprs_get_set_ne _ (by decide), gprs_get_set_ne _ (by decide)]
        exact hcu1
      exit := by
        rw [hg, gprs_get_set_self]
        exact ⟨fun _ => rfl, fun h => by cases h⟩
      haltPc := by
        rw [hg, gprs_get_set_ne _ (by decide), gprs_get_set_self, zext_pc32 pc hpc, hvpc]
      sp := (keep rsp (by decide) (by decide) (by decide)).trans hpre.sp
      spFits := hpre.spFits
      slotCtx := by rw [hm]; exact hpre.slotCtx
      slotR10 := by rw [hm]; exact hpre.slotR10
      slotEntry := by rw [hm]; exact hpre.slotEntry
      saved := by rw [hm]; exact hpre.saved }, h3.is.rip⟩
  by_cases hz : refund = 0
  · rw [ite_eq_left hz]
    subst hz
    exact fin s _ _ _ (fun _ _ => rfl) (by rw [hpre.cu]; simp) (h0.cast (by rfl))
  · rw [ite_eq_right hz]
    have hb : (refund == 0) = false := by simpa using hz
    have hins : exitRefundInsns refund = [alu64ri32 .add x64Cu (Int32.ofInt refund)] := by
      unfold exitRefundInsns; rw [hb]; rfl
    rw [hins] at hs1
    obtain ⟨c1, -⟩ := hs1
    have st1 := K.add64ri h0.is r15 (Int32.ofInt refund) _ (h0.code (hX.code hwf c1)) rfl
    refine ExecSteps.step (h0.reg st1) fun s1 h1 => ?_
    refine fin s1 _ _ _ (fun r hr => gprs_get_set_ne _ (Ne.symm hr) _) ?_
      (h1.cast (by rw [hins, ← endOff_eq]; rfl))
    rw [gprs_get_set_self, hpre.cu, sext_ofInt refund hrefund]
    simp [BitVec.sub_add_cancel]

#trjitt_verify_axioms emitX64Op_exit_leaf
#trjitt_verify_axioms exitLeafPure_bytes
#trjitt_verify_axioms guest_exit_top
#trjitt_verify_axioms exit_tail_run
#trjitt_verify_axioms exitLeaf_epilogueEntry

/-! ## From the block-boundary relation to the C caller -/

/-- At call depth 0 the block-boundary relation with `refund + 1` units of the debit
    outstanding, the process facts, the loaded image and the saved registers above the entry
    frame give `ExitSite` for the guest state after the unit charge. `X64Rel` does not keep the
    saved registers, so they are a separate hypothesis. -/
theorem exitSite_of_rel (prof : Profile) (a : X64Abi) (img : ByteArray) (vmE : VmState)
    (bias : Nat) (ret : Nat → Addr → Prop) (thunk : X64Rel.CallKind → Addr → Prop)
    (st : PackedIrState) (refund : Int) (s : State)
    (hwf : AbiWf a) (himg : img.size ≤ a.codeLen)
    (hrel : X64Rel.X64Rel prof.feat (a.site vmE bias ret thunk) s st (refund + 1))
    (hproc : X64Rel.X64ProcInv s)
    (hload : CodeBuf.LoadedX64 prof.feat s a.codeBase img)
    (hsaved : SavedFrame a s.proc.mm.mem)
    (hfr : st.vm.frames.size = 0) :
    ExitSite prof a img { st.vm with cu := st.vm.cu - 1 } refund (a.stackDepth - 264) s := by
  have hD := hwf.stackRoom
  have hinv : X64Rel.X64HostInv prof.feat (a.site vmE bias ret thunk) st.vm.mem st.vm.frames
      (st.vm.getReg 10) s := hrel.2
  have hslot : ∀ o, a.frameBase.add o = a.stackBase.add (a.stackDepth - 264 + o) :=
    fun o => addr_add_add _ _ _
  have hsp : s.cpu.gpr.get rsp = a.frameBase := hinv.frames.nil_sp hfr
  have hh := hinv.header
  rw [hsp] at hh
  exact {
    env := {
      imgFits := himg
      loaded := hload
      noAlias := hproc.noAlias
      ctxR := hinv.perms.ctxR
      ctxW := hinv.perms.ctxW
      stackR := hinv.perms.stackR
      stackW := hinv.perms.stackW
      tf := hrel.1.1.1
      ac := hproc.ac
      shstk := hproc.shstk }
    regs := fun i => hrel.1.1.2.2 i
    cu := hrel.1.2.trans (cu_debit_step st.vm.cu refund)
    sp := hsp
    spFits := by omega
    slotCtx := by rw [← hslot 8]; exact hh.ctx
    slotR10 := by rw [← hslot 32]; exact hh.r10
    slotEntry := by rw [← hslot 48]; exact hh.entry
    saved := hsaved }

/-- **Guest `exit` at call depth 0, leaf programs: the whole way out.** At an `exit` slot with
    an empty call stack the guest halts with `.ok` and the state after the unit charge, and the
    code `emitX64Op` emits for the slot (`emitX64Op_exit_leaf`), followed by the shared
    epilogue, returns to the C caller in `HaltRel` for exactly that state: for every program,
    placement, guest state and position in the image. `hj`/`hjrel` say the slot's jump was
    resolved to the epilogue at `offE`. -/
theorem exit_leaf_haltRel (prof : Profile) (a : X64Abi) (img : ByteArray) (b bE : CodeBuf)
    (ir : PackedIrProg) (sys : SyscallHandler) (st : PackedIrState) (vmE : VmState)
    (bias : Nat) (ret : Nat → Addr → Prop) (thunk : X64Rel.CallKind → Addr → Prop)
    (refund : Int) (off offE : Nat) (rel : Int32) (s : State)
    (hwf : AbiWf a) (himg : img.size ≤ a.codeLen)
    (hrefund : refund.natAbs < 2 ^ 31) (hpc32 : st.vm.pc < 2 ^ 32)
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hop : ir.getSlot st.vm.pc = .exit) (hfr : st.vm.frames.size = 0)
    (hem : EmittedAt b (exitLeafPure b refund st.vm.pc) img off)
    (hj : CodeBuf.SliceAt img
      (off + (exitRefundInsns refund ++ exitTailInsns st.vm.pc.toUInt32).flatten.length)
      ((jmpRel32 rel).map byteToU8))
    (hjrel : a.codeBase.add
      (off + (exitRefundInsns refund ++ exitTailInsns st.vm.pc.toUInt32).flatten.length + 5) +
      rel.toBitVec.signExtend 64 = a.codeBase.add offE)
    (hemE : EmittedAt bE (emitX64EpilogueCommon bE) img offE)
    (hrel : X64Rel.X64Rel prof.feat (a.site vmE bias ret thunk) s st (refund + 1))
    (hproc : X64Rel.X64ProcInv s)
    (hat : s.cpu.rip = a.codeBase.add off ∧ CodeBuf.LoadedX64 prof.feat s a.codeBase img)
    (hsaved : SavedFrame a s.proc.mm.mem) :
    stepPackedIr ir sys st = .halt .ok { st.vm with cu := st.vm.cu - 1 } ∧
    ExecSteps prof ((if refund = 0 then 3 else 4) + 25) s
      (HaltRel a .ok { st.vm with cu := st.vm.cu - 1 }) := by
  have hoffE : offE < a.codeLen := by
    have h1 := (hemE.to_sliceAt (emitX64EpilogueCommon_bytes bE)).1.1
    rw [List.length_map] at h1
    have h2 : 0 < epilogueInsns.flatten.length := by decide
    omega
  refine ⟨guest_exit_top hcu hpc hcold hop hfr, ?_⟩
  refine ExecSteps.trans (exitLeaf_epilogueEntry prof a img b refund st.vm.pc off offE
    (a.stackDepth - 264) rel { st.vm with cu := st.vm.cu - 1 } s hwf hrefund hpc32 rfl hem hj
    hjrel hoffE hat.1
    (exitSite_of_rel prof a img vmE bias ret thunk st refund s hwf himg hrel hproc hat.2 hsaved
      hfr)) ?_
  rintro s1 ⟨he, hr⟩
  exact epilogue_haltRel prof a img bE offE .ok _ _ s1 hwf hemE hr he

/-- `exit_leaf_haltRel` in the `HostMachine` of `X64Arch`: a positive number of host steps. -/
theorem exit_leaf_stepN (arch : X64Arch) (a : X64Abi) (img : ByteArray) (b bE : CodeBuf)
    (ir : PackedIrProg) (sys : SyscallHandler) (st : PackedIrState) (vmE : VmState)
    (bias : Nat) (ret : Nat → Addr → Prop) (thunk : X64Rel.CallKind → Addr → Prop)
    (refund : Int) (off offE : Nat) (rel : Int32) (s : State)
    (pos : Nat)
    (hwf : AbiWf a) (himg : img.size ≤ a.codeLen)
    (hrefund : refund.natAbs < 2 ^ 31) (hpc32 : st.vm.pc < 2 ^ 32)
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hop : ir.getSlot st.vm.pc = .exit) (hfr : st.vm.frames.size = 0)
    (hem : EmittedAt b (exitLeafPure b refund st.vm.pc) img off)
    (hj : CodeBuf.SliceAt img
      (off + (exitRefundInsns refund ++ exitTailInsns st.vm.pc.toUInt32).flatten.length)
      ((jmpRel32 rel).map byteToU8))
    (hjrel : a.codeBase.add
      (off + (exitRefundInsns refund ++ exitTailInsns st.vm.pc.toUInt32).flatten.length + 5) +
      rel.toBitVec.signExtend 64 = a.codeBase.add offE)
    (hemE : EmittedAt bE (emitX64EpilogueCommon bE) img offE)
    (hrel : X64Rel.X64Rel arch.profile.feat (a.site vmE bias ret thunk) s st (refund + 1))
    (hproc : X64Rel.X64ProcInv s)
    (hat : s.cpu.rip = a.codeBase.add off ∧
      CodeBuf.LoadedX64 arch.profile.feat s a.codeBase img)
    (hsaved : SavedFrame a s.proc.mm.mem) :
    stepPackedIr ir sys st = .halt .ok { st.vm with cu := st.vm.cu - 1 } ∧
    ∃ t, StepN arch.machine ((if refund = 0 then 3 else 4) + 24 + 1) (s, pos) t ∧
      HaltRel a .ok { st.vm with cu := st.vm.cu - 1 } t.1 := by
  obtain ⟨hg, hx⟩ := exit_leaf_haltRel arch.profile a img b bE ir sys st vmE bias ret thunk
    refund off offE rel s hwf himg hrefund hpc32 hcu hpc hcold hop hfr hem hj hjrel hemE hrel
    hproc hat hsaved
  exact ⟨hg, arch.of_execSteps hx pos⟩

#trjitt_verify_axioms exitSite_of_rel
#trjitt_verify_axioms exit_leaf_haltRel
#trjitt_verify_axioms exit_leaf_stepN

end Trjitt.Backend.X64Adequacy
