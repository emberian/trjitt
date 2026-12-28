import Trjitt.Backend.X64MemBetween
import Trjitt.Backend.X64BlockFunded
import Trjitt.Backend.X64WinProbeLayout
import Trjitt.Backend.X64FrameSafe
import Trjitt.Ir.TargetIrWf

/-!
# From the C caller to the first block

`AbiCall` is what a C caller owes a compiled program: the SysV entry state on its guest state, the guest
memory in the placement, spare memory for store faults, and a callable syscall trampoline. From there the
prologue ends in `Live` at the entry block (`compiled_entry_live`), the state every slot, call and syscall
starts from.

`framePos_of_live`: at every state the guest reaches from a covered stack, the current frame lies in the
stack. Calls, returns and syscalls need no extra argument, since the fact is about the guest alone.
-/

set_option linter.unusedSimpArgs false

namespace Trjitt.Backend.X64EntryLive
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

open ZellicX86
open Trjitt.Sbpf Trjitt.Ir
open Trjitt.Tactics Trjitt.Tactics.ZellicX86Sim Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Encoder Trjitt.Emit.X64Stepper Trjitt.Emit.MemAndCallSim
open Trjitt.Backend Trjitt.Backend.X64IsaLemmas Trjitt.Backend.X64CodeBuf
open Trjitt.Backend.X64EmitOps Trjitt.Backend.X64Emit Trjitt.Backend.X64Proofs
open Trjitt.Backend.TargetCfgSim Trjitt.Backend.CodeSep Trjitt.Backend.X64SliceSim
open Trjitt.Backend.X64BranchSites Trjitt.Backend.X64LayoutProofs Trjitt.Backend.X64DriverWalk
open Trjitt.Backend.X64HostOracle (HostLayout GuestMapped TrampOk EnvOk mappedBytes_not_scratch)
open Trjitt.Backend.X64Adequacy Trjitt.Backend.X64Rel Trjitt.Backend.X64CallKit
open Trjitt.Backend.X64OpSimMem (MemInv FramePos)
open Trjitt.Backend.X64OpSimSlow Trjitt.Backend.X64OpSimCall Trjitt.Backend.X64RunSlots
open Trjitt.Backend.X64DriverTotal Trjitt.Backend.X64ColdOoc Trjitt.Backend.X64MemBetween

/-! ## What the caller owes -/

/-- **The C call of an image on guest state `vm`.** -/
structure AbiCall (prof : Profile) (a : X64Abi) (img : ByteArray) (ver : Version) (cfg : AgaveConfig)
    (vm : VmState) (s : State) (policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop := by table_policy) : Prop where
  wf     : AbiWf a
  room   : StackRoom a cfg
  pre    : AbiEntryPre prof a img 0 vm s
  df     : s.cpu.rflags.df = false
  codeR  : X86SpanPerm prof.feat s a.codeSpan .read
  placed : Placed a (.ofMem vm.mem)
  memory : ∃ HL, LayoutOf a HL ∧ GuestMapped ver prof.feat (oracleEnv a) HL vm.mem s ∧
    HL.Servable prof.feat (oracleEnv a) vm.mem s
  tramp  : TrampOk prof.feat (oracleEnv a) s.proc.mm.mem

/-- The regions as the prologue theorem reads them. -/
theorem entryRegions_of_mapped {prof : Profile} {a : X64Abi} {ver : Version} {vm : VmState} {s : State} {HL : HostLayout}
    (hL : LayoutOf a HL) (h : GuestMapped ver prof.feat (oracleEnv a) HL vm.mem s) : EntryRegions prof a vm s := by
  obtain ⟨l1, l2, l3, l4⟩ := hL
  have hp : ∀ rid, HL.flatPtr rid = (a.arena vm.mem).regionPtr rid := by intro rid; cases rid <;> assumption
  have hsp : ∀ rid, (a.arena vm.mem).regionSpan rid = ⟨HL.flatPtr rid, (getRegion vm.mem rid).data.size⟩ := by
    intro rid; rw [hp]; cases rid <;> rfl
  refine ⟨fun rid => ?_, fun rid hw => ?_, ?_⟩
  · rw [hsp]; exact h.owned_read _ (.flat rid)
  · rw [hsp]
    refine h.flat_write rid ?_
    cases rid with
    | rodata => exact absurd hw (by simp [NativeArena.regionWritable])
    | stack => exact hw
    | heap => exact hw
    | input => exact hw
  · have hs : ∀ rid, X86RegionBytesSynced ((a.arena vm.mem).regionPtr rid) (getRegion vm.mem rid) s.proc.mm.mem :=
      fun rid => by rw [← hp]; exact h.flat_sync rid
    exact ⟨rfl, h.rodata_ro, hs .rodata, rfl, rfl, hs .stack, rfl, rfl, hs .heap, rfl, rfl, hs .input⟩

/-! ## The prologue in the image -/

section Compiled

variable {ir : PackedIrProg} {plan : MachPlan}

/-- The empty buffer the driver starts from. -/
def emptyCb (ir : PackedIrProg) (inp : X64Stream.Input) : CodeBuf :=
  CodeBuf.emptyWithCapacity
    (byteCap := ir.numSlots * 20 + inp.headers.size * 48 +
      (if inp.info.hasCallReg then ir.numSlots * 4 else 0) + 6144)
    (fixupCap := inp.headers.size * (if inp.info.hasCallReg then 7 else 6) + 128)

/-- Block 0 is the entry block and no direct callee, so the image's prologue falls into it. -/
def fallsIn (ir : PackedIrProg) (inp : X64Stream.Input) : Bool :=
  if inp.headers.size > 0 then inp.headers[0]!.startPc == inp.info.entryPc && (proIdAt ir inp 0).isNone else false

theorem hotStart_cb (ir : PackedIrProg) (inp : X64Stream.Input) : (hotStart ir inp).cb =
    emitX64Entry ir (drvTargets ir inp) (resolveJumpTarget (drvTargets ir inp) inp.info.entryPc.toNat) (fallsIn ir inp)
      (emptyCb ir inp) := rfl

/-- Where the prologue hands over: behind itself, or at the entry block's label. -/
def entryAt (ir : PackedIrProg) (plan : MachPlan) : Nat :=
  if fallsIn ir (drvInp plan) then
    x64RemapOff (compileX64CodeBuf ir plan).1 (compileX64CodeBuf ir plan).2 (hotStart ir (drvInp plan)).cb.bytes.size
  else finalAt ir plan (jumpId ir plan.entryPc.toNat)

theorem prologueTail_fixups (b : CodeBuf) (bias : Nat) : (prologueTail b bias).fixups = b.fixups := by
  have f1 : ∀ (b : CodeBuf) d s k, (emitMov64rm b d s k).fixups = b.fixups := by
    intro b _ _ _; rcases b with ⟨_, _, _⟩; rfl
  have f2 : ∀ (b : CodeBuf) d k s, (emitMov64mr b d k s).fixups = b.fixups := by
    intro b _ _ _; rcases b with ⟨_, _, _⟩; rfl
  have f3 : ∀ (b : CodeBuf) d i, (emitMov64ri b d i).fixups = b.fixups := by
    intro b _ _; rcases b with ⟨_, _, _⟩; rfl
  have f5 : ∀ (b : CodeBuf) d s, (emitAlu64rr b .add d s).fixups = b.fixups := by
    intro b _ _; rcases b with ⟨_, _, _⟩; rfl
  have f4 : ∀ b : CodeBuf, (emitX64PinFrame b rcx bias).fixups = b.fixups := by
    intro b; unfold emitX64PinFrame; rcases b with ⟨_, _, _⟩; split <;> rfl
  unfold prologueTail
  simp only [f1, f2, f3, f4, f5]

/-- The code buffer behind the last load of the prologue. -/
def headCb (ir : PackedIrProg) (inp : X64Stream.Input) : CodeBuf :=
  prologueTail (emitCallFixup (prologueHead (emptyCb ir inp)) (ir.numSlots + 18).toUInt32) (x64FrameBias ir inp.info.cfg)

/-- The prologue is `headCb`, and a jump to the entry block unless that follows. -/
theorem prologue_headCb (ir : PackedIrProg) (inp : X64Stream.Input) (e : UInt32) (f : Bool) :
    emitX64Prologue (emptyCb ir inp) e (drvTargets ir inp).refreshWinTables f (drvTargets ir inp).frameBias =
      if f then headCb ir inp else emitJmpRelaxFixup (headCb ir inp) e := rfl

/-- Image offset behind the last load of the prologue. -/
abbrev headEnd (ir : PackedIrProg) (plan : MachPlan) : Nat :=
  0 + 46 + (prologueTailInsns (x64FrameBias ir plan.cfg)).flatten.length

/-- **The prologue in the image**: its head at 0, the call of the table refresh at 41, its tail at 46. -/
theorem compiled_head (h : DriverFits ir plan) :
    EmittedAt (emptyCb ir (drvInp plan)) (prologueHead (emptyCb ir (drvInp plan))) (compileX64 ir plan).code 0 ∧
    CodeBuf.SliceAt (compileX64 ir plan).code 41 ((callRel32 (rel32Disp 46 (finalAt ir plan (ir.numSlots + 18)))).map byteToU8) ∧
    EmittedAt (emitCallFixup (prologueHead (emptyCb ir (drvInp plan))) (ir.numSlots + 18).toUInt32)
      (prologueTail (emitCallFixup (prologueHead (emptyCb ir (drvInp plan))) (ir.numSlots + 18).toUInt32)
        (x64FrameBias ir plan.cfg)) (compileX64 ir plan).code 46 ∧
    CodeBufFixupsWf (headCb ir (drvInp plan)) ∧ Grew (headCb ir (drvInp plan)) (hotStart ir (drvInp plan)).cb ∧
    x64RemapOff (compileX64CodeBuf ir plan).1 (compileX64CodeBuf ir plan).2 (headCb ir (drvInp plan)).bytes.size =
      headEnd ir plan := by
  have hcb := hotStart_cb ir (drvInp plan)
  have hb0 : (emptyCb ir (drvInp plan)).bytes.size = 0 := rfl
  have hw0 : CodeBufFixupsWf (emptyCb ir (drvInp plan)) := CodeBufFixupsWf.emptyWithCapacity _ _ _
  have wf := wf_compiled h
  have gE : Grew (hotStart ir (drvInp plan)).cb (sEnd ir (drvInp plan)).cb :=
    (frontW ir (drvInp plan)).cb.trans (grew_fault h)
  have hsE := h.small.2
  have h18 := fixedId_lt h (show 18 ≤ 20 by decide)
  have g4 : Grew (headCb ir (drvInp plan)) (hotStart ir (drvInp plan)).cb := by
    rw [hcb]
    unfold emitX64Entry emitX64EmptyEntry
    rw [prologue_headCb, prologue_headCb]
    generalize headCb ir (drvInp plan) = b
    dsimp only
    split
    · simp only [↓reduceIte]; infer_instance
    · split <;> infer_instance
  -- the pieces
  unfold headCb at g4 ⊢
  change Grew (prologueTail _ (x64FrameBias ir plan.cfg)) _ at g4
  change _ ∧ _ ∧ _ ∧ CodeBufFixupsWf (prologueTail _ (x64FrameBias ir plan.cfg)) ∧ Grew (prologueTail _ (x64FrameBias ir plan.cfg)) _ ∧
    x64RemapOff _ _ (prologueTail _ (x64FrameBias ir plan.cfg)).bytes.size = _
  generalize hb1 : prologueHead (emptyCb ir (drvInp plan)) = b1 at g4 ⊢
  generalize hb2 : emitCallFixup b1 (ir.numSlots + 18).toUInt32 = b2 at g4 ⊢
  generalize hb3 : prologueTail b2 (x64FrameBias ir plan.cfg) = b3 at g4 ⊢
  have g1 : Grew (emptyCb ir (drvInp plan)) b1 := by rw [← hb1]; unfold prologueHead; dsimp only; infer_instance
  have g2 : Grew b1 b2 := by rw [← hb2]; infer_instance
  have g3 : Grew b2 b3 := by rw [← hb3]; unfold prologueTail; dsimp only; infer_instance
  have l4 := (g4.trans gE).le
  have l3 := g3.le; have l2 := g2.le
  have w1 := (g1.ext (by omega) hw0).2
  have w2 := (g2.ext (by omega) w1).2
  have w3 := (g3.ext (by omega) w2).2
  have x3 := ext_compiled h w3 (g4.trans gE)
  have x2 := ext_compiled h w2 (g3.trans (g4.trans gE))
  have x1 := ext_compiled h w1 (g2.trans (g3.trans (g4.trans gE)))
  have s1 : b1.bytes.size = 41 := by rw [← hb1, prologueHead_size, hb0]
  have r0 : x64RemapOff (compileX64CodeBuf ir plan).1 (compileX64CodeBuf ir plan).2 0 = 0 :=
    Nat.le_zero.mp (x64RemapOff_le_self _ _ _)
  obtain ⟨em1, o1⟩ := emittedAt_final (compileX64CodeBuf ir plan).2 (mkFixedTargets ir.numSlots).pcTable hw0
    (by rw [← hb1]; rfl) (by omega) x1 wf
  rw [hb0, r0] at em1 o1
  have e2 : X64OpSimCall.Emits b1 b2 [.rel [0xE8#8] (ir.numSlots + 18).toUInt32] := by
    rw [← hb2]; exact X64OpSimCall.Emits.via rfl
  obtain ⟨i2, o2⟩ := X64WinProbeLayout.seg (offs := (compileX64CodeBuf ir plan).2)
    (ptid := (mkFixedTargets ir.numSlots).pcTable) e2 w1 wf x2 (fun opc t ht => by
      simp only [List.mem_singleton, Item.rel.injEq] at ht
      obtain ⟨-, rfl⟩ := ht
      exact ⟨h18.2, (compiled_valid h _ h18.2).1⟩)
  have o2' : x64RemapOff (compileX64CodeBuf ir plan).1 (compileX64CodeBuf ir plan).2 b2.bytes.size = 46 := by
    have h5 : itemsLen [.rel [0xE8#8] (ir.numSlots + 18).toUInt32] = 5 := by simp [itemsLen, Item.len]
    omega
  obtain ⟨em3, o3⟩ := emittedAt_final (compileX64CodeBuf ir plan).2 (mkFixedTargets ir.numSlots).pcTable w2
    (by rw [← hb3]; exact prologueTail_fixups _ _) l3 x3 wf
  rw [o2'] at em3 o3
  have s3 : b3.bytes.size - b2.bytes.size = (prologueTailInsns (x64FrameBias ir plan.cfg)).flatten.length := by
    rw [← hb3, prologueTail_size]; omega
  rw [s3] at o3
  rw [o1, s1] at i2
  have hTeq : x64RemapOff (compileX64CodeBuf ir plan).1 (compileX64CodeBuf ir plan).2
      (compileX64CodeBuf ir plan).2[(ir.numSlots + 18).toUInt32.toNat]!.toNat = finalAt ir plan (ir.numSlots + 18) := by
    rw [h18.1]; rfl
  have hi2 := i2.1
  dsimp only at hi2
  rw [hTeq, show 0 + (41 - 0) + [0xE8#8].length + 4 = 46 from rfl, show 0 + (41 - 0) = 41 from rfl] at hi2
  exact ⟨em1, hi2, em3, w3, g4, o3.trans (congrArg (· + _) (Nat.zero_add 46).symm)⟩

/-- **The way into a program entered at an operation**: the entry block follows the prologue, or a jump to its label does. -/
theorem compiled_prologue (h : DriverFits ir plan) (he : (ir.getSlot ir.entryPc == .empty) = false)
    (hin : fallsIn ir (drvInp plan) = false → entryAt ir plan < (compileX64 ir plan).code.size) :
    entryAt ir plan = headEnd ir plan ∨
      (X64RelaxedJmpAt (compileX64 ir plan).code (headEnd ir plan)
        (x64RemapOff (compileX64CodeBuf ir plan).1 (compileX64CodeBuf ir plan).2 (hotStart ir (drvInp plan)).cb.bytes.size)
        (entryAt ir plan) ∧ entryAt ir plan < (compileX64 ir plan).code.size) := by
  obtain ⟨-, -, -, w3, g4, o3⟩ := compiled_head h
  have wf := wf_compiled h
  have gE : Grew (hotStart ir (drvInp plan)).cb (sEnd ir (drvInp plan)).cb :=
    (frontW ir (drvInp plan)).cb.trans (grew_fault h)
  have hsE := h.small.2
  have ecb : (hotStart ir (drvInp plan)).cb = if fallsIn ir (drvInp plan) then headCb ir (drvInp plan) else
      emitJmpRelaxFixup (headCb ir (drvInp plan)) (resolveJumpTarget (drvTargets ir (drvInp plan)) plan.entryPc.toNat) := by
    rw [hotStart_cb]; unfold emitX64Entry; rw [he]; rfl
  have wH := (g4.ext (by have := gE.le; omega) w3).2
  generalize headCb ir (drvInp plan) = b3 at *
  unfold entryAt
  cases hf : fallsIn ir (drvInp plan) with
  | true =>
    left
    rw [ecb, hf]
    simp only [↓reduceIte]
    rw [o3]
  | false =>
    right
    have hin' := hin hf
    unfold entryAt at hin'
    rw [hf] at hin' ecb
    simp only [Bool.false_eq_true, ↓reduceIte] at hin' ecb ⊢
    have ej := jumpId_eq h (T := drvTargets ir (drvInp plan)) rfl plan.entryPc.toNat
    have hlt : (resolveJumpTarget (drvTargets ir (drvInp plan)) plan.entryPc.toNat).toNat <
        (compileX64CodeBuf ir plan).2.size := by
      rw [ej]; unfold jumpId
      split
      · have := fixedId_lt h (show 0 ≤ 20 by decide); omega
      · have := fixedId_lt h (show 9 ≤ 20 by decide); omega
    have xH := ext_compiled h wH gE
    rw [ecb] at xH
    have J := jmpSite (offs := (compileX64CodeBuf ir plan).2) (ptid := (mkFixedTargets ir.numSlots).pcTable) w3 wf xH hlt
      (compiled_valid h _ hlt)
    rw [o3, ej, ← ecb] at J
    exact ⟨J, hin'⟩

/-- **From the C caller through the prologue**, to the code behind it or to where a jump behind it leads. -/
theorem prologue_live {prof : Profile} {a : X64Abi} {vm : VmState} {s : State} {ret : Nat → Addr → Prop}
    {thunk : CallKind → Addr → Prop} (h : DriverFits ir plan) (hcfg : plan.cfg = ir.cfg)
    (C : AbiCall prof a (compileX64 ir plan).code ir.version ir.cfg vm s)
    (hregs : 11 ≤ vm.regs.size) (hfr : vm.frames = #[]) {entry fall : Nat}
    (hentry : entry = headEnd ir plan ∨
      (X64RelaxedJmpAt (compileX64 ir plan).code (headEnd ir plan) fall entry ∧ entry < (compileX64 ir plan).code.size)) :
    ExecReach prof s (Live prof a (compileX64 ir plan).code ir.version ir.cfg vm (x64FrameBias ir plan.cfg) ret thunk
      entry { vm := vm } 0) := by
  have hwf := C.wf
  have himg := C.pre.env.imgFits
  obtain ⟨HL, hL, hgm, hsv⟩ := C.memory
  obtain ⟨pr1, pr2, pr3, -⟩ := compiled_head h
  have hTin := (compiled_refresh h).inside
  have hreach := hwf.codeReach
  refine (prologue_enters prof a (compileX64 ir plan).code (emptyCb ir (drvInp plan)) (sFaultShared ir (drvInp plan)).cb
    ir.version ir.cfg (ir.numSlots + 18).toUInt32 (x64FrameBias ir plan.cfg) 0 (finalAt ir plan (ir.numSlots + 18)) _ vm s
    ret thunk entry fall hwf
    (Nat.lt_of_le_of_lt (x64FrameBias_bound _ _) (by decide)) pr1 pr2 pr3
    (rel32_target_exact _ _ _ (by decide) (Nat.lt_trans hTin (by omega))) (Nat.lt_of_lt_of_le hTin himg)
    (by have := X64CompiledHelpers.compiled_refresh_emitted h; rwa [hcfg] at this) C.pre C.placed hregs hfr
    (entryRegions_of_mapped hL hgm) hentry).mono ?_
  intro t ht
  have hB := between_of_entry hfr ht C.df C.codeR
  obtain ⟨-, -, -, -, -, hW, -⟩ := ht
  have hdis : ∀ x, X64HostOracle.MappedBytes (oracleEnv a) HL vm.mem x → t.proc.mm.mem.readByte x = s.proc.mm.mem.readByte x := by
    intro x hx
    refine hW.frame.read x ?_
    have := (mappedBytes_not_scratch hgm (envOk_of_hostEnv hwf C.pre.env) hx).2.2
    unfold stkW
    have e1 : (oracleEnv a).stack.base = a.stackBase := rfl
    have e2 : (oracleEnv a).stack.len = a.stackDepth + 8 := rfl
    rw [e1, e2] at this
    omega
  have hgm' := hgm.frame (envOk_of_hostEnv hwf C.pre.env) hW.pkru hW.frame.check hdis
  have hsv' := hsv.frame hW.pkru hW.frame.check (fun _ => rfl) rfl
  have htr' : TrampOk prof.feat (oracleEnv a) t.proc.mm.mem := by
    refine X64StoreFault.TrampOk.of_eq (hW.frame.rd64 fun i hi hx => ?_) C.tramp
    have h3 := hwf.ctx_lt
    have hd := hwf.ctx_stack_nat
    have e : (Addr.add (Addr.add (oracleEnv a).ctx 0xB0) i).toNat = a.ctx.toNat + (0xB0 + i) := by
      rw [addr_add_add]
      exact addr_add_toNat a.ctx _ (by omega)
    unfold stkW at hx
    rw [e] at hx
    omega
  exact ⟨hB.rel.1, ⟨hB.rip, hB.loaded⟩, HL, memInv_of_between hwf C.room himg hB hL hgm' hsv' htr'⟩

/-- **From the C caller to the entry block.** -/
theorem compiled_entry_live {prof : Profile} {a : X64Abi} {vm : VmState} {s : State} {ret : Nat → Addr → Prop}
    {thunk : CallKind → Addr → Prop} (h : DriverFits ir plan) (he : (ir.getSlot ir.entryPc == .empty) = false) (hcfg : plan.cfg = ir.cfg)
    (C : AbiCall prof a (compileX64 ir plan).code ir.version ir.cfg vm s)
    (hin : fallsIn ir (drvInp plan) = false → entryAt ir plan < (compileX64 ir plan).code.size)
    (hregs : 11 ≤ vm.regs.size) (hfr : vm.frames = #[]) :
    ExecReach prof s (Live prof a (compileX64 ir plan).code ir.version ir.cfg vm (x64FrameBias ir plan.cfg) ret thunk
      (entryAt ir plan) { vm := vm } 0) :=
  prologue_live h hcfg C hregs hfr (compiled_prologue h he hin)

/-- When block 0 is the entry block and clears no vector state, the prologue falls to its label. -/
theorem entryAt_block (h : DriverFits ir plan) (hs : StartsWf ir (drvInp plan)) (h0 : 0 < (drvInp plan).headers.size)
    (hclear : clearAt ir (drvInp plan) 0 = 0) (hpc : plan.entryPc.toNat < ir.numSlots) : entryAt ir plan = finalAt ir plan plan.entryPc.toNat := by
  unfold entryAt
  cases hf : fallsIn ir (drvInp plan) with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    unfold jumpId; rw [ite_eq_left hpc]
  | true =>
    simp only [↓reduceIte]
    have L := compiled_block h hs h0
    unfold fallsIn at hf
    rw [ite_eq_left h0] at hf
    have hsp := (Bool.and_eq_true_iff.mp hf).1
    have hnp : proIdAt ir (drvInp plan) 0 = none := Option.isNone_iff_eq_none.mp (Bool.and_eq_true_iff.mp hf).2
    have e : ((drvInp plan).block 0).startPc = plan.entryPc := by
      have hsz : 0 < plan.blocks.size := by rwa [Trjitt.Backend.MachPlanSliceProofs.ofPlan_headers_size] at h0
      have hf' : (drvInp plan).headers[0]!.startPc = plan.entryPc := beq_iff_eq.mp hsp
      rw [Trjitt.Backend.MachPlanSliceProofs.ofPlan_block plan 0 hsz]
      refine Eq.trans ?_ hf'
      rw [getElem!_pos plan.blocks 0 hsz, getElem!_pos (drvInp plan).headers 0 h0]
      simp [drvInp, X64Stream.ofPlan, X64Stream.localBlock, X64Stream.header]
    unfold finalAt
    rw [← e, L.offset, labelSt_eq _ _ hclear hnp]
    unfold est blockIn
    split
    · rw [allocTarget_cb]; rfl
    · rfl

end Compiled

/-! ## The current frame -/

/-- **At every state a program reaches from a covered stack**, a whole frame below `r10` lies in the stack.
    `vmE` is the guest state whose regions the placement was last bound to: the entry state, or the one a
    syscall left. `FrameSafe` programs are those without a movable frame pointer; only they have unchecked
    frame accesses. -/
theorem framePos_of_live {prof : Profile} {a : X64Abi} {img : ByteArray} {ver : Version} {cfg : AgaveConfig} {vmE : VmState}
    {bias : Nat} {ret : Nat → Addr → Prop} {thunk : CallKind → Addr → Prop} {k : Nat} {n : Int} {s : State}
    {p : PackedIrProg} (hp : FrameSafe p) {sys : SyscallHandler} (hsys : TargetSyscallWf sys)
    {vm0 : VmState} {st : PackedIrState} (h0 : EntryState p vm0) (hw : vm0.mem.stack.writable = true)
    (hcov : StackCovers p.version p.cfg FrameGuest.stackBase.toNat vm0.mem.stack.data.size (vm0.getReg 10))
    (hr : PackedReach p sys { vm := vm0 } st)
    (hE : vmE.mem.stack.data.size = vm0.mem.stack.data.size ∧ vmE.mem.stack.writable = vm0.mem.stack.writable)
    (hL : Live prof a img ver cfg vmE bias ret thunk k st n s) : FramePos p.cfg.stackFrameSize st := by
  obtain ⟨-, -, HL, hI⟩ := hL
  obtain ⟨_, _, _, g4, g5, _⟩ := hI.inv.gmem
  have g4' : st.vm.mem.stack.data.size = vmE.mem.stack.data.size := g4
  have g5' : st.vm.mem.stack.writable = vmE.mem.stack.writable := g5
  exact framePos_of_reach hp hsys.pcWf (fun _ _ _ h => hsys.fp h) h0.regsWf h0.frames rfl
    (by rw [g4', hE.1]; exact hcov) hr (g5'.trans (hE.2.trans hw))

#trjitt_verify_axioms compiled_head
#trjitt_verify_axioms compiled_prologue
#trjitt_verify_axioms prologue_live
#trjitt_verify_axioms compiled_entry_live
#trjitt_verify_axioms entryAt_block
#trjitt_verify_axioms framePos_of_live

end Trjitt.Backend.X64EntryLive
