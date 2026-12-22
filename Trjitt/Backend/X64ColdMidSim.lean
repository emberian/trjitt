import Trjitt.Backend.X64ColdMidBranch

/-!
# An indirect call into the middle of a block

The optimizer only keeps the first slots of blocks as entry points. An indirect call to any other slot runs the program's own text,
one instruction at a time, on the shared stepper in mode 1, until it reaches a slot that starts a block. `mid_step` is one such
instruction, `mid_run` a run up to the next block of compiled code or a halt, `mid_enter` the landing of the call.

Covered are straight-line instructions and `ja`. `Plain` says so for a slot.
-/

namespace Trjitt.Backend.X64ColdSim

open BitVec ZellicX86 ZellicX86.Decode Trjitt.Sbpf Trjitt.Ir
open Trjitt.Tactics Trjitt.Tactics.ZellicX86Sim Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Encoder Trjitt.Emit.X64Step Trjitt.Emit.X64Stepper
open Trjitt.Emit.MemAndCallSim
open Trjitt.Backend Trjitt.Backend.BitVecBridges Trjitt.Backend.X64IsaLemmas
open Trjitt.Backend.X64CodeBuf Trjitt.Backend.X64EmitOps Trjitt.Backend.X64Emit
open Trjitt.Backend.X64Proofs Trjitt.Backend.X64ColdStepper Trjitt.Backend.ColdOp
open Trjitt.Backend.X64StoreFault
open Trjitt.Backend.X64Adequacy hiding HostEnv
open Trjitt.Backend.X64CallKit Trjitt.Backend.X64OpSimCall
open Trjitt.Backend.X64HostOracle (GuestMapped HostLayout HostCallContract)
open Trjitt.Backend.X64Rel Trjitt.Backend.X64SliceSim Trjitt.Backend.X64RunKit
open Trjitt.Backend.X64OpSimMem (MemInv extLayout_flat)
open Trjitt.Backend.X64MemBetween
open Trjitt.Backend.X64OpSimAlu32 Trjitt.Backend.X64OpSimAlu32.RegInsn

set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

/-- No instruction can be read at the slot. -/
def Blank (p : PackedIrProg) (pc : Nat) : Prop :=
  (p.getSlot pc == .empty) = true ∨ ∀ i, ¬ decodeAtWithMode p.version p.rawText pc p.version.staticSyscalls = .ok i

/-- What the pc table and the pool say about every slot: the word of the slot's own instruction in the middle of a block, and the
    offset `K` of the code of a block at its first slot. -/
structure MidTable (prog : PackedIrProg) (img : ByteArray) (pool table : Nat) (base : Addr) (K : Nat → Nat) : Prop where
  word : ∀ pc, pc < prog.numSlots → prog.isLeader pc = false → ∃ e, PcEntry img table pc e ∧ e.msb = false ∧
    (∀ i, (prog.getSlot pc == .empty) = false → decodeAtWithMode prog.version prog.rawText pc prog.version.staticSyscalls = .ok i →
      TokAt img (pool + 8 * (e &&& 0x3FFFFFFF#32).toNat)
        (encodeColdMidInsn prog.version prog.numSlots (fun q => q < prog.numSlots && prog.getSlot q == .empty) i)) ∧
    (Blank prog pc → TokAt img (pool + 8 * (e &&& 0x3FFFFFFF#32).toNat) (packColdWord coldOpcEmpty 0 0 0 0, none))
  hot  : ∀ pc, pc < prog.numSlots → prog.isLeader pc = true → ∃ e, PcEntry img table pc e ∧ e.msb = true ∧ K pc < img.size ∧
    e.signExtend 64 + base.add table = base.add (K pc)

/-- In the middle of a block. -/
def Interior (p : PackedIrProg) (st : PackedIrState) : Prop := st.vm.pc < p.numSlots ∧ p.isLeader st.vm.pc = false

/-- An instruction this file covers: a straight-line one, a branch to a slot, or a direct call to a slot without an
    instruction. -/
def Easy (p : PackedIrProg) (pc : Nat) (i : Insn) : Prop :=
  (RegsIn i ∧ (encodeColdInsn p.version i).isSome = true) ∨
  (∃ d : Int16, i = .ja d ∧ 0 ≤ (pc : Int) + 1 + d.toInt) ∨
  ((IrOpView.ofInsn i).operandOk p.version p.numSlots pc = true ∧
    ∀ vm, ∃ w32 c d x y, jccParts vm i = some (w32, c, d, x, y) ∧ 0 ≤ (pc : Int) + 1 + d.toInt) ∨
  ∃ t, i = .callImm t ∧ t < 2 ^ 32 ∧ (decide (t ≥ p.numSlots) || p.getSlot t == .empty) = true

/-- The guest's step at the slot is one this file covers. -/
def Plain (p : PackedIrProg) (pc : Nat) : Prop :=
  Blank p pc ∨ (p.getSlot pc == .empty) = false ∧ ∃ i, decodeAtWithMode p.version p.rawText pc p.version.staticSyscalls = .ok i ∧ Easy p pc i

/-- The guest's run through the middle of a block: it ends at a slot that starts a block or lies behind the last one, or halts. -/
inductive MidPath (p : PackedIrProg) (sys : SyscallHandler) : PackedIrState → PackedStepOutcome → Prop
  | out {st : PackedIrState} (h : ¬ Interior p st) : MidPath p sys st (.cont st)
  | halt {st : PackedIrState} {code : ExitCode} {vm : VmState} (h : Interior p st) (hp : Plain p st.vm.pc)
      (hs : stepPackedIr p sys st = .halt code vm) : MidPath p sys st (.halt code vm)
  | step {st st' : PackedIrState} {o : PackedStepOutcome} (h : Interior p st) (hp : Plain p st.vm.pc)
      (hs : stepPackedIr p sys st = .cont st') (tail : MidPath p sys st' o) : MidPath p sys st o

section
variable {arch : X64Arch} {a : X64Abi} {sys : SyscallHandler} {prog : PackedIrProg}
  {H : HostCallContract prog.version arch.profile (oracleEnv a) sys} {img : ByteArray} {off : UInt32 → Nat} {n : Nat}
  {core pool tl ts epi : UInt32} {dict bias : Nat} {vmE : VmState}
  {ret : Nat → Addr → Prop} {thunk : CallKind → Addr → Prop} {s : State} {mc : X64ColdMidConfig} {j hh : UInt32} {st : PackedIrState} {K : Nat → Nat}

/-- Everything a mid-block run relies on. -/
structure MidImage (arch : X64Arch) {a : X64Abi} {sys : SyscallHandler} (prog : PackedIrProg)
    (H : HostCallContract prog.version arch.profile (oracleEnv a) sys) (img : ByteArray) (off : UInt32 → Nat) (n : Nat)
    (core pool tl ts epi : UInt32) (mc : X64ColdMidConfig) (dict bias : Nat) (j hh : UInt32) (K : Nat → Nat) : Prop where
  abi   : AbiWf a
  image : ColdImage arch H prog.cfg img off n core pool tl ts epi (some mc) dict bias
  code  : MidCode img off n bias pool mc j hh
  halts : MidHalt img off n bias epi
  cases : ∀ kD, kD = off (lid n 5) + (mov32rr rax r10).length + (alu32ri32 .and rax 0x3F).length → MidCases img off n bias mc tl ts kD
  slots : mc.numSlots = prog.numSlots
  small : prog.numSlots < 2 ^ 31
  tabIn : off mc.pcTableTgt < img.size
  ovrIn : off mc.overrunStubTgt < img.size
  table : MidTable prog img (off pool) (off mc.pcTableTgt) a.codeBase K

/-- At the word of an interior slot. -/
def AtSlot (arch : X64Arch) (a : X64Abi) (prog : PackedIrProg) (img : ByteArray) (off : UInt32 → Nat) (n : Nat) (pool : UInt32)
    (mc : X64ColdMidConfig) (vmE : VmState) (bias : Nat) (ret : Nat → Addr → Prop) (thunk : CallKind → Addr → Prop) (st : PackedIrState) (s : State) : Prop :=
  Interior prog st ∧ ∃ e, PcEntry img (off mc.pcTableTgt) st.vm.pc e ∧ (∀ i, (prog.getSlot st.vm.pc == .empty) = false →
      decodeAtWithMode prog.version prog.rawText st.vm.pc prog.version.staticSyscalls = .ok i →
      TokAt img (off pool + 8 * (e &&& 0x3FFFFFFF#32).toNat)
        (encodeColdMidInsn prog.version prog.numSlots (fun q => q < prog.numSlots && prog.getSlot q == .empty) i)) ∧
    (Blank prog st.vm.pc → TokAt img (off pool + 8 * (e &&& 0x3FFFFFFF#32).toNat) (packColdWord coldOpcEmpty 0 0 0 0, none)) ∧
    AtWord arch.profile prog.version prog.cfg a img vmE bias ret thunk (off (lid n 26)) (off pool + 8 * (e &&& 0x3FFFFFFF#32).toNat) st s

/-- Out of the middle of a block: at the code of a block, at the overrun stub, or out of compute behind the last slot and back in the
    C caller. -/
def Left (arch : X64Arch) (a : X64Abi) (prog : PackedIrProg) (img : ByteArray) (off : UInt32 → Nat) (mc : X64ColdMidConfig) (vmE : VmState)
    (bias : Nat) (ret : Nat → Addr → Prop) (thunk : CallKind → Addr → Prop) (K : Nat → Nat) (st : PackedIrState) (s : State) : Prop :=
  (st.vm.pc < prog.numSlots ∧ prog.isLeader st.vm.pc = true ∧
    Live arch.profile a img prog.version prog.cfg vmE bias ret thunk (K st.vm.pc) st 0 s) ∨
  (prog.numSlots ≤ st.vm.pc ∧ ¬ st.vm.cu ≤ 0 ∧ Live arch.profile a img prog.version prog.cfg vmE bias ret thunk (off mc.overrunStubTgt) st 0 s) ∨
  (prog.numSlots ≤ st.vm.pc ∧ st.vm.cu ≤ 0 ∧ HaltRel a .outOfCompute st.vm s)

/-- **The jump to a slot.** -/
theorem mid_jump (X : MidImage arch prog H img off n core pool tl ts epi mc dict bias j hh K) (hpc : st.vm.pc < 2 ^ 64)
    (h : InMid arch.profile prog.version prog.cfg a img vmE bias ret thunk (off (lid n 17)) st s) :
    ExecReach arch.profile s (fun s' => AtSlot arch a prog img off n pool mc vmE bias ret thunk st s' ∨
      Left arch a prog img off mc vmE bias ret thunk K st s') := by
  have hN := X.slots
  have hN31 := X.small
  by_cases hlt : st.vm.pc < prog.numSlots
  · cases hl : prog.isLeader st.vm.pc with
    | false =>
      obtain ⟨e, h1, h2, h3, h3'⟩ := X.table.word _ hlt hl
      exact (jump_word X.image X.code (by omega) (by omega) X.tabIn h1 h2 h).mono fun s' h' => .inl ⟨⟨hlt, hl⟩, e, h1, h3, h3', h'⟩
    | true =>
      obtain ⟨e, h1, h2, h3, h4⟩ := X.table.hot _ hlt hl
      exact (jump_hot X.image X.code X.abi (by omega) (by omega) X.tabIn h1 h2 h3 h4 h).mono fun s' h' => .inr (.inl ⟨hlt, hl, h'⟩)
  · by_cases hcu : st.vm.cu ≤ 0
    · exact (jump_ooc X.image X.code (by omega) (by omega) hpc hcu h).mono fun s' h' => .inr (.inr (.inr ⟨by omega, hcu, h'⟩))
    · exact (jump_past X.image X.code X.abi (by omega) (by omega) hpc X.ovrIn hcu h).mono fun s' h' => .inr (.inr (.inl ⟨by omega, hcu, h'⟩))

/-- **One instruction in the middle of a block.** -/
theorem mid_step (X : MidImage arch prog H img off n core pool tl ts epi mc dict bias j hh K) (hp : Plain prog st.vm.pc)
    (hc : st.coldMidBlock = true) (h : AtSlot arch a prog img off n pool mc vmE bias ret thunk st s) :
    X64Arch.OReach arch H s (fun s' => match stepPackedIr prog sys st with
      | .cont st' => st'.coldMidBlock = !prog.isLeader st'.vm.pc ∧ (AtSlot arch a prog img off n pool mc vmE bias ret thunk st' s' ∨
          Left arch a prog img off mc vmE bias ret thunk K st' s')
      | .halt code vm => HaltRel a code vm s'
      | _ => False) := by
  obtain ⟨⟨hlt, hl⟩, e, he, htok, hblank, hw⟩ := h
  have trap : TokAt img (off pool + 8 * (e &&& 0x3FFFFFFF#32).toNat) (packColdWord coldOpcEmpty 0 0 0 0, none) → ¬ st.vm.cu ≤ 0 →
      X64Arch.OReach arch H s (HaltRel a .invalidCallTarget { st.vm with cu := st.vm.cu - 1, faultKind := FAULT_UNSUPPORTED_INSN }) := fun hT hcu => by
    have hW := hT.word
    rw [unpack_packColdWord _ _ _ _ _ zero16 zero16] at hW
    exact lift_exec (empty_mid X.image X.halts X.cases rfl hcu hW hw)
  rcases hp with hb | ⟨hne, i, hi, hcase⟩
  · by_cases hcu : st.vm.cu ≤ 0
    · rw [stepPackedIr_cu_le_zero prog sys st hcu]
      exact lift_exec (word_ooc X.image (hblank hb).word.opc rfl hcu hw)
    have hstep : stepPackedIr prog sys st = .halt .invalidCallTarget { st.vm with cu := st.vm.cu - 1, faultKind := FAULT_UNSUPPORTED_INSN } := by
      unfold stepPackedIr
      simp only [hcu, Nat.not_le.mpr hlt, hc, hl, Bool.not_false, Bool.and_self, ↓reduceIte]
      split
      · rfl
      · rename_i hne
        split
        · rename_i i hi
          exact absurd hi (hb.resolve_left hne i)
        · rfl
    rw [hstep]
    exact trap (hblank hb) hcu
  have hT := htok i hne hi
  by_cases hcu : st.vm.cu ≤ 0
  · rw [stepPackedIr_cu_le_zero prog sys st hcu]
    exact lift_exec (word_ooc X.image hT.word.opc rfl hcu hw)
  have hstep : stepPackedIr prog sys st = stepOpView prog sys (IrOpView.ofInsn i) st true := by
    unfold stepPackedIr
    simp only [hcu, Nat.not_le.mpr hlt, hc, hl, hne, hi, Bool.not_false, Bool.and_self, Bool.false_eq_true, ↓reduceIte]
  have hsm := X.small
  rw [hstep]
  rcases hcase with ⟨hr, hsome⟩ | ⟨d, rfl, hd⟩ | ⟨hr, hjcc⟩ | ⟨t, rfl, ht, hbad⟩
  · obtain ⟨tok, htk⟩ := Option.isSome_iff_exists.mp hsome
    have et : encodeColdMidInsn prog.version prog.numSlots (fun q => q < prog.numSlots && prog.getSlot q == .empty) i = tok := by
      unfold encodeColdMidInsn; rw [htk]
    rw [et] at hT
    refine X64Arch.OReach.trans (straight_mid X.image rfl rfl hr htk hT rfl hcu hw) fun s1 h1 => ?_
    revert h1
    cases ho : stepOpView prog sys (IrOpView.ofInsn i) st true with
    | cont st' =>
      intro h1
      obtain ⟨-, -, k3⟩ := straight_kept sys htk ho
      have k4 := straight_pc sys htk ho
      exact lift_exec ((mid_jump X (by omega) h1).mono fun s2 h2 => ⟨k3, h2⟩)
    | halt code vm => exact fun h1 => X64Arch.OReach.refl h1
    | contSpan => exact fun h1 => h1.elim
    | haltSpan => exact fun h1 => h1.elim
  · have hW := hT.word
    rw [show encodeColdMidInsn prog.version prog.numSlots (fun q => q < prog.numSlots && prog.getSlot q == .empty) (.ja d) =
      (packColdWord coldOpcJa 0 0 d 0, none) from rfl, unpack_packColdWord _ _ _ _ _ zero16 zero16] at hW
    obtain ⟨st', h1, h2, h3, h4, h5⟩ := ja_mid (sys := sys) X.image X.code X.cases rfl (prog := prog) hcu hW hd hw
    rw [show IrOpView.ofInsn (.ja d) = .ja d from rfl, h1]
    refine lift_exec (ExecReach.trans h5 fun s1 h6 => (mid_jump X ?_ h6).mono fun s2 h7 => ⟨h4, h7⟩)
    rw [h2]
    unfold jumpTargetPc
    have := d.toInt_lt
    omega
  · obtain ⟨w32, c, d, x, y, hp, hd⟩ := hjcc st.vm
    obtain ⟨hw32, h1⟩ := jcc_parts sys hp hr (isE := fun q => q < prog.numSlots && prog.getSlot q == .empty)
    rw [h1]
    refine lift_exec (ExecReach.trans (jcc_mid (st' := PackedIrState.clearWins { st.vm with
      cu := st.vm.cu - 1, pc := if evalJcc w32 c x y then jumpTargetPc st.vm.pc d else st.vm.pc + 1 }
      (!prog.isLeader (if evalJcc w32 c x y then jumpTargetPc st.vm.pc d else st.vm.pc + 1))) X.image X.code X.cases ?_ rfl hcu hT.word hw32 (fun _ => hd) rfl rfl rfl rfl rfl hw) fun s1 h6 =>
      (mid_jump X ?_ h6).mono fun s2 h7 => ⟨rfl, h7⟩)
    · have := X.code.in17
      have := X.code.l17
      omega
    · show (if evalJcc w32 c x y then jumpTargetPc st.vm.pc d else st.vm.pc + 1) < _
      unfold jumpTargetPc
      have := d.toInt_lt
      split <;> omega
  · have et : encodeColdMidInsn prog.version prog.numSlots (fun q => q < prog.numSlots && prog.getSlot q == .empty) (.callImm t) =
        (packColdWord coldOpcEmpty 0 0 0 0, none) := by
      have hb2 : (decide (t ≥ prog.numSlots) || (decide (t < prog.numSlots) && prog.getSlot t == .empty)) = true := by
        rcases Nat.lt_or_ge t prog.numSlots with h | h
        · simpa [h, Nat.not_le.mpr h] using hbad
        · simp [h]
      show (if (decide (t ≥ prog.numSlots) || (decide (t < prog.numSlots) && prog.getSlot t == .empty)) = true then _ else _) = _
      rw [ite_eq_left hb2]
    rw [et] at hT
    have e32 : t.toUInt32.toNat = t := by simp [Nat.toUInt32, UInt32.toNat_ofNat', Nat.mod_eq_of_lt ht]
    have h1 : stepOpView prog sys (IrOpView.ofInsn (.callImm t)) st true =
        .halt .invalidCallTarget { st.vm with cu := st.vm.cu - 1, faultKind := FAULT_UNSUPPORTED_INSN } := by
      show (if (decide (t.toUInt32.toNat ≥ prog.numSlots) || prog.getSlot t.toUInt32.toNat == .empty) = true then _ else _) = _
      rw [e32, ite_eq_left hbad]
    rw [h1]
    exact trap hT hcu

/-- The host behind a run in the middle of a block, for the guest's outcome. -/
def MidEnd (arch : X64Arch) (a : X64Abi) (prog : PackedIrProg) (img : ByteArray) (off : UInt32 → Nat) (mc : X64ColdMidConfig) (vmE : VmState)
    (bias : Nat) (ret : Nat → Addr → Prop) (thunk : CallKind → Addr → Prop) (K : Nat → Nat) (o : PackedStepOutcome) (s : State) : Prop :=
  match o with
  | .cont st' => st'.coldMidBlock = !prog.isLeader st'.vm.pc ∧ Left arch a prog img off mc vmE bias ret thunk K st' s
  | .halt code vm => HaltRel a code vm s
  | _ => False

/-- **A run in the middle of a block**, up to the next block or a halt. -/
theorem mid_run (X : MidImage arch prog H img off n core pool tl ts epi mc dict bias j hh K) {o : PackedStepOutcome}
    (hr : MidPath prog sys st o) : ∀ {s : State}, st.coldMidBlock = !prog.isLeader st.vm.pc →
    (AtSlot arch a prog img off n pool mc vmE bias ret thunk st s ∨ Left arch a prog img off mc vmE bias ret thunk K st s) →
    X64Arch.OReach arch H s (MidEnd arch a prog img off mc vmE bias ret thunk K o) := by
  have stay : ∀ {st : PackedIrState} {s : State}, Interior prog st → Left arch a prog img off mc vmE bias ret thunk K st s → False := by
    rintro st s ⟨h1, h2⟩ (⟨-, h3, -⟩ | ⟨h3, -⟩ | ⟨h3, -⟩)
    · rw [h2] at h3; cases h3
    · omega
    · omega
  induction hr with
  | out h => exact fun hc hs => X64Arch.OReach.refl ⟨hc, hs.resolve_left fun h' => h h'.1⟩
  | halt h hp hs =>
    intro s hc hh'
    rw [h.2] at hc
    have := mid_step X hp hc (hh'.resolve_right (stay h))
    rw [hs] at this
    exact this
  | step h hp hs _ ih =>
    intro s hc hh'
    rw [h.2] at hc
    have := mid_step X hp hc (hh'.resolve_right (stay h))
    rw [hs] at this
    exact X64Arch.OReach.trans this fun s1 h1 => ih h1.1 h1.2

/-- **The landing of an indirect call in the middle of a block**, as `callReg_live` leaves it: at the shared entry, with the word's
    offset and the slot in the callee's frame. -/
theorem mid_enter (X : MidImage arch prog H img off n core pool tl ts epi mc dict bias j hh K) (himg : img.size ≤ a.codeLen) {coldMid : UInt32}
    (hcode : ItemsAt img off (off coldMid) (midEntryItems core)) (hi : Interior prog st) {e : BitVec 32}
    (he : PcEntry img (off mc.pcTableTgt) st.vm.pc e)
    (htok : ∀ i, (prog.getSlot st.vm.pc == .empty) = false →
      decodeAtWithMode prog.version prog.rawText st.vm.pc prog.version.staticSyscalls = .ok i →
      TokAt img (off pool + 8 * (e &&& 0x3FFFFFFF#32).toNat)
        (encodeColdMidInsn prog.version prog.numSlots (fun q => q < prog.numSlots && prog.getSlot q == .empty) i))
    (hblank : Blank prog st.vm.pc → TokAt img (off pool + 8 * (e &&& 0x3FFFFFFF#32).toNat) (packColdWord coldOpcEmpty 0 0 0 0, none))
    (hL : Live arch.profile a img prog.version prog.cfg vmE bias ret thunk (off coldMid) st 0 s)
    (h16 : load64 s.proc.mm.mem (Addr.add (s.cpu.gpr.get rsp) 16) = ((e &&& 0x3FFFFFFF#32).setWidth 64) <<< 3)
    (h24 : load64 s.proc.mm.mem (Addr.add (s.cpu.gpr.get rsp) 24) = BitVec.ofNat 64 st.vm.pc) :
    ExecReach arch.profile s (AtSlot arch a prog img off n pool mc vmE bias ret thunk st) := by
  obtain ⟨HL, q, S⟩ := start_of_live X.abi himg hL
  obtain ⟨hb, hat, -⟩ := hL
  have hrsp : s.cpu.gpr.get rsp = a.stackBase.add (q + 16) := S.rsp
  rw [hrsp] at h16 h24
  have hsz : 11 ≤ st.vm.regs.size := hb.1.2.1
  refine (enter_mid (x := 8 * (e &&& 0x3FFFFFFF#32).toNat) X.image S hb hat.1 hcode ?_ ?_).mono fun s1 hs1 => ?_
  · rw [show a.stackBase.add (q + 32) = (a.stackBase.add (q + 16)).add 16 by rw [addr_add_add]]
    refine h16.trans ?_
    have := word_offset e
    rw [BitVec.setWidth_setWidth_of_le _ (by decide), BitVec.setWidth_eq, show (0x3FFFFFFF : Int32).toBitVec = 0x3FFFFFFF#32 by decide] at this
    exact this
  · rw [show a.stackBase.add (q + 40) = (a.stackBase.add (q + 16)).add 24 by rw [addr_add_add]]
    exact h24
  · exact ⟨hi, e, he, htok, hblank, ⟨s, HL, HL, q, st, _, S, hsz, .refl st, rfl, hs1.1⟩, hs1.2⟩

end

#trjitt_verify_axioms mid_step
#trjitt_verify_axioms mid_run
#trjitt_verify_axioms mid_enter

end Trjitt.Backend.X64ColdSim
