import Trjitt.Backend.X64ColdMidWords
import Trjitt.Backend.X64OpSimLatch

/-!
# Conditional branches and empty slots of a mid-block run

`jcc_mid` runs a conditional branch in the middle of a block up to the jump label, `empty_mid` the trap of a slot without an
instruction, up to the C caller. `trap_mid` is the way out all traps of a block-ending word share.
-/

namespace Trjitt.Backend.X64ColdSim
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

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

/-! ## The code -/

/-- The halts of the block-ending words. -/
structure MidHalt (img : ByteArray) (off : UInt32 → Nat) (n bias : Nat) (epi : UInt32) : Prop where
  top   : ItemsAt img off (off (lid n 22)) ([.ins (mov64rr rcx rsi), .ins (alu32rr .xor rax rax)] ++ (reloadItems bias ++
            [.ins (alu64ri32 .add rsp 8), jm epi]))
  empty : ItemsAt img off (off (lid n 23)) (trapItems bias epi faultKindUnsupported.toUInt32 ExitCode.invalidCallTarget.toUInt32)
  depth : ItemsAt img off (off (lid n 24)) (trapItems bias epi 0 ExitCode.callDepthExceeded.toUInt32)
  inv   : ItemsAt img off (off (lid n 25)) (trapItems bias epi 0 ExitCode.invalidCallTarget.toUInt32)
  inside : ∀ j, 22 ≤ j → j ≤ 25 → off (lid n j) < img.size

attribute [local irreducible] LAt

theorem midHalt_of {img : ByteArray} {off : UInt32 → Nat} {n k : Nat} {pool tl ts epi : UInt32} {mc : X64ColdMidConfig} {dict bias : Nat}
    (h : LAt img off n k (coreL n pool tl ts epi (some mc) dict bias)) (hend : EndsIn img k (coreL n pool tl ts epi (some mc) dict bias)) :
    MidHalt img off n bias epi := by
  have e : labs (midHaltL bias epi) = [some 22, some 23, some 24, some 25] := by kernel_rfl
  have hin : ∀ j, 22 ≤ j → j ≤ 25 → off (lid n j) < img.size := fun j h1 h2 => by
    refine lab_lt h hend ?_
    unfold coreL
    refine mem_r (mem_r ?_)
    rw [e]
    rcases (by omega : j = 22 ∨ j = 23 ∨ j = 24 ∨ j = 25) with rfl | rfl | rfl | rfl <;> simp
  unfold coreL at h
  obtain ⟨-, h⟩ := lat_append.mp h
  dsimp only at h
  obtain ⟨-, h⟩ := lat_append.mp h
  have e2 : midHaltL bias epi = .lab 22 :: (([.ins (mov64rr rcx rsi), .ins (alu32rr .xor rax rax)] ++ (reloadItems bias ++
      [.ins (alu64ri32 .add rsp 8), jm epi]) : List Item).map L.i ++ (.lab 23 ::
      ((trapItems bias epi faultKindUnsupported.toUInt32 ExitCode.invalidCallTarget.toUInt32).map L.i ++ (.lab 24 ::
      ((trapItems bias epi 0 ExitCode.callDepthExceeded.toUInt32).map L.i ++ (.lab 25 ::
      ((trapItems bias epi 0 ExitCode.invalidCallTarget.toUInt32).map L.i ++ []))))))) := by
    unfold midHaltL
    simp only [List.map_append, List.map_cons, List.map_nil, List.append_assoc, List.cons_append, List.nil_append, List.append_nil]
  rw [e2] at h
  obtain ⟨-, h⟩ := segl h
  obtain ⟨q1, h⟩ := seg h
  obtain ⟨-, h⟩ := segl h
  obtain ⟨q2, h⟩ := seg h
  obtain ⟨-, h⟩ := segl h
  obtain ⟨q3, h⟩ := seg h
  obtain ⟨-, h⟩ := segl h
  obtain ⟨q4, -⟩ := seg h
  exact ⟨q1, q2, q3, q4, hin⟩

/-! ## Conditions -/

section
variable {prof : Profile} {g : Gprs} {A B : X64Reg} {x y : UInt64}

/-- The comparison a condition is tested by. -/
def condInsn (w32 : Bool) (c : JmpCond) (A B : X64Reg) : List Byte :=
  if c = .set then (if w32 then test32rr A B else test64rr A B) else (if w32 then alu32rr .cmp A B else alu64rr .cmp A B)

def evalJcc (w32 : Bool) (c : JmpCond) (x y : UInt64) : Bool := if w32 then evalJcc32 c x y else evalJcc64 c x y

theorem flag_cond (w32 : Bool) (c : JmpCond) (hA : g.get A = x.toBitVec) (hB : g.get B = y.toBitVec) :
    FlagInsn prof (condInsn w32 c A B) g (jmpCondToX64 c) (evalJcc w32 c x y) := by
  have e32 : ∀ z : UInt64, z.toBitVec.setWidth 32 = z.toUInt32.toBitVec := fun z => (UInt64.toBitVec_toUInt32 z).symm
  unfold condInsn evalJcc
  by_cases hs : c = .set
  · subst hs
    simp only [↓reduceIte]
    cases w32 with
    | true =>
      intro s htf hg hb
      refine (step_test32rr prof s A B htf hb).mono fun s' h => ⟨h.base, ?_⟩
      obtain ⟨af, hf⟩ := h.flags
      rw [hf, hg]
      exact X64OpSim.test32_set_cond x y _ af _ _ (by rw [hA, e32]) (by rw [hB, e32])
    | false =>
      intro s htf hg hb
      refine (step_test64rr prof s A B htf hb).mono fun s' h => ⟨h.base, ?_⟩
      obtain ⟨af, hf⟩ := h.flags
      rw [hf, hg, hA, hB]
      exact X64OpSimLatch.test64_set_cond x y _ af
  · simp only [hs, ↓reduceIte]
    cases w32 with
    | true =>
      intro s htf hg hb
      refine (step_cmp32rr prof s A B htf hb).mono fun s' h => ⟨h.base, ?_⟩
      rw [h.flags, hg]
      exact X64OpSim.cmp32_cond c hs x y _ _ _ (by rw [hA, e32]) (by rw [hB, e32])
    | false => exact X64OpSimLatch.flag_cmp64rr prof c hs hA hB

theorem condTab_find (w32 : Bool) (taken : UInt32) (c : JmpCond) :
    (condTab w32 taken).find? (fun x => x.1 == coldJmpCondCode c) =
      some (coldJmpCondCode c, [.ins (condInsn w32 c r12 r13), jc (jmpCondToX64 c) taken]) := by
  cases w32 <;> cases c <;> rfl

end

section
variable {arch : X64Arch} {ver : Version} {a : X64Abi} {sys : SyscallHandler}
  {H : HostCallContract ver arch.profile (oracleEnv a) sys} {cfg : AgaveConfig} {img : ByteArray} {off : UInt32 → Nat} {n : Nat}
  {core pool tl ts epi : UInt32} {mid : Option X64ColdMidConfig} {dict bias : Nat} {vmE : VmState}
  {ret : Nat → Addr → Prop} {thunk : CallKind → Addr → Prop} {s : State} {mc : X64ColdMidConfig} {j hh : UInt32} {st : PackedIrState}

/-! ## A tracked run behind the decoder -/

/-- The host inside a block-ending word: at `k` with registers `g`, the frame and the guest registers known. -/
structure Tracked (arch : X64Arch) (ver : Version) (cfg : AgaveConfig) (a : X64Abi) (img : ByteArray) (vmE : VmState) (bias : Nat)
    (ret : Nat → Addr → Prop) (thunk : CallKind → Addr → Prop) (st : PackedIrState) (E s0 : State) (HL HL' : HostLayout) (q : Nat)
    (st0 : PackedIrState) (rd : BitVec 64) (k0 : Nat)
    (policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop := by table_policy) : Prop where
  start  : Start arch.profile ver cfg a img vmE bias ret thunk HL q st0 E
  size   : 11 ≤ st0.vm.regs.size
  kept   : Kept st0 st
  flat   : HL'.flatPtr = HL.flatPtr
  cold   : Cold ver cfg arch.profile a img (q + 16) (frameG a q 1#64 (wordAt a E q)) E HL' st.vm.mem (regOf st.vm) st.vm.pc 1#64 0#64
    st.vm.cu.toBitVec rd k0 s0

/-- The registers a tracked run has in hand, whatever the case put into `rax`, `rcx`, `rdx`. -/
abbrev Hand (a : X64Abi) (q : Nat) (st : PackedIrState) (rd : BitVec 64) (f : Fields) (g : Gprs) : Prop :=
  LoopRegs a (q + 16 - 8) g st.vm.pc 1#64 0#64 (st.vm.cu.toBitVec - 1#64) rd ∧ g.rbp = f.off.toBitVec.signExtend 64

/-- **Off to the next slot**, by a branch or behind it. -/
theorem land_mid (M : MidCode img off n bias pool mc j hh) {E s0 : State} {HL HL' : HostLayout} {q k0 : Nat}
    {st0 st' : PackedIrState} {rd : BitVec 64} {f : Fields}
    (T : Tracked arch ver cfg a img vmE bias ret thunk st E s0 HL HL' q st0 rd k0) {g : Gprs} (L : Hand a q st rd f g) {taken : Bool}
    (hin : taken = true → 0 ≤ (st.vm.pc : Int) + 1 + f.off.toInt)
    (hpc : st'.vm.pc = if taken then jumpTargetPc st.vm.pc f.off else st.vm.pc + 1) (hcu : st'.vm.cu = st.vm.cu - 1)
    (hregs : st'.vm.regs = st.vm.regs) (hmem : st'.vm.mem = st.vm.mem) (hfr : st'.vm.frames = st.vm.frames)
    (h : CS a 0 (q + 16 + 40) true s0 (off (lid n (if taken then 18 else 19))) g (coldF HL' (frameG a q 1#64 (wordAt a E q)) (regOf st.vm)) s) :
    ExecReach arch.profile s (fun s' => InMid arch.profile ver cfg a img vmE bias ret thunk (off (lid n 17)) st' s') := by
  have P := T.start.place
  have z := P.runIn T.cold.env
  have hR : regOf st'.vm = regOf st.vm := by funext i; unfold regOf; rw [hregs]
  have K : Kept st0 st' := T.kept.trans ⟨by rw [hregs], hfr, by rw [hmem]; exact extMemLayoutEq_refl _⟩
  have done : ∀ {g' : Gprs} {t : State}, g'.rbx = g.rbx → g'.rsp = g.rsp → g'.r8 = g.r8 → g'.r9 = g.r9 → g'.r15 = g.r15 → g'.rdi = g.rdi →
      g'.rsi = BitVec.ofNat 64 st'.vm.pc →
      CS a 0 (q + 16 + 40) true s0 (off (lid n 17)) g' (coldF HL' (frameG a q 1#64 (wordAt a E q)) (regOf st.vm)) t →
      InMid arch.profile ver cfg a img vmE bias ret thunk (off (lid n 17)) st' t := fun {g' t} e1 e2 e3 e4 e5 e6 e7 h => by
    have L := L.1
    refine ⟨E, HL, HL', q, st0, rd, T.start, T.size, K, T.flat, ?_⟩
    rw [hR, hmem, hcu]
    exact T.cold.of_cs P (frameG_stack a q 1#64 _) h ⟨e1.trans L.rbx, e2.trans L.rsp, e7, e3.trans L.r8, e4.trans L.r9, e5.trans L.r15, e6.trans L.rdi⟩
      (coldF_regs HL' _ _) fun _ hf _ => hf
  have hrsi : g.get rsi = BitVec.ofNat 64 st.vm.pc := L.1.rsi
  cases taken with
  | true =>
    simp only [↓reduceIte] at h hpc
    obtain ⟨t1, t2, t3, -⟩ := M.taken
    krun h.addri z rsi 1 t1 => s5 h5
    krun h5.addrr z rsi rbp t2 => s6 h6
    krun h6.jmp z (off (lid n 17)) M.in17 t3 => s7 h7
    refine ExecReach.refl (done (g' := { g with rsi := g.rsi + (1 : Int32).toBitVec.signExtend 64 + g.rbp }) rfl rfl rfl rfl rfl rfl ?_ h7)
    show g.rsi + 1#64 + g.rbp = _
    rw [show g.rsi = _ from hrsi, L.2, hpc]
    exact branch_pc (hin rfl)
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h hpc
    krun h.addri z rsi 1 M.not.1 => s5 h5
    refine ExecReach.refl (done (g' := { g with rsi := g.rsi + (1 : Int32).toBitVec.signExtend 64 }) rfl rfl rfl rfl rfl rfl ?_ (h5.cast M.l17.symm rfl fun _ hf => hf))
    show g.rsi + 1#64 = _
    rw [show g.rsi = _ from hrsi, hpc]
    exact (BitVec.ofNat_add st.vm.pc 1).symm

/-- **A trap without an address** of a block-ending word, up to the C caller. -/
theorem trap_mid (I : ColdImage arch H cfg img off n core pool tl ts epi mid dict bias) {E s0 : State} {HL HL' : HostLayout} {q k0 : Nat}
    {st0 : PackedIrState} {rd : BitVec 64} {f : Fields} (T : Tracked arch ver cfg a img vmE bias ret thunk st E s0 HL HL' q st0 rd k0)
    {g : Gprs} (L : Hand a q st rd f g) {k : Nat} {kind : UInt32} {ec : ExitCode} (hec : ec ≠ .syscallAbort)
    (hc : ItemsAt img off k (trapItems bias epi kind ec.toUInt32)) {vm : VmState} (hregs : vm.regs = st.vm.regs) (hpc : vm.pc = st.vm.pc)
    (hcu : vm.cu = st.vm.cu - 1)
    (h0 : ¬ st.vm.cu ≤ 0) (h : CS a 0 (q + 16 + 40) true s0 k g (coldF HL' (frameG a q 1#64 (wordAt a E q)) (regOf st.vm)) s) :
    ExecReach arch.profile s (HaltRel a ec vm) := by
  obtain ⟨kD, Rd⟩ := InMid.ready I T.start
  have P := Rd.place
  have z := P.runIn T.cold.env
  have L := L.1
  obtain ⟨cc, c3⟩ := itemsAt_append.mp hc
  obtain ⟨c1, c2, -⟩ := cc
  krun h.storeI z rbx ctxOffFaultKind kind (.ctx 0x104) (by show _ ≤ 2328; omega) ⟨rfl, Or.inr (by omega)⟩
    (coldF_clear Rd.stk (by decide)) (by
      show g.rbx + _ = _
      rw [L.rbx, show ctxOffFaultKind.toBitVec.signExtend 64 = BitVec.ofNat 64 0x104 by decide]; rfl) c1 => s1 h1
  have h1' := h1.cast (F' := coldF HL' (frameG a q 1#64 (wordAt a E q)) (regOf st.vm)) rfl rfl fun f hf => List.mem_cons_of_mem _ hf
  krun h1'.storeI z rbx ctxOffFaultLen 0 (.ctx 0x100) (by show _ ≤ 2328; omega) ⟨rfl, Or.inr (by omega)⟩
    (coldF_clear Rd.stk (by decide)) (by
      show g.rbx + _ = _
      rw [L.rbx, show ctxOffFaultLen.toBitVec.signExtend 64 = BitVec.ofNat 64 0x100 by decide]; rfl) c2 => s2 h2
  have h2' := h2.cast (F' := coldF HL' (frameG a q 1#64 (wordAt a E q)) (regOf st.vm)) rfl rfl fun f hf => List.mem_cons_of_mem _ hf
  obtain ⟨bE, ooc, com, hem⟩ := Rd.epil
  refine (leave_haltRel P Rd.entry Rd.ctx T.cold (h2'.cast (by klen) rfl fun _ hf => hf) (fun _ hf _ => hf) (coldF_regs HL' _ _) L.rbx L.rsp
    (L.rsi.trans (by rw [hpc])) (L.r15.trans (by rw [hcu]; exact meter_full (st.vm.cu - 1))) (units_range _) (fun i hi => ?_) hec Rd.biasLt c3 hem).mono
    fun _ h => told_zero h (by rw [hcu]; exact (units_left h0).2)
  rw [regOf_num vm hi]; unfold regOf; rw [hregs]

/-! ## The words -/

/-- **From a block-ending word to its case**, as a tracked run. -/
theorem to_case (I : ColdImage arch H cfg img off n core pool tl ts epi mid dict bias)
    (hMC : ∀ kD, kD = off (lid n 5) + (mov32rr rax r10).length + (alu32ri32 .and rax 0x3F).length → MidCases img off n bias mc tl ts kD)
    (hm : mid.isSome = true) (hcu : ¬ st.vm.cu ≤ 0) {w : Nat} {f : Fields} (hW : WordAt img w f) (h1 : 21 < (f.opc &&& coldOpcMask).toNat)
    (h2 : (f.opc &&& coldOpcMask).toNat < 30) (hd : f.dst.toNat < 11) (hsr : f.opc &&& coldFlagReg ≠ 0 → f.src.toNat < 11)
    (h : AtWord arch.profile ver cfg a img vmE bias ret thunk (off (lid n 26)) w st s) :
    ExecReach arch.profile s (fun s' => ∃ (E : State) (HL HL' : HostLayout) (q : Nat) (st0 : PackedIrState) (rd : BitVec 64) (g : Gprs) (k : Nat),
      Tracked arch ver cfg a img vmE bias ret thunk st E s HL HL' q st0 rd (off (lid n 26)) ∧ Hand a q st rd f (decoded g (regOf st.vm) f) ∧
      g.r10 = BitVec.ofNat 64 f.opc.toNat ∧ LAt img off n k (midL n 86 bias mc (lid n 18) (lid n 19) (lid n 20) (lid n 21) (lid n 22) (lid n 23) (lid n 24) (lid n 25)) ∧
      k + codeLen (midL n 86 bias mc (lid n 18) (lid n 19) (lid n 20) (lid n 21) (lid n 22) (lid n 23) (lid n 24) (lid n 25)) < img.size ∧
      off (lid n 18) < img.size ∧
      CS a 0 (q + 16 + 40) true s k (decoded g (regOf st.vm) f) (coldF HL' (frameG a q 1#64 (wordAt a E q)) (regOf st.vm)) s') :=
  (to_midCases I hMC hm hcu hW h1 h2 hd hsr h).mono fun _ ⟨E, HL, HL', q, st0, rd, g, _, S, hsz, hk, hflat, h, MC, hc, L, h10⟩ =>
    ⟨E, HL, HL', q, st0, rd, g, _, ⟨S, hsz, hk, hflat, h⟩, ⟨L, rfl⟩, h10, MC.lat, MC.room, MC.in18, hc⟩

/-- **A slot without an instruction**, or a direct call to one. -/
theorem empty_mid (I : ColdImage arch H cfg img off n core pool tl ts epi mid dict bias) (MH : MidHalt img off n bias epi)
    (hMC : ∀ kD, kD = off (lid n 5) + (mov32rr rax r10).length + (alu32ri32 .and rax 0x3F).length → MidCases img off n bias mc tl ts kD)
    (hm : mid.isSome = true) (hcu : ¬ st.vm.cu ≤ 0) {w : Nat} (hW : WordAt img w ⟨coldOpcEmpty, 0, 0, 0, 0⟩)
    (h : AtWord arch.profile ver cfg a img vmE bias ret thunk (off (lid n 26)) w st s) :
    ExecReach arch.profile s (HaltRel a .invalidCallTarget { st.vm with cu := st.vm.cu - 1, faultKind := FAULT_UNSUPPORTED_INSN }) := by
  refine ExecReach.trans (to_case I hMC hm hcu hW (show 21 < (coldOpcEmpty &&& coldOpcMask).toNat by decide)
    (show (coldOpcEmpty &&& coldOpcMask).toNat < 30 by decide) (show (0 : UInt8).toNat < 11 by decide)
    (fun _ => show (0 : UInt8).toNat < 11 by decide) h) fun s1 h1 => ?_
  obtain ⟨E, HL, HL', q, st0, rd, g, k, T, L, -, lat, room, -, hc⟩ := h1
  have z := T.start.place.runIn T.cold.env
  unfold midL at lat room
  simp only [List.append_assoc, codeLen_append] at lat room
  obtain ⟨l1, -⟩ := lat_append.mp lat
  refine ExecReach.trans (cases_hit z hc (t := coldOpcEmpty) (by rfl) (x := (coldOpcEmpty, [])) rfl l1 (by omega)) fun s2 h2 => ?_
  obtain ⟨kb, h2, hb⟩ := h2
  krun h2.jmp z (off (lid n 23)) (MH.inside 23 (by decide) (by decide)) hb.1 => s3 h3
  exact trap_mid I T L (by decide) MH.empty rfl rfl rfl hcu h3

/-- The word of a conditional branch. -/
structure JccWord (w32 : Bool) (c : JmpCond) (d : Int16) (x y : UInt64) (R : Nat → UInt64) (f : Fields) : Prop where
  opc  : f.opc &&& coldOpcMask = if w32 then coldOpcJcc32 else coldOpcJcc64
  dst  : f.dst.toNat < 11
  src  : f.opc &&& coldFlagReg ≠ 0 → f.src.toNat < 11
  off  : f.off = d
  code : (if (f.opc &&& coldFlagReg) == 0 then BitVec.ofNat 64 f.src.toNat else f.imm.toBitVec.setWidth 64) =
    BitVec.ofNat 64 (coldJmpCondCode c).toNat
  lhs  : R f.dst.toNat = x
  rhs  : rhsOf R f = y


/-- The form bit of the opcode, set for a register operand. -/
theorem flag_form_ne {prof : Profile} {g : Gprs} {op : UInt8} (h : g.get r10 = BitVec.ofNat 64 op.toNat) :
    FlagInsn prof (test32ri32 r10 0x80) g .ne ((op &&& coldFlagReg) != 0) := by
  intro s htf hG hb
  refine (flag_reg (prof := prof) h s htf hG hb).mono fun s' h' => ⟨h'.base, ?_⟩
  have h1 : s'.cpu.rflags.zf = ((op &&& coldFlagReg) == 0) := h'.flags
  show (!s'.cpu.rflags.zf) = _
  rw [h1]; rfl

/-- What a branch case does behind its tag: on to `taken` or to `nottaken`. -/
theorem jccL_run {lo hi : Nat} {c' : Bool} {s0 : State} {F : List Fact} {prof : Profile} (z : RunIn prof a img hi s0) {w32 : Bool} {c : JmpCond}
    {d : Int16} {x y : UInt64} {R : Nat → UInt64} {f : Fields} (hw : JccWord w32 c d x y R f) {g0 g : Gprs} (hg : g = decoded g0 R f)
    (h10 : g0.r10 = BitVec.ofNat 64 f.opc.toNat) {m k : Nat} {t e : UInt32} (h : CS a lo hi c' s0 k g F s)
    (hc : LAt img off n k (jccL n m w32 t e)) (hend : k + codeLen (jccL n m w32 t e) < img.size) (ht : off t < img.size) (he : off e < img.size) :
    ExecReach prof s (fun s' => ∃ v, CS a lo hi c' s0 (off (if evalJcc w32 c x y then t else e)) { g with rax := v } F s') := by
  subst hg
  unfold jccL at hc hend
  rw [List.append_assoc] at hc hend
  simp only [codeLen_append] at hend
  obtain ⟨hh, hc⟩ := seg hc
  rw [codeLen_items] at hend
  obtain ⟨tab, last⟩ := lat_append.mp hc
  obtain ⟨c1, c2⟩ := itemsAt_append.mp (show ItemsAt img off k ([.ins (mov32rr rax rcx)] ++ [.ins (test32ri32 r10 0x80), .ins (cmovcc64rr .ne rax r14)]) from hh)
  have e1 : itemsLen jccHead = (mov32rr rax rcx).length + (test32ri32 r10 0x80).length + (cmovcc64rr .ne rax r14).length := by
    simp [jccHead, itemsLen, Item.len, Nat.add_assoc]
  have e2 : itemsLen [Item.ins (mov32rr rax rcx)] = (mov32rr rax rcx).length := by simp [itemsLen, Item.len]
  rw [e2] at c2
  krun h.mov32rr z rax rcx c1.1 => s1 h1
  have fl := flag_form_ne (prof := prof) (g := { decoded g0 R f with rax := (((decoded g0 R f).get rcx).setWidth 32).setWidth 64 }) (op := f.opc) h10
  refine ExecReach.trans (ExecReach.of_steps (h1.testCmov z rax r14 fl c2)) fun s2 h2 => ?_
  have hs := UInt8.toNat_lt f.src
  have hrax : ∀ v : BitVec 64, v = (if ((f.opc &&& coldFlagReg) != 0) then f.imm.toBitVec.setWidth 64 else
      ((BitVec.ofNat 64 f.src.toNat).setWidth 32).setWidth 64) → v = BitVec.ofNat 64 (coldJmpCondCode c).toNat := fun v hv => by
    rw [hv, ← hw.code]
    have e : ((BitVec.ofNat 64 f.src.toNat).setWidth 32).setWidth 64 = BitVec.ofNat 64 f.src.toNat := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      omega
    rw [e]
    by_cases h0 : (f.opc &&& coldFlagReg) = 0
    · simp [h0]
    · simp [h0]
  have h3 := h2.cast (k' := k + itemsLen jccHead) (F' := F) (g' := { decoded g0 R f with rax := BitVec.ofNat 64 (coldJmpCondCode c).toNat })
    (by rw [e1]; omega) (by
      refine congrArg (fun v => ({ decoded g0 R f with rax := v } : Gprs)) (hrax _ ?_)
      cases (f.opc &&& coldFlagReg) != 0 <;> rfl) fun _ hf => hf
  refine ExecReach.trans (cases_hit z h3 (t := coldJmpCondCode c) rfl (condTab_find w32 t c) tab (by omega)) fun s3 h4 => ?_
  obtain ⟨kb, h4, hb⟩ := h4
  have fc := flag_cond (prof := prof) (g := { decoded g0 R f with rax := BitVec.ofNat 64 (coldJmpCondCode c).toNat }) (A := r12) (B := r13)
    (x := x) (y := y) w32 c (by show (R f.dst.toNat).toBitVec = _; rw [hw.lhs]) (by show (rhsOf R f).toBitVec = _; rw [hw.rhs])
  obtain ⟨b1, b2⟩ := itemsAt_append.mp (show ItemsAt img off kb ([.ins (condInsn w32 c r12 r13), jc (jmpCondToX64 c) t] ++ [jm e]) from hb)
  cases hv : evalJcc w32 c x y with
  | true =>
    rw [hv] at fc
    exact ExecReach.of_steps ((h4.testT z fc ht b1).mono fun s5 h5 => ⟨_, h5⟩)
  | false =>
    rw [hv] at fc
    refine ExecReach.trans (ExecReach.of_steps (h4.testF z fc ht b1)) fun s5 h5 => ?_
    have e3 : itemsLen [Item.ins (condInsn w32 c r12 r13), jc (jmpCondToX64 c) t] = (condInsn w32 c r12 r13).length + 6 := by
      simp [itemsLen, Item.len]
    rw [e3, ← Nat.add_assoc] at b2
    exact ExecReach.of_steps ((h5.jmp z (off e) he b2.1).mono fun s6 h6 => ⟨_, h6⟩)

/-- **A conditional branch**, up to the jump label. -/
theorem jcc_mid (I : ColdImage arch H cfg img off n core pool tl ts epi mid dict bias) (M : MidCode img off n bias pool mc j hh)
    (hMC : ∀ kD, kD = off (lid n 5) + (mov32rr rax r10).length + (alu32ri32 .and rax 0x3F).length → MidCases img off n bias mc tl ts kD)
    (h19 : off (lid n 19) < img.size) (hm : mid.isSome = true) (hcu : ¬ st.vm.cu ≤ 0) {w : Nat} {w32 : Bool} {c : JmpCond} {d : Int16}
    {x y : UInt64} {f : Fields} (hW : WordAt img w f) (hw : JccWord w32 c d x y (regOf st.vm) f)
    (hin : evalJcc w32 c x y = true → 0 ≤ (st.vm.pc : Int) + 1 + d.toInt) {st' : PackedIrState}
    (hpc : st'.vm.pc = if evalJcc w32 c x y then jumpTargetPc st.vm.pc d else st.vm.pc + 1) (hcu' : st'.vm.cu = st.vm.cu - 1)
    (hregs : st'.vm.regs = st.vm.regs) (hmem : st'.vm.mem = st.vm.mem) (hfr : st'.vm.frames = st.vm.frames)
    (h : AtWord arch.profile ver cfg a img vmE bias ret thunk (off (lid n 26)) w st s) :
    ExecReach arch.profile s (fun s' => InMid arch.profile ver cfg a img vmE bias ret thunk (off (lid n 17)) st' s') := by
  have ho := hw.opc
  refine ExecReach.trans (to_case I hMC hm hcu hW (by rw [ho]; cases w32 <;> decide) (by rw [ho]; cases w32 <;> decide) hw.dst hw.src h) fun s1 h1 => ?_
  obtain ⟨E, HL, HL', q, st0, rd, g, k, T, La, h10, lat, room, h18, hc⟩ := h1
  have z := T.start.place.runIn T.cold.env
  have hrax : (decoded g (regOf st.vm) f).get rax = BitVec.ofNat 64 (if w32 then coldOpcJcc32 else coldOpcJcc64).toNat := by
    show BitVec.ofNat 64 (f.opc &&& coldOpcMask).toNat = _; rw [ho]
  unfold midL at lat room
  simp only [List.append_assoc, codeLen_append] at lat room
  obtain ⟨l1, lat⟩ := lat_append.mp lat
  obtain ⟨l2, lat⟩ := lat_append.mp lat
  obtain ⟨l3, lat⟩ := lat_append.mp lat
  obtain ⟨l4, -⟩ := lat_append.mp lat
  refine ExecReach.trans (cases_miss z hc hrax (by cases w32 <;> rfl) l1 (by omega)) fun s2 h2 => ?_
  refine ExecReach.trans (cases_miss z h2 hrax (by cases w32 <;> rfl) l2 (by omega)) fun s3 h3 => ?_
  -- the body of the case that holds the tag
  have body : ∀ {k' m : Nat} {t : State}, CS a 0 (q + 16 + 40) true s k' (decoded g (regOf st.vm) f)
        (coldF HL' (frameG a q 1#64 (wordAt a E q)) (regOf st.vm)) t →
      LAt img off n k' (jccL n m w32 (lid n 18) (lid n 19)) → k' + codeLen (jccL n m w32 (lid n 18) (lid n 19)) < img.size →
      ExecReach arch.profile t (fun s' => InMid arch.profile ver cfg a img vmE bias ret thunk (off (lid n 17)) st' s') := fun {k' m t} hc hl hr => by
    refine ExecReach.trans (jccL_run z hw rfl h10 hc hl hr h18 h19) fun s4 ⟨v, h4⟩ => ?_
    refine land_mid (f := f) (taken := evalJcc w32 c x y) M T (g := { decoded g (regOf st.vm) f with rax := v })
      ⟨⟨La.1.rbx, La.1.rsp, La.1.rsi, La.1.r8, La.1.r9, La.1.r15, La.1.rdi⟩, La.2⟩ (by rw [hw.off]; exact hin) (by rw [hw.off]; exact hpc) hcu' hregs hmem hfr ?_
    cases hv : evalJcc w32 c x y <;> (rw [hv] at h4; exact h4)
  -- its test of the tag
  have tag : ∀ {k' m : Nat} {tg : UInt8} {b : Bool} {t : State}, CS a 0 (q + 16 + 40) true s k' (decoded g (regOf st.vm) f)
        (coldF HL' (frameG a q 1#64 (wordAt a E q)) (regOf st.vm)) t →
      LAt img off n k' (jccCaseL n m tg b (lid n 18) (lid n 19)) → k' + codeLen (jccCaseL n m tg b (lid n 18) (lid n 19)) < img.size →
      ExecReach arch.profile t (fun t' => if (if w32 then coldOpcJcc32 else coldOpcJcc64) = tg then
          ∃ k'' , CS a 0 (q + 16 + 40) true s k'' (decoded g (regOf st.vm) f) (coldF HL' (frameG a q 1#64 (wordAt a E q)) (regOf st.vm)) t' ∧
            LAt img off n k'' (jccL n (m + 1) b (lid n 18) (lid n 19)) ∧ k'' + codeLen (jccL n (m + 1) b (lid n 18) (lid n 19)) < img.size
        else CS a 0 (q + 16 + 40) true s (k' + codeLen (jccCaseL n m tg b (lid n 18) (lid n 19))) (decoded g (regOf st.vm) f)
          (coldF HL' (frameG a q 1#64 (wordAt a E q)) (regOf st.vm)) t') := fun {k' m tg b t} hc hl hr => by
    have e : jccCaseL n m tg b (lid n 18) (lid n 19) = .al :: (([.ins (alu32ri32 .cmp rax (Int32.ofInt tg.toNat)), jc .ne (lid n m)] : List Item).map L.i ++
        (jccL n (m + 1) b (lid n 18) (lid n 19) ++ [.lab m])) := by simp [jccCaseL]
    have e0 : codeLen (jccCaseL n m tg b (lid n 18) (lid n 19)) = (alu32ri32 .cmp rax (Int32.ofInt tg.toNat)).length + 6 +
        codeLen (jccL n (m + 1) b (lid n 18) (lid n 19)) := by
      rw [e, show ∀ r : List L, codeLen (.al :: r) = codeLen r from fun _ => rfl, codeLen_append, codeLen_append, codeLen_items]
      have : codeLen [L.lab m] = 0 := rfl
      rw [this]
      simp [itemsLen, Item.len]
    rw [e0] at hr ⊢
    rw [e] at hl
    obtain ⟨i1, i2⟩ := seg (lat_al hl)
    have e4 : itemsLen [Item.ins (alu32ri32 .cmp rax (Int32.ofInt tg.toNat)), jc .ne (lid n m)] = (alu32ri32 .cmp rax (Int32.ofInt tg.toNat)).length + 6 := by
      simp [itemsLen, Item.len]
    rw [e4] at i2
    obtain ⟨i2, i3⟩ := lat_append.mp i2
    have hlab : off (lid n m) = k' + ((alu32ri32 .cmp rax (Int32.ofInt tg.toNat)).length + 6) + codeLen (jccL n (m + 1) b (lid n 18) (lid n 19)) := (segl i3).1
    refine ExecReach.of_steps ((hc.testJcc z (flag_tag hrax) (by rw [hlab]; omega) i1).mono fun t' h' => ?_)
    by_cases ht : (if w32 then coldOpcJcc32 else coldOpcJcc64) = tg
    · rw [ite_eq_left ht]
      rw [ht] at h'
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h'
      exact ⟨_, h'.cast (Nat.add_assoc _ _ _) rfl fun _ hf => hf, i2, by omega⟩
    · rw [ite_eq_right ht]
      have : ((if w32 then coldOpcJcc32 else coldOpcJcc64) != tg) = true := by simpa using ht
      rw [this, ite_eq_left rfl, hlab] at h'
      exact h'.cast (by omega) rfl fun _ hf => hf
  cases w32 with
  | false =>
    refine ExecReach.trans (tag h3 l3 (by omega)) fun s4 h4 => ?_
    rw [ite_eq_left (by decide)] at h4
    obtain ⟨k', h4, h5, h6⟩ := h4
    exact body h4 h5 h6
  | true =>
    refine ExecReach.trans (tag h3 l3 (by omega)) fun s4 h4 => ?_
    rw [ite_eq_right (by decide)] at h4
    refine ExecReach.trans (tag h4 l4 (by omega)) fun s5 h5 => ?_
    rw [ite_eq_left (by decide)] at h5
    obtain ⟨k', h5, h6, h7⟩ := h5
    exact body h5 h6 h7

/-! ## Conditional branches as instructions -/

/-- The parts of a conditional branch: width, condition, distance and operands. -/
def jccParts (vm : VmState) : Insn → Option (Bool × JmpCond × Int16 × UInt64 × UInt64)
  | .jcc64Imm c dst off imm => some (false, c, off, vm.getReg dst, sext32To64 imm)
  | .jcc64Reg c dst src off => some (false, c, off, vm.getReg dst, vm.getReg src)
  | .jcc32Imm c dst off imm => some (true, c, off, vm.getReg dst, sext32To64 imm)
  | .jcc32Reg c dst src off => some (true, c, off, vm.getReg dst, vm.getReg src)
  | _ => none

theorem code_lt (c : JmpCond) : (coldJmpCondCode c).toNat < 16 := by cases c <;> decide

theorem code_widen (c : JmpCond) : (coldJmpCondCode c).toUInt32.toBitVec.setWidth 64 = BitVec.ofNat 64 (coldJmpCondCode c).toNat := by
  cases c <;> rfl

/-- The word a conditional branch is encoded to, and what the guest does. -/
theorem jcc_parts {p : PackedIrProg} (sys : SyscallHandler) {i : Insn} {w32 : Bool} {c : JmpCond} {d : Int16} {x y : UInt64}
    (h : jccParts st.vm i = some (w32, c, d, x, y)) (hr : (IrOpView.ofInsn i).operandOk p.version p.numSlots st.vm.pc = true) {isE : Nat → Bool} :
    JccWord w32 c d x y (regOf st.vm) (unpackColdWord (encodeColdMidInsn p.version p.numSlots isE i).1) ∧
    stepOpView p sys (IrOpView.ofInsn i) st true = .cont (PackedIrState.clearWins { st.vm with
      cu := st.vm.cu - 1, pc := if evalJcc w32 c x y then jumpTargetPc st.vm.pc d else st.vm.pc + 1 }
      (!p.isLeader (if evalJcc w32 c x y then jumpTargetPc st.vm.pc d else st.vm.pc + 1))) := by
  have lt11 : ∀ {r : Sbpf.Reg}, rregOk r = true → r.toNat < 11 := fun h => by simpa [rregOk] using h
  have hrhs : ∀ imm : Int32, Int32.ofUInt32 imm.toUInt32 = imm := fun imm => by cases imm; rfl
  cases i with
  | jcc64Imm c dst off imm =>
    simp only [jccParts, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
    simp only [IrOpView.ofInsn, IrOpView.operandOk, Bool.and_eq_true] at hr
    have h1 := lt11 hr.1
    refine ⟨?_, rfl⟩
    rw [show (encodeColdMidInsn p.version p.numSlots isE (.jcc64Imm c dst off imm)).1 = packColdWord coldOpcJcc64 dst (coldJmpCondCode c) off imm.toUInt32 from rfl,
      unpack_packColdWord _ _ _ _ _ (by omega) (code_lt _)]
    exact ⟨show coldOpcJcc64 &&& coldOpcMask = coldOpcJcc64 by decide, h1, fun h => absurd (show coldOpcJcc64 &&& coldFlagReg = 0 by decide) h, rfl,
      ite_eq_left (show (coldOpcJcc64 &&& coldFlagReg == 0) = true by decide), (regOf_get _ _).symm,
      (ite_eq_left (show (coldOpcJcc64 &&& coldFlagReg == 0) = true by decide)).trans (by rw [hrhs])⟩
  | jcc64Reg c dst src off =>
    simp only [jccParts, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
    simp only [IrOpView.ofInsn, IrOpView.operandOk, Bool.and_eq_true] at hr
    have h1 := lt11 hr.1.1
    have h2 := lt11 hr.1.2
    refine ⟨?_, rfl⟩
    rw [show (encodeColdMidInsn p.version p.numSlots isE (.jcc64Reg c dst src off)).1 =
      packColdWord (coldOpcJcc64 ||| coldFlagReg) dst src off (coldJmpCondCode c).toUInt32 from rfl, unpack_packColdWord _ _ _ _ _ (by omega) (by omega)]
    exact ⟨show (coldOpcJcc64 ||| coldFlagReg) &&& coldOpcMask = coldOpcJcc64 by decide, h1, fun _ => h2, rfl,
      (ite_eq_right (show ¬ ((coldOpcJcc64 ||| coldFlagReg) &&& coldFlagReg == 0) = true by decide)).trans (code_widen _), (regOf_get _ _).symm,
      (ite_eq_right (show ¬ ((coldOpcJcc64 ||| coldFlagReg) &&& coldFlagReg == 0) = true by decide)).trans (regOf_get _ _).symm⟩
  | jcc32Imm c dst off imm =>
    simp only [jccParts, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
    simp only [IrOpView.ofInsn, IrOpView.operandOk, Bool.and_eq_true] at hr
    have h1 := lt11 hr.1
    refine ⟨?_, rfl⟩
    rw [show (encodeColdMidInsn p.version p.numSlots isE (.jcc32Imm c dst off imm)).1 = packColdWord coldOpcJcc32 dst (coldJmpCondCode c) off imm.toUInt32 from rfl,
      unpack_packColdWord _ _ _ _ _ (by omega) (code_lt _)]
    exact ⟨show coldOpcJcc32 &&& coldOpcMask = coldOpcJcc32 by decide, h1, fun h => absurd (show coldOpcJcc32 &&& coldFlagReg = 0 by decide) h, rfl,
      ite_eq_left (show (coldOpcJcc32 &&& coldFlagReg == 0) = true by decide), (regOf_get _ _).symm,
      (ite_eq_left (show (coldOpcJcc32 &&& coldFlagReg == 0) = true by decide)).trans (by rw [hrhs])⟩
  | jcc32Reg c dst src off =>
    simp only [jccParts, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
    simp only [IrOpView.ofInsn, IrOpView.operandOk, Bool.and_eq_true] at hr
    have h1 := lt11 hr.1.1
    have h2 := lt11 hr.1.2
    refine ⟨?_, rfl⟩
    rw [show (encodeColdMidInsn p.version p.numSlots isE (.jcc32Reg c dst src off)).1 =
      packColdWord (coldOpcJcc32 ||| coldFlagReg) dst src off (coldJmpCondCode c).toUInt32 from rfl, unpack_packColdWord _ _ _ _ _ (by omega) (by omega)]
    exact ⟨show (coldOpcJcc32 ||| coldFlagReg) &&& coldOpcMask = coldOpcJcc32 by decide, h1, fun _ => h2, rfl,
      (ite_eq_right (show ¬ ((coldOpcJcc32 ||| coldFlagReg) &&& coldFlagReg == 0) = true by decide)).trans (code_widen _), (regOf_get _ _).symm,
      (ite_eq_right (show ¬ ((coldOpcJcc32 ||| coldFlagReg) &&& coldFlagReg == 0) = true by decide)).trans (regOf_get _ _).symm⟩
  | _ => cases h

end

#trjitt_verify_axioms jcc_parts
#trjitt_verify_axioms empty_mid
#trjitt_verify_axioms jcc_mid
#trjitt_verify_axioms midHalt_of

end Trjitt.Backend.X64ColdSim
