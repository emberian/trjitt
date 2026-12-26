import Trjitt.Backend.X64ColdStore

/-!
# One word of the cold stepper is one guest instruction

`insn_step`: from the loop head with a funded word that encodes `i`, the host reaches the step-to-next label
in the invariant for the guest's next state, or the C caller in `HaltRel` for the guest's halt.
-/

namespace Trjitt.Backend.X64ColdSim

open BitVec ZellicX86 ZellicX86.Decode Trjitt.Sbpf Trjitt.Ir
open Trjitt.Tactics Trjitt.Tactics.ZellicX86Sim Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Encoder Trjitt.Emit.X64Step Trjitt.Emit.X64Stepper
open Trjitt.Emit.MemAndCallSim
open Trjitt.Backend Trjitt.Backend.BitVecBridges Trjitt.Backend.X64IsaLemmas
open Trjitt.Backend.X64CodeBuf Trjitt.Backend.X64EmitOps Trjitt.Backend.X64Emit
open Trjitt.Backend.X64Proofs Trjitt.Backend.X64ColdStepper Trjitt.Backend.ColdOp
open Trjitt.Backend.X64HostOracle
open Trjitt.Backend.X64StoreFault
open Trjitt.Backend.X64Adequacy hiding HostEnv
open Trjitt.Backend.X64CallKit Trjitt.Backend.X64OpSimCall
open Trjitt.Backend.X64OpSimSlow (LoadsAt StoresAt)

set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

/-- The guest registers by number. -/
def regOf (vm : VmState) (i : Nat) : UInt64 := vm.regs[i]!

theorem regOf_get (vm : VmState) (r : Sbpf.Reg) : vm.getReg r = regOf vm r.toNat := rfl

theorem regOf_num (vm : VmState) {i : Nat} (h : i < 11) : vm.getReg i.toUInt8 = regOf vm i := by
  rw [regOf_get]
  congr 1
  show i % 256 = i
  omega

theorem regOf_upd {regs : Array UInt64} {d : Nat} (hd : d < 11) (hs : 11 ≤ regs.size) (v : UInt64) :
    (fun i => (regs.set! d v)[i]!) = upd (fun i => regs[i]!) d v := by
  funext i
  unfold upd
  rw [Array.set!_eq_setIfInBounds]
  by_cases h : i = d
  · subst h
    rw [ite_eq_left rfl, getElem!_pos (regs.setIfInBounds i v) i (by rw [Array.size_setIfInBounds]; omega),
      Array.getElem_setIfInBounds_self]
  · rw [ite_eq_right h]
    by_cases hi : i < regs.size
    · rw [getElem!_pos (regs.setIfInBounds d v) i (by rw [Array.size_setIfInBounds]; exact hi),
        Array.getElem_setIfInBounds_ne hi (Ne.symm h)]
      exact (getElem!_pos regs i hi).symm
    · rw [getElem!_neg (regs.setIfInBounds d v) i (by rw [Array.size_setIfInBounds]; exact hi)]
      exact (getElem!_neg regs i hi).symm

/-- The registers an instruction names exist. -/
def RegsIn : Insn → Prop
  | .alu64Reg _ d s | .alu32Reg _ d s | .ldx _ d s _ | .stx _ d s _ => d.toNat < 11 ∧ s.toNat < 11
  | .alu64Imm _ d _ | .alu32Imm _ d _ | .lddw d _ | .endian _ d | .stImm _ d _ _ => d.toNat < 11
  | _ => True

/-- The word of a token, with its literal, at image offset `q`. -/
structure TokAt (img : ByteArray) (q : Nat) (tok : Token) : Prop where
  word : WordAt img q (unpackColdWord tok.1)
  lit  : ∀ v, tok.2 = some v → CodeBuf.SliceAt img (q + 8) ((toBytesLE v.toBitVec 8).map byteToU8)

/-- **The stepper with everything it relies on**: its code, the pool behind it, the epilogue, the two
    translation helpers, and a frame of the activation. -/
structure Ready (arch : X64Arch) {ver : Version} {a : X64Abi} {sys : SyscallHandler}
    (H : HostCallContract ver arch.profile (oracleEnv a) sys) (cfg : AgaveConfig) (img : ByteArray) (off : UInt32 → Nat)
    (n : Nat) (pool tl ts epi : UInt32) (mid : Option X64ColdMidConfig) (dict bias k0 kD : Nat) (p : Nat) (G : List Fact)
    (E : State) : Prop where
  place  : ColdPlace a p
  entry  : EntryFrame a p E
  stk    : StackFacts p G
  ctx    : Fact.w64 (.stk (p + 8)) a.ctx ∈ G
  core   : CoreAt img off n pool tl ts epi mid dict bias k0 kD
  halt   : HaltCode img off n bias epi
  poolIn : off pool < img.size
  tlIn   : off tl < img.size
  tsIn   : off ts < img.size
  epiIn  : off epi < img.size
  biasLt : bias < 2 ^ 31
  epil   : ∃ bE, EmittedAt bE (emitX64EpilogueCommon bE) img (off epi)
  loads  : LoadsAt arch H cfg img (off tl)
  stores : StoresAt arch H cfg img (off ts)

section

variable {arch : X64Arch} {ver : Version} {a : X64Abi} {sys : SyscallHandler}
  {H : HostCallContract ver arch.profile (oracleEnv a) sys} {cfg : AgaveConfig} {img : ByteArray} {off : UInt32 → Nat} {n : Nat}
  {pool tl ts epi : UInt32} {mid : Option X64ColdMidConfig} {dict bias k0 kD : Nat} {p : Nat} {G : List Fact} {E s : State}
  {HL : HostLayout} {md rf cu rd : BitVec 64}

theorem pay_back (md rf cu : BitVec 64) : backCu md (payRf md rf) (payCu md cu) = backCu md rf cu - 1#64 := by
  unfold backCu payRf payCu
  split
  · simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  · rfl

/-- What one word leaves: the invariant for the guest's next state, or the caller. -/
def Stepped (arch : X64Arch) (ver : Version) (cfg : AgaveConfig) (a : X64Abi) (img : ByteArray) (p : Nat) (G : List Fact)
    (E : State) (HL : HostLayout) (md rf cu rd : BitVec 64) (k : Nat) (o : PackedStepOutcome) (s' : State) : Prop :=
  match o with
  | .cont st' => ∃ HL', HL'.flatPtr = HL.flatPtr ∧
      Cold ver cfg arch.profile a img p G E HL' st'.vm.mem (regOf st'.vm) st'.vm.pc md rf cu rd k s'
  | .halt code vm => HaltRel a code vm s'
  | _ => False

theorem insn_step (Rd : Ready arch H cfg img off n pool tl ts epi mid dict bias k0 kD p G E) {prog : PackedIrProg}
    (hver : prog.version = ver) (hcfg : prog.cfg = cfg) {i : Insn} (hi : RegsIn i) {tok : Token}
    (he : encodeColdInsn ver i = some tok) {st : PackedIrState} (hsz : 11 ≤ st.vm.regs.size) (cold : Bool)
    {k : Nat} {s0 : State}
    (h : Cold ver cfg arch.profile a img p G E HL st.vm.mem (regOf st.vm) st.vm.pc md rf cu rd k s0)
    (hcu : backCu md rf cu = st.vm.cu.toBitVec) {rd' : BitVec 64} {q : Nat} (hT : TokAt img q tok)
    (hdec : AtDecode a p s0 off n (coldF HL G (regOf st.vm)) st.vm.pc md rf cu rd' q (unpackColdWord tok.1).opc s) :
    X64Arch.OReach arch H s (Stepped arch ver cfg a img p G E HL md (payRf md rf) (payCu md cu) rd' (off (lid n 28))
      (stepOpView prog sys (IrOpView.ofInsn i) st cold)) := by
  subst hver hcfg
  obtain ⟨P, hE, hG, hGc, C, HC, hpool, htl, hts, hepi, hb, ⟨bE, hem⟩, hLd, hSt⟩ := Rd
  obtain ⟨w, lit⟩ := tok
  have hW := hT.word
  have hpay : ∀ vm' : VmState, vm'.cu = st.vm.cu - 1 → backCu md (payRf md rf) (payCu md cu) = vm'.cu.toBitVec := by
    intro vm' e; rw [pay_back, hcu, e]; rfl
  have i13 := C.inside 13 (by decide) (by decide)
  have i16 := C.inside 16 (by decide) (by decide)
  -- the ALU family
  have alu : ∀ {w32 imm : Bool} {op : AluOp} {d : UInt8} {y : UInt64}, AluFields prog.version w32 imm op d (unpackColdWord w) →
      d.toNat < 11 → (imm = false → (unpackColdWord w).src.toNat < 11) → rhsOf (regOf st.vm) (unpackColdWord w) = y →
      ∀ (o : PackedStepOutcome), (∀ v, aluEval prog.version w32 op imm (regOf st.vm d.toNat) y = some v → ∃ st' : PackedIrState,
          o = .cont st' ∧ st'.vm.mem = st.vm.mem ∧ regOf st'.vm = upd (regOf st.vm) d.toNat v ∧ st'.vm.pc = st.vm.pc + 1) →
        (aluEval prog.version w32 op imm (regOf st.vm d.toNat) y = none → ∃ vm : VmState, o = .halt .divByZeroOrOverflow vm ∧
          vm.pc = st.vm.pc ∧ vm.cu = st.vm.cu - 1 ∧ vm.regs = st.vm.regs) →
      X64Arch.OReach arch H s (Stepped arch prog.version prog.cfg a img p G E HL md (payRf md rf) (payCu md cu) rd' (off (lid n 28)) o) := by
    intro w32 imm op d y hf hd hs hy o hsome hnone
    refine lift_exec (ExecReach.trans (alu_step P hG C h hW hf hd hs hy hdec) fun s1 h1 => ?_)
    cases hv : aluEval prog.version w32 op imm (regOf st.vm d.toNat) y with
    | some v =>
      rw [hv] at h1
      obtain ⟨st', rfl, e1, e2, e3⟩ := hsome v hv
      refine ExecReach.refl ⟨HL, rfl, ?_⟩
      rw [e1, e2, e3]; exact h1
    | none =>
      rw [hv] at h1
      obtain ⟨vm, rfl, e1, e2, e3⟩ := hnone hv
      obtain ⟨j, hj, hc⟩ := h1
      exact div_haltRel P hE hG hGc HC hj i13 hc e1 (hpay vm e2) (fun i hi => by rw [regOf_num vm hi]; unfold regOf; rw [e3]) hb hepi hem
  cases i with
  | alu64Imm op d im =>
    have hd : d.toNat < 11 := hi
    obtain ⟨hf, him⟩ := fields_alu64Imm (by omega) he
    refine alu hf hd (fun h => by cases h) (y := sext32To64 im) (by
      unfold rhsOf; rw [hf.form, ite_eq_left rfl, him]) _ (fun v hv => ?_) fun hv => ?_
    · apply Exists.intro
      apply And.intro
      · simp only [IrOpView.ofInsn, stepOpView]
        rw [show evalAlu64 prog.version op true (VmState.getReg { st.vm with cu := st.vm.cu - 1 } d) (sext32To64 im) = some v from hv]
      · exact ⟨rfl, regOf_upd hd hsz v, rfl⟩
    · apply Exists.intro
      apply And.intro
      · simp only [IrOpView.ofInsn, stepOpView]
        rw [show evalAlu64 prog.version op true (VmState.getReg { st.vm with cu := st.vm.cu - 1 } d) (sext32To64 im) = none from hv]
      · exact ⟨rfl, rfl, rfl⟩
  | alu32Imm op d im =>
    have hd : d.toNat < 11 := hi
    obtain ⟨hf, him⟩ := fields_alu32Imm (by omega) he
    refine alu hf hd (fun h => by cases h) (y := sext32To64 im) (by
      unfold rhsOf; rw [hf.form, ite_eq_left rfl, him]) _ (fun v hv => ?_) fun hv => ?_
    · apply Exists.intro
      apply And.intro
      · simp only [IrOpView.ofInsn, stepOpView]
        rw [show evalAlu32 prog.version op true (VmState.getReg { st.vm with cu := st.vm.cu - 1 } d) (sext32To64 im) = some v from hv]
      · exact ⟨rfl, regOf_upd hd hsz v, rfl⟩
    · apply Exists.intro
      apply And.intro
      · simp only [IrOpView.ofInsn, stepOpView]
        rw [show evalAlu32 prog.version op true (VmState.getReg { st.vm with cu := st.vm.cu - 1 } d) (sext32To64 im) = none from hv]
      · exact ⟨rfl, rfl, rfl⟩
  | alu64Reg op d r =>
    obtain ⟨hd, hr⟩ : d.toNat < 11 ∧ r.toNat < 11 := hi
    obtain ⟨hf, hsr⟩ := fields_alu64Reg (by omega) (by omega) he
    refine alu hf hd (fun _ => by rw [hsr]; exact hr) (y := regOf st.vm r.toNat) (by
      unfold rhsOf; rw [hf.form, ite_eq_right (by decide), hsr]) _ (fun v hv => ?_) fun hv => ?_
    · apply Exists.intro
      apply And.intro
      · simp only [IrOpView.ofInsn, stepOpView]
        rw [show evalAlu64 prog.version op false (VmState.getReg { st.vm with cu := st.vm.cu - 1 } d) (VmState.getReg { st.vm with cu := st.vm.cu - 1 } r) = some v from hv]
      · exact ⟨rfl, regOf_upd hd hsz v, rfl⟩
    · apply Exists.intro
      apply And.intro
      · simp only [IrOpView.ofInsn, stepOpView]
        rw [show evalAlu64 prog.version op false (VmState.getReg { st.vm with cu := st.vm.cu - 1 } d) (VmState.getReg { st.vm with cu := st.vm.cu - 1 } r) = none from hv]
      · exact ⟨rfl, rfl, rfl⟩
  | alu32Reg op d r =>
    obtain ⟨hd, hr⟩ : d.toNat < 11 ∧ r.toNat < 11 := hi
    obtain ⟨hf, hsr⟩ := fields_alu32Reg (by omega) (by omega) he
    refine alu hf hd (fun _ => by rw [hsr]; exact hr) (y := regOf st.vm r.toNat) (by
      unfold rhsOf; rw [hf.form, ite_eq_right (by decide), hsr]) _ (fun v hv => ?_) fun hv => ?_
    · apply Exists.intro
      apply And.intro
      · simp only [IrOpView.ofInsn, stepOpView]
        rw [show evalAlu32 prog.version op false (VmState.getReg { st.vm with cu := st.vm.cu - 1 } d) (VmState.getReg { st.vm with cu := st.vm.cu - 1 } r) = some v from hv]
      · exact ⟨rfl, regOf_upd hd hsz v, rfl⟩
    · apply Exists.intro
      apply And.intro
      · simp only [IrOpView.ofInsn, stepOpView]
        rw [show evalAlu32 prog.version op false (VmState.getReg { st.vm with cu := st.vm.cu - 1 } d) (VmState.getReg { st.vm with cu := st.vm.cu - 1 } r) = none from hv]
      · exact ⟨rfl, rfl, rfl⟩
  | lddw d v =>
    have hd : d.toNat < 11 := hi
    obtain ⟨hf, hl⟩ := fields_lddw (by omega) he
    subst hl
    have hW' := hW
    rw [hf] at hW'
    rw [show (unpackColdWord (w, some v).1).opc = coldOpcLddw by rw [show unpackColdWord (w, some v).1 = _ from hf]] at hdec
    refine lift_exec ((lddw_step P hG C h hW' hd (hT.lit v rfl) hdec).mono fun s1 h1 => ⟨HL, rfl, ?_⟩)
    have e : regOf (st.vm.setReg d v) = upd (regOf st.vm) d.toNat v := regOf_upd hd hsz v
    exact e ▸ h1
  | endian kd d =>
    have hd : d.toNat < 11 := hi
    have hf := fields_endian (by omega) he
    have hW' := hW
    rw [hf] at hW'
    rw [show (unpackColdWord (w, lit).1).opc = endTag kd by rw [show unpackColdWord (w, lit).1 = _ from hf]] at hdec
    refine lift_exec ((endian_step P hG C h hW' hd hdec).mono fun s1 h1 => ⟨HL, rfl, ?_⟩)
    have e : regOf (st.vm.setReg d (evalEndian kd (regOf st.vm d.toNat))) = upd (regOf st.vm) d.toNat _ := regOf_upd hd hsz _
    exact e ▸ h1
  | ldx wd d r o =>
    obtain ⟨hd, hr⟩ : d.toNat < 11 ∧ r.toNat < 11 := hi
    have hf := fields_ldx (by omega) (by omega) he
    have hW' := hW
    rw [hf] at hW'
    rw [show (unpackColdWord (w, lit).1).opc = ldxTag wd ||| coldFlagReg by rw [show unpackColdWord (w, lit).1 = _ from hf]] at hdec
    refine X64Arch.OReach.trans (load_step H P hE hG hGc C htl hLd h hW' hd hr hdec) fun s1 h1 => ?_
    simp only [IrOpView.ofInsn, stepOpView]
    cases hv : st.vm.mem.loadWithCfg prog.cfg wd (coldAddr (regOf st.vm) r.toNat o) with
    | some v =>
      rw [hv] at h1
      obtain ⟨HL', hflat, h1⟩ := h1
      rw [show st.vm.mem.loadWithCfg prog.cfg wd (VmState.getReg { st.vm with cu := st.vm.cu - 1 } r + sextInt64 o.toInt) = some v from hv]
      have e : regOf (st.vm.setReg d v) = upd (regOf st.vm) d.toNat v := regOf_upd hd hsz v
      exact X64Arch.OReach.refl ⟨HL', hflat, e ▸ h1⟩
    | none =>
      rw [hv] at h1
      obtain ⟨HL', -, h1⟩ := h1
      rw [show st.vm.mem.loadWithCfg prog.cfg wd (VmState.getReg { st.vm with cu := st.vm.cu - 1 } r + sextInt64 o.toInt) = none from hv]
      exact lift_exec (av_haltRel P hE hG hGc HC (Or.inl rfl) i16 h1 rfl (hpay _ rfl) (fun i hi => regOf_num st.vm hi) hb hepi hem)
  | stx wd d r o =>
    obtain ⟨hd, hr⟩ : d.toNat < 11 ∧ r.toNat < 11 := hi
    have hf := fields_stx (by omega) (by omega) he
    have ht : (stTag wd ||| coldFlagReg) &&& coldOpcMask = stTag wd ∧
        (((stTag wd ||| coldFlagReg) &&& coldFlagReg) == 0) = false := by cases wd <;> decide
    refine X64Arch.OReach.trans (store_step H P hE hG hGc C hts hSt h hW (w := wd) (b := d) (o := o) (v := regOf st.vm r.toNat)
      (by rw [show unpackColdWord (w, lit).1 = _ from hf]; exact ht.1) (by rw [show unpackColdWord (w, lit).1 = _ from hf])
      (by rw [show unpackColdWord (w, lit).1 = _ from hf]) hd (fun _ => by rw [show unpackColdWord (w, lit).1 = _ from hf]; exact hr)
      (by rw [show unpackColdWord (w, lit).1 = _ from hf]; unfold rhsOf; dsimp only; rw [ht.2, ite_eq_right (by decide)]) hdec)
      fun s1 h1 => ?_
    simp only [IrOpView.ofInsn, stepOpView]
    cases hv : st.vm.mem.storeWithCfg prog.cfg wd (coldAddr (regOf st.vm) d.toNat o) (regOf st.vm r.toNat) with
    | some m' =>
      rw [hv] at h1
      rw [show st.vm.mem.storeWithCfg prog.cfg wd (VmState.getReg { st.vm with cu := st.vm.cu - 1 } d + sextInt64 o.toInt) (VmState.getReg { st.vm with cu := st.vm.cu - 1 } r) = some m' from hv]
      exact X64Arch.OReach.refl h1
    | none =>
      rw [hv] at h1
      obtain ⟨HL', -, h1⟩ := h1
      rw [show st.vm.mem.storeWithCfg prog.cfg wd (VmState.getReg { st.vm with cu := st.vm.cu - 1 } d + sextInt64 o.toInt) (VmState.getReg { st.vm with cu := st.vm.cu - 1 } r) = none from hv]
      exact lift_exec (av_haltRel P hE hG hGc HC (Or.inr rfl) i16 h1 rfl (hpay _ rfl) (fun i hi => regOf_num st.vm hi) hb hepi hem)
  | stImm wd d o im =>
    have hd : d.toNat < 11 := hi
    have hf := fields_stImm (by omega) he
    have ht : stTag wd &&& coldOpcMask = stTag wd ∧ ((stTag wd &&& coldFlagReg) == 0) = true := by cases wd <;> decide
    refine X64Arch.OReach.trans (store_step H P hE hG hGc C hts hSt h hW (w := wd) (b := d) (o := o) (v := sext32To64 im)
      (by rw [show unpackColdWord (w, lit).1 = _ from hf]; exact ht.1) (by rw [show unpackColdWord (w, lit).1 = _ from hf])
      (by rw [show unpackColdWord (w, lit).1 = _ from hf]) hd (fun hne => by
        rw [show unpackColdWord (w, lit).1 = _ from hf] at hne; exact absurd (by simpa using ht.2) hne)
      (by rw [show unpackColdWord (w, lit).1 = _ from hf]; unfold rhsOf; dsimp only; rw [ht.2, ite_eq_left rfl]) hdec)
      fun s1 h1 => ?_
    simp only [IrOpView.ofInsn, stepOpView]
    cases hv : st.vm.mem.storeWithCfg prog.cfg wd (coldAddr (regOf st.vm) d.toNat o) (sext32To64 im) with
    | some m' =>
      rw [hv] at h1
      rw [show st.vm.mem.storeWithCfg prog.cfg wd (VmState.getReg { st.vm with cu := st.vm.cu - 1 } d + sextInt64 o.toInt) (sext32To64 im) = some m' from hv]
      exact X64Arch.OReach.refl h1
    | none =>
      rw [hv] at h1
      obtain ⟨HL', -, h1⟩ := h1
      rw [show st.vm.mem.storeWithCfg prog.cfg wd (VmState.getReg { st.vm with cu := st.vm.cu - 1 } d + sextInt64 o.toInt) (sext32To64 im) = none from hv]
      exact lift_exec (av_haltRel P hE hG hGc HC (Or.inr rfl) i16 h1 rfl (hpay _ rfl) (fun i hi => regOf_num st.vm hi) hb hepi hem)
  | _ => exact absurd he (by simp [encodeColdInsn])

#trjitt_verify_axioms insn_step

end

end Trjitt.Backend.X64ColdSim
