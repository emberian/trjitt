import Trjitt.Backend.X64ColdInsn

/-!
# A cold run

`cold_run` follows a reference stream in the image. It can reach the end of the stream
in `Cold`, report the guest halt through `Told`, or return out of compute early through
`Cut`. A negative adjusted meter also changes a `Told` outcome to out of compute.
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
open Trjitt.Backend.X64HostOracle
open Trjitt.Backend.X64StoreFault
open Trjitt.Backend.X64Adequacy hiding HostEnv
open Trjitt.Backend.X64CallKit Trjitt.Backend.X64OpSimCall

set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

/-! ## The words of a stream -/

abbrev nopTok : Token := (packColdWord coldOpcNop 0 0 0 0, none)

/-- A word the pool builder puts in a linear run: an encoded instruction or the one-unit no-op. -/
inductive ColdTok (ver : Version) : Token → Prop
  | insn {i : Insn} {tok : Token} (hi : RegsIn i) (he : encodeColdInsn ver i = some tok) : ColdTok ver tok
  | nop : ColdTok ver nopTok

theorem RegsIn.fits {i : Insn} (h : RegsIn i) {ver : Version} {tok : Token} (he : encodeColdInsn ver i = some tok) :
    FitsNibbles i := by
  cases i <;> simp only [RegsIn, FitsNibbles] at h ⊢ <;> first
    | omega
    | (simp only [encodeColdInsn, reduceCtorEq] at he)

theorem tag64_ne (ver : Version) (imm : Bool) (op : AluOp) : tag64 ver imm op ≠ 0 := by
  cases op <;> cases imm <;> cases ver <;> decide

theorem tag32_ne (ver : Version) (imm : Bool) (op : AluOp) (h : Is32 op) : tag32 ver imm op ≠ 0 := by
  cases op <;> first | exact h.elim | (cases imm <;> cases ver <;> decide)

theorem AluFields.opc_ne {ver : Version} {w32 imm : Bool} {op : AluOp} {d : UInt8} {f : Fields}
    (h : AluFields ver w32 imm op d f) : f.opc ≠ 0 := by
  intro h0
  have ht := h.tag
  have hk := h.ok
  rw [h0, show (0 : UInt8) &&& coldOpcMask = 0 by decide] at ht
  cases w32
  · exact tag64_ne ver imm op ht.symm
  · exact tag32_ne ver imm op hk ht.symm

/-- No word of a run is the end mark. -/
theorem ColdTok.opc_ne {ver : Version} {tok : Token} (h : ColdTok ver tok) : (unpackColdWord tok.1).opc ≠ 0 := by
  cases h with
  | nop =>
    show (unpackColdWord (packColdWord coldOpcNop 0 0 0 0)).opc ≠ 0
    rw [unpack_packColdWord _ _ _ _ _ zero16 zero16]; decide
  | @insn i tok hi he =>
    obtain ⟨w, lit⟩ := tok
    cases i with
    | alu64Imm op d im => exact (fields_alu64Imm (by have : d.toNat < 11 := hi; omega) he).1.opc_ne
    | alu32Imm op d im => exact (fields_alu32Imm (by have : d.toNat < 11 := hi; omega) he).1.opc_ne
    | alu64Reg op d r =>
      obtain ⟨hd, hr⟩ : d.toNat < 11 ∧ r.toNat < 11 := hi
      exact (fields_alu64Reg (by omega) (by omega) he).1.opc_ne
    | alu32Reg op d r =>
      obtain ⟨hd, hr⟩ : d.toNat < 11 ∧ r.toNat < 11 := hi
      exact (fields_alu32Reg (by omega) (by omega) he).1.opc_ne
    | lddw d v => rw [(fields_lddw (by have : d.toNat < 11 := hi; omega) he).1]; show coldOpcLddw ≠ 0; decide
    | endian kd d =>
      rw [fields_endian (by have : d.toNat < 11 := hi; omega) he]; show endTag kd ≠ 0; cases kd <;> decide
    | ldx wd d r o =>
      obtain ⟨hd, hr⟩ : d.toNat < 11 ∧ r.toNat < 11 := hi
      rw [fields_ldx (by omega) (by omega) he]; show ldxTag wd ||| coldFlagReg ≠ 0; cases wd <;> decide
    | stx wd d r o =>
      obtain ⟨hd, hr⟩ : d.toNat < 11 ∧ r.toNat < 11 := hi
      rw [fields_stx (by omega) (by omega) he]; show stTag wd ||| coldFlagReg ≠ 0; cases wd <;> decide
    | stImm wd d o im =>
      rw [fields_stImm (by have : d.toNat < 11 := hi; omega) he]; show stTag wd ≠ 0; cases wd <;> decide
    | _ => exact absurd he (by simp [encodeColdInsn])

/-! ## The guest over the words -/

/-- The guest's run over the words of a stream. -/
def runToks (p : PackedIrProg) (sys : SyscallHandler) : List Token → PackedIrState → PackedStepOutcome
  | [], st => .cont st
  | tok :: rest, st =>
    match stepToken p sys tok st false with
    | .cont t => runToks p sys rest t
    | o => o

/-- What a straight-line word leaves alone in the guest, and what it charges. -/
structure Straightened (st st' : PackedIrState) : Prop where
  cu     : st'.vm.cu = st.vm.cu - 1
  size   : st'.vm.regs.size = st.vm.regs.size
  frames : st'.vm.frames = st.vm.frames
  cold   : st'.coldMidBlock = false
  layout : ExtMemLayoutEq st.vm.mem st'.vm.mem

theorem size_set! (regs : Array UInt64) (d : Nat) (v : UInt64) : (regs.set! d v).size = regs.size := by
  rw [Array.set!_eq_setIfInBounds, Array.size_setIfInBounds]

theorem nop_view (p : PackedIrProg) (sys : SyscallHandler) {st : PackedIrState} (hz : ¬ st.vm.cu ≤ 0) :
    stepOpView p sys (.nop 1) { st with coldMidBlock := false } false =
      .cont { st with vm := { st.vm with cu := st.vm.cu - 1, pc := st.vm.pc + 1 }, coldMidBlock := false } := by
  have h1 : ¬ st.vm.cu.toInt < ((1 : Nat) : Int) := by
    rw [Int64.le_iff_toInt_le, Int64.toInt_zero] at hz; omega
  show stepMacroCond { st with coldMidBlock := false } 1 _ _ = _
  unfold stepMacroCond
  rw [show Nat.max 1 1 = 1 from rfl]
  dsimp only
  rw [ite_eq_right h1, ite_eq_left (Nat.le_refl 1)]
  rfl

/-- The outcomes a word of a run can have. -/
def WordOut (st : PackedIrState) : PackedStepOutcome → Prop
  | .cont st' => ¬ st.vm.cu ≤ 0 ∧ Straightened st st'
  | .halt code _ => code ≠ .ok
  | _ => False

theorem wordOut_cont {st st' : PackedIrState} (h : ¬ st.vm.cu ≤ 0) (h' : Straightened st st') : WordOut st (.cont st') := ⟨h, h'⟩
theorem wordOut_halt {st : PackedIrState} {code : ExitCode} {vm : VmState} (h : code ≠ .ok) : WordOut st (.halt code vm) := h

theorem ColdTok.step {p : PackedIrProg} {tok : Token} (h : ColdTok p.version tok) (sys : SyscallHandler)
    (st : PackedIrState) : WordOut st (stepToken p sys tok st false) := by
  by_cases hz : st.vm.cu ≤ 0
  · rw [stepToken, ite_eq_left hz]; exact wordOut_halt (by decide)
  rw [stepToken, ite_eq_right hz]
  cases h with
  | nop =>
    rw [show decodeCold nopTok = .nop 1 by decide +kernel, nop_view p sys hz]
    exact wordOut_cont hz ⟨rfl, rfl, rfl, rfl, extMemLayoutEq_refl _⟩
  | @insn i tok hi he =>
    rw [decode_encodeColdInsn _ _ (hi.fits he) he]
    cases i <;> first
      | (simp only [encodeColdInsn, reduceCtorEq] at he; done)
      | skip
    all_goals
      simp only [IrOpView.ofInsn, stepOpView]
      first
        | exact wordOut_cont hz ⟨rfl, size_set! _ _ _, rfl, rfl, extMemLayoutEq_refl _⟩
        | (split <;> rename_i heq <;> first
            | exact wordOut_halt (by decide)
            | exact wordOut_cont hz ⟨rfl, size_set! _ _ _, rfl, rfl, extMemLayoutEq_refl _⟩
            | exact wordOut_cont hz ⟨rfl, rfl, rfl, rfl, extMemLayoutEq_guestMem_storeWithCfg heq⟩)

/-- What the words of a finished run leave alone in the guest, and what they charge. -/
structure Ran (st st' : PackedIrState) (k : Nat) : Prop where
  cu     : st'.vm.cu.toInt + k = st.vm.cu.toInt
  size   : st'.vm.regs.size = st.vm.regs.size
  frames : st'.vm.frames = st.vm.frames
  cold   : st.coldMidBlock = false → st'.coldMidBlock = false
  layout : ExtMemLayoutEq st.vm.mem st'.vm.mem

/-- No word of a run is an `exit`, so none ends it with `ok`. -/
theorem runToks_not_ok {p : PackedIrProg} (sys : SyscallHandler) : ∀ {toks : List Token} {st : PackedIrState} {code : ExitCode} {vm : VmState},
    (∀ t ∈ toks, ColdTok p.version t) → runToks p sys toks st = .halt code vm → code ≠ .ok := by
  intro toks
  induction toks with
  | nil => intro _ _ _ _ h; cases h
  | cons tok rest ih =>
    intro st code vm ht h
    have hg := (ht tok List.mem_cons_self).step sys st
    rw [runToks] at h
    cases ho : stepToken p sys tok st false with
    | cont st1 => rw [ho] at h; exact ih (fun t h' => ht t (List.mem_cons_of_mem _ h')) h
    | halt c v => rw [ho] at h hg; cases h; exact hg
    | contSpan => rw [ho] at h; cases h
    | haltSpan => rw [ho] at h; cases h

theorem replay_not_ok {p : PackedIrProg} (sys : SyscallHandler) : ∀ {toks : List Token} {st : PackedIrState} {code : ExitCode} {vm : VmState},
    (∀ t ∈ toks, ColdTok p.version t) → replay p sys toks st = .halt code vm → code ≠ .ok := by
  intro toks
  induction toks with
  | nil => intro _ _ _ _ h; cases h; decide
  | cons tok rest ih =>
    intro st code vm ht h
    have hg := (ht tok List.mem_cons_self).step sys st
    rw [replay] at h
    cases ho : stepToken p sys tok st false with
    | cont st1 => rw [ho] at h; exact ih (fun t h' => ht t (List.mem_cons_of_mem _ h')) h
    | halt c v => rw [ho] at h hg; cases h; exact hg
    | contSpan => rw [ho] at h; cases h; decide
    | haltSpan => rw [ho] at h; cases h; decide

theorem runToks_ran {p : PackedIrProg} (sys : SyscallHandler) : ∀ {toks : List Token} {st st' : PackedIrState},
    (∀ t ∈ toks, ColdTok p.version t) → runToks p sys toks st = .cont st' → Ran st st' toks.length := by
  intro toks
  induction toks with
  | nil =>
    intro st st' _ h
    cases h
    exact ⟨by simp, rfl, rfl, id, extMemLayoutEq_refl _⟩
  | cons tok rest ih =>
    intro st st' ht h
    have hg := (ht tok List.mem_cons_self).step sys st
    rw [runToks] at h
    cases ho : stepToken p sys tok st false with
    | cont st1 =>
      rw [ho] at h hg
      obtain ⟨hz, g⟩ : _ ∧ Straightened st st1 := hg
      have r := ih (fun t h' => ht t (List.mem_cons_of_mem _ h')) h
      have hpos : (1 : Int64) ≤ st.vm.cu := Int64.le_iff_toInt_le.mpr (by
        rw [Int64.le_iff_toInt_le, Int64.toInt_zero] at hz
        rw [show (1 : Int64).toInt = 1 by decide]; omega)
      have hcu : st1.vm.cu.toInt = st.vm.cu.toInt - 1 := by
        rw [g.cu, Int64.toInt_sub_of_le _ _ (by decide) hpos, show (1 : Int64).toInt = 1 by decide]
      have hr := r.cu
      exact ⟨by rw [List.length_cons]; omega, r.size.trans g.size, r.frames.trans g.frames, fun _ => r.cold g.cold,
        extMemLayoutEq_trans g.layout r.layout⟩
    | halt => rw [ho] at h; cases h
    | contSpan => rw [ho] at h; cases h
    | haltSpan => rw [ho] at h; cases h

/-! ## The stream in the image -/

/-- **A reference stream.** `toks` is the run at image offset `rp`, over the dictionary at `pool`, whose word
    0 is the end mark. -/
inductive StreamAt (img : ByteArray) (pool : Nat) : List Token → Nat → Prop
  | stop {rp rp' : Nat} : RefAt img rp 0 rp' → CodeBuf.SliceAt img pool [0] → StreamAt img pool [] rp
  | next {tok : Token} {rest : List Token} {rp i rp' : Nat} :
      RefAt img rp i rp' → TokAt img (pool + 8 * i) tok → StreamAt img pool rest rp' →
      StreamAt img pool (tok :: rest) rp

section

variable {arch : X64Arch} {ver : Version} {a : X64Abi} {sys : SyscallHandler}
  {H : HostCallContract ver arch.profile (oracleEnv a) sys} {cfg : AgaveConfig} {img : ByteArray} {off : UInt32 → Nat} {n : Nat}
  {pool tl ts epi : UInt32} {mid : Option X64ColdMidConfig} {dict bias k0 kD : Nat} {p : Nat} {G : List Fact} {E s : State}
  {HL : HostLayout} {md rf cu rd : BitVec 64} {prof : Profile} {m : GuestMem} {R : Nat → UInt64} {pc : Nat}

/-- Where a run stops that does not get to its next word: behind the last word, or out of compute. -/
theorem loop_stop (P : ColdPlace a p) (hG : StackFacts p G) (C : CoreAt img off n pool tl ts epi mid dict bias k0 kD)
    (hpool : off pool < img.size) {rp rp' i : Nat} (hr : RefAt img rp i rp')
    (h : Cold ver cfg prof a img p G E HL m R pc md rf cu (a.codeBase.add rp) (off (lid n 0)) s) {op : UInt8}
    (hop : CodeBuf.SliceAt img (off pool + 8 * i) [op]) (hmd : md ≠ 1#64) {v : Int64} (hv : 1 < md.toNat ∨ cu = v.toBitVec)
    (hstop : op = 0 ∨ (¬ 1 < md.toNat ∧ v ≤ 0)) :
    ExecReach prof s (Cold ver cfg prof a img p G E HL m R pc md rf cu (a.codeBase.add rp')
      (off (lid n (if 1 < md.toNat then 9 else 10)))) := by
  have z := P.runIn h.env
  have L := h.regs
  refine ExecReach.trans (fetch_run z h.codeR (h.run P) C.fetch C.l27 C.index C.l26 (C.inside 27 (by decide) (by decide))
    hpool L.rdi hr) fun s1 h1 => ?_
  refine (meter_run z h.codeR C.meter h1 L.r8 (hv.imp id fun e => L.r15.trans e) rfl hop fun _ => hmd).mono fun s2 h2 => ?_
  dsimp only at h2
  have hm0 : ¬ 1 < md.toNat → md = 0#64 := fun hm => by
    apply BitVec.eq_of_toNat_eq
    have : md.toNat ≠ 1 := fun e => hmd (BitVec.eq_of_toNat_eq e)
    show md.toNat = 0; omega
  have fin : ∀ j, CS a 0 (p + 40) true s (off (lid n j)) { s.cpu.gpr with
        rax := BitVec.ofNat 64 i, rdi := a.codeBase.add rp', rdx := a.codeBase.add (off pool + 8 * i),
        r10 := BitVec.ofNat 64 op.toNat } (coldF HL G R) s2 →
      Cold ver cfg prof a img p G E HL m R pc md rf cu (a.codeBase.add rp') (off (lid n j)) s2 := fun j hj =>
    h.of_cs P hG hj ⟨L.rbx, L.rsp, L.rsi, L.r8, L.r9, L.r15, rfl⟩ (coldF_regs HL G R) fun _ hf _ => hf
  unfold meterNext at h2
  by_cases hm : 1 < md.toNat
  · rw [ite_eq_left hm, ite_eq_left (hstop.resolve_right fun h => h.1 hm)] at h2
    rw [ite_eq_left hm]
    exact fin 9 h2
  · rw [ite_eq_right hm] at h2 ⊢
    by_cases hv0 : v ≤ 0
    · rw [ite_eq_left hv0] at h2; exact fin 10 h2
    · rw [ite_eq_right hv0, ite_eq_left (hstop.resolve_right fun h => hv0 h.2), ite_eq_left (hm0 hm)] at h2
      exact fin 10 h2

/-- From the step-to-next label back to the loop head. -/
theorem again_cold (P : ColdPlace a p) (hG : StackFacts p G) (C : CoreAt img off n pool tl ts epi mid dict bias k0 kD)
    (hmd : md ≠ 1#64) (h : Cold ver cfg prof a img p G E HL m R pc md rf cu rd (off (lid n 28)) s) :
    ExecReach prof s (Cold ver cfg prof a img p G E HL m R pc md rf cu rd (off (lid n 0))) := by
  have L := h.regs
  refine (again_run (P.runIn h.env) C.next (h.run P) fun _ e => hmd (L.r8.symm.trans e)).mono fun s1 h1 => ?_
  rw [ite_eq_right fun e => hmd (L.r8.symm.trans e)] at h1
  exact h.of_cs P hG h1 L (coldF_regs HL G R) fun _ hf _ => hf

/-- **One word, loop head to loop head.** -/
theorem word_step (Rd : Ready arch H cfg img off n pool tl ts epi mid dict bias k0 kD p G E) {prog : PackedIrProg}
    (hver : prog.version = ver) (hcfg : prog.cfg = cfg) {tok : Token} (ht : ColdTok ver tok) {st : PackedIrState}
    (hsz : 11 ≤ st.vm.regs.size) (hmd : md ≠ 1#64) {rp rp' i : Nat} (hr : RefAt img rp i rp')
    (hT : TokAt img (off pool + 8 * i) tok) (hpos : ¬ st.vm.cu ≤ 0) {β : Int} (hrng : -2 ^ 62 < st.vm.cu.toInt - β ∧ st.vm.cu.toInt - β < 2 ^ 63)
    (hmode : 1 < md.toNat ∨ β = 0)
    (h : Cold ver cfg arch.profile a img p G E HL st.vm.mem (regOf st.vm) st.vm.pc md rf cu (a.codeBase.add rp) (off (lid n 0)) s)
    (hcu : backCu md rf cu = BitVec.ofInt 64 (st.vm.cu.toInt - β)) :
    X64Arch.OReach arch H s (fun s' => (match stepToken prog sys tok st false with
      | .cont st' => ∃ HL', HL'.flatPtr = HL.flatPtr ∧ Cold ver cfg arch.profile a img p G E HL' st'.vm.mem (regOf st'.vm)
          st'.vm.pc md (payRf md rf) (payCu md cu) (a.codeBase.add rp') (off (lid n 0)) s'
      | .halt code vm => Told a β code vm s'
      | _ => False) ∨ Dead a (st.vm.cu.toInt - 1 - β) s') := by
  have hpos1 : 1 ≤ st.vm.cu.toInt := Int64.lt_iff_toInt_lt.mp (Int64.not_le.mp hpos)
  have hfund : Funded md cu := by
    by_cases hm : 1 < md.toNat
    · exact Or.inl hm
    · refine Or.inr ⟨st.vm.cu, ?_, hpos⟩
      rw [show st.vm.cu.toBitVec = BitVec.ofInt 64 (st.vm.cu.toInt - β) by
        rw [hmode.resolve_left hm, Int.sub_zero]; exact BitVec.ofInt_toInt.symm, ← hcu]
      unfold backCu; rw [ite_eq_right hm]
  have hW := hT.word
  refine X64Arch.OReach.trans (lift_exec (to_decode Rd.place Rd.core Rd.poolIn hr h hfund (fun _ => hmd) hW ht.opc_ne)) fun s1 h1 => ?_
  have hstep : stepToken prog sys tok st false =
      stepOpView prog sys (decodeCold tok) { st with coldMidBlock := false } false := by
    simp only [stepToken, hpos, ↓reduceIte]
  rw [hstep]
  cases ht with
  | nop =>
    have hf : unpackColdWord nopTok.1 = ⟨coldOpcNop, 0, 0, 0, 0⟩ := unpack_packColdWord _ _ _ _ _ zero16 zero16
    rw [hf] at hW
    rw [show (unpackColdWord nopTok.1).opc = coldOpcNop by rw [hf]] at h1
    rw [show decodeCold nopTok = .nop 1 by decide +kernel, nop_view prog sys hpos]
    refine lift_exec (ExecReach.trans (nop_step Rd.place Rd.stk Rd.core h hW h1) fun s2 h2 => ?_)
    exact (again_cold Rd.place Rd.stk Rd.core hmd h2).mono fun s3 h3 => .inl ⟨HL, rfl, h3⟩
  | @insn i tok hi he =>
    subst hver
    rw [decode_encodeColdInsn _ _ (hi.fits he) he]
    refine X64Arch.OReach.trans (insn_step Rd rfl hcfg hi he (st := { st with coldMidBlock := false }) hsz false h hpos1 hrng hcu hT h1)
      fun s2 h2 => ?_
    unfold Stepped at h2
    rcases h2 with h2 | h2
    rotate_left
    · exact X64Arch.OReach.refl (.inr h2)
    split at h2
    · rename_i heq
      obtain ⟨HL', e, h2⟩ := h2
      rw [heq]
      exact lift_exec ((again_cold Rd.place Rd.stk Rd.core hmd h2).mono fun s3 h3 => .inl ⟨HL', e, h3⟩)
    · rename_i heq
      rw [heq]
      exact X64Arch.OReach.refl (.inl h2)
    · exact h2.elim

theorem back_pos {st : PackedIrState} {k : Nat} (h : ((k + 1 : Nat) : Int) ≤ st.vm.cu.toInt) : ¬ st.vm.cu ≤ 0 := by
  rw [Int64.le_iff_toInt_le, Int64.toInt_zero]; omega

/-- A continuing prefix leaves at least one word and the adjusted next balance is
    negative. The host returns out of compute. The remaining opcode and any host refusal
    are unspecified. -/
def Cut (a : X64Abi) (p : PackedIrProg) (sys : SyscallHandler) (β : Int) (toks : List Token) (st : PackedIrState) (s : State) : Prop :=
  ∃ done rest st1, toks = done ++ rest ∧ rest ≠ [] ∧ runToks p sys done st = .cont st1 ∧ Dead a (st1.vm.cu.toInt - 1 - β) s

/-- An early return requires a strict shortfall against the full stream
    after the debit. Each token of the continuing prefix costs one unit. -/
theorem Cut.shortfall {prog : PackedIrProg} {β : Int} {toks : List Token} {st : PackedIrState}
    (h : Cut a prog sys β toks st s) (valid : ∀ t ∈ toks, ColdTok prog.version t) :
    st.vm.cu.toInt - β < (toks.length : Int) := by
  obtain ⟨done, rest, st1, split, nonempty, ran, neg, -⟩ := h
  have cost := (runToks_ran sys (fun t ht => valid t (by
    rw [split]
    exact List.mem_append_left _ ht)) ran).cu
  have := List.length_pos_iff.mpr nonempty
  rw [split, List.length_append]
  omega

/-- From the loop head with guest funding for all words, account for a native
    deficit of `β` units. The result admits both adjusted halts and early exhaustion. -/
theorem cold_run (Rd : Ready arch H cfg img off n pool tl ts epi mid dict bias k0 kD p G E) {prog : PackedIrProg}
    (hver : prog.version = ver) (hcfg : prog.cfg = cfg) (hm : 1 < md.toNat) {β : Int} {toks : List Token} {rp : Nat}
    (hS : StreamAt img (off pool) toks rp) : ∀ {st : PackedIrState} {HL : HostLayout} {rf cu : BitVec 64} {s : State},
    (∀ t ∈ toks, ColdTok ver t) → 11 ≤ st.vm.regs.size → (toks.length : Int) ≤ st.vm.cu.toInt →
    -2 ^ 62 < st.vm.cu.toInt - toks.length - β ∧ st.vm.cu.toInt - β < 2 ^ 63 →
    Cold ver cfg arch.profile a img p G E HL st.vm.mem (regOf st.vm) st.vm.pc md rf cu (a.codeBase.add rp) (off (lid n 0)) s →
    backCu md rf cu = BitVec.ofInt 64 (st.vm.cu.toInt - β) →
    X64Arch.OReach arch H s (fun s' => (match runToks prog sys toks st with
      | .cont st' => ∃ HL' rd', HL'.flatPtr = HL.flatPtr ∧
          Cold ver cfg arch.profile a img p G E HL' st'.vm.mem (regOf st'.vm) st'.vm.pc md (rf - BitVec.ofNat 64 toks.length) cu rd'
            (off (lid n 9)) s'
      | .halt code vm => Told a β code vm s'
      | _ => False) ∨ Cut a prog sys β toks st s') := by
  have hmd : md ≠ 1#64 := fun e => by rw [e] at hm; exact absurd hm (by decide)
  induction hS with
  | @stop rp rp' hr h0 =>
    intro st HL rf cu s _ _ _ _ h hcu
    have hop : CodeBuf.SliceAt img (off pool + 8 * 0) [0] := h0
    refine lift_exec ((loop_stop Rd.place Rd.stk Rd.core Rd.poolIn hr h hop hmd (v := st.vm.cu) (.inl hm) (Or.inl rfl)).mono
      fun s' h' => .inl ⟨HL, a.codeBase.add rp', rfl, ?_⟩)
    rw [ite_eq_left hm] at h'
    rw [List.length_nil, show rf - BitVec.ofNat 64 0 = rf from BitVec.sub_zero _]; exact h'
  | @next tok rest rp i rp' hr hT hS ih =>
    intro st HL rf cu s htoks hsz hlen hrng h hcu
    have ht := htoks tok List.mem_cons_self
    have hz : ¬ st.vm.cu ≤ 0 := back_pos hlen
    refine X64Arch.OReach.trans (word_step Rd hver hcfg ht hsz hmd hr hT hz ⟨by omega, hrng.2⟩ (.inl hm) h hcu) fun s1 h1 => ?_
    have hg := ColdTok.step (p := prog) (hver ▸ ht) sys st
    rw [List.length_cons] at hlen hrng ⊢
    rcases h1 with h1 | ⟨h1, h2⟩
    rotate_left
    · exact X64Arch.OReach.refl (.inr ⟨[], _, st, rfl, List.cons_ne_nil _ _, rfl, h1, h2⟩)
    cases ho : stepToken prog sys tok st false with
    | cont st' =>
      rw [ho] at h1 hg
      obtain ⟨HL1, e1, h1⟩ := h1
      obtain ⟨-, g1, g2, -, -, -⟩ : _ ∧ Straightened st st' := hg
      have hrun : runToks prog sys (tok :: rest) st = runToks prog sys rest st' := by simp only [runToks, ho]
      have g1' : st'.vm.cu.toInt = st.vm.cu.toInt - 1 := by rw [g1]; exact Arm64SliceSim.cu_pred_toInt (by omega)
      rw [hrun]
      refine X64Arch.OReach.mono (ih (fun t ht => htoks t (List.mem_cons_of_mem _ ht)) (by rw [g2]; exact hsz) (by omega) (by omega) h1
        (by rw [pay_back, hcu, g1', ofInt_pred]; exact congrArg _ (by omega))) fun s2 h2 => ?_
      have e : payRf md rf - BitVec.ofNat 64 rest.length = rf - BitVec.ofNat 64 (rest.length + 1) := by
        unfold payRf; rw [ite_eq_left hm, BitVec.sub_sub, Nat.add_comm, BitVec.ofNat_add]
      have epay : payCu md cu = cu := by unfold payCu; rw [ite_eq_left hm]
      rcases h2 with h2 | ⟨l1, r, st1, e1, e2, e3, h3⟩
      rotate_left
      · exact .inr ⟨tok :: l1, r, st1, by rw [e1]; rfl, e2, by simp only [runToks, ho]; exact e3, h3⟩
      left
      revert h2
      cases runToks prog sys rest st' with
      | cont st2 =>
        rintro ⟨HL2, rd2, e2, h2⟩
        rw [e, epay] at h2
        exact ⟨HL2, rd2, e2.trans e1, h2⟩
      | _ => exact id
    | halt code vm =>
      rw [ho] at h1
      have hrun : runToks prog sys (tok :: rest) st = .halt code vm := by simp only [runToks, ho]
      rw [hrun]
      exact X64Arch.OReach.refl (.inl h1)
    | _ => rw [ho] at hg; exact hg.elim

end

#trjitt_verify_axioms ColdTok.step
#trjitt_verify_axioms runToks_ran
#trjitt_verify_axioms word_step
#trjitt_verify_axioms Cut.shortfall
#trjitt_verify_axioms cold_run

end Trjitt.Backend.X64ColdSim
