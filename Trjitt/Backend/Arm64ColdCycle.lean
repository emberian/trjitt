import Trjitt.Backend.Arm64ColdSim

/-!
# A cold run on ARM64

`word_run` is one word of either mode, from the word label. `cold_run` is the induction over a block's reference stream: from the loop
head the host follows `replay`, the guest's run over the words of the stream, to the label of the guest's halt: out of compute,
a division, or an access violation.
-/

namespace Trjitt.Backend.Arm64Cold

open BitVec
open Trjitt.Sbpf Trjitt.Ir Trjitt.Tactics.FrameSpec Trjitt.Tactics.LnsymSim
open Trjitt.Emit.Arm64Encoder Trjitt.Emit.MemAndCallSim Trjitt.Emit.Arm64Stepper Trjitt.Emit.Arm64BranchFrames
open Trjitt.Backend.Arm64Emit Trjitt.Backend.ColdOp Trjitt.Backend.Arm64IsaLemmas Trjitt.Backend.Arm64ProofBase
open Trjitt.Backend.Arm64HostOracle Trjitt.Backend.Arm64SlowMem Trjitt.Backend.Arm64FrameHost Trjitt.Backend.Arm64ExtStepper
open Trjitt.Backend.Arm64Driver (ImageAt)
open Trjitt.Backend.Arm64MemCallProofs (AtWord)
open Trjitt.Backend.X64HostOracle (HostLayout HostSide)
open Trjitt.Backend.X64ColdSim (ColdTok nopTok nop_view StreamAt runToks Straightened upd RefAt WordAt TokAt rhsOf regOf regOf_upd RegsIn aluEval AluFields tag64 tag32 endTag ldxTag stTag zero16 fields_alu64Imm fields_alu64Reg fields_alu32Imm
  fields_alu32Reg fields_lddw fields_endian fields_ldx fields_stx fields_stImm coldAddr)
open Trjitt.Backend.Arm64OpSimAlu (zext32_sext)
open Trjitt.Backend.Arm64ByteOrder (rev16_low rev32_eq rev64_eq)
open Trjitt.Backend.BitVecBridges

set_option maxHeartbeats 400000
set_option autoImplicit false

section
variable {ver : Version} {env : HostEnv} {sys : SyscallHandler} {H : HostCallContract ver env sys} {g : HostSide} {sp fb lr dep : BitVec 64} {HL : HostLayout} {m : GuestMem}
  {R : Nat → UInt64} {E : Memory} {s t : ArmState}
  {base : BitVec 64} {img : ByteArray} {T : UInt32 → Nat} {n : Nat} {P : Par} {G G' : Regs} {pc : Nat} {md rf cu rd : BitVec 64} {k : Nat}

theorem word_fields {tok : Token} (ht : ColdTok ver tok) : (unpackColdWord tok.1).dst.toNat < 11 ∧ ((((unpackColdWord tok.1).opc &&& coldFlagReg) == 0) = false → (unpackColdWord tok.1).src.toNat < 11) := by
  cases ht with
  | nop => rw [show unpackColdWord nopTok.1 = ⟨coldOpcNop, 0, 0, 0, 0⟩ from unpack_packColdWord _ _ _ _ _ zero16 zero16]; decide
  | @insn i tok hi he =>
    obtain ⟨w, lit⟩ := tok
    cases i with
    | alu64Imm op d im =>
      have hd : d.toNat < 11 := hi
      have h := (fields_alu64Imm (by omega) he).1
      exact ⟨by rw [h.dst]; exact hd, fun e => by rw [h.form] at e; cases e⟩
    | alu32Imm op d im =>
      have hd : d.toNat < 11 := hi
      have h := (fields_alu32Imm (by omega) he).1
      exact ⟨by rw [h.dst]; exact hd, fun e => by rw [h.form] at e; cases e⟩
    | alu64Reg op d x =>
      obtain ⟨hd, hr⟩ : d.toNat < 11 ∧ x.toNat < 11 := hi
      have h := fields_alu64Reg (by omega) (by omega) he
      exact ⟨by rw [h.1.dst]; exact hd, fun _ => by rw [h.2]; exact hr⟩
    | alu32Reg op d x =>
      obtain ⟨hd, hr⟩ : d.toNat < 11 ∧ x.toNat < 11 := hi
      have h := fields_alu32Reg (by omega) (by omega) he
      exact ⟨by rw [h.1.dst]; exact hd, fun _ => by rw [h.2]; exact hr⟩
    | lddw d v =>
      have hd : d.toNat < 11 := hi
      rw [(fields_lddw (by omega) he).1]; exact ⟨hd, fun _ => (show (0 : UInt8).toNat < 11 by decide)⟩
    | endian kd d =>
      have hd : d.toNat < 11 := hi
      rw [fields_endian (by omega) he]; exact ⟨hd, fun _ => (show (0 : UInt8).toNat < 11 by decide)⟩
    | ldx wd d x o =>
      obtain ⟨hd, hr⟩ : d.toNat < 11 ∧ x.toNat < 11 := hi
      rw [fields_ldx (by omega) (by omega) he]; exact ⟨hd, fun _ => hr⟩
    | stx wd d x o =>
      obtain ⟨hd, hr⟩ : d.toNat < 11 ∧ x.toNat < 11 := hi
      rw [fields_stx (by omega) (by omega) he]; exact ⟨hd, fun _ => hr⟩
    | stImm wd d o im =>
      have hd : d.toNat < 11 := hi
      rw [fields_stImm (by omega) he]; exact ⟨hd, fun _ => (show (0 : UInt8).toNat < 11 by decide)⟩
    | _ => exact absurd he (by simp [encodeColdInsn])

/-- The host at the word label, with the word's address in `x15`. -/
def AtWordLabel (ver : Version) (env : HostEnv) (sp fb lr dep : BitVec 64) (E : Memory) (base : BitVec 64) (img : ByteArray) (HL : HostLayout) (m : GuestMem) (R : Nat → UInt64)
    (pc : Nat) (md rf cu rd : BitVec 64) (q k : Nat) (t : ArmState) : Prop :=
  ∃ G, On base img k ⟨G, noF, t.mem⟩ t ∧ Loop env sp fb dep pc md rf cu G ∧ G 1#5 = rd ∧ G 15#5 = base + BitVec.ofNat 64 q ∧ Held ver env sp fb lr HL m R E t

/-- **One decoded word**, whatever the host's meter `mc`. -/
theorem op_run (hs : ServesFaults H) (C : CoreAt base img T n P) (I : ImageAt env base img) (g0 : Ground env sp fb) (Hp : Helps ver base img (T P.tl) (T P.ts)) {prog : PackedIrProg}
    (hver : prog.version = ver) (hgap : prog.cfg.enableStackFrameGaps = false) {tok : Token} (ht : ColdTok ver tok) {st : PackedIrState} (hsz : 11 ≤ st.vm.regs.size) {mc : BitVec 64}
    {q : Nat} (hT : TokAt img q tok) (hpos : ¬ st.vm.cu ≤ 0) (cold : Bool)
    (A : AtOp ver env sp fb lr dep E base img HL st.vm.mem (regOf st.vm) st.vm.pc md rf mc rd q (unpackColdWord tok.1) (T (lid n 5) + 1) G t) :
    OGo H g t (SteppedAt ver env sp fb lr dep E base img T n HL md rf mc rd st (stepToken prog sys tok st cold)) := by
  have hstep : stepToken prog sys tok st cold = stepOpView prog sys (decodeCold tok) { st with coldMidBlock := cold } cold := by simp only [stepToken, hpos, ↓reduceIte]
  rw [hstep]
  cases ht with
  | nop =>
    have hf : unpackColdWord nopTok.1 = ⟨coldOpcNop, 0, 0, 0, 0⟩ := unpack_packColdWord _ _ _ _ _ zero16 zero16
    obtain ⟨b, hv⟩ : ∃ b, stepOpView prog sys (decodeCold nopTok) { st with coldMidBlock := cold } cold = .cont { st with vm := { st.vm with cu := st.vm.cu - 1, pc := st.vm.pc + 1 }, coldMidBlock := b } := by
      rw [show decodeCold nopTok = .nop 1 by decide +kernel]
      have h1 : ¬ st.vm.cu.toInt < ((1 : Nat) : Int) := by rw [Int64.le_iff_toInt_le, Int64.toInt_zero] at hpos; omega
      refine ⟨cold && !prog.isLeader (st.vm.pc + 1), ?_⟩
      show stepMacroCond { st with coldMidBlock := cold } 1 _ _ = _
      unfold stepMacroCond
      rw [show Nat.max 1 1 = 1 from rfl]
      dsimp only
      rw [ite_eq_right h1, ite_eq_left (Nat.le_refl 1)]
      rfl
    rw [hv]
    exact (nop_word C g0 (by rw [hf]) A).lift.mono fun u2 h2 => ⟨rfl, HL, rfl, h2⟩
  | @insn i tok hi he =>
    subst hver
    rw [decode_encodeColdInsn _ _ (hi.fits he) he]
    exact insn_step hs C I g0 Hp rfl hgap hi he (st := { st with coldMidBlock := cold }) hsz cold hT A

/-- **One funded word**, from the word label. -/
theorem word_run (hs : ServesFaults H) (C : CoreAt base img T n P) (I : ImageAt env base img) (g0 : Ground env sp fb) (Hp : Helps ver base img (T P.tl) (T P.ts)) {prog : PackedIrProg}
    (hver : prog.version = ver) (hgap : prog.cfg.enableStackFrameGaps = false) {tok : Token} (ht : ColdTok ver tok) {st : PackedIrState} (hsz : 11 ≤ st.vm.regs.size) (hmd : md ≠ 1#64)
    {q : Nat} (hT : TokAt img q tok) (hpos : ¬ st.vm.cu ≤ 0) (cold : Bool)
    (h : AtWordLabel ver env sp fb lr dep E base img HL st.vm.mem (regOf st.vm) st.vm.pc md rf st.vm.cu.toBitVec rd q (T (lid n 25)) t) :
    OGo H g t (Stepped ver env sp fb lr dep E base img T n HL md rf rd st (stepToken prog sys tok st cold)) := by
  obtain ⟨G, on, L, h1, h15, Hd⟩ := h
  obtain ⟨hd, hr⟩ := word_fields ht
  refine OGo.trans (to_decode C I g0 on L h1 Hd hmd hpos h15 hT.word ht.opc_ne hd hr).lift fun u ⟨G', A⟩ => ?_
  exact (op_run hs C I g0 Hp hver hgap ht hsz hT hpos cold A).mono fun _ h => h.meter

/-- The label a halt of a cold run ends at. -/
def HaltLabel (code : ExitCode) (j : Nat) : Prop := code = .outOfCompute ∧ j = 10 ∨ code = .accessViolation ∧ j = 14 ∨ code = .divByZeroOrOverflow ∧ (j = 11 ∨ j = 12)

/-- From the loop head to the word label. -/
theorem to_word (C : CoreAt base img T n P) (I : ImageAt env base img) (g0 : Ground env sp fb) {rp rp' i : Nat} (hr : RefAt img rp i rp')
    (h : Cold ver env sp fb lr dep E base img HL m R pc md rf cu (base + BitVec.ofNat 64 rp) (T (lid n 0)) t) :
    Go t (AtWordLabel ver env sp fb lr dep E base img HL m R pc md rf cu (base + BitVec.ofNat 64 rp') (4 * T P.pool + 8 * i) (T (lid n 25))) := by
  obtain ⟨G, on, L, h1, Hd⟩ := h
  refine (fetch_run I g0.wf Hd.image C.fetch C.word hr on h1).mono fun u ⟨G', hu, e1, e15, hs⟩ => ?_
  exact ⟨G', hu.weak (fun _ => rfl) hu.mem.symm (fun _ _ h => h), L.same hs (by decide), e1, e15, Hd.congr g0 hu.mem⟩

/-- **Out of the loop**: out of compute, or at the end mark of a block's run. -/
theorem leave_loop (C : CoreAt base img T n P) (I : ImageAt env base img) (g0 : Ground env sp fb) {q : Nat} {op : UInt8} (hop : CodeBuf.SliceAt img q [op]) (hmd : md ≠ 1#64) {v : Int64}
    (hstop : v ≤ 0 ∨ op = 0 ∧ md = 0#64) (h : AtWordLabel ver env sp fb lr dep E base img HL m R pc md rf v.toBitVec rd q (T (lid n 25)) t) :
    Go t (Cold ver env sp fb lr dep E base img HL m R pc md rf v.toBitVec rd (T (lid n 10))) := by
  obtain ⟨G, on, L, h1, h15, Hd⟩ := h
  have hb : Memory.read_bytes 1 (base + BitVec.ofNat 64 q) t.mem = op.toBitVec := read_image I g0.wf Hd.image (n := 1) (by decide) (by
    rw [show (ZellicX86.toBytesLE op.toBitVec 1).map Trjitt.Emit.X64Encoder.byteToU8 = [op] from congrArg (fun x => [x]) (UInt8.eq_of_toBitVec_eq (by
      show (op.toBitVec >>> (8 * 0)).setWidth 8 = _
      simp))]
    exact hop)
  refine (meter_run C.meter on h15 hb (by rw [show (Sy.G _ 3#5) = _ from L.md]; exact hmd) L.cu).mono fun u ⟨G1, _, hu⟩ => ?_
  have fin : On base img (T (lid n 10)) ⟨G1, noF, t.mem⟩ u ∧ Same [5#5] G G1 → Cold ver env sp fb lr dep E base img HL m R pc md rf v.toBitVec rd (T (lid n 10)) u := fun ⟨hu, hs⟩ =>
    ⟨G1, hu.weak (fun _ => rfl) hu.mem.symm (fun _ _ h => h), L.same hs (by decide), (hs _ (by decide)).trans h1, Hd.congr g0 hu.mem⟩
  by_cases hv : v ≤ 0
  · rw [ite_eq_left hv] at hu; exact fin hu
  · obtain ⟨h0, h3⟩ := hstop.resolve_left hv
    rw [ite_eq_right hv, ite_eq_left h0, ite_eq_right (fun h => h.2 (by rw [show (Sy.G _ 3#5) = _ from L.md]; exact h3))] at hu
    exact fin hu

/-- **A cold run** of a block's words: it ends where the guest's run over them does. -/
theorem cold_run (hs : ServesFaults H) (C : CoreAt base img T n P) (I : ImageAt env base img) (g0 : Ground env sp fb) (Hp : Helps ver base img (T P.tl) (T P.ts)) {prog : PackedIrProg}
    (hver : prog.version = ver) (hgap : prog.cfg.enableStackFrameGaps = false) {toks : List Token} {rp : Nat} (hS : StreamAt img (4 * T P.pool) toks rp) :
    ∀ {st : PackedIrState} {HL : HostLayout} {t : ArmState}, (∀ t ∈ toks, ColdTok ver t) → 11 ≤ st.vm.regs.size →
    Cold ver env sp fb lr dep E base img HL st.vm.mem (regOf st.vm) st.vm.pc 0#64 rf st.vm.cu.toBitVec (base + BitVec.ofNat 64 rp) (T (lid n 0)) t →
    OGo H g t (fun t' => ∃ code vm HL' m' rd' j, replay prog sys toks st = .halt code vm ∧ HaltLabel code j ∧
      Cold ver env sp fb lr dep E base img HL' m' (regOf vm) vm.pc 0#64 rf vm.cu.toBitVec rd' (T (lid n j)) t') := by
  induction hS with
  | @stop rp rp' hr h0 =>
    intro st HL t _ _ h
    refine (Go.trans (to_word C I g0 hr h) fun u hu => leave_loop C I g0 (op := 0) h0 (by decide) (.inr ⟨rfl, rfl⟩) hu).lift.mono fun u hu => ?_
    exact ⟨_, _, HL, _, _, 10, rfl, .inl ⟨rfl, rfl⟩, hu⟩
  | @next tok rest rp i rp' hr hT _ ih =>
    intro st HL t htoks hsz h
    have ht := htoks tok List.mem_cons_self
    refine OGo.trans (to_word C I g0 hr h).lift fun u hu => ?_
    by_cases hz : st.vm.cu ≤ 0
    · have hrun : replay prog sys (tok :: rest) st = .halt .outOfCompute st.vm := by simp only [replay, stepToken, hz, ↓reduceIte]
      exact (leave_loop C I g0 hT.word.opc (by decide) (.inl hz) hu).lift.mono fun u2 hu2 => ⟨_, _, HL, _, _, 10, hrun, .inl ⟨rfl, rfl⟩, hu2⟩
    refine OGo.trans (word_run hs C I g0 Hp hver hgap ht hsz (by decide) hT hz false hu) fun u2 h2 => ?_
    have hg := Trjitt.Backend.X64ColdSim.ColdTok.step (p := prog) (hver ▸ ht) sys st
    cases ho : stepToken prog sys tok st false with
    | cont st' =>
      rw [ho] at h2 hg
      obtain ⟨HL1, -, h2⟩ := h2
      obtain ⟨-, -, g2, -, -, -⟩ : _ ∧ Straightened st st' := hg
      have hrun : replay prog sys (tok :: rest) st = replay prog sys rest st' := by simp only [replay, ho]
      rw [hrun]
      refine OGo.trans (again_run C.next g0 h2).lift fun u3 h3 => ?_
      rw [ite_eq_right (fun h => absurd h.2 (by decide))] at h3
      exact ih (fun t ht => htoks t (List.mem_cons_of_mem _ ht)) (by rw [g2]; exact hsz) h3
    | halt code vm =>
      rw [ho] at h2
      obtain ⟨e1, e2, e3, HL', j, hj, h2⟩ := h2
      have hrun : replay prog sys (tok :: rest) st = .halt code vm := by simp only [replay, ho]
      refine ⟨0, u2, .zero _, code, vm, HL', st.vm.mem, base + BitVec.ofNat 64 rp', j, hrun, ?_, ?_⟩
      · rcases hj with ⟨a, b⟩ | ⟨a, b⟩
        · exact .inr (.inl ⟨a, b⟩)
        · exact .inr (.inr ⟨a, b⟩)
      · rw [show regOf vm = regOf st.vm from by unfold regOf; rw [e1], e2]; exact h2
    | _ => rw [ho] at hg; exact hg.elim

end

#trjitt_verify_axioms word_run
#trjitt_verify_axioms cold_run

end Trjitt.Backend.Arm64Cold
