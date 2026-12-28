import Trjitt.Backend.Arm64ColdText
import Trjitt.Backend.X64ColdSliceGuest

/-!
# The cold replay of a slice, on ARM64

A slice whose window check failed for good leaves the hot code for a stub that runs the slice's words on the shared stepper. The block has been paid
for, so this run does not touch the host's meter: `x4` holds the units still owed, and a word that traps gives them back. `replay_run` is the run over the
words, `replay_back` the return to the stub with the guest in its registers.
-/

namespace Trjitt.Backend.Arm64Cold
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

open BitVec
open Trjitt.Sbpf Trjitt.Ir Trjitt.Tactics.FrameSpec Trjitt.Tactics.LnsymSim
open Trjitt.Emit.Arm64Encoder Trjitt.Emit.MemAndCallSim Trjitt.Emit.Arm64Stepper Trjitt.Emit.Arm64BranchFrames
open Trjitt.Backend.Arm64Emit Trjitt.Backend.Arm64ColdStepper Trjitt.Backend.ColdOp Trjitt.Backend.Arm64IsaLemmas Trjitt.Backend.Arm64ProofBase
open Trjitt.Backend.Arm64HostOracle Trjitt.Backend.Arm64SlowMem Trjitt.Backend.Arm64FrameHost Trjitt.Backend.Arm64ExtStepper
open Trjitt.Backend.Arm64Driver (ImageAt)
open Trjitt.Backend.Arm64MemCallProofs (AtWord)
open Trjitt.Backend.X64HostOracle (HostLayout HostSide)
open Trjitt.Backend.X64ColdSim (ColdTok StreamAt runToks Straightened RefAt TokAt regOf)
open Trjitt.Backend.BitVecBridges

set_option maxHeartbeats 400000
set_option autoImplicit false

section
variable {ver : Version} {env : HostEnv} {sys : SyscallHandler} {H : HostCallContract ver env sys} {g : HostSide} {sp fb lr dep : BitVec 64} {HL : HostLayout} {m : GuestMem}
  {R : Nat → UInt64} {E : Memory} {s t : ArmState}
  {base : BitVec 64} {img : ByteArray} {T : UInt32 → Nat} {n : Nat} {P : Par} {G G' : Regs} {pc : Nat} {rf mc rd : BitVec 64} {k : Nat}

/-- **The meter of a replay**: a unit less is owed, or the run is over. -/
theorem owe_run (C : CoreAt base img T n P) {z : Sy} (h : On base img (T (lid n 25)) z t) {a : BitVec 64} (ha : z.G 15#5 = a) {op : UInt8}
    (hop : Memory.read_bytes 1 a z.M = op.toBitVec) (hmd : z.G 3#5 = 1#64) :
    Go t (fun t' => ∃ G', G' 5#5 = op.toBitVec.setWidth 64 ∧
      if op = 0 then On base img (T (lid n 9)) ⟨G', noF, z.M⟩ t' ∧ Same [5#5] z.G G' else
      On base img (T (lid n 3)) ⟨G', noF, z.M⟩ t' ∧ G' 4#5 = z.G 4#5 - 1#64 ∧ Same [4#5, 5#5] z.G G') := by
  have hb := C.body
  have C := C.meter
  simp only [meterL, len_append, ws_len, len, L.len, List.length_cons, List.length_nil, Nat.zero_add, Nat.add_zero, Nat.reduceAdd, Nat.add_assoc] at hb
  pieces [meterL] at C
  obtain ⟨-, c1, c2, c3, c4, c5, c6, c7, c8, c9⟩ := C
  have e5 : setWidth 64 (Memory.read_bytes 1 (z.G 15#5 + zeroExtend 64 0#12 <<< 0) z.M) = op.toBitVec.setWidth 64 := by
    rw [ha, show (zeroExtend 64 0#12 <<< 0 : BitVec 64) = 0#64 by decide, BitVec.add_zero, hop]
  have b1 : evalJcc64 .eq (.ofBitVec (z.G 3#5)) (.ofBitVec (zeroExtend 64 1#12)) = true := by rw [jcc_eq', hmd]; decide
  refine Go.trans (h.run _ c1 ⟨trivial, trivial, trivial⟩) fun u hu => ?_
  refine Go.trans (hu.yes c2.1 (congrArg some b1)) fun u2 hu2 => ?_
  rw [c8.2.1] at hu2
  have e0 : op.toBitVec.setWidth 64 = 0#64 ↔ op = 0 := by
    constructor
    · intro h
      have := congrArg BitVec.toNat h
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this
      apply UInt8.toNat_inj.mp
      have h2 := op.toNat_lt
      have : op.toNat % 2 ^ 64 = 0 := this
      show op.toNat = 0; omega
    · rintro rfl; rfl
  by_cases ho : op = 0
  · refine (hu2.zero c8.2.2.1 (e5.trans (e0.mpr ho))).mono fun u3 hu3 => ⟨hu3.sy.G, e5, ?_⟩
    rw [ite_eq_left ho]
    exact ⟨hu3.forget, by same⟩
  · refine Go.trans (hu2.nonzero c8.2.2.1 (by rw [show (Sy.G _ 5#5) = _ from e5]; exact fun h => ho (e0.mp h))) fun u3 hu3 => ?_
    refine (hu3.run _ c9 ⟨trivial, trivial⟩).mono fun u4 hu4 => ⟨hu4.sy.G, e5, ?_⟩
    rw [ite_eq_right ho]
    exact ⟨On.cast hu4.forget (by rw [hb]; simp only [List.length_cons, List.length_nil]; omega), rfl, by same⟩

/-- Where a replay is after its words: at its return, or at a trap label. The host's meter `mc` and what is owed make the guest's meter. -/
def Replayed (ver : Version) (env : HostEnv) (sp fb lr dep : BitVec 64) (E : Memory) (base : BitVec 64) (img : ByteArray) (T : UInt32 → Nat) (n : Nat) (HL : HostLayout)
    (mc : BitVec 64) (o : PackedStepOutcome) (t : ArmState)
    (policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop := by table_policy) : Prop :=
  match o with
  | .cont st' => ∃ HL' rf rd, HL'.flatPtr = HL.flatPtr ∧ mc + rf = st'.vm.cu.toBitVec ∧
      Cold ver env sp fb lr dep E base img HL' st'.vm.mem (regOf st'.vm) st'.vm.pc 1#64 rf mc rd (T (lid n 9)) t
  | .halt code vm => ∃ HL' m' rf rd j, HaltLabel code j ∧ code ≠ .outOfCompute ∧ mc + rf = vm.cu.toBitVec ∧
      Cold ver env sp fb lr dep E base img HL' m' (regOf vm) vm.pc 1#64 rf mc rd (T (lid n j)) t
  | _ => False

/-- **The run over the words of a slice** the guest has paid for. -/
theorem replay_run (hs : ServesFaults H) (C : CoreAt base img T n P) (I : ImageAt env base img) (g0 : Ground env sp fb) (Hp : Helps ver base img (T P.tl) (T P.ts)) {prog : PackedIrProg}
    (hver : prog.version = ver) (hgap : prog.cfg.enableStackFrameGaps = false) {toks : List Token} {rp : Nat} (hS : StreamAt img (4 * T P.pool) toks rp) :
    ∀ {st : PackedIrState} {HL : HostLayout} {t : ArmState} {rf : BitVec 64}, (∀ t ∈ toks, ColdTok ver t) → 11 ≤ st.vm.regs.size → (toks.length : Int) ≤ st.vm.cu.toInt → mc + rf = st.vm.cu.toBitVec →
    Cold ver env sp fb lr dep E base img HL st.vm.mem (regOf st.vm) st.vm.pc 1#64 rf mc (base + BitVec.ofNat 64 rp) (T (lid n 0)) t →
    OGo H g t (fun u => Replayed ver env sp fb lr dep E base img T n HL mc (runToks prog sys toks st) u) := by
  induction hS with
  | @stop rp rp' hr h0 =>
    intro st HL t rf _ _ _ hinv h
    refine (Go.trans (to_word C I g0 hr h) fun u hu => ?_).lift
    obtain ⟨G, on, L, h1, h15, Hd⟩ := hu
    have hb : Memory.read_bytes 1 (base + BitVec.ofNat 64 (4 * T P.pool + 8 * 0)) u.mem = (0 : UInt8).toBitVec := read_image I g0.wf Hd.image (n := 1) (by decide) h0
    refine (owe_run C on h15 hb L.md).mono fun u2 ⟨G1, _, hu⟩ => ?_
    rw [ite_eq_left rfl] at hu
    obtain ⟨hu, hs⟩ := hu
    exact ⟨HL, rf, _, rfl, hinv, G1, hu.weak (fun _ => rfl) hu.mem.symm (fun _ _ h => h), L.same hs (by decide), (hs _ (by decide)).trans h1, Hd.congr g0 hu.mem⟩
  | @next tok rest rp i rp' hr hT _ ih =>
    intro st HL t rf htoks hsz hfund hinv h
    have ht := htoks tok List.mem_cons_self
    rw [List.length_cons] at hfund
    have hz : ¬ st.vm.cu ≤ 0 := by rw [Int64.le_iff_toInt_le, Int64.toInt_zero]; omega
    refine OGo.trans (to_word C I g0 hr h).lift fun u ⟨G, on, L, h1, h15, Hd⟩ => ?_
    obtain ⟨hd, hr'⟩ := word_fields ht
    have hop : Memory.read_bytes 1 (base + BitVec.ofNat 64 (4 * T P.pool + 8 * i)) u.mem = (unpackColdWord tok.1).opc.toBitVec := read_image I g0.wf Hd.image (n := 1) (by decide) (by
      rw [show (ZellicX86.toBytesLE (unpackColdWord tok.1).opc.toBitVec 1).map Trjitt.Emit.X64Encoder.byteToU8 = [(unpackColdWord tok.1).opc] from congrArg (fun x => [x]) (UInt8.eq_of_toBitVec_eq (by
        show ((unpackColdWord tok.1).opc.toBitVec >>> (8 * 0)).setWidth 8 = _
        simp))]
      exact hT.word.opc)
    refine OGo.trans (owe_run C on h15 hop L.md).lift fun u1 ⟨G1, e5, hu⟩ => ?_
    rw [ite_eq_right ht.opc_ne] at hu
    obtain ⟨hu, e4, hs1⟩ := hu
    refine OGo.trans (to_fields C I g0 (hu.weak (z' := ⟨G1, noF, u1.mem⟩) (fun _ => rfl) hu.mem.symm (fun _ _ h => h))
      (rf := rf - 1#64) (md := 1#64) (cu := mc) ⟨(hs1 _ (by decide)).trans L.ctx, (hs1 _ (by decide)).trans L.pc, (hs1 _ (by decide)).trans L.md, e4.trans (congrArg (· - 1#64) L.rf), (hs1 _ (by decide)).trans L.cu,
        (hs1 _ (by decide)).trans L.dep, (hs1 _ (by decide)).trans L.fb, (hs1 _ (by decide)).trans L.sp⟩
      ((hs1 _ (by decide)).trans h1) (Hd.congr g0 hu.mem) ((hs1 _ (by decide)).trans h15) e5 hT.word hd hr').lift fun u2 ⟨G2, A⟩ => ?_
    refine OGo.trans (op_run hs C I g0 Hp hver hgap ht hsz hT hz false A) fun u3 h3 => ?_
    have hinv' : mc + (rf - 1#64) = (st.vm.cu - 1).toBitVec := by
      rw [show (st.vm.cu - 1).toBitVec = st.vm.cu.toBitVec - 1#64 from rfl, ← hinv, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    have hg := Trjitt.Backend.X64ColdSim.ColdTok.step (p := prog) (hver ▸ ht) sys st
    rw [runToks]
    cases ho : stepToken prog sys tok st false with
    | cont st' =>
      rw [ho] at h3 hg
      obtain ⟨e, HL1, eL, h3⟩ := h3
      obtain ⟨-, -, g2, -, -, -⟩ : _ ∧ Straightened st st' := hg
      refine OGo.trans (again_run C.next g0 h3).lift fun u4 h4 => ?_
      rw [ite_eq_right (fun h => absurd h.2 (by decide))] at h4
      refine (ih (fun t ht => htoks t (List.mem_cons_of_mem _ ht)) (by rw [g2]; exact hsz) (by rw [e, Arm64SliceSim.cu_pred_toInt (by omega)]; omega) (by rw [e]; exact hinv') h4).mono fun u5 h5 => ?_
      dsimp only
      revert h5
      cases runToks prog sys rest st' with
      | cont st2 => rintro ⟨HL2, rf2, rd2, a, b⟩; exact ⟨HL2, rf2, rd2, a.trans eL, b⟩
      | halt => exact id
      | contSpan => exact id
      | haltSpan => exact id
    | halt code vm =>
      rw [ho] at h3
      obtain ⟨e1, e2, e3, HL', j, hj, h3⟩ := h3
      refine ⟨0, u3, .zero _, HL', st.vm.mem, rf - 1#64, _, j, ?_, ?_, by rw [e3]; exact hinv', by rw [show regOf vm = regOf st.vm from by unfold regOf; rw [e1], e2]; exact h3⟩
      · rcases hj with ⟨a, b⟩ | ⟨a, b⟩
        · exact .inr (.inl ⟨a, b⟩)
        · exact .inr (.inr ⟨a, b⟩)
      · rcases hj with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> decide
    | contSpan => rw [ho] at hg; exact hg.elim
    | haltSpan => rw [ho] at hg; exact hg.elim

/-- **Back to the caller of a run**, with the guest in its registers and the frame pointer of its `r10`. -/
theorem replay_back (N : HaltAt base img T n P) (g0 : Ground env sp fb) {j : Nat} {md : BitVec 64} (hlr : lr = wordAddr base j)
    (h : Cold ver env sp fb lr dep E base img HL m R pc md rf mc rd (T (lid n 9)) t) :
    Go t (fun u => ∃ G', On base img j ⟨G', noF, u.mem⟩ u ∧ Outside ver env sp fb lr dep E HL m R mc G' u ∧ G' 20#5 = topOf HL P.fixed (R 10)) := by
  obtain ⟨k, C⟩ := N.back
  unfold backL at C
  obtain ⟨C, c3⟩ := lat_append.mp C
  obtain ⟨C, c2⟩ := lat_append.mp C
  obtain ⟨c0, c1⟩ := lat_append.mp C
  obtain ⟨G, h, L, -, Hd⟩ := h
  rw [c0.1] at h
  refine Go.trans (back_run g0 c1 h L Hd) fun u ⟨G1, h1, o1, _, _⟩ => ?_
  refine Go.trans (refresh_run g0 c2 (h1.cast (by simp only [len_append, ws_len, len, Arm64Cold.L.len, List.length_cons, List.length_nil, reload])) o1) fun u2 ⟨G2, h2, o2, _, top⟩ => ?_
  refine (On.ret (h2.cast (by simp only [len_append, ws_len, len, Arm64Cold.L.len, List.length_cons, List.length_nil, reload]; omega)) c3.1 (j := j) (o2.lr.trans hlr)).mono fun u3 h3 => ⟨G2, ?_, ?_, top⟩
  · exact h3.weak (z' := ⟨G2, noF, u3.mem⟩) (fun _ => rfl) h3.mem.symm (fun _ _ h => h)
  · exact o2.congr g0 (Same.refl _ _) h3.mem

end

#trjitt_verify_axioms owe_run
#trjitt_verify_axioms replay_run
#trjitt_verify_axioms replay_back

end Trjitt.Backend.Arm64Cold
