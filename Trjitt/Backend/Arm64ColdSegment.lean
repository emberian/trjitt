-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Backend.Arm64ColdStub
import Trjitt.Backend.Arm64PooledRun
import Trjitt.Backend.Arm64ColdMoved

/-!
# A run of a chain

`chain_run`: the host at the stub of a run goes over its words on the shared stepper and comes back behind the stub, or it reports the guest's halt to the C caller. The run meters itself
(`owed = false`), or the guest has paid for it and a trap gives back what is owed.
-/

namespace Trjitt.Backend.Arm64Cold
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

open BitVec
open Trjitt.Sbpf Trjitt.Ir Trjitt.Tactics.FrameSpec Trjitt.Tactics.LnsymSim
open Trjitt.Emit.Arm64Encoder Trjitt.Emit.MemAndCallSim Trjitt.Emit.Arm64Stepper Trjitt.Emit.Arm64BranchFrames
open Trjitt.Backend.Arm64Emit Trjitt.Backend.Arm64ColdStepper Trjitt.Backend.ColdOp Trjitt.Backend.TargetCfgSim Trjitt.Backend.Arm64Relocation
open Trjitt.Backend.Arm64HostOracle Trjitt.Backend.Arm64SlowMem Trjitt.Backend.Arm64ProgramSim
open Trjitt.Backend.Arm64MemCallProofs (AtWord Boundary)
open Trjitt.Backend.Arm64ProofBase
open Trjitt.Backend.Arm64Driver hiding set_size set_get set_get_ne
open Trjitt.Backend.Arm64FaultPath
open Trjitt.Backend.X64HostOracle (HostLayout HostSide)
open Trjitt.Backend.X64ColdSim (Sits Issued.streamed regOf regOf_num runToks ColdTok)
open Trjitt.Backend.X64ColdBroke (coldTakes takes_any)
open Trjitt.Backend.X64ColdSlice (RunOver run_of_success run_toks run_sum over_of_run Over Whole)
open Trjitt.Backend.X64BlockRun (GPath)
open Trjitt.Backend.Reach (Strides)
open Trjitt.Backend.Arm64IsaLemmas (xTmp1 xTmp2 xTmp3 xCtx xCu xWin0 xWin1 xCallDepth xFrameTop sbpfGpr)

open_private Trjitt.Backend.Arm64Emit.pushTableU32LE from Trjitt.Backend.Arm64Emit

set_option maxHeartbeats 800000
set_option autoImplicit false

section
variable {ir : PackedIrProg} {plan : MachPlan} {env : HostEnv} {sys : SyscallHandler} {base sp ra fb : BitVec 64} {H : HostCallContract ir.version env sys}

/-- The table of descriptors a kind of run uses. -/
abbrev runTable (ir : PackedIrProg) (plan : MachPlan) (owed : Bool) : ByteArray := if owed then (cold ir plan).deopt else (cold ir plan).step

/-- A chain so far: whole words, and a descriptor for each run. -/
structure ChainOk (t : ChainSt) : Prop where
  wf    : CodeBufFixupsWf t.buf
  al    : t.buf.bytes.size % 4 = 0
  table : t.table.size = 12 * t.count.toNat
  room  : 8 * t.count.toNat ≤ t.buf.bytes.size
  dict  : t.pool.words.size < 2 ^ 32 → Dict t.pool

/-- What a chain has written is in the final image. -/
structure ChainIn (ir : PackedIrProg) (plan : MachPlan) (owed : Bool) (t : ChainSt) : Prop where
  code  : CodeBufExtends t.buf (fin ir plan).1
  table : CodeBuf.IsPrefix t.table (runTable ir plan owed)
  pool  : PoolLe t.pool (cold ir plan).pool

theorem ChainOk.next {t u : ChainSt} (h : ChainOk t) (c : Chains t u) (hs : u.buf.bytes.size < 2 ^ 32) : ChainOk u := by
  obtain ⟨k, a, b, d⟩ := c.count hs h.room
  have := h.table; have := h.room
  exact ⟨c.buf.wf hs h.wf, c.buf.al h.al, by omega, by omega, fun hz => c.pool.dict hz (h.dict (Nat.lt_of_le_of_lt c.pool.words.1 hz))⟩

theorem ChainIn.back {owed : Bool} {t u : ChainSt} (h : ChainIn ir plan owed u) (c : Chains t u) (hs : u.buf.bytes.size < 2 ^ 32) : ChainIn ir plan owed t :=
  ⟨(c.buf.ext hs).trans h.code, c.table.trans h.table, c.pool.trans h.pool⟩

/-- The word a chain has come to. -/
abbrev chainWord (t : ChainSt) : Nat := t.buf.bytes.size / 4

theorem ChainOk.word {t : ChainSt} (h : ChainOk t) : t.buf.bytes.size = 4 * chainWord t := by
  have := h.al; unfold chainWord; omega

/-- Over a jump. -/
theorem live_b {st : PackedIrState} {N i n : Nat} {T : UInt32 → Nat} {x : UInt32} {s : ArmState} (L : Live ir plan env base sp ra fb st N i s) (C : LAt base (image ir plan) T n i [bTo x]) :
    Go s (Live ir plan env base sp ra fb st N (T x)) :=
  ((On.start L.rel.1 L.at').b C.1).mono fun u hu =>
    L.moved hu.at' hu.mem (fun rn _ _ _ => hu.gpr rn) ⟨hu.err, (hu.gpr _).trans L.rel.2.1, fun k => (hu.gpr _).trans (L.rel.2.2 k)⟩ rfl rfl rfl rfl L.cold

/-- What becomes of the guest behind a path becomes of it in front. -/
theorem fated_behind {st st1 : PackedIrState} {c : Nat} {code : ExitCode} {vm : VmState} (p : GPath ir sys c st st1) (h : Fated ir sys code vm st1) : Fated ir sys code vm st := by
  induction p with
  | refl => exact h
  | step T _ ih => exact .later T (ih h)

/-- **A run**, over the operations from `a` to `e`. -/
theorem chain_run (X : Setting ir plan H base fb) {owed : Bool} {st : PackedIrState} {g : HostSide} {s : ArmState} {a e N M : Nat} {t : ChainSt} (Ok : ChainOk t)
    (In : ChainIn ir plan owed (chainRun ir (fid plan (entryId owed)) t a e M)) (Gu : Guest ir sys st g) (hpc : st.vm.pc = a) (hlt : a < e) (he : e ≤ ir.numSlots) (hst : Strides ir a e)
    (ops : ∀ q, Strides ir a q → q < e → isPooled ir q = true ∧ (ir.getSlot q).isKey = false) (hM : M < 2 ^ 32)
    (mode : if owed then M = N ∧ (N : Int) ≤ st.vm.cu.toInt ∧ blockCuSum ir a e ≤ N else N = 0 ∧ M = 0)
    (L : Live ir plan env base sp ra fb st N (chainWord t) s) :
    OGo H g s (fun u => (∃ c st1, GPath ir sys c st st1 ∧ Guest ir sys st1 g ∧ st1.vm.pc = e ∧ st1.vm.cu.toInt + blockCuSum ir a e = st.vm.cu.toInt ∧ (owed = false → ¬ st1.vm.cu ≤ 0) ∧
        Live ir plan env base sp ra fb st1 (if owed then N - blockCuSum ir a e else 0) (chainWord (chainRun ir (fid plan (entryId owed)) t a e M)) u) ∨
      ∃ code vm, Fated ir sys code vm st ∧ Failed env sp ra code vm u) := by
  have F := X.cov.fits
  have R := X.cov.reloc
  have hW := X.cov.wf
  have hslots := hW.numSlots_lt
  -- the run in the pool
  obtain ⟨⟨_, hro0⟩, whole⟩ := run_over hW _ (Nat.le_refl _) hst he ops
  have hok := takes_run hro0 t.pool 0 (e - a + 1) (by omega)
  obtain ⟨toks, hro, iss⟩ := run_of_success (e - a + 1) t.pool a 0 hok
  have hsum := run_sum _ (Nat.le_refl _) hro whole
  have hcold : ∀ k ∈ toks, ColdTok ir.version k := run_toks hW.operands hro fun q h1 h2 => (whole q h1 h2).known
  -- what is written
  have y1 : CodeBufExtends (emitArm64CompactDeoptStub t.buf t.count (fid plan (entryId owed))) (fin ir plan).1 := In.code
  have ps : CodeBuf.IsPrefix (pushTableU32LE (pushTableU32LE (pushTableU32LE t.table t.pool.refs.size.toUInt32) a.toUInt32) (UInt32.ofNat M)) (runTable ir plan owed) := by
    have := In.table; unfold chainRun at this; rw [appendAt_eq] at this; exact this
  have pl : PoolLe (t.pool.appendRun ir a e 0).1 (cold ir plan).pool := by
    have := In.pool; unfold chainRun at this; rw [appendAt_eq] at this; exact this
  have hz1 := word_size t.table t.pool.refs.size.toUInt32
  have hz2 := word_size (pushTableU32LE t.table t.pool.refs.size.toUInt32) a.toUInt32
  have hz3 := word_size (pushTableU32LE (pushTableU32LE t.table t.pool.refs.size.toUInt32) a.toUInt32) (UInt32.ofNat M)
  have hps := ps.1
  have used : if owed then (cold ir plan).deoptN > 0 else (cold ir plan).stepN > 0 := by
    cases owed with
    | true =>
      have := F.coldGood.replays
      have hps : _ ≤ (cold ir plan).deopt.size := hps
      rcases Nat.eq_zero_or_pos (cold ir plan).deoptN.toNat with h0 | h0
      · omega
      · exact UInt32.lt_iff_toNat_lt.mpr h0
    | false =>
      have := F.coldGood.steps
      have hps : _ ≤ (cold ir plan).step.size := hps
      rcases Nat.eq_zero_or_pos (cold ir plan).stepN.toNat with h0 | h0
      · omega
      · exact UInt32.lt_iff_toNat_lt.mpr h0
  have hS : HasStepper ir plan := by
    have h : coldUses (cold ir plan) > 0 := by
      unfold coldUses
      cases owed with
      | true => split; · assumption
                · exact used
      | false => rw [ite_eq_left (show (cold ir plan).stepN > 0 from used)]; exact used
    unfold HasStepper; rw [decide_eq_true h]; rfl
  obtain ⟨CL, sw, sr, -⟩ := Fits.stepper F R hS base
  obtain ⟨-, -, core, halts, -⟩ := core_parts CL
  have small : (image ir plan).size < 2 ^ 32 := by rw [show (image ir plan).size = (fin ir plan).1.bytes.size from applyArm64Fixups_size _ _]; exact F.code
  have hle := pl.trans (midPool_le ir plan)
  have hwz := sw.1
  have hrz := sr.1
  have hap := poolLe_appendRun t.pool ir a e 0
  have hdict := Ok.dict (by have := hap.words.1; have := hle.words.1; omega)
  have St := Issued.streamed iss hdict (by have := hle.words.1; show (t.pool.appendRun ir _ _ _).1.words.size < _; omega)
  have stream := St.read hle.words sw (sr.mono hle.refs)
  have hoff : t.pool.refs.size < 2 ^ 32 := by have := hap.refs.1; have := hle.refs.1; omega
  -- the entry and its table
  obtain ⟨be, we, ze, xe, bt, w2, al2, o2, z2'⟩ : ∃ be, CodeBufFixupsWf be ∧ be.bytes.size = 4 * fidWord ir plan (entryId owed) ∧
      CodeBufExtends (codeOf (runEntryL owed (fid plan (tableId owed)) (fid plan 25)) be) (fin ir plan).1 ∧ ∃ bt, CodeBufFixupsWf bt ∧ bt.bytes.size % 4 = 0 ∧
      (fin ir plan).2[(fid plan (tableId owed)).toNat]! = bt.bytes.size.toUInt32 ∧ CodeBufExtends (bt.emitByteArray (runTable ir plan owed)) (fin ir plan).1 := by
    cases owed with
    | true =>
      obtain ⟨P, bt, w2, al2, o2, z2⟩ := Fits.deoptEntry F used
      obtain ⟨be, we, ze, xe⟩ := P.word F
      exact ⟨be, we, ze, by rw [show runEntryL true _ _ = deoptEntryL _ _ from rfl, ← deoptEntry_code]; exact xe, bt, w2, al2, o2, z2⟩
    | false =>
      obtain ⟨P, bt, w2, al2, o2, z2⟩ := Fits.coldEntry F used
      obtain ⟨be, we, ze, xe⟩ := P.word F
      exact ⟨be, we, ze, by rw [show runEntryL false _ _ = oocEntryL _ _ from rfl, ← oocEntry_code]; exact xe, bt, w2, al2, o2, z2⟩
  generalize runTable ir plan owed = tab at *
  have z2 : bt.bytes.size = 4 * fidWord ir plan (tableId owed) := word_of_offset al2 o2 (Nat.le_trans (isPrefix_byteArray_append bt.bytes _).1 z2'.bytesPrefix.1) F.code
  have T := table_slice (offs := (fin ir plan).2) w2 z2'
  have hsz := T.1
  rw [show tab.data.toList.length = tab.size by simp] at hsz
  have hsz : bt.bytes.size + tab.size ≤ (image ir plan).size := hsz
  have hf : base.toNat + (image ir plan).size ≤ 2 ^ 64 := X.img.fits X.wf
  have hct := Ok.table
  have hA : base + BitVec.ofNat 64 (bt.bytes.size + t.table.size) = wordAddr base (fidWord ir plan (tableId owed)) + BitVec.ofNat 64 (12 * t.count.toNat) := by
    rw [z2, hct, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hA' : (base + BitVec.ofNat 64 (bt.bytes.size + t.table.size)).toNat = base.toNat + (bt.bytes.size + t.table.size) := add_toNat (by omega)
  have u32 : ∀ v : UInt32, v.toBitVec = BitVec.ofNat 32 v.toNat := fun v => by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat]; exact (Nat.mod_eq_of_lt v.toNat_lt).symm
  have w12 := word_prefix (pushTableU32LE t.table t.pool.refs.size.toUInt32) a.toUInt32
  have w23 := word_prefix (pushTableU32LE (pushTableU32LE t.table t.pool.refs.size.toUInt32) a.toUInt32) (UInt32.ofNat M)
  have t1 := X.img.word T (t0 := t.table) (v := t.pool.refs.size.toUInt32) (by omega) (fun j hj => (ps.2 _ (by omega)).trans ((w23.2 _ (by omega)).trans (w12.2 _ (by omega))))
  have t2 := X.img.word T (t0 := pushTableU32LE t.table t.pool.refs.size.toUInt32) (v := a.toUInt32) (by omega) (fun j hj => (ps.2 _ (by omega)).trans (w23.2 _ (by omega)))
  have t3 := X.img.word T (t0 := pushTableU32LE (pushTableU32LE t.table t.pool.refs.size.toUInt32) a.toUInt32) (v := UInt32.ofNat M) (by omega) (fun j hj => ps.2 _ (by omega))
  rw [u32, Arm64Driver.small_id hoff] at t1
  rw [hz1, show bt.bytes.size + (t.table.size + 4) = bt.bytes.size + t.table.size + 4 by omega, BitVec.ofNat_add, ← BitVec.add_assoc, u32, Arm64Driver.small_id (show a < 2 ^ 32 by omega), ← hpc] at t2
  rw [hz2, hz1, show bt.bytes.size + (t.table.size + 4 + 4) = bt.bytes.size + t.table.size + 8 by omega, BitVec.ofNat_add, ← BitVec.add_assoc, u32,
    show (UInt32.ofNat M).toNat = M by rw [UInt32.toNat_ofNat']; exact Nat.mod_eq_of_lt hM] at t3
  have hcode := X.img.code
  have b1 : env.code.base.toNat ≤ (base + BitVec.ofNat 64 (bt.bytes.size + t.table.size)).toNat := by rw [hA', hcode]; dsimp only; omega
  have b2 : (base + BitVec.ofNat 64 (bt.bytes.size + t.table.size)).toNat + 12 ≤ env.code.base.toNat + env.code.len := by rw [hA', hcode]; dsimp only; omega
  generalize base + BitVec.ofNat 64 (bt.bytes.size + t.table.size) = A at *
  obtain ⟨HL, E, K, enter⟩ := stub_enter X hS owed L Ok.wf Ok.word y1 we ze xe hA (by omega) hM hoff t1 t2 t3 b1 b2
  have g1 := K.ground
  have hret : stubRet (chainWord t) t.count + 1 = chainWord (chainRun ir (fid plan (entryId owed)) t a e M) := by
    have hw := Ok.word
    show _ = (emitArm64CompactDeoptStub t.buf t.count (fid plan (entryId owed))).bytes.size / 4
    have : (emitArm64CompactDeoptStub t.buf t.count (fid plan (entryId owed))).bytes.size = t.buf.bytes.size + 4 * len (runStubL t.count (fid plan (entryId owed))) := by
      rw [runStub_code]; exact emitL_size 0 _ (t.buf, #[])
    rw [this, hw]
    unfold runStubL stubRet
    simp only [len_append, ws_len, len, Arm64Cold.L.len, List.length_cons, List.length_nil]
    omega
  have hsz' := L.size
  have ov := over_of_run sys hW.operands hW.noGaps _ (Nat.le_refl _) hro whole (s := st) (t := st) ⟨rfl, L.cold, L.cold⟩ hpc (by omega) Gu.valid Gu.cacheless
  -- the guest's own steps, and the way back
  have back : ∀ {s1 : PackedIrState} {HL' : HostLayout} {rf mc rd : BitVec 64} {u : ArmState}, runToks ir sys toks st = .cont s1 → HL'.flatPtr = HL.flatPtr →
      mc = s1.vm.cu.toBitVec - BitVec.ofNat 64 (if owed then N - blockCuSum ir a e else 0) →
      Cold ir.version env (r (.GPR 31#5) s - 16#64) fb (wordAddr base (stubRet (chainWord t) t.count)) (r (.GPR xCallDepth) s) E base (image ir plan) HL' s1.vm.mem (regOf s1.vm) s1.vm.pc (modeOf owed) rf mc rd
        (wordOf (fin ir plan).2 (lid (coreN ir plan) 9)) u → (owed = false → ¬ s1.vm.cu ≤ 0) →
      Go u (fun u => ∃ c st1, GPath ir sys c st st1 ∧ Guest ir sys st1 g ∧ st1.vm.pc = e ∧ st1.vm.cu.toInt + blockCuSum ir a e = st.vm.cu.toInt ∧ (owed = false → ¬ st1.vm.cu ≤ 0) ∧
        Live ir plan env base sp ra fb st1 (if owed then N - blockCuSum ir a e else 0) (chainWord (chainRun ir (fid plan (entryId owed)) t a e M)) u) := by
    intro s1 HL' rf mc rd u hq eL hmc hc hleft
    rw [hq] at ov
    obtain ⟨st1, -, wi, ev, c1'⟩ := ov
    obtain ⟨_, p⟩ := wi.path
    have Rn := X64ColdSim.runToks_ran sys hcold hq
    have side := runToks_side sys hcold hq
    have ecu := Rn.cu
    have efr := Rn.frames
    have elay := Rn.layout
    have esz := Rn.size
    rw [ev] at hc hmc side ecu efr elay esz hleft
    refine (stub_back (st1 := st1) X L K Ok.wf Ok.word y1 halts eL efr (by omega) c1' hmc hc).mono fun u2 L2 => ⟨_, st1, p, Gu.path p side elay, wi.pc, by omega, hleft, ?_⟩
    rw [← hret]; exact L2
  have failing : ∀ {code : ExitCode} {vm : VmState} {HL' : HostLayout} {m' : GuestMem} {rf mc rd : BitVec 64} {j : Nat} {u : ArmState}, runToks ir sys toks st = .halt code vm → HaltLabel code j →
      (code = .outOfCompute → modeOf owed ≠ 1#64) → vm.cu.toBitVec = paid (modeOf owed) rf mc →
      Cold ir.version env (r (.GPR 31#5) s - 16#64) fb (wordAddr base (stubRet (chainWord t) t.count)) (r (.GPR xCallDepth) s) E base (image ir plan) HL' m' (regOf vm) vm.pc (modeOf owed) rf mc rd
        (wordOf (fin ir plan).2 (lid (coreN ir plan) j)) u → Go u (fun u => ∃ code vm, Fated ir sys code vm st ∧ Failed env sp ra code vm u) := by
    intro code vm HL' m' rf mc rd j u hq hj hmd hcu hc
    rw [hq] at ov
    obtain ⟨_, _, vm', pp, -, hh, al⟩ := ov
    have hd := fated_behind pp.path (.now hh)
    refine Go.trans (halt_run halts g1 hj hmd hcu hc) fun u9 h9 => ?_
    have hcode : code = .outOfCompute ∨ code = .divByZeroOrOverflow ∨ code = .accessViolation := by
      rcases hj with ⟨a, -⟩ | ⟨a, -⟩ | ⟨a, -⟩
      · exact .inl a
      · exact .inr (.inr a)
      · exact .inr (.inl a)
    obtain ⟨n', u10, r4, ho⟩ := Leaving.halts X hcode K.caller g1 h9
    exact ⟨n', u10, r4, code, vm', hd, Failed.alike ⟨by rcases hcode with rfl | rfl | rfl <;> decide, ho⟩ al⟩
  refine OGo.trans enter.lift fun u7 h7 => ?_
  cases owed with
  | true =>
    obtain ⟨rfl, hfund, hsumN⟩ : M = N ∧ (N : Int) ≤ st.vm.cu.toInt ∧ blockCuSum ir a e ≤ N := mode
    refine OGo.trans (replay_run X.serves core X.img g1 (Setting.helps X) rfl hW.noGaps (rp := 4 * fidWord ir plan 26 + ((thePool ir plan).words.size + t.pool.refs.size))
      (by rw [← Nat.add_assoc]; exact stream) hcold (by omega) (by omega) (BitVec.sub_add_cancel _ _) h7) fun u8 h8 => ?_
    cases hq : runToks ir sys toks st with
    | cont s1 =>
      rw [hq] at h8
      obtain ⟨HL', rf, rd', eL, hinv, hc8⟩ := h8
      refine ((back hq eL ?_ hc8 (fun h => by cases h)).mono fun u h => .inl h).lift
      have ecu := (X64ColdSim.runToks_ran sys hcold hq).cu
      apply BitVec.eq_of_toInt_eq
      have ea : s1.vm.cu = st.vm.cu - Int64.ofInt (toks.length : Int) := by
        apply Int64.toInt_inj.mp
        rw [int64_sub_nat_toInt_exact _ _ (by omega)]; omega
      rw [ea]
      show (st.vm.cu.toBitVec - BitVec.ofNat 64 M).toInt = (st.vm.cu.toBitVec - BitVec.ofInt 64 (toks.length : Int) - BitVec.ofNat 64 (M - blockCuSum ir a e)).toInt
      rw [BitVec.ofInt_natCast, BitVec.sub_sub, ← BitVec.ofNat_add, hsum, Nat.add_sub_cancel' hsumN]
    | halt code vm =>
      rw [hq] at h8
      obtain ⟨HL', m', rf, rd', j, hj, hne, hinv, hc8⟩ := h8
      exact ((failing hq hj (fun h => absurd h hne) (by unfold paid; rw [ite_eq_left (show modeOf true = 1#64 from rfl)]; exact hinv.symm) hc8).mono fun u h => .inr h).lift
    | contSpan => rw [hq] at h8; exact h8.elim
    | haltSpan => rw [hq] at h8; exact h8.elim
  | false =>
    obtain ⟨rfl, rfl⟩ : N = 0 ∧ M = 0 := mode
    have ecu0 : (if false = true then st.vm.cu.toBitVec - BitVec.ofNat 64 0 else st.vm.cu.toBitVec - BitVec.ofNat 64 0 + BitVec.ofNat 64 0) = st.vm.cu.toBitVec := by
      rw [ite_eq_right (by decide)]; simp
    rw [ecu0] at h7
    refine OGo.trans (cold_run X.serves core X.img g1 (Setting.helps X) rfl hW.noGaps (rp := 4 * fidWord ir plan 26 + ((thePool ir plan).words.size + t.pool.refs.size))
      (by rw [← Nat.add_assoc]; exact stream) hcold (by omega) h7) fun u8 h8 => ?_
    cases hq : runToks ir sys toks st with
    | cont s1 =>
      rw [hq] at h8
      obtain ⟨HL', rd', eL, hc8⟩ := h8
      by_cases hz : s1.vm.cu ≤ 0
      · -- out of compute behind the last word: the guest halts at the next operation
        rw [ite_eq_left hz] at hc8
        rw [hq] at ov
        obtain ⟨st1, -, wi, ev, c1'⟩ := ov
        obtain ⟨_, p⟩ := wi.path
        have hd : Fated ir sys .outOfCompute st1.vm st := fated_behind p (.now (.now (stepPackedIr_cu_le_zero ir sys st1 (by rw [← ev]; exact hz))))
        refine ((Go.trans (halt_run halts g1 (.inl ⟨rfl, rfl⟩) (fun _ => by decide) (paid_other (by decide)).symm hc8) fun u9 h9 => ?_).mono fun u h => .inr h).lift
        obtain ⟨n', u10, r4, ho⟩ := Leaving.halts X (.inl rfl) K.caller g1 h9
        exact ⟨n', u10, r4, _, _, hd, Failed.alike ⟨by decide, ho⟩ (by rw [ev]; exact .refl _ _)⟩
      · rw [ite_eq_right hz] at hc8
        exact ((back hq eL (by rw [ite_eq_right (by decide)]; simp) hc8 (fun _ => hz)).mono fun u h => .inl h).lift
    | halt code vm =>
      rw [hq] at h8
      obtain ⟨HL', m', rd', j, hj, hc8⟩ := h8
      exact ((failing hq hj (fun _ => by decide) (paid_other (by decide)).symm hc8).mono fun u h => .inr h).lift
    | contSpan => rw [hq] at h8; exact h8.elim
    | haltSpan => rw [hq] at h8; exact h8.elim

end

#trjitt_verify_axioms chain_run

end Trjitt.Backend.Arm64Cold
