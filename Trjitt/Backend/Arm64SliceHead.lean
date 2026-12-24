import Trjitt.Backend.Arm64WinHead
import Trjitt.Backend.Arm64ColdReplay
import Trjitt.Backend.X64ColdSliceGuest

/-!
# In front of a slice with window checks

`headed`: the host runs the checks of a slice, without a step of the guest. If every window is found, inline or by the resolver, it stands in front of the first slot
with the windows held. If one is not, it leaves for the slice's cold replay (`replay_slice`), which runs the slice's words on the stepper and comes back behind the slice, or
meets the guest's halt.
-/

namespace Trjitt.Backend.Arm64Cold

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

set_option maxHeartbeats 400000
set_option autoImplicit false

/-! ## The guest's side of a run over words -/

/-- Words of straight code leave the callback side alone. -/
theorem runToks_side {p : PackedIrProg} (sys : SyscallHandler) : ∀ {toks : List Token} {st st' : PackedIrState}, (∀ t ∈ toks, ColdTok p.version t) → runToks p sys toks st = .cont st' →
    HostSide.of st'.vm = .of st.vm := by
  intro toks
  induction toks with
  | nil => intro st st' _ h; cases h; rfl
  | cons tok rest ih =>
    intro st st' ht h
    rw [runToks] at h
    cases ho : stepToken p sys tok st false with
    | cont st1 =>
      rw [ho] at h
      refine (ih (fun t h => ht t (List.mem_cons_of_mem _ h)) h).trans ?_
      unfold stepToken at ho
      split at ho
      · cases ho
      · refine (X64ReturnSites.stepOpView_side p sys (decodeCold tok) (st := { st with coldMidBlock := false }) (fun hash e => ?_)).1 ho
        have hk := ht tok List.mem_cons_self
        cases hk with
        | nop => rw [show decodeCold X64ColdSim.nopTok = .nop 1 by decide +kernel] at e; cases e
        | @insn i tok hi he =>
          rw [decode_encodeColdInsn _ _ (hi.fits he) he] at e
          cases i <;> first
            | (simp only [encodeColdInsn, reduceCtorEq] at he; done)
            | (simp only [IrOpView.ofInsn, reduceCtorEq] at e; done)
    | halt => rw [ho] at h; cases h
    | contSpan => rw [ho] at h; cases h
    | haltSpan => rw [ho] at h; cases h

/-! ## The replay in the image -/

/-- The entry of a replay. -/
def deoptEntryL (table core : UInt32) : List L :=
  adrTo 16#5 table :: (ws [addLsl 13#5 13#5 13#5 1#6, addLsl 16#5 16#5 13#5 2#6, ldr 13#5 16#5 .b4 0#12, ldr 14#5 16#5 .b4 1#12, ldr 17#5 16#5 .b4 2#12, movz 15#5 1#16 0#2] ++ [bTo core])

theorem deoptEntry_code (b : CodeBuf) (table core : UInt32) : emitArm64ColdDeoptEntry b table core = codeOf (deoptEntryL table core) b := rfl

/-- The stub of a replay: it saves the link around the call. -/
def deoptStubL (idx helper resume : UInt32) : List L := ws [pushZ 30#5] ++ (.mv 13#5 idx.toUInt64 :: (blTo helper :: (ws [popZ 30#5] ++ [bTo resume])))

theorem deoptStub_code (b : CodeBuf) (idx helper resume : UInt32) : emitBToTarget (emitArm64CompactDeoptStub b idx helper) resume = codeOf (deoptStubL idx helper resume) b := rfl

section
variable {ir : PackedIrProg} {plan : MachPlan} {env : HostEnv} {sys : SyscallHandler} {base sp ra fb : BitVec 64} {H : HostCallContract ir.version env sys}

open_private Trjitt.Backend.Arm64Emit.pushTableU32LE from Trjitt.Backend.Arm64Emit

/-- **The shared entry of the replays and its table.** -/
theorem Fits.deoptEntry (F : Fits ir plan) (h : (cold ir plan).deoptN > 0) : Placed ir plan 23 (emitArm64ColdDeoptEntry · (fid plan 24) (fid plan 25)) ∧
    Placed ir plan 24 (·.emitByteArray (cold ir plan).deopt) := by
  have ht := F.coldGood.replay
  have e23 := F.fromReplay (F.free 23 _ (by decide))
  have e24 := F.fromReplay (F.free 24 _ (by decide))
  have big := F.fromReplay (free_big _)
  unfold tReplay deoptTable at e23 e24 big
  rw [ite_eq_left h] at e23 e24 big
  have k24 := fun Y (hY : (fid plan 24).toNat ≠ Y) p => keeps_table plan (X := Y) (p := p) 24 hY _ ht
  have n := fun k : UInt32 => free_big (plan := plan) [k] k (List.mem_singleton.mpr rfl)
  have I := F.tailStep
  refine ⟨F.put (by decide) I ((k24 _ (F.free 23 [24] (by decide) 24 (List.mem_singleton.mpr rfl)) _).ends.trans e23), F.put (by decide) ?_ e24⟩
  exact I.next (keeps_put (.refl _ _) _ (emitArm64ColdDeoptEntry · _ _) (n 23)) (Nat.lt_of_le_of_lt (Nat.le_trans (k24 _ (n 24) _).buf.le big.le) F.code)

/-- What the stub of a slice writes when the shared stepper replays all of it. -/
theorem deopt_cold {isl : UInt32} {t : ColdSt} {x : QueuedDeoptSlice} (h1 : linearDeoptEnd ir x.slice.startPc.toNat x.slice.endPc.toNat = x.slice.endPc.toNat)
    (h2 : (t.pool.appendRun ir x.slice.startPc.toNat x.slice.endPc.toNat 0).2 = true) :
    (deoptNext ir plan isl t x).buf = emitBToTarget (emitArm64CompactDeoptStub t.buf t.deoptN (fid plan 23)) x.resumeTarget ∧
    (deoptNext ir plan isl t x).deopt = pushTableU32LE (pushTableU32LE (pushTableU32LE t.deopt t.pool.refs.size.toUInt32) x.slice.startPc)
      (if x.blockMaxCu ≥ x.slice.cuConsumedBefore.toNat then UInt32.ofNat (x.blockMaxCu - x.slice.cuConsumedBefore.toNat) else 0) ∧
    (deoptNext ir plan isl t x).pool = (t.pool.appendRun ir x.slice.startPc.toNat x.slice.endPc.toNat 0).1 := by
  unfold deoptNext
  dsimp only
  rw [h1, appendAt_eq]
  dsimp only
  rw [ite_eq_left h2, ite_eq_right (Nat.lt_irrefl _)]
  exact ⟨rfl, rfl, rfl⟩

/-- **The cold replay of a slice**, from its stub to the word behind the slice or to the guest's halt. -/
theorem replay_slice (X : Setting ir plan H base fb) {i k out : Nat} {isl : UInt32} (hi : i < plan.blocks.size) (hk : k < plan.blocks[i]!.slices.size) (hc : checks ir plan i k ≠ []) {st : PackedIrState} {g : HostSide}
    {s : ArmState} (Gu : Guest ir sys st g) (hpc : st.vm.pc = startAt ir plan i k) (fund : (left ir plan i (startAt ir plan i k) : Int) ≤ st.vm.cu.toInt) {x : QueuedDeoptSlice} (hx : DeoptAt ir plan isl x)
    (x1 : x.slice = sliceAt ir plan i k) (x2 : x.blockMaxCu = plan.blocks[i]!.blockMaxCu.toNat) (hr : wordOf (fin ir plan).2 x.resumeTarget = out)
    (L : Live ir plan env base sp ra fb st (left ir plan i (startAt ir plan i k)) (wordOf (fin ir plan).2 x.targetId) s) :
    OGo H g s (fun u => (∃ c st1, GPath ir sys c st st1 ∧ Guest ir sys st1 g ∧ st1.vm.pc = stopAt ir plan i k ∧ (left ir plan i (stopAt ir plan i k) : Int) ≤ st1.vm.cu.toInt ∧
        Live ir plan env base sp ra fb st1 (left ir plan i (stopAt ir plan i k)) out u) ∨ ∃ code vm, Fated ir sys code vm st ∧ Failed env sp ra code vm u) := by
  have F := X.cov.fits
  have R := X.cov.reloc
  have hW := X.cov.wf
  have S := X.cov.shape hi hk
  have hbd := X.cov.bounds hi
  have hlt := hW.numSlots_lt
  have hM := plan.blocks[i]!.blockMaxCu.toNat_lt
  have hSl := S.lt
  have hSe := S.le
  have hcu := S.cu
  obtain ⟨r1, r2, r3⟩ := (X.cov.slices i hi k hk).replay hc
  have hN : left ir plan i (startAt ir plan i k) = blockCuSum ir (startAt ir plan i k) (stopAt ir plan i k) + left ir plan i (stopAt ir plan i k) :=
    X64BlockRun.blockCuSum_split (S.lead.tail (X.cov.strides hi) (by omega)) S.run hSe
  obtain ⟨cs, Gd, o1, y1, -, -, -, pl, ps⟩ := hx
  have hok : (cs.pool.appendRun ir (startAt ir plan i k) (stopAt ir plan i k) 0).2 = true := takes_any cs.pool r1
  obtain ⟨e1, e2, e3⟩ := deopt_cold (plan := plan) (isl := isl) (t := cs) (x := x) (by rw [x1]; exact r2) (by rw [x1]; exact hok)
  dsimp only at y1 ps pl
  rw [x1] at e2 e3
  rw [x2, ite_eq_left (by omega), show plan.blocks[i]!.blockMaxCu.toNat - (sliceAt ir plan i k).cuConsumedBefore.toNat = left ir plan i (startAt ir plan i k) by unfold left; omega] at e2
  generalize hNe : left ir plan i (startAt ir plan i k) = N at *
  have hN32 : N < 2 ^ 32 := by rw [← hNe]; unfold left; omega
  rw [e1] at y1
  rw [e2] at ps
  rw [e3] at pl
  change PoolLe (cs.pool.appendRun ir (startAt ir plan i k) (stopAt ir plan i k) 0).1 _ at pl
  -- the run in the pool
  obtain ⟨toks, hro, iss⟩ := run_of_success (stopAt ir plan i k - startAt ir plan i k + 1) cs.pool (startAt ir plan i k) 0 hok
  have hsum := run_sum _ (Nat.le_refl _) hro r3
  have hcold : ∀ t ∈ toks, ColdTok ir.version t := run_toks hW.toPackedIrWf hW.operands hro fun q a b => (r3 q a b).known
  -- its table entry
  have hz1 := word_size cs.deopt cs.pool.refs.size.toUInt32
  have hz2 := word_size (pushTableU32LE cs.deopt cs.pool.refs.size.toUInt32) (sliceAt ir plan i k).startPc
  have hz3 := word_size (pushTableU32LE (pushTableU32LE cs.deopt cs.pool.refs.size.toUInt32) (sliceAt ir plan i k).startPc) (UInt32.ofNat N)
  have hps := ps.1
  have hdN : (cold ir plan).deoptN > 0 := by
    have := F.coldGood.replays
    rcases Nat.eq_zero_or_pos (cold ir plan).deoptN.toNat with h0 | h0
    · omega
    · exact UInt32.lt_iff_toNat_lt.mpr h0
  have hS : HasStepper ir plan := by
    have h : coldUses (cold ir plan) > 0 := by
      unfold coldUses; split
      · assumption
      · exact hdN
    unfold HasStepper; rw [decide_eq_true h]; rfl
  obtain ⟨CL, sw, sr, -⟩ := Fits.stepper F R hS base
  have small : (image ir plan).size < 2 ^ 32 := by rw [show (image ir plan).size = (fin ir plan).1.bytes.size from applyArm64Fixups_size _ _]; exact F.code
  have hle := pl.trans (midPool_le ir plan)
  have hwz := sw.1
  have hrz := sr.1
  have hdict := Gd.dict (by have := (poolLe_appendRun cs.pool ir (startAt ir plan i k) (stopAt ir plan i k) 0).words.1; have := hle.words.1; omega)
  have St := Issued.streamed iss hdict (by have := hle.words.1; show (cs.pool.appendRun ir _ _ _).1.words.size < _; omega)
  have stream := St.read hle.words sw (sr.mono hle.refs)
  have hoff : cs.pool.refs.size < 2 ^ 32 := by
    have := (poolLe_appendRun cs.pool ir (startAt ir plan i k) (stopAt ir plan i k) 0).refs.1
    have := hle.refs.1
    omega
  obtain ⟨P23, bt, w2, al2, o2, z2'⟩ := Fits.deoptEntry F hdN
  have z2 : bt.bytes.size = 4 * fidWord ir plan 24 := word_of_offset al2 o2 (Nat.le_trans (isPrefix_byteArray_append bt.bytes _).1 z2'.bytesPrefix.1) F.code
  have T := table_slice (offs := (fin ir plan).2) w2 z2'
  have hsz := T.1
  rw [show (cold ir plan).deopt.data.toList.length = (cold ir plan).deopt.size by simp] at hsz
  have hsz : bt.bytes.size + (cold ir plan).deopt.size ≤ (image ir plan).size := hsz
  have hf : base.toNat + (image ir plan).size ≤ 2 ^ 64 := X.img.fits X.wf
  have hqz : cs.buf.bytes.size = 4 * wordOf (fin ir plan).2 x.targetId := word_of_offset Gd.al o1 (Nat.le_trans (by rw [deoptStub_code]; exact (grew_emitL _ _ (_, _)).le) y1.bytesPrefix.1) F.code
  have hst := Gd.replays
  have hA : base + BitVec.ofNat 64 (bt.bytes.size + cs.deopt.size) = wordAddr base (fidWord ir plan 24) + BitVec.ofNat 64 (12 * cs.deoptN.toNat) := by
    rw [z2, hst, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hA' : (base + BitVec.ofNat 64 (bt.bytes.size + cs.deopt.size)).toNat = base.toNat + (bt.bytes.size + cs.deopt.size) := add_toNat (by omega)
  have u32 : ∀ v : UInt32, v.toBitVec = BitVec.ofNat 32 v.toNat := fun v => by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat]; exact (Nat.mod_eq_of_lt v.toNat_lt).symm
  have w12 := word_prefix (pushTableU32LE cs.deopt cs.pool.refs.size.toUInt32) (sliceAt ir plan i k).startPc
  have w23 := word_prefix (pushTableU32LE (pushTableU32LE cs.deopt cs.pool.refs.size.toUInt32) (sliceAt ir plan i k).startPc) (UInt32.ofNat N)
  have t1 := X.img.word T (t0 := cs.deopt) (v := cs.pool.refs.size.toUInt32) (by omega) (fun j hj => (ps.2 _ (by omega)).trans ((w23.2 _ (by omega)).trans (w12.2 _ (by omega))))
  have t2 := X.img.word T (t0 := pushTableU32LE cs.deopt cs.pool.refs.size.toUInt32) (v := (sliceAt ir plan i k).startPc) (by omega) (fun j hj => (ps.2 _ (by omega)).trans (w23.2 _ (by omega)))
  have t3 := X.img.word T (t0 := pushTableU32LE (pushTableU32LE cs.deopt cs.pool.refs.size.toUInt32) (sliceAt ir plan i k).startPc) (v := UInt32.ofNat N) (by omega) (fun j hj => ps.2 _ (by omega))
  rw [u32, Arm64Driver.small_id hoff] at t1
  rw [hz1, show bt.bytes.size + (cs.deopt.size + 4) = bt.bytes.size + cs.deopt.size + 4 by omega, BitVec.ofNat_add, ← BitVec.add_assoc, u32, show (sliceAt ir plan i k).startPc.toNat = st.vm.pc from hpc.symm] at t2
  rw [hz2, hz1, show bt.bytes.size + (cs.deopt.size + 4 + 4) = bt.bytes.size + cs.deopt.size + 8 by omega, BitVec.ofNat_add, ← BitVec.add_assoc, u32,
    show (UInt32.ofNat N).toNat = N by rw [UInt32.toNat_ofNat']; exact Nat.mod_eq_of_lt hN32] at t3
  have hcode := X.img.code
  have b1 : env.code.base.toNat ≤ (base + BitVec.ofNat 64 (bt.bytes.size + cs.deopt.size)).toNat := by rw [hA', hcode]; dsimp only; omega
  have b2 : (base + BitVec.ofNat 64 (bt.bytes.size + cs.deopt.size)).toNat + 12 ≤ env.code.base.toNat + env.code.len := by rw [hA', hcode]; dsimp only; omega
  generalize base + BitVec.ofNat 64 (bt.bytes.size + cs.deopt.size) = A at *
  have hfit := Arm64Call.EnvWf.code_fits X.wf
  have hsc := X.wf.stack_canon
  unfold HostSpan.canonicalLa48 la48UserLimit at hsc
  -- the frame
  have g0 := Live.ground X L
  have gle := g0.le
  have ghi := g0.hi
  have glo : env.stack.base.toNat + 192 ≤ (r (.GPR 31#5) s).toNat := by obtain ⟨_, _, I, _⟩ := L.inv; exact I.stackRoom.1
  have n16 : (r (.GPR 31#5) s - 16#64).toNat = (r (.GPR 31#5) s).toNat - 16 := by rw [BitVec.toNat_sub, show (16#64 : BitVec 64).toNat = 16 from rfl]; omega
  -- memory once the link is saved
  generalize hs' : write_mem_bytes 16 (r (.GPR 31#5) s - 16#64) (two (r (.GPR 30#5) s) 0#64) s = s'
  have mE : s'.mem = Memory.write_bytes 16 (r (.GPR 31#5) s - 16#64) (two (r (.GPR 30#5) s) 0#64) s.mem := by rw [← hs', Memory.write_mem_bytes_eq_mem_write_bytes]
  have rE : ∀ f, r f s' = r f s := fun f => by rw [← hs']; exact r_of_write_mem_bytes
  have L' : Live ir plan env base sp ra fb st N (wordOf (fin ir plan).2 x.targetId) s' :=
    L.low ((rE _).trans L.rel.1) ⟨loadedArm64_of_program_eq L.at'.1 (by rw [← hs']; exact write_mem_bytes_program ..), (rE _).trans L.at'.2⟩ (fun rn _ => rE _) fun a ha _ => by
      rw [mE]
      unfold Below48 at ha
      by_cases h : a.toNat < (r (.GPR 31#5) s - 16#64).toNat
      · exact Memory.write_bytes_eq_of_le (by omega) (by omega)
      · exact Memory.write_bytes_eq_of_ge (by omega) (by omega)
  obtain ⟨arena, o, I, Fr⟩ := L'.inv
  obtain ⟨HL, hp, hm⟩ := I.mapped
  have Rt : Root ir plan env base sp ra fb HL st.vm.frames (r (.GPR 31#5) s) (r (.GPR 30#5) s) (r (.GPR xCallDepth) s) s'.mem :=
    ⟨⟨arena, o, st, s', I, Fr, rfl, rfl, rE _, rE _, rE _, (hp .stack).symm⟩, L'.caller⟩
  have img0 : Arm64Call.ImageIn env s'.mem := L'.ready.image
  have g1 : Ground env (r (.GPR 31#5) s - 16#64) fb :=
    ⟨X.wf, by rw [BitVec.sub_eq_add_neg, show (-16#64 : BitVec 64) = BitVec.ofInt 64 (16 * (-1)) by decide]; exact aligned4_add_mul16 _ _ g0.align, by omega, by omega, X.room⟩
  -- the stub
  have C := placed_plain (base := base) R F.ids (is := deoptStubL cs.deoptN (fid plan 23) x.resumeTarget) rfl Gd.wf hqz (by rw [← deoptStub_code]; exact y1)
  unfold deoptStubL at C
  obtain ⟨c1, C⟩ := lat_append.mp C
  obtain ⟨c2, c3, C⟩ := C
  obtain ⟨c4, c5⟩ := lat_append.mp C
  simp only [ws_len, List.length_cons, List.length_nil, Nat.zero_add] at c2 c3 c4 c5
  refine OGo.trans (((On.start L.rel.1 L.at').run _ c1 ⟨g0.align, trivial⟩).lift) fun u1 h1 => ?_
  refine OGo.trans ((h1.mov (by decide) c2).lift) fun u2 h2 => ?_
  refine OGo.trans ((h2.bl c3).lift) fun u3 h3 => ?_
  have m3 : u3.mem = s'.mem := h3.mem.trans mE.symm
  -- the entry
  obtain ⟨be, we, ze, xe⟩ := P23.word F
  have Ce := placed_plain (base := base) R F.ids (is := deoptEntryL (fid plan 24) (fid plan 25)) rfl we ze (by rw [← deoptEntry_code]; exact xe)
  obtain ⟨d1, Ce⟩ := Ce
  obtain ⟨d2, d3⟩ := lat_append.mp Ce
  rw [ws_len] at d3
  refine OGo.trans ((h3.adr (by decide) d1).lift) fun u4 h4 => ?_
  refine OGo.trans ((h4.run _ d2 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩).lift) fun u5 h5 => ?_
  refine OGo.trans ((h5.b d3.1).lift) fun u6 h6 => ?_
  have m6 : u6.mem = s'.mem := h6.mem.trans mE.symm
  have hAe : h4.sy.G 16#5 + ((h4.sy.G 13#5 + h4.sy.G 13#5 <<< (1#6 : BitVec 6).toNat) <<< (2#6 : BitVec 6).toNat) = A := by
    show wordAddr base _ + ((cs.deoptN.toUInt64.toBitVec + cs.deoptN.toUInt64.toBitVec <<< (1#6 : BitVec 6).toNat) <<< (2#6 : BitVec 6).toNat) = _
    rw [hA]
    congr 1
    apply BitVec.eq_of_toNat_eq
    have hz := cs.deoptN.toNat_lt
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.reducePow, Nat.reduceMod, UInt64.toNat_toBitVec, UInt32.toNat_toUInt64]
    omega
  have rd : ∀ {d v : Nat} {imm : BitVec 12}, (zeroExtend 64 imm <<< 2 : BitVec 64) = BitVec.ofNat 64 d → d + 4 ≤ 12 → v < 2 ^ 32 → Memory.read_bytes 4 (A + BitVec.ofNat 64 d) env.image = BitVec.ofNat 32 v →
      setWidth 64 (Memory.read_bytes 4 (A + zeroExtend 64 imm <<< 2) h4.sy.M) = BitVec.ofNat 64 v := by
    intro d v imm he hd hv h
    have hAd : (A + BitVec.ofNat 64 d).toNat = A.toNat + d := add_toNat (by omega)
    rw [he, show h4.sy.M = s'.mem from mE.symm, (img0.read (n := 4) (by decide) hfit (by omega) (by omega)).trans h]
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
  have e13 : h5.sy.G 13#5 = BitVec.ofNat 64 cs.pool.refs.size := by
    show setWidth 64 (Memory.read_bytes 4 (h4.sy.G 16#5 + ((h4.sy.G 13#5 + h4.sy.G 13#5 <<< (1#6 : BitVec 6).toNat) <<< (2#6 : BitVec 6).toNat) + zeroExtend 64 0#12 <<< 2) h4.sy.M) = _
    rw [hAe]; exact rd (d := 0) (by decide) (by decide) hoff (by rw [BitVec.add_zero]; exact t1)
  have e14 : h5.sy.G 14#5 = BitVec.ofNat 64 st.vm.pc := by
    show setWidth 64 (Memory.read_bytes 4 (h4.sy.G 16#5 + ((h4.sy.G 13#5 + h4.sy.G 13#5 <<< (1#6 : BitVec 6).toNat) <<< (2#6 : BitVec 6).toNat) + zeroExtend 64 1#12 <<< 2) h4.sy.M) = _
    rw [hAe]; exact rd (d := 4) (by decide) (by decide) (by omega) t2
  have e17 : h5.sy.G 17#5 = BitVec.ofNat 64 N := by
    show setWidth 64 (Memory.read_bytes 4 (h4.sy.G 16#5 + ((h4.sy.G 13#5 + h4.sy.G 13#5 <<< (1#6 : BitVec 6).toNat) <<< (2#6 : BitVec 6).toNat) + zeroExtend 64 2#12 <<< 2) h4.sy.M) = _
    rw [hAe]; exact rd (d := 8) (by decide) (by decide) hN32 t3
  have old : ∀ rn, rn ∉ ([13#5, 14#5, 15#5, 16#5, 17#5, 30#5, 31#5] : List (BitVec 5)) → h5.sy.G rn = r (.GPR rn) s := fun rn hnot => by
    have h1 : Same [13#5, 14#5, 15#5, 16#5, 17#5, 30#5, 31#5] (here s).G h5.sy.G := by same
    exact h1 rn hnot
  have e31 : h5.sy.G 31#5 = r (.GPR 31#5) s - 16#64 := rfl
  -- the stepper
  obtain ⟨cst, e0, core, halts, -⟩ := core_parts CL
  have hm6 : HostMem ir.version env HL st.vm.mem fb.toNat u6 := hm.congr X.wf m6
  have run := start_run cst e0 g1 (by show (thePool ir plan).words.size < _; omega) (h6.weak (z' := ⟨h5.sy.G, noF, u6.mem⟩) (fun _ => rfl) h6.mem.symm (fun _ _ h => (by cases h)))
    ((old _ (by decide)).trans L.ctx) e31 rfl (R := regOf st.vm) (fun i hi => by
      have key : ∀ i : Fin 11, sbpfGpr i.val ∉ ([13#5, 14#5, 15#5, 16#5, 17#5, 30#5, 31#5] : List (BitVec 5)) := by decide
      rw [old _ (key ⟨i, hi⟩), L.rel.2.2 ⟨i, hi⟩]; exact congrArg UInt64.toBitVec (regOf_num st.vm hi)) hm6 e13 e14 (md := 1#64) (by show BitVec.partInstall _ _ _ _ = _; decide) e17 ((old _ (by decide)).trans L.rel.2.1)
    ((old _ (by decide)).trans L.fp) (old _ (by decide))
  refine OGo.trans run.lift fun u7 h7 => ?_
  rw [ite_eq_right (by decide), m6] at h7
  have hsz := L.size
  refine OGo.trans (replay_run X.serves core X.img g1 (Setting.helps X) rfl hW.noGaps (rp := 4 * fidWord ir plan 26 + ((thePool ir plan).words.size + cs.pool.refs.size))
    (by rw [← Nat.add_assoc]; exact stream) hcold (by omega) (by omega) (BitVec.sub_add_cancel _ _) h7) fun u8 h8 => ?_
  -- the guest's own steps
  have ov := over_of_run sys hW.toPackedIrWf hW.operands hW.noGaps _ (Nat.le_refl _) hro r3 (s := st) (t := st) ⟨rfl, L.cold, L.cold⟩ hpc (by omega) Gu.valid Gu.cacheless
  cases hq : runToks ir sys toks st with
  | cont s1 =>
    rw [hq] at h8 ov
    obtain ⟨HL', rf, rd', eL, hinv, hc8⟩ := h8
    obtain ⟨st1, wi, ev, c1'⟩ := ov
    have epc := wi.pc
    obtain ⟨_, p⟩ := wi.path
    have Rn := X64ColdSim.runToks_ran sys hcold hq
    have side := runToks_side sys hcold hq
    have ecu := Rn.cu
    have efr := Rn.frames
    have elay := Rn.layout
    have esz := Rn.size
    rw [ev] at hc8 hinv side ecu efr elay esz
    refine OGo.trans (replay_back halts g1 (j := wordOf (fin ir plan).2 x.targetId + 1 + measureMovImm64Words cs.deoptN.toUInt64 + 1) rfl hc8).lift fun u9 ⟨G9, h9, o9, top⟩ => ?_
    refine OGo.trans ((h9.run _ c4 ⟨by show Aligned (G9 31#5) 4; rw [o9.sp]; exact g1.align, trivial⟩).lift) fun u10 h10 => ?_
    refine ((h10.b c5.1).lift).mono fun u11 h11 => .inl ⟨_, st1, p, Gu.path p side elay, epc, by omega, ?_⟩
    have m11 : u11.mem = u9.mem := h11.mem
    -- the saved link
    have link : Memory.read_bytes 16 (r (.GPR 31#5) s - 16#64) u9.mem = two (r (.GPR 30#5) s) 0#64 := by
      rw [show Memory.read_bytes 16 (r (.GPR 31#5) s - 16#64) u9.mem = Memory.read_bytes 16 (r (.GPR 31#5) s - 16#64) s'.mem from
        Arm64Call.readBytes_congr (by decide) fun j hj => o9.held.above _ (by rw [add_toNat (by omega)]; omega) (by rw [add_toNat (by omega)]; omega) (.inl (by rw [add_toNat (by omega)]; omega)), mE]
      exact Arm64Walk.read_same (by omega) (by decide)
    have o11 : Outside ir.version env (r (.GPR 31#5) s) fb (r (.GPR 30#5) s) (r (.GPR xCallDepth) s) s'.mem HL' st1.vm.mem (regOf st1.vm) (st.vm.cu.toBitVec - BitVec.ofNat 64 N)
        (up (up G9 30#5 (extractLsb' 0 64 (Memory.read_bytes 16 (G9 31#5) u9.mem))) 31#5 (G9 31#5 + 16#64)) u11 := by
      have ne : ∀ (rn : BitVec 5), rn ≠ 30#5 → rn ≠ 31#5 → (up (up G9 30#5 (extractLsb' 0 64 (Memory.read_bytes 16 (G9 31#5) u9.mem))) 31#5 (G9 31#5 + 16#64) : Regs) rn = G9 rn := fun rn a b => by
        rw [up_ne _ _ b, up_ne _ _ a]
      have key : ∀ i : Fin 11, sbpfGpr i.val ≠ 30#5 ∧ sbpfGpr i.val ≠ 31#5 := by decide
      refine ⟨⟨?_, ?_, o9.held.host.congr X.wf m11, fun y a b c => ?_⟩, (ne _ (by decide) (by decide)).trans o9.ctx, fun j hj => (ne _ (key ⟨j, hj⟩).1 (key ⟨j, hj⟩).2).trans (o9.regs j hj),
        (ne _ (by decide) (by decide)).trans o9.cu, (ne _ (by decide) (by decide)).trans o9.dep, (ne _ (by decide) (by decide)).trans o9.fb, ?_, ?_⟩
      · rw [m11, link, two_lo]
      · intro j hj; rw [m11]; exact o9.held.regs j hj
      · rw [m11]; exact o9.held.above y (by omega) b c
      · rw [up_ne _ _ (by decide), up_self, o9.sp, link, two_lo]
      · rw [up_self, o9.sp, BitVec.sub_add_cancel]
    have on11 : On base (image ir plan) out ⟨up (up G9 30#5 (extractLsb' 0 64 (Memory.read_bytes 16 (G9 31#5) u9.mem))) 31#5 (G9 31#5 + 16#64), noF, u11.mem⟩ u11 :=
      hr ▸ h11.weak (z' := ⟨up (up G9 30#5 (extractLsb' 0 64 (Memory.read_bytes 16 (G9 31#5) u9.mem))) 31#5 (G9 31#5 + 16#64), noF, u11.mem⟩) (fun _ => rfl) h11.mem.symm (fun _ _ h => (by cases h))
    have Rt1 := Rt.layout eL
    rw [← efr] at Rt1
    obtain ⟨arena1, oa, I1, F1, -⟩ := Rt1.back on11 o11 (by rw [up_ne _ _ (by decide), up_ne _ _ (by decide), (vers X).1]; exact top)
    refine ⟨o11.boundary on11 ?_, on11.at', ⟨arena1, oa, I1, F1⟩, Rt1.callerAt X o11.held, by omega, c1'⟩
    -- the meter
    apply BitVec.eq_of_toInt_eq
    have ea : st1.vm.cu = st.vm.cu - Int64.ofInt (toks.length : Int) := by
      apply Int64.toInt_inj.mp
      rw [int64_sub_nat_toInt_exact _ _ (by omega)]; omega
    rw [ea]
    show (st.vm.cu.toBitVec - BitVec.ofNat 64 N).toInt = (st.vm.cu.toBitVec - BitVec.ofInt 64 (toks.length : Int) - BitVec.ofNat 64 (left ir plan i (stopAt ir plan i k))).toInt
    rw [BitVec.ofInt_natCast, BitVec.sub_sub, ← BitVec.ofNat_add, hsum, ← hN]
  | halt code vm =>
    rw [hq] at h8 ov
    obtain ⟨HL', m', rf, rd', j, hj, hne, hinv, hc8⟩ := h8
    obtain ⟨vm', hd, al⟩ := ov
    refine OGo.trans (halt_run halts g1 hj (fun h => absurd h hne) (by unfold paid; rw [ite_eq_left rfl]; exact hinv.symm) hc8).lift fun u9 h9 => ?_
    have hcode : code = .outOfCompute ∨ code = .divByZeroOrOverflow ∨ code = .accessViolation := by
      rcases hj with ⟨a, -⟩ | ⟨a, -⟩ | ⟨a, -⟩
      · exact .inl a
      · exact .inr (.inr a)
      · exact .inr (.inl a)
    obtain ⟨n', u10, r4, ho⟩ := Leaving.halts X hcode L'.caller g1 h9
    exact (show Go u9 _ from ⟨n', u10, r4, .inr ⟨code, vm', hd, Failed.alike ⟨by rcases hcode with rfl | rfl | rfl <;> decide, ho⟩ al⟩⟩).lift
  | contSpan => rw [hq] at h8; exact h8.elim
  | haltSpan => rw [hq] at h8; exact h8.elim

/-! ## The checks -/

/-- A window check of the driver leaves for its miss stub, and that is where it goes on from. -/
def missOf (D : UInt32) (d : SlotSt) (w : WindowGuardPlan) : QueuedWinMiss :=
  { targetId := d.offs.size.toUInt32, deoptTarget := D, resumeAfterGuard := (d.offs.push 0).size.toUInt32, guard := w }

/-- **One check of a slice**: behind it with the window held, or at the slice's replay. -/
theorem guard_step (X : Setting ir plan H base fb) {d : SlotSt} {D : UInt32} {w : WindowGuardPlan} (W : GuardWf w) {st : PackedIrState} {n : Nat} {s : ArmState} {gs : List WindowGuardPlan}
    (hw : CodeBufFixupsWf d.buf) (al : d.buf.bytes.size % 4 = 0) (ext : CodeBufExtends (guardNext D d w).buf (fin ir plan).1) (hm : MissAt ir plan (missOf D d w))
    (hl : (fin ir plan).2[(missOf D d w).resumeAfterGuard.toNat]! = (guardNext D d w).buf.bytes.size.toUInt32) (use : (if w.writable then (cold ir plan).wr else (cold ir plan).ld) = true)
    (L : Live ir plan env base sp ra fb st n (word d) s) (hgs : Arm64SlowMem.Held ir.version env gs st s) (hd : ∀ g' ∈ gs, winRegOf g'.winSlot ≠ winRegOf w.winSlot) :
    ∃ k t, StepN arm64HostMachine k s t ∧ Arm64SlowMem.Held ir.version env gs st t ∧
      ((Live ir plan env base sp ra fb st n (word (guardNext D d w)) t ∧ Arm64SlowMem.Held ir.version env [w] st t) ∨ Live ir plan env base sp ra fb st n (wordOf (fin ir plan).2 D) t) := by
  have F := X.cov.fits
  have hz : d.buf.bytes.size = 4 * word d := by unfold word; omega
  have code := F.code
  have hle := ext.bytesPrefix.1
  have en : word (guardNext D d w) = word d + measureArm64IndexedWinGuardWords w true := by
    unfold word
    show (emitArm64IndexedWinGuard d.buf w _ d.offs.size.toUInt32 true).bytes.size / 4 = _
    rw [emitArm64IndexedWinGuard_size, hz]; unfold word; omega
  obtain ⟨k1, t1, r1, h1, ⟨L1, q1⟩ | ⟨L1, v1⟩⟩ := check_run (gs := gs) X L W hw hz (miss := d.offs.size.toUInt32) ext hgs hd
  · exact ⟨k1, t1, r1, h1, .inl ⟨en ▸ L1, q1⟩⟩
  obtain ⟨cs, Gd, o1, x1, -⟩ := hm
  dsimp only at x1
  rw [miss_code] at x1
  have hq : cs.buf.bytes.size = 4 * wordOf (fin ir plan).2 d.offs.size.toUInt32 := word_of_offset Gd.al o1 (Nat.le_trans (grew_emitL _ _ (_, _)).le x1.bytesPrefix.1) code
  have C := placed_plain (base := base) X.cov.reloc F.ids (miss_plain _ _ _ _ _ _) Gd.wf hq x1
  obtain ⟨k2, t2, r2, h2, ⟨L2, q2⟩ | L2⟩ := miss_run (gs := gs) X L1 W rfl _ C use v1 h1 hd
  · refine ⟨_, t2, r1.trans r2, h2, .inl ⟨?_, q2⟩⟩
    have e : wordOf (fin ir plan).2 (missOf D d w).resumeAfterGuard = word (guardNext D d w) := by
      unfold wordOf word
      rw [hl, Arm64Driver.small_id (by omega)]
    exact e ▸ L2
  · exact ⟨_, t2, r1.trans r2, h2, .inr L2⟩

theorem guards_kept (d : UInt32) : ∀ (l : List WindowGuardPlan) (t : SlotSt), (l.foldl (guardNext d) t).ld = t.ld ∧ (l.foldl (guardNext d) t).wr = t.wr ∧ (l.foldl (guardNext d) t).deopts = t.deopts
  | [], _ => ⟨rfl, rfl, rfl⟩
  | g :: l, t => guards_kept d l (guardNext d t g)

/-- **What the host does in front of a slice with checks.** -/
theorem headed (X : Setting ir plan H base fb) {isl : Arm64Island} {i : Nat} {t : HotSt} {k : Nat} {st : PackedIrState} {m : ArmState × HostSide} (G : Guest ir sys st m.2)
    (A : AtSlice ir plan env base sp ra fb isl i t k st m.1) (hc : checks ir plan i k ≠ []) : Headed (Failed env sp ra) ir plan H base sp ra fb isl i t k st m := by
  have F := X.cov.fits
  have S := X.cov.shape A.lt A.idx
  have fit := X.cov.slices i A.lt k A.idx
  have I := inBlock_head X.cov A.lt A.block A.pick A.idx
  have B := A.block
  have L := A.live
  have e0 := sliceHead_checks (ir := ir) (plan := plan) (bi := i) (k := k) (u := sliceIn ir plan isl.islandId i t k) rfl (by
    revert hc; show guardsOf _ ≠ [] → _; cases guardsOf (sliceAt ir plan i k).kind <;> simp)
  -- what the slots behind the checks keep
  have run := I.run
  have tail := fun Y => (slice_rest (ir := ir) (plan := plan) isl.islandId i t (k := k + 1) A.idx Y (fun h => absurd h (Nat.succ_ne_zero _))).1
  have ids : (blockSlots ir plan isl.islandId i t).offs.size < 2 ^ 32 := B.ids
  have ext := ((((run.keeps 0).buf).trans (grew_tail isl t A.idx)).ext (Nat.lt_of_le_of_lt B.ext.bytesPrefix.1 F.code)).trans B.ext
  have code := ext.bytesPrefix.1
  obtain ⟨qm, qd, ql, qw⟩ := Arm64Driver.slots_rest (ir := ir) (plan := plan) isl.islandId i (sliceAt ir plan i k).endPc.toNat ((sliceAt ir plan i k).endPc.toNat - (sliceAt ir plan i k).startPc.toNat - 0) 0
    (sliceHead ir plan i k (sliceIn ir plan isl.islandId i t k))
  obtain ⟨-, -, sm, sd⟩ := Arm64ProgramSim.slots_rest (ir := ir) (plan := plan) isl.islandId i t A.idx
  have uld : (sliceHead ir plan i k (sliceIn ir plan isl.islandId i t k)).ld = true → (cold ir plan).ld = true := fun h => by
    refine B.uses.1 ?_
    have e : blockSlots ir plan isl.islandId i t = loop (sliceNext ir plan isl.islandId i) (k + 1) (plan.blocks[i]!.slices.size - (k + 1)) (sliceIn ir plan isl.islandId i t (k + 1)) := by
      unfold blockSlots sliceIn
      have := A.idx
      rw [show plan.blocks[i]!.slices.size - 0 = (k + 1) + (plan.blocks[i]!.slices.size - (k + 1)) by omega, loop_split, Nat.zero_add]
    rw [e]
    exact (slices_uses ir plan isl.islandId i _ _ _).1 (by rw [sliceIn_succ]; exact (edge_rest ir plan isl.islandId i k _).2.2.2.2.2.1.trans (ql.trans h))
  have uwr : (sliceHead ir plan i k (sliceIn ir plan isl.islandId i t k)).wr = true → (cold ir plan).wr = true := fun h => by
    refine B.uses.2 ?_
    have e : blockSlots ir plan isl.islandId i t = loop (sliceNext ir plan isl.islandId i) (k + 1) (plan.blocks[i]!.slices.size - (k + 1)) (sliceIn ir plan isl.islandId i t (k + 1)) := by
      unfold blockSlots sliceIn
      have := A.idx
      rw [show plan.blocks[i]!.slices.size - 0 = (k + 1) + (plan.blocks[i]!.slices.size - (k + 1)) by omega, loop_split, Nat.zero_add]
    rw [e]
    exact (slices_uses ir plan isl.islandId i _ _ _).2 (by rw [sliceIn_succ]; exact (edge_rest ir plan isl.islandId i k _).2.2.2.2.2.2.trans (qw.trans h))
  -- a label bound at or in front of the head keeps its offset
  have hzh : (sliceHead ir plan i k (sliceIn ir plan isl.islandId i t k)).offs.size ≤ (sliceOut ir plan isl.islandId i t k).offs.size := (run.keeps 0).offs.size
  have hzo : (sliceOut ir plan isl.islandId i t k).offs.size ≤ (blockSlots ir plan isl.islandId i t).offs.size := by
    have h := (tail 0).offs.size
    rw [sliceIn_succ] at h
    refine Nat.le_trans (Nat.le_of_eq ?_) h
    unfold sliceNext; dsimp only; rw [bindBody_size, Arm64Driver.set_size]
  have hz0 : (sliceIn ir plan isl.islandId i t k).offs.size + 2 ≤ (sliceHead ir plan i k (sliceIn ir plan isl.islandId i t k)).offs.size := by
    rw [e0]
    refine Nat.le_trans ?_ (keeps_guards 0 _ _ (checksFrom plan i (sliceAt ir plan i k) (sliceIn ir plan isl.islandId i t k))).offs.size
    show _ ≤ (((sliceIn ir plan isl.islandId i t k).offs.push 0).push 0).size
    rw [Array.size_push, Array.size_push]; exact Nat.le_refl _
  have low : bodyAt plan i < (sliceIn ir plan isl.islandId i t k).offs.size := by
    have h1 := B.room
    have h2 : t.offs.size ≤ (blockHead plan i t).offs.size := by unfold blockHead; dsimp only; rw [Array.size_push, Arm64Driver.set_size]; omega
    have h3 : (blockHead plan i t).offs.size ≤ (sliceIn ir plan isl.islandId i t k).offs.size := (keeps_slices ir plan (X := 0) isl.islandId i k 0 (blockHead plan i t) (fun _ => by unfold bodyAt; omega)).offs.size
    have := A.lt
    unfold bodyAt; omega
  have label : ∀ Y, (sliceIn ir plan isl.islandId i t k).offs.size < Y → Y < (sliceHead ir plan i k (sliceIn ir plan isl.islandId i t k)).offs.size → (blockSlots ir plan isl.islandId i t).offs[Y]! = (sliceHead ir plan i k (sliceIn ir plan isl.islandId i t k)).offs[Y]! := fun Y h1 h2 => by
    have h3 := (run.keeps 0).offs.size
    have t1 := (tail Y).offs.keep ids (by rw [sliceIn_succ]; unfold sliceNext; dsimp only; rw [bindBody_size, Arm64Driver.set_size]; exact Nat.lt_of_lt_of_le h2 h3)
    refine t1.trans ?_
    have e : (sliceIn ir plan isl.islandId i t (k + 1)).offs[Y]! = (sliceSlots ir plan isl.islandId i k (sliceIn ir plan isl.islandId i t k)).offs[Y]! := by
      rw [sliceIn_succ]
      unfold sliceNext bindBody
      dsimp only
      split
      · rw [Arm64Driver.set_get_ne _ (by omega), Arm64Driver.set_get_ne _ (by rw [Arm64Driver.small_id (by omega)]; omega)]
      · rw [Arm64Driver.set_get_ne _ (by rw [Arm64Driver.small_id (by omega)]; omega)]
    exact e.trans ((run.keeps Y).offs.keep (Nat.lt_of_le_of_lt hzo ids) h2)
  -- the word behind the slice
  have back : wordOf (fin ir plan).2 (sliceIn ir plan isl.islandId i t k).offs.size.toUInt32 = word (sliceIn ir plan isl.islandId i t (k + 1)) := by
    have hlt : (sliceIn ir plan isl.islandId i t k).offs.size < (sliceSlots ir plan isl.islandId i k (sliceIn ir plan isl.islandId i t k)).offs.size :=
      Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide)) (Nat.le_trans hz0 hzh)
    have hx := (B.deopts _ (sd { targetId := ((sliceIn ir plan isl.islandId i t k).offs.push 0).size.toUInt32, slice := sliceAt ir plan i k, resumeTarget := (sliceIn ir plan isl.islandId i t k).offs.size.toUInt32, blockMaxCu := plan.blocks[i]!.blockMaxCu.toNat } (by
      unfold sliceOut; rw [show (sliceSlots ir plan isl.islandId i k (sliceIn ir plan isl.islandId i t k)).deopts = _ from qd, e0, (guards_kept _ _ _).2.2]
      exact Array.mem_toList_iff.mpr Array.mem_push_self))).2
    dsimp only at hx
    unfold wordOf word
    rw [hx, Arm64Driver.small_id (by omega)]
    have hsz : (sliceIn ir plan isl.islandId i t (k + 1)).offs.size = (sliceSlots ir plan isl.islandId i k (sliceIn ir plan isl.islandId i t k)).offs.size := by
      rw [sliceIn_succ]; unfold sliceNext; dsimp only; rw [bindBody_size, Arm64Driver.set_size]
    have t1 := (tail (sliceIn ir plan isl.islandId i t k).offs.size).offs.keep ids (by dsimp only; omega)
    rw [show (blockSlots ir plan isl.islandId i t).offs[(sliceIn ir plan isl.islandId i t k).offs.size]! = _ from t1]
    have h2 : (sliceIn ir plan isl.islandId i t (k + 1)).buf.bytes.size < 2 ^ 32 := Nat.lt_of_le_of_lt (Nat.le_trans ((tail 0).buf.trans (show Grew _ (blockNext ir plan isl.islandId isl.endBlk i t).buf by
      show Grew _ (islandJump _ _ _ _ _); unfold islandJump; infer_instance)).le B.ext.bytesPrefix.1) F.code
    have e : (sliceIn ir plan isl.islandId i t (k + 1)).offs[(sliceIn ir plan isl.islandId i t k).offs.size]! = (sliceIn ir plan isl.islandId i t (k + 1)).buf.bytes.size.toUInt32 := by
      rw [sliceIn_succ]
      unfold sliceNext bindBody
      dsimp only
      split
      · rw [Arm64Driver.set_get_ne _ (Nat.ne_of_lt low), Arm64Driver.small_id (by omega), Arm64Driver.set_get _ hlt]
      · rw [Arm64Driver.small_id (by omega), Arm64Driver.set_get _ hlt]
    dsimp only
    rw [e, Arm64Driver.small_id h2]
  -- the replay, from its stub
  have replay : ∀ {n : Nat} {s : ArmState}, StepN (oracleMachine H) n m (s, m.2) → Live ir plan env base sp ra fb st (left ir plan i (startAt ir plan i k)) (wordOf (fin ir plan).2 ((sliceIn ir plan isl.islandId i t k).offs.push 0).size.toUInt32) s →
      Headed (Failed env sp ra) ir plan H base sp ra fb isl i t k st m := fun {n s} r0 L0 => by
    have hd := (B.deopts _ (sd { targetId := ((sliceIn ir plan isl.islandId i t k).offs.push 0).size.toUInt32, slice := sliceAt ir plan i k, resumeTarget := (sliceIn ir plan isl.islandId i t k).offs.size.toUInt32, blockMaxCu := plan.blocks[i]!.blockMaxCu.toNat } (by
      unfold sliceOut; rw [show (sliceSlots ir plan isl.islandId i k (sliceIn ir plan isl.islandId i t k)).deopts = _ from qd, e0, (guards_kept _ _ _).2.2]
      exact Array.mem_toList_iff.mpr Array.mem_push_self))).1
    obtain ⟨n', u, r1, ⟨c, st1, p, G1, q1, q2, L1⟩ | ⟨code, vm, hf, ho⟩⟩ := replay_slice (H := H) X A.lt A.idx hc G A.pc A.fund hd rfl rfl back L0
    · exact ⟨_, u, r0.trans r1, .inr (.inl ⟨c, st1, p, G1, q1, q2, L1⟩)⟩
    · refine ⟨0, m.1, .zero _, .inr (.inr ⟨code, vm, hf, n + n', (u, m.2), ?_, r0.trans r1, ho⟩)⟩
      rcases Nat.eq_zero_or_pos (n + n') with h0 | h0
      · have h := r0.trans r1
        rw [h0] at h
        have z : ∀ {a b : ArmState × HostSide}, StepN (oracleMachine H) 0 a b → b = a := fun h => by cases h; rfl
        have em := z h
        exact absurd ho.2 (live_not_halted (by rw [show u = m.1 from congrArg Prod.fst em]; exact A.live))
      · exact h0
  have missed : ∀ x ∈ (sliceHead ir plan i k (sliceIn ir plan isl.islandId i t k)).misses.toList, (sliceIn ir plan isl.islandId i t k).offs.size < x.resumeAfterGuard.toNat → x.resumeAfterGuard.toNat < (sliceHead ir plan i k (sliceIn ir plan isl.islandId i t k)).offs.size →
      MissAt ir plan x ∧ (fin ir plan).2[x.resumeAfterGuard.toNat]! = (sliceHead ir plan i k (sliceIn ir plan isl.islandId i t k)).offs[x.resumeAfterGuard.toNat]! := fun x hx h1 h2 => by
    obtain ⟨a, b⟩ := B.misses x (sm x (by unfold sliceOut; rw [show (sliceSlots ir plan isl.islandId i k (sliceIn ir plan isl.islandId i t k)).misses = _ from qm]; exact hx))
    exact ⟨a, b.trans (label _ h1 h2)⟩
  have small := Nat.lt_of_le_of_lt hzh (Nat.lt_of_le_of_lt hzo ids)
  have wfc : CodeBufFixupsWf (sliceIn ir plan isl.islandId i t k).buf ∧ (sliceIn ir plan isl.islandId i t k).buf.bytes.size % 4 = 0 := by
    have g0 : Grew t.buf (blockHead plan i t).buf := by unfold blockHead; infer_instance
    have g := g0.trans (grew_in (ir := ir) isl.islandId i t k)
    exact ⟨g.wf (Nat.lt_of_le_of_lt (Nat.le_trans (head_grew (ir := ir) (plan := plan) i k (sliceIn ir plan isl.islandId i t k)).le code) F.code) B.wf, g.al B.al⟩
  have flags := guards_kept ((sliceIn ir plan isl.islandId i t k).offs.push 0).size.toUInt32 (guardsOf (sliceAt ir plan i k).kind) (checksFrom plan i (sliceAt ir plan i k) (sliceIn ir plan isl.islandId i t k))
  rw [← e0] at flags
  have use : ∀ w ∈ guardsOf (sliceAt ir plan i k).kind, (if w.writable then (cold ir plan).wr else (cold ir plan).ld) = true := fun w hw => by
    cases hwr : w.writable
    · rw [ite_eq_right (by decide)]
      refine uld (flags.1.trans ?_)
      show ((sliceIn ir plan isl.islandId i t k).ld || _) = true
      rw [List.any_eq_true.mpr ⟨w, hw, by rw [hwr]; rfl⟩, Bool.or_true]
    · rw [ite_eq_left rfl]
      refine uwr (flags.2.1.trans ?_)
      show ((sliceIn ir plan isl.islandId i t k).wr || _) = true
      rw [List.any_eq_true.mpr ⟨w, hw, hwr⟩, Bool.or_true]
  have gwf : ∀ w ∈ guardsOf (sliceAt ir plan i k).kind, GuardWf w := fun w hw => ⟨(fit.wf w hw).1, (fit.wf w hw).2⟩
  have none' : ∀ {s : ArmState}, Arm64SlowMem.Held ir.version env [] st s := fun _ h => absurd h List.not_mem_nil
  have apart := fit.apart
  have rz : ∀ (d : SlotSt) (D : UInt32) (w : WindowGuardPlan), (guardNext D d w).offs.size = d.offs.size + 2 := fun d D w => by
    show (((d.offs.push 0).push 0).set! _ _).size = _
    rw [Arm64Driver.set_size, Array.size_push, Array.size_push]
  have rs : ∀ {d : SlotSt} {D : UInt32} {w : WindowGuardPlan}, d.offs.size + 2 < 2 ^ 32 → (missOf D d w).resumeAfterGuard.toNat = d.offs.size + 1 ∧
      (guardNext D d w).offs[d.offs.size + 1]! = (guardNext D d w).buf.bytes.size.toUInt32 := fun {d D w} h => by
    have e : ((d.offs.push 0).size.toUInt32).toNat = d.offs.size + 1 := by rw [Array.size_push, Arm64Driver.small_id (by omega)]
    refine ⟨e, ?_⟩
    · show (((d.offs.push 0).push 0).set! ((d.offs.push 0).size.toUInt32).toNat _)[_]! = _
      rw [e]
      exact Arm64Driver.set_get _ (by rw [Array.size_push, Array.size_push]; omega)
  have c0s : (checksFrom plan i (sliceAt ir plan i k) (sliceIn ir plan isl.islandId i t k)).offs.size = (sliceIn ir plan isl.islandId i t k).offs.size + 2 := by
    show (((sliceIn ir plan isl.islandId i t k).offs.push 0).push 0).size = _
    rw [Array.size_push, Array.size_push]
  revert hc
  have eh : checks ir plan i k = guardsOf (sliceAt ir plan i k).kind := rfl
  show guardsOf (sliceAt ir plan i k).kind ≠ [] → _
  rw [eh] at apart
  cases hk : (sliceAt ir plan i k).kind with
  | plain => exact fun h => absurd rfl h
  | guarded1 w =>
    intro _
    rw [hk] at e0 use gwf
    have e0 : sliceHead ir plan i k (sliceIn ir plan isl.islandId i t k) = guardNext ((sliceIn ir plan isl.islandId i t k).offs.push 0).size.toUInt32 (checksFrom plan i (sliceAt ir plan i k) (sliceIn ir plan isl.islandId i t k)) w := e0
    have z2 := rz (checksFrom plan i (sliceAt ir plan i k) (sliceIn ir plan isl.islandId i t k)) ((sliceIn ir plan isl.islandId i t k).offs.push 0).size.toUInt32 w
    obtain ⟨z1, z3⟩ := rs (d := checksFrom plan i (sliceAt ir plan i k) (sliceIn ir plan isl.islandId i t k)) (D := ((sliceIn ir plan isl.islandId i t k).offs.push 0).size.toUInt32) (w := w) (by rw [← z2, ← e0]; exact small)
    obtain ⟨hm, hl⟩ := missed (missOf ((sliceIn ir plan isl.islandId i t k).offs.push 0).size.toUInt32 (checksFrom plan i (sliceAt ir plan i k) (sliceIn ir plan isl.islandId i t k)) w) (by rw [e0]; exact Array.mem_toList_iff.mpr Array.mem_push_self) (by rw [z1]; omega) (by rw [z1, e0, z2]; omega)
    obtain ⟨n, u, r1, -, ⟨L1, q1⟩ | L1⟩ := guard_step (gs := []) X (gwf w List.mem_cons_self) (d := checksFrom plan i (sliceAt ir plan i k) (sliceIn ir plan isl.islandId i t k)) wfc.1 wfc.2 (by rw [← e0]; exact ext) hm
      (by rw [hl, z1, e0, z3]) (use w List.mem_cons_self) L none' (fun _ h => absurd h List.not_mem_nil)
    · exact ⟨n, u, stepN_oracle H m.2 r1, .inl ⟨by rw [e0]; exact L1, by rw [eh, hk]; exact q1⟩⟩
    · exact replay (stepN_oracle H m.2 r1) L1
  | guarded2 w v =>
    intro _
    rw [hk] at e0 use gwf apart
    generalize hD : ((sliceIn ir plan isl.islandId i t k).offs.push 0).size.toUInt32 = D at *
    generalize hd0 : checksFrom plan i (sliceAt ir plan i k) (sliceIn ir plan isl.islandId i t k) = d0 at *
    have e0 : sliceHead ir plan i k (sliceIn ir plan isl.islandId i t k) = guardNext D (guardNext D d0 w) v := e0
    have y1 := rz d0 D w
    have y2 := rz (guardNext D d0 w) D v
    have hs2 : (guardNext D (guardNext D d0 w) v).offs.size < 2 ^ 32 := by rw [← e0]; exact small
    have K := fun Y => keeps_guard Y (if v.writable then arm64WrWinTblOff else arm64RoWinTblOff) D (guardNext D d0 w) v
    have g2 : Grew (guardNext D d0 w).buf (guardNext D (guardNext D d0 w) v).buf := (K 0).buf
    have g1 : Grew d0.buf (guardNext D d0 w).buf := (keeps_guard 0 (if w.writable then arm64WrWinTblOff else arm64RoWinTblOff) D d0 w).buf
    rw [e0] at ext code
    have ext1 := (g2.ext (Nat.lt_of_le_of_lt code F.code)).trans ext
    have wf0 : CodeBufFixupsWf d0.buf ∧ d0.buf.bytes.size % 4 = 0 := by rw [← hd0]; exact wfc
    obtain ⟨z1, z3⟩ := rs (d := d0) (D := D) (w := w) (by omega)
    obtain ⟨x1, x3⟩ := rs (d := guardNext D d0 w) (D := D) (w := v) (by omega)
    obtain ⟨hm, hl⟩ := missed (missOf D d0 w) (by rw [e0]; exact Array.mem_toList_iff.mpr (Array.mem_push_of_mem _ Array.mem_push_self)) (by rw [z1]; omega) (by rw [z1, e0]; omega)
    obtain ⟨hm', hl'⟩ := missed (missOf D (guardNext D d0 w) v) (by rw [e0]; exact Array.mem_toList_iff.mpr Array.mem_push_self) (by rw [x1]; omega) (by rw [x1, e0]; omega)
    obtain ⟨n, u, r1, -, ⟨L1, q1⟩ | L1⟩ := guard_step (gs := []) X (gwf w List.mem_cons_self) (d := d0) wf0.1 wf0.2 ext1 hm
      (by rw [hl, z1, e0, ← z3]; exact (K _).offs.keep hs2 (by show _ < (guardNext D d0 w).offs.size; omega)) (use w List.mem_cons_self) (by rw [← hd0]; exact L) none' (fun _ h => absurd h List.not_mem_nil)
    · obtain ⟨n', u', r2, q1', ⟨L2, q2⟩ | L2⟩ := guard_step (gs := [w]) X (gwf v (List.mem_cons_of_mem _ List.mem_cons_self)) (d := guardNext D d0 w) (g1.wf (Nat.lt_of_le_of_lt ext1.bytesPrefix.1 F.code) wf0.1) (g1.al wf0.2) ext hm'
        (by rw [hl', x1, e0, x3]) (use v (List.mem_cons_of_mem _ List.mem_cons_self)) L1 q1 (fun g' hg => by rw [List.mem_singleton.mp hg]; exact apart w v rfl)
      · refine ⟨_, u', (stepN_oracle H m.2 r1).trans (stepN_oracle H m.2 r2), .inl ⟨by rw [e0]; exact L2, ?_⟩⟩
        rw [eh, hk]
        intro g' hg
        rcases List.mem_cons.mp hg with rfl | hg
        · exact q1' _ List.mem_cons_self
        · exact q2 _ hg
      · exact replay ((stepN_oracle H m.2 r1).trans (stepN_oracle H m.2 r2)) L2
    · exact replay (stepN_oracle H m.2 r1) L1

end

#trjitt_verify_axioms runToks_side
#trjitt_verify_axioms Fits.deoptEntry
#trjitt_verify_axioms replay_slice
#trjitt_verify_axioms guard_step
#trjitt_verify_axioms headed

end Trjitt.Backend.Arm64Cold
