import Trjitt.Backend.Arm64ColdPlaced
import Trjitt.Backend.Arm64ColdParts
import Trjitt.Backend.Arm64PureOoc
import Trjitt.Backend.X64GuestFacts

/-!
# Underfunded blocks of a compiled ARM64 program

`cold_block_ooc`: when the guest cannot pay for a block of instructions, window accesses and macros that are their words, the host leaves
through the block's descriptor, runs it word by word on the shared stepper, and reports the guest's halt to the C caller. `broke_all` is
`Broke` for every block that `coldB` or the earlier checks accept.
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
open Trjitt.Backend.X64ColdSim (Sits Issued.streamed regOf regOf_num)
open Trjitt.Backend.X64ColdBroke (coldTakes takes_any)
open Trjitt.Backend.Arm64IsaLemmas (xTmp1 xTmp2 xTmp3 xCtx xCu xWin0 xWin1 sbpfGpr)

set_option maxHeartbeats 200000
set_option autoImplicit false

/-- **Plain code anywhere in the final buffer.** -/
theorem placed_plain {base : BitVec 64} {cb : CodeBuf} {offs : Array UInt32} (R : relocOk cb offs = true) (hs : offs.size < 2 ^ 32) {is : List L} (hp : plain is = true) {b : CodeBuf} {i : Nat}
    (hw : CodeBufFixupsWf b) (hz : b.bytes.size = 4 * i) (ext : CodeBufExtends (codeOf is b) cb) : LAt base (applyArm64Fixups cb offs) (wordOf offs) offs.size i is := by
  have e := codeOf_eq hp offs.size b offs
  have ha : allocs is = 0 := by rw [allocs_ops, plain_ops hp]; rfl
  exact placed R is 0 [] (b, offs) i (by rw [plain_ops hp]; rfl) rfl (by omega) hw hz (by rw [e]; exact ext) (fun j h1 h2 => by rw [e] at h2; dsimp only at h2; omega)

/-- The descriptor's way into the stepper. -/
def oocEntryL (table core : UInt32) : List L :=
  adrTo 16#5 table :: (ws [addLsl 13#5 13#5 13#5 1#6, addLsl 16#5 16#5 13#5 2#6, ldr 13#5 16#5 .b4 0#12, ldr 14#5 16#5 .b4 1#12, ldr 17#5 16#5 .b4 2#12, addR 12#5 12#5 17#5,
    movz 15#5 0#16 0#2] ++ [bTo core])

theorem oocEntry_code (b : CodeBuf) (table core : UInt32) : emitArm64ColdOocEntry b table core = codeOf (oocEntryL table core) b := rfl

section
variable {ir : PackedIrProg} {plan : MachPlan} {env : HostEnv} {sys : SyscallHandler} {base sp ra fb : BitVec 64} {H : HostCallContract ir.version env sys}

/-- The frame a cold run stands on. -/
theorem Live.ground (X : Setting ir plan H base fb) {st : PackedIrState} {n i : Nat} {s : ArmState} (L : Live ir plan env base sp ra fb st n i s) : Ground env (r (.GPR 31#5) s) fb := by
  obtain ⟨a, _, I, _⟩ := L.inv
  have h1 := I.stackRoom
  have h2 := I.spAligned
  exact ⟨X.wf, by simpa only [CheckSPAlignment, read_gpr, BitVec.setWidth_eq] using h2, by omega, h1.2, X.room⟩

/-- The lookup helpers of the image. -/
theorem Setting.helps (X : Setting ir plan H base fb) : Helps ir.version base (image ir plan) (wordOf (fin ir plan).2 (drvPar ir plan).tl) (wordOf (fin ir plan).2 (drvPar ir plan).ts) := by
  have hv := vers X
  have hg : plan.cfg.enableStackFrameGaps = false := by rw [hv.2]; exact X.cov.wf.noGaps
  exact ⟨fun s hl => by rw [← hv.1]; exact X.cov.fits.loadHelper hg hl, fun s hl => by rw [← hv.1]; exact X.cov.fits.storeHelper hg hl⟩

/-- **From an epilogue entry back to the C caller.** -/
theorem Leaving.halts (X : Setting ir plan H base fb) {code : ExitCode} (hc : code = .outOfCompute ∨ code = .divByZeroOrOverflow ∨ code = .accessViolation) {vm : VmState} {sp0 lr dep : BitVec 64} {E : Memory}
    (C : Caller env.ctx sp ra fb E) (g : Ground env sp0 fb) {t : ArmState} (h : Leaving env sp0 fb lr dep base (image ir plan) vm E (wordOf (fin ir plan).2 ((drvPar ir plan).exit code)) t) :
    ∃ k u, StepN arm64HostMachine k t u ∧ Observed env.ctx sp ra code vm u := by
  have F := X.cov.fits
  have g2 := g.le
  have g3 := g.hi
  obtain ⟨bC, E'⟩ := X.epilogue
  have hC : Caller env.ctx sp ra fb t.mem := Caller.congr C fun x a b => h.above x (by omega) (by omega) (.inr (by omega))
  have go : ∀ k : UInt32, fid plan k = (drvPar ir plan).exit code → Placed ir plan k (fun b => emitEpEntry (fid plan 14) b code) → ∃ k u, StepN arm64HostMachine k t u ∧ Observed env.ctx sp ra code vm u := by
    intro k hk hp
    obtain ⟨b, w, z, x⟩ := hp.word F
    have at' := h.at'
    rw [← hk] at at'
    have L : Arm64BranchHost.Link (fin ir plan).1 (fin ir plan).2 (fid plan 14) (fidWord ir plan k) 3 (fidWord ir plan 14) 25 := by
      have x' := x
      unfold emitEpEntry at x'
      refine relocOk_link (op := encodeB 0#26) (kind := fixupB26) (q := fidWord ir plan k + 2) X.cov.reloc x' rfl ?_ (by omega) (by omega) (by decide)
      simp only [emitArm64Word_size, z]; omega
    obtain ⟨n, u, run, hh⟩ := entry_halt (vm := vm) E' ⟨h.rel.1, w, z, at'⟩ x L h.rel h.ctx h.base hC h.halt
    exact ⟨n, u, run, .of_haltRel hh⟩
  rcases hc with rfl | rfl | rfl
  · exact go 1 rfl F.epilogue.2.1
  · exact go 2 rfl (Fits.exits F).1
  · exact go 3 rfl (Fits.exits F).2.1

open_private Trjitt.Backend.Arm64Emit.pushTableU32LE from Trjitt.Backend.Arm64Emit

theorem midPool_le (ir : PackedIrProg) (plan : MachPlan) : PoolLe (cold ir plan).pool (thePool ir plan) := by
  show PoolLe _ (midPool ir plan (cold ir plan).pool).1
  unfold midPool
  split
  · exact poolLe_addMid _ _ _ _
  · exact .refl _

/-- What the descriptor of a block writes when the shared stepper serves it. -/
theorem ooc_cold {isl : UInt32} {t : ColdSt} {x : UInt32 × ColdOocBlockDesc} (h1 : ¬ x.2.blockMaxCu.toNat ≤ 1) (h2 : isPureSingleSlotBlock ir x.2.startPc.toNat x.2.endPc.toNat = false)
    (h0 : X64ColdMacro.replays ir x.2.startPc.toNat x.2.endPc.toNat = true) (h3 : (t.pool.appendRun ir x.2.startPc.toNat x.2.endPc.toNat x.2.blockMaxCu.toNat).2 = true) :
    (oocNext ir plan isl t x).buf = emitArm64CompactIdxJump t.buf t.stepN (fid plan 21) ∧
    (oocNext ir plan isl t x).step = pushTableU32LE (pushTableU32LE (pushTableU32LE t.step t.pool.refs.size.toUInt32) x.2.startPc) x.2.blockMaxCu ∧
    (oocNext ir plan isl t x).pool = (t.pool.appendRun ir x.2.startPc.toNat x.2.endPc.toNat x.2.blockMaxCu.toNat).1 := by
  unfold oocNext
  dsimp only
  rw [ite_eq_right h1, ite_eq_right (by rw [h2]; decide), ite_eq_left h0, appendAt_eq]
  dsimp only
  rw [ite_eq_left h3]
  exact ⟨rfl, rfl, rfl⟩

/-- **From the stub of a block to the loop head of the stepper.** -/
theorem enter_run (X : Setting ir plan H base fb) (hS : HasStepper ir plan) {st : PackedIrState} {n q idx off : Nat} {s : ArmState} (L : Live ir plan env base sp ra fb st n q s) (hsN : (cold ir plan).stepN > 0)
    {bs : CodeBuf} {ix : UInt32} (hix : ix.toNat = idx) (w1 : CodeBufFixupsWf bs) (p1 : bs.bytes.size = 4 * q) (x1 : CodeBufExtends (emitArm64CompactIdxJump bs ix (fid plan 21)) (fin ir plan).1)
    (hpc32 : st.vm.pc < 2 ^ 32) (hn : n < 2 ^ 32) (hoff : off < 2 ^ 32) {A : BitVec 64} (hA : A = wordAddr base (fidWord ir plan 22) + BitVec.ofNat 64 (12 * idx)) (hidx : 12 * idx < 2 ^ 32)
    (r1 : Memory.read_bytes 4 A env.image = BitVec.ofNat 32 off) (r2 : Memory.read_bytes 4 (A + 4#64) env.image = BitVec.ofNat 32 st.vm.pc) (r3 : Memory.read_bytes 4 (A + 8#64) env.image = BitVec.ofNat 32 n)
    (b1 : env.code.base.toNat ≤ A.toNat) (b2 : A.toNat + 12 ≤ env.code.base.toNat + env.code.len) (hdict : (thePool ir plan).words.size < 2 ^ 32) :
    ∃ HL lr dep, Go s (Cold ir.version env (r (.GPR 31#5) s) fb lr dep s.mem base (image ir plan) HL st.vm.mem (regOf st.vm) st.vm.pc 0#64 (BitVec.ofNat 64 n) st.vm.cu.toBitVec
      (base + BitVec.ofNat 64 (4 * fidWord ir plan 26 + ((thePool ir plan).words.size + off))) (wordOf (fin ir plan).2 (lid (coreN ir plan) 0))) := by
  have R := X.cov.reloc
  have F := X.cov.fits
  have hfit := Arm64Call.EnvWf.code_fits X.wf
  have g0 := Live.ground X L
  obtain ⟨a, _, I, _⟩ := L.inv
  obtain ⟨HL, -, hm⟩ := I.mapped
  have hmv := mov_le ix.toUInt64
  refine ⟨HL, r (.GPR 30#5) s, r (.GPR 19#5) s, ?_⟩
  -- the stub
  have L1 : Arm64BranchHost.Link (fin ir plan).1 (fin ir plan).2 (fid plan 21) q (measureMovImm64Words ix.toUInt64 + 1) (fidWord ir plan 21) 25 := by
    have x1' := x1
    unfold emitArm64CompactIdxJump at x1'
    exact relocOk_link (op := encodeB 0#26) (kind := fixupB26) (q := q + measureMovImm64Words ix.toUInt64) R x1' rfl (by rw [emitMovImm64ToBuf_size, p1]; omega) (by omega) (by omega) (by unfold slack; omega)
  obtain ⟨k0, t0, hk0, ha0, he0, hx0, hr0, hm0⟩ := stub_jump ⟨L.rel.1, w1, p1, L.at'⟩ x1 L1
  refine Go.trans ⟨k0, t0, hk0, rfl⟩ fun t0' e => ?_
  subst e
  have img0 : Arm64Call.ImageIn env t0.mem := by rw [hm0]; exact L.ready.image
  -- the entry
  obtain ⟨be, we, ze, xe⟩ := (Fits.coldEntry F hsN).1.word F
  have C := placed_plain (base := base) R F.ids (is := oocEntryL (fid plan 22) (fid plan 25)) rfl we ze xe
  obtain ⟨c1, C⟩ := C
  obtain ⟨c2, c3⟩ := lat_append.mp C
  rw [ws_len] at c3
  have h0 := On.start he0 ha0
  refine Go.trans (h0.adr (by decide) c1) fun u hu => ?_
  refine Go.trans (hu.run _ c2 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩) fun u2 hu2 => ?_
  refine Go.trans (hu2.b c3.1) fun u3 hu3 => ?_
  have m3 : u3.mem = s.mem := hu3.mem.trans hm0
  have hA' : hu.sy.G 16#5 + ((hu.sy.G 13#5 + hu.sy.G 13#5 <<< (1#6 : BitVec 6).toNat) <<< (2#6 : BitVec 6).toNat) = A := by
    show wordAddr base _ + ((r (.GPR 13#5) t0 + r (.GPR 13#5) t0 <<< (1#6 : BitVec 6).toNat) <<< (2#6 : BitVec 6).toNat) = _
    rw [show r (.GPR 13#5) t0 = _ from hx0, hix, hA]
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.reducePow, Nat.reduceMod]
    omega
  have rd : ∀ {d v : Nat} {imm : BitVec 12}, (zeroExtend 64 imm <<< 2 : BitVec 64) = BitVec.ofNat 64 d → d + 4 ≤ 12 → v < 2 ^ 32 → Memory.read_bytes 4 (A + BitVec.ofNat 64 d) env.image = BitVec.ofNat 32 v →
      setWidth 64 (Memory.read_bytes 4 (A + zeroExtend 64 imm <<< 2) t0.mem) = BitVec.ofNat 64 v := by
    intro d v imm he hd hv h
    have hAd : (A + BitVec.ofNat 64 d).toNat = A.toNat + d := add_toNat (by omega)
    rw [he, (img0.read (n := 4) (by decide) hfit (by omega) (by omega)).trans h]
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
  have e13 : hu2.sy.G 13#5 = BitVec.ofNat 64 off := by
    show setWidth 64 (Memory.read_bytes 4 (hu.sy.G 16#5 + ((hu.sy.G 13#5 + hu.sy.G 13#5 <<< (1#6 : BitVec 6).toNat) <<< (2#6 : BitVec 6).toNat) + zeroExtend 64 0#12 <<< 2) t0.mem) = _
    rw [hA']; exact rd (d := 0) (by decide) (by decide) hoff (by rw [BitVec.add_zero]; exact r1)
  have e14 : hu2.sy.G 14#5 = BitVec.ofNat 64 st.vm.pc := by
    show setWidth 64 (Memory.read_bytes 4 (hu.sy.G 16#5 + ((hu.sy.G 13#5 + hu.sy.G 13#5 <<< (1#6 : BitVec 6).toNat) <<< (2#6 : BitVec 6).toNat) + zeroExtend 64 1#12 <<< 2) t0.mem) = _
    rw [hA']; exact rd (d := 4) (by decide) (by decide) hpc32 r2
  have e17 : hu2.sy.G 17#5 = BitVec.ofNat 64 n := by
    show setWidth 64 (Memory.read_bytes 4 (hu.sy.G 16#5 + ((hu.sy.G 13#5 + hu.sy.G 13#5 <<< (1#6 : BitVec 6).toNat) <<< (2#6 : BitVec 6).toNat) + zeroExtend 64 2#12 <<< 2) t0.mem) = _
    rw [hA']; exact rd (d := 8) (by decide) (by decide) hn r3
  have old : ∀ rn, rn ∉ ([12#5, 13#5, 14#5, 15#5, 16#5, 17#5] : List (BitVec 5)) → hu2.sy.G rn = r (.GPR rn) s := fun rn hnot => by
    have h1 : Same [12#5, 13#5, 14#5, 15#5, 16#5, 17#5] (here t0).G hu2.sy.G := by same
    exact (h1 rn hnot).trans (hr0 rn (fun e => hnot (by rw [e]; decide)))
  have e12 : hu2.sy.G 12#5 = st.vm.cu.toBitVec := by
    show r (.GPR 12#5) t0 + hu2.sy.G 17#5 = _
    rw [e17, hr0 _ (by decide), show r (.GPR 12#5) s = _ from L.rel.2.1]
    exact BitVec.sub_add_cancel _ _
  -- the stepper
  obtain ⟨CL, -, -⟩ := Fits.stepper F R hS base
  obtain ⟨cs, e0, -, -, -⟩ := core_parts CL
  have hm3 : HostMem ir.version env HL st.vm.mem fb.toNat u3 := hm.congr X.wf m3
  have run := start_run cs e0 g0 (by show (thePool ir plan).words.size < _; omega) (hu3.weak (z' := ⟨hu2.sy.G, noF, u3.mem⟩) (fun _ => rfl) hu3.mem.symm (fun _ _ h => (by cases h)))
    ((old _ (by decide)).trans L.ctx) (old _ (by decide)) rfl (R := regOf st.vm) (fun i hi => by
      have key : ∀ i : Fin 11, sbpfGpr i.val ∉ ([12#5, 13#5, 14#5, 15#5, 16#5, 17#5] : List (BitVec 5)) := by decide
      rw [old _ (key ⟨i, hi⟩), L.rel.2.2 ⟨i, hi⟩]; exact congrArg UInt64.toBitVec (regOf_num st.vm hi)) hm3 e13 e14 (md := 0#64) (by show BitVec.partInstall _ _ _ _ = _; decide) e17 e12
    ((old _ (by decide)).trans L.fp) rfl
  refine run.mono fun u4 h4 => ?_
  rw [ite_eq_right (by decide), show hu2.sy.G 30#5 = r (.GPR 30#5) s from old _ (by decide), show hu2.sy.G 19#5 = r (.GPR 19#5) s from old _ (by decide), m3] at h4
  exact h4

/-- The C caller cannot tell the two halts apart. -/
theorem Failed.alike {ctx : HostEnv} {code : ExitCode} {vm vm' : VmState} {t : ArmState} (h : Failed ctx sp ra code vm t) (a : X64ColdMacro.Alike code vm vm') : Failed ctx sp ra code vm' t := by
  obtain ⟨hc, o⟩ := h
  exact ⟨hc, o.err, o.pc, o.sp, o.exit, o.abort, by rw [a.2.1]; exact o.cu, by rw [a.1]; exact o.halt, fun e => absurd e hc⟩

/-- **An underfunded block** of slots the cold path goes over. -/
theorem cold_block_ooc (X : Setting ir plan H base fb) {i : Nat} (hi : i < plan.blocks.size) (h1 : 1 < plan.blocks[i]!.blockMaxCu.toNat)
    (h2 : isPureSingleSlotBlock ir plan.blocks[i]!.startPc.toNat plan.blocks[i]!.endPc.toNat = false)
    (hu : ∀ pc, plan.blocks[i]!.startPc.toNat ≤ pc → pc < plan.blocks[i]!.endPc.toNat → X64ColdMacro.ColdSlot ir pc)
    (h0 : X64ColdMacro.replays ir plan.blocks[i]!.startPc.toNat plan.blocks[i]!.endPc.toNat = true) (ht : coldTakes ir plan.blocks[i]!.startPc.toNat plan.blocks[i]!.endPc.toNat plan.blocks[i]!.blockMaxCu.toNat = true) : BrokeTo (Seen (Failed env sp ra)) ir plan H base sp ra fb i := by
  intro st m Gu A hcu
  have F := X.cov.fits
  have R := X.cov.reloc
  have hW := X.cov.wf
  obtain ⟨isl, t, k, s', run, L, O⟩ := to_ooc X A hcu
  obtain ⟨d1, d2, d3, -⟩ := X.cov.desc hi
  have hbd := X.cov.bounds hi
  have hlt := X.cov.wf.numSlots_lt
  have hpc := A.pc
  obtain ⟨cs, G, o1, x1, -, -, ps, pl, -⟩ := O
  have hok := takes_any cs.pool ht
  obtain ⟨e1, e2, e3⟩ := ooc_cold (plan := plan) (isl := isl) (t := cs) (x := (t.offs.size.toUInt32, descOf plan i)) (by dsimp only; rw [d3]; omega) (by dsimp only; rw [d1, d2]; exact h2)
    (by dsimp only; rw [d1, d2]; exact h0) (by dsimp only; rw [d1, d2, d3]; exact hok)
  dsimp only at e1 e2 e3 x1 ps pl
  rw [d1, d2, d3] at e3
  rw [d1, d3] at e2
  rw [e1] at x1
  rw [e2] at ps
  rw [e3] at pl
  -- the run in the pool
  obtain ⟨toks, hq, hlen, iss⟩ := path_of_success (by omega) (plan.blocks[i]!.endPc.toNat - plan.blocks[i]!.startPc.toNat + 1) cs.pool plan.blocks[i]!.startPc.toNat 0 hok
  -- its table entry
  have hz1 := word_size cs.step cs.pool.refs.size.toUInt32
  have hz2 := word_size (pushTableU32LE cs.step cs.pool.refs.size.toUInt32) plan.blocks[i]!.startPc
  have hz3 := word_size (pushTableU32LE (pushTableU32LE cs.step cs.pool.refs.size.toUInt32) plan.blocks[i]!.startPc) plan.blocks[i]!.blockMaxCu
  have hps := ps.1
  have hsN : (cold ir plan).stepN > 0 := by
    have := F.coldGood.steps
    rcases Nat.eq_zero_or_pos (cold ir plan).stepN.toNat with h0 | h0
    · omega
    · exact UInt32.lt_iff_toNat_lt.mpr h0
  have hS : HasStepper ir plan := by unfold HasStepper coldUses; rw [ite_eq_left hsN, decide_eq_true hsN]; rfl
  obtain ⟨-, sw, sr, -⟩ := Fits.stepper F R hS base
  have small : (image ir plan).size < 2 ^ 32 := by rw [show (image ir plan).size = (fin ir plan).1.bytes.size from applyArm64Fixups_size _ _]; exact F.code
  have hle := pl.trans (midPool_le ir plan)
  have hwz := sw.1
  have hrz := sr.1
  have hdict := G.dict (by have := (poolLe_appendRun cs.pool ir plan.blocks[i]!.startPc.toNat plan.blocks[i]!.endPc.toNat plan.blocks[i]!.blockMaxCu.toNat).words.1; have := hle.words.1; omega)
  have S := Issued.streamed iss hdict (by have := hle.words.1; show (cs.pool.appendRun ir _ _ _).1.words.size < _; omega)
  have stream := S.read hle.words sw (sr.mono hle.refs)
  have hoff : cs.pool.refs.size < 2 ^ 32 := by
    have := (poolLe_appendRun cs.pool ir plan.blocks[i]!.startPc.toNat plan.blocks[i]!.endPc.toNat plan.blocks[i]!.blockMaxCu.toNat).refs.1
    have := hle.refs.1
    omega
  obtain ⟨bt, w2, al2, o2, x2⟩ := (Fits.coldEntry F hsN).2
  have z2 : bt.bytes.size = 4 * fidWord ir plan 22 := word_of_offset al2 o2 (Nat.le_trans (isPrefix_byteArray_append bt.bytes _).1 x2.bytesPrefix.1) F.code
  have T := table_slice (offs := (fin ir plan).2) w2 x2
  have hsz := T.1
  rw [show (cold ir plan).step.data.toList.length = (cold ir plan).step.size by simp] at hsz
  have hsz : bt.bytes.size + (cold ir plan).step.size ≤ (image ir plan).size := hsz
  have hf : base.toNat + (image ir plan).size ≤ 2 ^ 64 := X.img.fits X.wf
  have hqz : cs.buf.bytes.size = 4 * oocWord ir plan t := word_of_offset G.al o1 (Nat.le_trans (idxJump_grows _ _ _).1.le x1.bytesPrefix.1) F.code
  have hst := G.steps
  have hA : base + BitVec.ofNat 64 (bt.bytes.size + cs.step.size) = wordAddr base (fidWord ir plan 22) + BitVec.ofNat 64 (12 * cs.stepN.toNat) := by
    rw [z2, hst, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hA' : (base + BitVec.ofNat 64 (bt.bytes.size + cs.step.size)).toNat = base.toNat + (bt.bytes.size + cs.step.size) := add_toNat (by omega)
  have u32 : ∀ v : UInt32, v.toBitVec = BitVec.ofNat 32 v.toNat := fun v => by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat]; exact (Nat.mod_eq_of_lt v.toNat_lt).symm
  have w12 := word_prefix (pushTableU32LE cs.step cs.pool.refs.size.toUInt32) plan.blocks[i]!.startPc
  have w23 := word_prefix (pushTableU32LE (pushTableU32LE cs.step cs.pool.refs.size.toUInt32) plan.blocks[i]!.startPc) plan.blocks[i]!.blockMaxCu
  have r1 := X.img.word T (t0 := cs.step) (v := cs.pool.refs.size.toUInt32) (by omega) (fun j hj => (ps.2 _ (by omega)).trans ((w23.2 _ (by omega)).trans (w12.2 _ (by omega))))
  have r2 := X.img.word T (t0 := pushTableU32LE cs.step cs.pool.refs.size.toUInt32) (v := plan.blocks[i]!.startPc) (by omega) (fun j hj => (ps.2 _ (by omega)).trans (w23.2 _ (by omega)))
  have r3 := X.img.word T (t0 := pushTableU32LE (pushTableU32LE cs.step cs.pool.refs.size.toUInt32) plan.blocks[i]!.startPc) (v := plan.blocks[i]!.blockMaxCu) (by omega) (fun j hj => ps.2 _ (by omega))
  have hcode := X.img.code
  obtain ⟨HL, lr, dep, start⟩ := enter_run (off := cs.pool.refs.size) X hS L hsN (idx := cs.stepN.toNat) rfl G.wf hqz x1 (by omega) plan.blocks[i]!.blockMaxCu.toNat_lt hoff hA (by omega)
    (by rw [r1, u32]; congr 1; exact Arm64Driver.small_id hoff)
    (by rw [show base + BitVec.ofNat 64 (bt.bytes.size + cs.step.size) + 4#64 = base + BitVec.ofNat 64 (bt.bytes.size + (pushTableU32LE cs.step cs.pool.refs.size.toUInt32).size) from by
          rw [hz1, BitVec.add_assoc, show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, ← BitVec.ofNat_add, Nat.add_assoc], r2, u32, hpc])
    (by rw [show base + BitVec.ofNat 64 (bt.bytes.size + cs.step.size) + 8#64 = base + BitVec.ofNat 64 (bt.bytes.size + (pushTableU32LE (pushTableU32LE cs.step cs.pool.refs.size.toUInt32) plan.blocks[i]!.startPc).size) from by
          rw [hz2, hz1, BitVec.add_assoc, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add, Nat.add_assoc, Nat.add_assoc], r3, u32])
    (by rw [hA', hcode]; dsimp only; omega) (by rw [hA', hcode]; dsimp only; omega) (by omega)
  -- the run
  have g0 := Live.ground X L
  obtain ⟨CL, -, -⟩ := Fits.stepper F R hS base
  obtain ⟨-, -, core, halts, -⟩ := core_parts CL
  have hcold : ∀ t ∈ toks, X64ColdSim.ColdTok ir.version t := X64ColdCompiled.path_toks hW.toPackedIrWf hW.operands hq hu
  have go : OGo H m.2 s' (fun u => ∃ code vm, replay ir sys toks st = .halt code vm ∧ Failed env sp ra code vm u) := by
    refine OGo.trans start.lift fun u hu => ?_
    refine OGo.trans (cold_halts X.serves core X.img g0 (Setting.helps X) rfl hW.noGaps (rp := 4 * fidWord ir plan 26 + ((thePool ir plan).words.size + cs.pool.refs.size))
      (by rw [← Nat.add_assoc]; exact stream) hcold L.size (by omega) hu) fun u2 ⟨code, vm, HL', m', rd', j, hr, hj, hc⟩ => ?_
    refine OGo.trans (halt_run halts g0 hj (fun _ => by decide) (paid_other (by decide)).symm hc).lift fun u3 h3 => ?_
    have hcode : code = .outOfCompute ∨ code = .divByZeroOrOverflow ∨ code = .accessViolation := by
      rcases hj with ⟨a, -⟩ | ⟨a, -⟩ | ⟨a, -⟩
      · exact .inl a
      · exact .inr (.inr a)
      · exact .inr (.inl a)
    obtain ⟨n', u4, r4, ho⟩ := Leaving.halts X hcode L.caller g0 h3
    exact (show Go u3 _ from ⟨n', u4, r4, code, vm, hr, by rcases hcode with rfl | rfl | rfl <;> decide, ho⟩).lift
  obtain ⟨k2, u, r2', code, vm, hr, ho⟩ := go
  obtain ⟨vm', hd, al⟩ := X64ColdMacro.fated_of_replay hW.operands hW.noGaps _ (Nat.le_refl _) hq hu ⟨rfl, L.cold, L.cold⟩ hpc (by omega) (by have := L.size; omega) Gu.valid Gu.cacheless hr
  refine .inl ⟨code, vm', hd, k + k2, (u, m.2), ?_, (stepN_oracle H m.2 run).trans r2', Failed.alike ho al⟩
  rcases Nat.eq_zero_or_pos (k + k2) with h0 | h0
  · have := (stepN_oracle H m.2 run).trans r2'
    rw [h0] at this
    cases this
    exact absurd ho.2 (live_not_halted A.live)
  · exact h0

end

#trjitt_verify_axioms placed_plain
#trjitt_verify_axioms Leaving.halts
#trjitt_verify_axioms cold_block_ooc

end Trjitt.Backend.Arm64Cold
