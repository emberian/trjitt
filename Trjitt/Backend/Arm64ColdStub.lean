-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Backend.Arm64ColdBroke
import Trjitt.Backend.Arm64ColdReplay
import Trjitt.Backend.X64ColdSliceGuest

/-!
# A run of a chain, from its stub into the stepper and back

`stub_enter`: a stub saves the link, calls the stepper's entry with the index of its descriptor, and the entry hands over the descriptor. `stub_back`: from the return of the stepper to the word
behind the stub, with the guest in its registers. Both hold for a run that meters itself (`owed = false`) and for one that is paid for.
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

/-! ## The entries and their tables -/

/-- The entry of a replay. -/
def deoptEntryL (table core : UInt32) : List L :=
  adrTo 16#5 table :: (ws [addLsl 13#5 13#5 13#5 1#6, addLsl 16#5 16#5 13#5 2#6, ldr 13#5 16#5 .b4 0#12, ldr 14#5 16#5 .b4 1#12, ldr 17#5 16#5 .b4 2#12, movz 15#5 1#16 0#2] ++ [bTo core])

theorem deoptEntry_code (b : CodeBuf) (table core : UInt32) : emitArm64ColdDeoptEntry b table core = codeOf (deoptEntryL table core) b := rfl

/-- The entry of a run, by kind. -/
def runEntryL (owed : Bool) (table core : UInt32) : List L := if owed then deoptEntryL table core else oocEntryL table core

/-- The mode the stepper runs in. -/
abbrev modeOf (owed : Bool) : BitVec 64 := if owed then 1#64 else 0#64

/-- The ids of the entry and its table. -/
abbrev entryId (owed : Bool) : UInt32 := if owed then 23 else 21
abbrev tableId (owed : Bool) : UInt32 := if owed then 24 else 22

/-- The stub of a run: it saves the link around the call. -/
def runStubL (idx helper : UInt32) : List L := ws [pushZ 30#5] ++ (.mv 13#5 idx.toUInt64 :: (blTo helper :: ws [popZ 30#5]))

theorem runStub_code (b : CodeBuf) (idx helper : UInt32) : emitArm64CompactDeoptStub b idx helper = codeOf (runStubL idx helper) b := rfl

section
variable {ir : PackedIrProg} {plan : MachPlan} {env : HostEnv} {sys : SyscallHandler} {base sp ra fb : BitVec 64} {H : HostCallContract ir.version env sys}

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

/-- What the host has set aside when it is in the stepper on behalf of a stub: the link, on the native stack. -/
structure Entered (ir : PackedIrProg) (plan : MachPlan) (env : HostEnv) (base sp ra fb : BitVec 64) (st : PackedIrState) (s : ArmState) (HL : HostLayout) (E : Memory)
    (policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop := by table_policy) : Prop where
  root   : Root ir plan env base sp ra fb HL st.vm.frames (r (.GPR 31#5) s) (r (.GPR 30#5) s) (r (.GPR xCallDepth) s) E
  ground : Ground env (r (.GPR 31#5) s - 16#64) fb
  low    : env.stack.base.toNat + 192 ≤ (r (.GPR 31#5) s).toNat
  link   : E = Memory.write_bytes 16 (r (.GPR 31#5) s - 16#64) (two (r (.GPR 30#5) s) 0#64) s.mem
  caller : Caller env.ctx sp ra fb E

/-- The word a stub's call returns to. -/
abbrev stubRet (q : Nat) (idx : UInt32) : Nat := q + 1 + measureMovImm64Words idx.toUInt64 + 1

/-- **From the stub of a run into the stepper.** `A` is the descriptor: offset in the pool, slot, refund. -/
theorem stub_enter (X : Setting ir plan H base fb) (hS : HasStepper ir plan) (owed : Bool) {st : PackedIrState} {N M q off : Nat} {s : ArmState} (L : Live ir plan env base sp ra fb st N q s)
    {b : CodeBuf} {idx : UInt32} (hw : CodeBufFixupsWf b) (hz : b.bytes.size = 4 * q) (ext : CodeBufExtends (emitArm64CompactDeoptStub b idx (fid plan (entryId owed))) (fin ir plan).1)
    {be : CodeBuf} (we : CodeBufFixupsWf be) (ze : be.bytes.size = 4 * fidWord ir plan (entryId owed)) (xe : CodeBufExtends (codeOf (runEntryL owed (fid plan (tableId owed)) (fid plan 25)) be) (fin ir plan).1)
    {A : BitVec 64} (hA : A = wordAddr base (fidWord ir plan (tableId owed)) + BitVec.ofNat 64 (12 * idx.toNat))
    (hpc : st.vm.pc < 2 ^ 32) (hM : M < 2 ^ 32) (hoff : off < 2 ^ 32)
    (t1 : Memory.read_bytes 4 A env.image = BitVec.ofNat 32 off) (t2 : Memory.read_bytes 4 (A + 4#64) env.image = BitVec.ofNat 32 st.vm.pc) (t3 : Memory.read_bytes 4 (A + 8#64) env.image = BitVec.ofNat 32 M)
    (b1 : env.code.base.toNat ≤ A.toNat) (b2 : A.toNat + 12 ≤ env.code.base.toNat + env.code.len) :
    ∃ HL E, Entered ir plan env base sp ra fb st s HL E ∧
      Go s (Cold ir.version env (r (.GPR 31#5) s - 16#64) fb (wordAddr base (stubRet q idx)) (r (.GPR xCallDepth) s) E base (image ir plan) HL st.vm.mem (regOf st.vm) st.vm.pc (modeOf owed) (BitVec.ofNat 64 M)
        (if owed then st.vm.cu.toBitVec - BitVec.ofNat 64 N else st.vm.cu.toBitVec - BitVec.ofNat 64 N + BitVec.ofNat 64 M)
        (base + BitVec.ofNat 64 (4 * fidWord ir plan 26 + ((thePool ir plan).words.size + off))) (wordOf (fin ir plan).2 (lid (coreN ir plan) 0))) := by
  have R := X.cov.reloc
  have F := X.cov.fits
  have hfit := Arm64Call.EnvWf.code_fits X.wf
  have hsc := X.wf.stack_canon
  unfold HostSpan.canonicalLa48 la48UserLimit at hsc
  have g0 := Live.ground X L
  have gle := g0.le
  have ghi := g0.hi
  have glo : env.stack.base.toNat + 192 ≤ (r (.GPR 31#5) s).toNat := by obtain ⟨_, _, I, _⟩ := L.inv; exact I.stackRoom.1
  have n16 : (r (.GPR 31#5) s - 16#64).toNat = (r (.GPR 31#5) s).toNat - 16 := by rw [BitVec.toNat_sub, show (16#64 : BitVec 64).toNat = 16 from rfl]; omega
  -- memory once the link is saved
  generalize hs' : write_mem_bytes 16 (r (.GPR 31#5) s - 16#64) (two (r (.GPR 30#5) s) 0#64) s = s'
  have mE : s'.mem = Memory.write_bytes 16 (r (.GPR 31#5) s - 16#64) (two (r (.GPR 30#5) s) 0#64) s.mem := by rw [← hs', Memory.write_mem_bytes_eq_mem_write_bytes]
  have rE : ∀ f, r f s' = r f s := fun f => by rw [← hs']; exact r_of_write_mem_bytes
  have L' : Live ir plan env base sp ra fb st N q s' :=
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
  refine ⟨HL, s'.mem, ⟨Rt, g1, glo, mE, L'.caller⟩, ?_⟩
  -- the stub
  have C := placed_plain (base := base) R F.ids (is := runStubL idx (fid plan (entryId owed))) rfl hw hz (by rw [← runStub_code]; exact ext)
  unfold runStubL at C
  obtain ⟨c1, c2, c3, -⟩ := lat_append.mp C
  simp only [ws_len, List.length_cons, List.length_nil, Nat.zero_add] at c2 c3
  refine Go.trans ((On.start L.rel.1 L.at').run _ c1 ⟨g0.align, trivial⟩) fun u1 h1 => ?_
  refine Go.trans (h1.mov (by decide) c2) fun u2 h2 => ?_
  refine Go.trans (h2.bl c3) fun u3 h3 => ?_
  -- the entry
  have rd : ∀ {d v : Nat} {imm : BitVec 12}, (zeroExtend 64 imm <<< 2 : BitVec 64) = BitVec.ofNat 64 d → d + 4 ≤ 12 → v < 2 ^ 32 → Memory.read_bytes 4 (A + BitVec.ofNat 64 d) env.image = BitVec.ofNat 32 v →
      setWidth 64 (Memory.read_bytes 4 (A + zeroExtend 64 imm <<< 2) s'.mem) = BitVec.ofNat 64 v := by
    intro d v imm he hd hv h
    have hAd : (A + BitVec.ofNat 64 d).toNat = A.toNat + d := add_toNat (by omega)
    rw [he, (img0.read (n := 4) (by decide) hfit (by omega) (by omega)).trans h]
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
  have hAe : wordAddr base (fidWord ir plan (tableId owed)) + ((idx.toUInt64.toBitVec + idx.toUInt64.toBitVec <<< (1#6 : BitVec 6).toNat) <<< (2#6 : BitVec 6).toNat) = A := by
    rw [hA]
    congr 1
    apply BitVec.eq_of_toNat_eq
    have hz := idx.toNat_lt
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.reducePow, Nat.reduceMod, UInt64.toNat_toBitVec, UInt32.toNat_toUInt64]
    omega
  have entry : Go u3 (fun u => ∃ G, On base (image ir plan) (wordOf (fin ir plan).2 (fid plan 25)) ⟨G, noF, s'.mem⟩ u ∧ Same [12#5, 13#5, 14#5, 15#5, 16#5, 17#5, 30#5, 31#5] (here s).G G ∧
      G 30#5 = wordAddr base (stubRet q idx) ∧ G 31#5 = r (.GPR 31#5) s - 16#64 ∧
      G 13#5 = BitVec.ofNat 64 off ∧ G 14#5 = BitVec.ofNat 64 st.vm.pc ∧ G 15#5 = modeOf owed ∧ G 17#5 = BitVec.ofNat 64 M ∧
      G 12#5 = if owed then r (.GPR 12#5) s else r (.GPR 12#5) s + BitVec.ofNat 64 M) := by
    cases owed with
    | true =>
      have Ce := placed_plain (base := base) R F.ids (is := deoptEntryL (fid plan 24) (fid plan 25)) rfl we ze xe
      obtain ⟨d1, Ce⟩ := Ce
      obtain ⟨d2, d3⟩ := lat_append.mp Ce
      rw [ws_len] at d3
      refine Go.trans (h3.adr (by decide) d1) fun u4 h4 => ?_
      refine Go.trans (h4.run _ d2 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩) fun u5 h5 => ?_
      refine (h5.b d3.1).mono fun u6 h6 => ?_
      have v13 : h5.sy.G 13#5 = BitVec.ofNat 64 off := by
        show setWidth 64 (Memory.read_bytes 4 (wordAddr base (fidWord ir plan 24) + ((idx.toUInt64.toBitVec + idx.toUInt64.toBitVec <<< (1#6 : BitVec 6).toNat) <<< (2#6 : BitVec 6).toNat) + zeroExtend 64 0#12 <<< 2) _) = _
        rw [show wordAddr base (fidWord ir plan 24) + _ = A from hAe]; exact (congrArg (fun m => setWidth 64 (Memory.read_bytes 4 (A + zeroExtend 64 0#12 <<< 2) m)) mE.symm).trans (rd (d := 0) (by decide) (by decide) hoff (by rw [BitVec.add_zero]; exact t1))
      have v14 : h5.sy.G 14#5 = BitVec.ofNat 64 st.vm.pc := by
        show setWidth 64 (Memory.read_bytes 4 (wordAddr base (fidWord ir plan 24) + ((idx.toUInt64.toBitVec + idx.toUInt64.toBitVec <<< (1#6 : BitVec 6).toNat) <<< (2#6 : BitVec 6).toNat) + zeroExtend 64 1#12 <<< 2) _) = _
        rw [show wordAddr base (fidWord ir plan 24) + _ = A from hAe]; exact (congrArg (fun m => setWidth 64 (Memory.read_bytes 4 (A + zeroExtend 64 1#12 <<< 2) m)) mE.symm).trans (rd (d := 4) (by decide) (by decide) hpc t2)
      have v17 : h5.sy.G 17#5 = BitVec.ofNat 64 M := by
        show setWidth 64 (Memory.read_bytes 4 (wordAddr base (fidWord ir plan 24) + ((idx.toUInt64.toBitVec + idx.toUInt64.toBitVec <<< (1#6 : BitVec 6).toNat) <<< (2#6 : BitVec 6).toNat) + zeroExtend 64 2#12 <<< 2) _) = _
        rw [show wordAddr base (fidWord ir plan 24) + _ = A from hAe]; exact (congrArg (fun m => setWidth 64 (Memory.read_bytes 4 (A + zeroExtend 64 2#12 <<< 2) m)) mE.symm).trans (rd (d := 8) (by decide) (by decide) hM t3)
      exact ⟨h5.sy.G, h6.weak (z' := ⟨h5.sy.G, noF, s'.mem⟩) (fun _ => rfl) mE.symm (fun _ _ h => (by cases h)), by same, rfl, rfl, v13, v14, (by show BitVec.partInstall _ _ _ _ = _; decide), v17, rfl⟩
    | false =>
      have Ce := placed_plain (base := base) R F.ids (is := oocEntryL (fid plan 22) (fid plan 25)) rfl we ze xe
      obtain ⟨d1, Ce⟩ := Ce
      obtain ⟨d2, d3⟩ := lat_append.mp Ce
      rw [ws_len] at d3
      refine Go.trans (h3.adr (by decide) d1) fun u4 h4 => ?_
      refine Go.trans (h4.run _ d2 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩) fun u5 h5 => ?_
      refine (h5.b d3.1).mono fun u6 h6 => ?_
      have v13 : h5.sy.G 13#5 = BitVec.ofNat 64 off := by
        show setWidth 64 (Memory.read_bytes 4 (wordAddr base (fidWord ir plan 22) + ((idx.toUInt64.toBitVec + idx.toUInt64.toBitVec <<< (1#6 : BitVec 6).toNat) <<< (2#6 : BitVec 6).toNat) + zeroExtend 64 0#12 <<< 2) _) = _
        rw [show wordAddr base (fidWord ir plan 22) + _ = A from hAe]; exact (congrArg (fun m => setWidth 64 (Memory.read_bytes 4 (A + zeroExtend 64 0#12 <<< 2) m)) mE.symm).trans (rd (d := 0) (by decide) (by decide) hoff (by rw [BitVec.add_zero]; exact t1))
      have v14 : h5.sy.G 14#5 = BitVec.ofNat 64 st.vm.pc := by
        show setWidth 64 (Memory.read_bytes 4 (wordAddr base (fidWord ir plan 22) + ((idx.toUInt64.toBitVec + idx.toUInt64.toBitVec <<< (1#6 : BitVec 6).toNat) <<< (2#6 : BitVec 6).toNat) + zeroExtend 64 1#12 <<< 2) _) = _
        rw [show wordAddr base (fidWord ir plan 22) + _ = A from hAe]; exact (congrArg (fun m => setWidth 64 (Memory.read_bytes 4 (A + zeroExtend 64 1#12 <<< 2) m)) mE.symm).trans (rd (d := 4) (by decide) (by decide) hpc t2)
      have v17 : h5.sy.G 17#5 = BitVec.ofNat 64 M := by
        show setWidth 64 (Memory.read_bytes 4 (wordAddr base (fidWord ir plan 22) + ((idx.toUInt64.toBitVec + idx.toUInt64.toBitVec <<< (1#6 : BitVec 6).toNat) <<< (2#6 : BitVec 6).toNat) + zeroExtend 64 2#12 <<< 2) _) = _
        rw [show wordAddr base (fidWord ir plan 22) + _ = A from hAe]; exact (congrArg (fun m => setWidth 64 (Memory.read_bytes 4 (A + zeroExtend 64 2#12 <<< 2) m)) mE.symm).trans (rd (d := 8) (by decide) (by decide) hM t3)
      exact ⟨h5.sy.G, h6.weak (z' := ⟨h5.sy.G, noF, s'.mem⟩) (fun _ => rfl) mE.symm (fun _ _ h => (by cases h)), by same, rfl, rfl, v13, v14, (by show BitVec.partInstall _ _ _ _ = _; decide), v17,
        (by show r (.GPR 12#5) s + h5.sy.G 17#5 = _; rw [v17]; rfl)⟩
  refine Go.trans entry fun u6 ⟨G, h6, old, e30, e31, e13, e14, e15, e17, e12⟩ => ?_
  -- the stepper
  obtain ⟨CL, -, -⟩ := Fits.stepper F R hS base
  obtain ⟨cst, e0, -, -, -⟩ := core_parts CL
  have m6 : u6.mem = s'.mem := h6.mem
  have hm6 : HostMem ir.version env HL st.vm.mem fb.toNat u6 := hm.congr X.wf m6
  have e12' : G 12#5 = if owed then st.vm.cu.toBitVec - BitVec.ofNat 64 N else st.vm.cu.toBitVec - BitVec.ofNat 64 N + BitVec.ofNat 64 M := by
    rw [e12, show r (.GPR 12#5) s = _ from L.rel.2.1]
  have run := start_run cst e0 g1 (h6.weak (z' := ⟨G, noF, u6.mem⟩) (fun _ => rfl) m6.symm (fun _ _ h => (by cases h)))
    ((old _ (by decide)).trans L.ctx) e31 e30 (R := regOf st.vm) (fun i hi => by
      have key : ∀ i : Fin 11, sbpfGpr i.val ∉ ([12#5, 13#5, 14#5, 15#5, 16#5, 17#5, 30#5, 31#5] : List (BitVec 5)) := by decide
      exact ((old _ (key ⟨i, hi⟩)).trans (L.rel.2.2 ⟨i, hi⟩)).trans (congrArg UInt64.toBitVec (regOf_num st.vm hi))) hm6 e13 e14 e15 e17 e12'
    ((old _ (by decide)).trans L.fp) (old _ (by decide))
  refine run.mono fun u7 h7 => ?_
  rw [ite_eq_right (by cases owed <;> decide), m6] at h7
  exact h7

/-- **Back behind the stub.** -/
theorem stub_back (X : Setting ir plan H base fb) {st st1 : PackedIrState} {N N1 q : Nat} {s t : ArmState} {b : CodeBuf} {idx : UInt32} {owed : Bool} {HL HL' : HostLayout} {E : Memory} {md rf mc rd : BitVec 64}
    (L : Live ir plan env base sp ra fb st N q s) (K : Entered ir plan env base sp ra fb st s HL E) (hw : CodeBufFixupsWf b) (hz : b.bytes.size = 4 * q)
    (ext : CodeBufExtends (emitArm64CompactDeoptStub b idx (fid plan (entryId owed))) (fin ir plan).1) (halts : HaltAt base (image ir plan) (wordOf (fin ir plan).2) (coreN ir plan) (drvPar ir plan))
    (eL : HL'.flatPtr = HL.flatPtr) (efr : st1.vm.frames = st.vm.frames) (esz : 11 ≤ st1.vm.regs.size) (ecold : st1.coldMidBlock = false) (hmc : mc = st1.vm.cu.toBitVec - BitVec.ofNat 64 N1)
    (h : Cold ir.version env (r (.GPR 31#5) s - 16#64) fb (wordAddr base (stubRet q idx)) (r (.GPR xCallDepth) s) E base (image ir plan) HL' st1.vm.mem (regOf st1.vm) st1.vm.pc md rf mc rd
      (wordOf (fin ir plan).2 (lid (coreN ir plan) 9)) t) :
    Go t (Live ir plan env base sp ra fb st1 N1 (stubRet q idx + 1)) := by
  have R := X.cov.reloc
  have F := X.cov.fits
  have hsc := X.wf.stack_canon
  unfold HostSpan.canonicalLa48 la48UserLimit at hsc
  obtain ⟨Rt, g1, glo, mE, -⟩ := K
  have ghi := g1.hi
  have g0 := Live.ground X L
  have gle := g0.le
  have n16 : (r (.GPR 31#5) s - 16#64).toNat = (r (.GPR 31#5) s).toNat - 16 := by rw [BitVec.toNat_sub, show (16#64 : BitVec 64).toNat = 16 from rfl]; omega
  have C := placed_plain (base := base) R F.ids (is := runStubL idx (fid plan (entryId owed))) rfl hw hz (by rw [← runStub_code]; exact ext)
  unfold runStubL at C
  obtain ⟨-, -, -, c4⟩ := lat_append.mp C
  simp only [ws_len, List.length_cons, List.length_nil, Nat.zero_add] at c4
  refine Go.trans (replay_back halts g1 (j := stubRet q idx) rfl h) fun u9 ⟨G9, h9, o9, top⟩ => ?_
  refine (h9.run _ c4 ⟨by show Aligned (G9 31#5) 4; rw [o9.sp]; exact g1.align, trivial⟩).mono fun u11 h11 => ?_
  have m11 : u11.mem = u9.mem := h11.mem
  -- the saved link
  have link : Memory.read_bytes 16 (r (.GPR 31#5) s - 16#64) u9.mem = two (r (.GPR 30#5) s) 0#64 := by
    rw [show Memory.read_bytes 16 (r (.GPR 31#5) s - 16#64) u9.mem = Memory.read_bytes 16 (r (.GPR 31#5) s - 16#64) E from
      Arm64Call.readBytes_congr (by decide) fun j hj => o9.held.above _ (by rw [add_toNat (by omega)]; omega) (by rw [add_toNat (by omega)]; omega) (.inl (by rw [add_toNat (by omega)]; omega)), mE]
    exact Arm64Walk.read_same (by omega) (by decide)
  have o11 : Outside ir.version env (r (.GPR 31#5) s) fb (r (.GPR 30#5) s) (r (.GPR xCallDepth) s) E HL' st1.vm.mem (regOf st1.vm) mc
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
  have on11 : On base (image ir plan) (stubRet q idx + 1) ⟨up (up G9 30#5 (extractLsb' 0 64 (Memory.read_bytes 16 (G9 31#5) u9.mem))) 31#5 (G9 31#5 + 16#64), noF, u11.mem⟩ u11 :=
    h11.weak (z' := ⟨up (up G9 30#5 (extractLsb' 0 64 (Memory.read_bytes 16 (G9 31#5) u9.mem))) 31#5 (G9 31#5 + 16#64), noF, u11.mem⟩) (fun _ => rfl) h11.mem.symm (fun _ _ h => (by cases h))
  have Rt1 := Rt.layout eL
  rw [← efr] at Rt1
  obtain ⟨arena1, oa, I1, F1, -⟩ := Rt1.back on11 o11 (by rw [up_ne _ _ (by decide), up_ne _ _ (by decide), (vers X).1]; exact top)
  exact ⟨o11.boundary on11 hmc, on11.at', ⟨arena1, oa, I1, F1⟩, Rt1.callerAt X o11.held, esz, ecold⟩

end

#trjitt_verify_axioms Fits.deoptEntry
#trjitt_verify_axioms stub_enter
#trjitt_verify_axioms stub_back

end Trjitt.Backend.Arm64Cold
