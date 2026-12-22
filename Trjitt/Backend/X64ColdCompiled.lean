import Trjitt.Backend.X64ColdTargets
import Trjitt.Backend.X64ColdDeoptSim
import Trjitt.Backend.X64ColdPool

/-!
# The cold stepper of a compiled program

`compiled_coldImage` and `compiled_entries` place the shared stepper and its two entries in the image of every compiled
program that has cold runs, `pool_sits` the pool. `compiled_stream` reads the references of a run anywhere in the
emission off that image: later emission only appends to the pool.
-/

namespace Trjitt.Backend.X64ColdCompiled

open BitVec ZellicX86 ZellicX86.Decode Trjitt.Sbpf Trjitt.Ir
open Trjitt.Tactics Trjitt.Tactics.ZellicX86Sim Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Encoder Trjitt.Emit.X64Step Trjitt.Emit.X64Stepper
open Trjitt.Backend Trjitt.Backend.X64IsaLemmas
open Trjitt.Backend.X64CodeBuf Trjitt.Backend.X64EmitOps Trjitt.Backend.X64Emit
open Trjitt.Backend.X64Proofs Trjitt.Backend.X64ColdStepper Trjitt.Backend.ColdOp
open Trjitt.Backend.X64HostOracle (HostCallContract)
open Trjitt.Backend.X64OpSimCall (oracleEnv)
open Trjitt.Backend.X64StoreFault (ServesFaults)
open Trjitt.Backend.X64Adequacy
open Trjitt.Backend.TargetCfgSim Trjitt.Backend.CodeSep Trjitt.Backend.X64SliceSim Trjitt.Backend.X64BranchSites
open Trjitt.Backend.X64LayoutProofs Trjitt.Backend.X64DriverWalk Trjitt.Backend.X64DriverTotal
open Trjitt.Backend.X64CallKit Trjitt.Backend.X64OpSimTrap
open Trjitt.Backend.X64ColdSim hiding sOoc
open Trjitt.Backend.X64ColdOoc (land land_fixed as_list l_alu64rr l_alu32rr jmp_as_list unpack_items unpackItems emitItems_append
  epilogueAt_compiled)

set_option synthInstance.maxSize 4000000
set_option synthInstance.maxHeartbeats 2000000
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

/-! ## The pool along the driver -/

theorem pool_withCb (s : EmitState) (f : CodeBuf → CodeBuf) : (s.withCb f).coldRawPool = s.coldRawPool := by
  rcases s with ⟨⟨_, _, _, _, _, _, _, _, _, _⟩, _⟩; rfl

theorem pool_mark (s : EmitState) (t : UInt32) : (s.markTargetHere t).coldRawPool = s.coldRawPool :=
  (mark_tasks s t).2.2.2.2.2

theorem pool_unpack (s : EmitState) (a b : UInt32) : (unpackColdArgs s a b).coldRawPool = s.coldRawPool := by
  unfold unpackColdArgs; simp only [pool_withCb, pool_mark]

theorem pool_core (ir : PackedIrProg) (inp : X64Stream.Input) (r : Bool) (s : EmitState) :
    (corePhase ir inp r s).coldRawPool = s.coldRawPool := by
  unfold corePhase
  split
  · have h := pool_mark s (drvTargets ir inp).coldStepCore
    revert h
    generalize s.markTargetHere (drvTargets ir inp).coldStepCore = m
    intro h
    rcases m with ⟨⟨_, _, _, _, _, _, _, _, _, _⟩, _⟩
    exact h
  · rfl

theorem pool_if {c : Prop} [Decidable c] {s t : EmitState} {x : ColdPool} (hs : s.coldRawPool = x) (ht : t.coldRawPool = x) :
    (if c then s else t).coldRawPool = x := by split <;> assumption

theorem bytes_size (b : CodeBuf) (x : ByteArray) : (b.emitByteArray x).bytes.size = b.bytes.size + x.size := by
  rcases b with ⟨_, _, _⟩; exact ByteArray.size_append

/-- The shared code leaves the pool alone. -/
theorem pool_tail (ir : PackedIrProg) (inp : X64Stream.Input) : (sFaultTable ir inp).coldRawPool = (sFault ir inp).coldRawPool ∧
    (sMidEntry ir inp).coldRawPool = (sFault ir inp).coldRawPool ∧ (sExtStore ir inp).coldRawPool = (sFault ir inp).coldRawPool := by
  have o1 : (sOverrun ir inp).coldRawPool = (sFault ir inp).coldRawPool := by
    unfold sOverrun overrunPhase; rw [pool_withCb, pool_mark]
  have o2 : (sEpilogue ir inp).coldRawPool = (sOverrun ir inp).coldRawPool := by
    unfold sEpilogue epiloguePhase; rw [pool_withCb, pool_mark]
  have o3 : (sFaultShared ir inp).coldRawPool = (sEpilogue ir inp).coldRawPool := by
    unfold sFaultShared faultSharedPhase; rw [pool_withCb, pool_mark]
  have o4 : (sOocPure ir inp).coldRawPool = (sFaultShared ir inp).coldRawPool := by
    unfold sOocPure oocPurePhase; rw [pool_withCb, pool_unpack]
  have o5 : (sRefresh ir inp).coldRawPool = (sOocPure ir inp).coldRawPool := by
    unfold sRefresh refreshPhase; rw [pool_withCb, pool_mark]
  have o6 : (sLoad ir inp).coldRawPool = (sRefresh ir inp).coldRawPool := by
    unfold sLoad loadPhase; rw [pool_withCb, pool_mark]
  have o7 : (sStore ir inp).coldRawPool = (sLoad ir inp).coldRawPool := by
    unfold sStore storePhase; rw [pool_withCb, pool_mark]
  have o8 : (sSyscall ir inp).coldRawPool = (sStore ir inp).coldRawPool := by
    unfold sSyscall syscallPhase; exact pool_if (by rw [pool_withCb, pool_mark]) rfl
  have o9 : (sExtLoad ir inp).coldRawPool = (sSyscall ir inp).coldRawPool := by
    unfold sExtLoad extLoadPhase; exact pool_if (by rw [pool_withCb, pool_mark]) rfl
  have o10 : (sExtStore ir inp).coldRawPool = (sExtLoad ir inp).coldRawPool := by
    unfold sExtStore extStorePhase; exact pool_if (by rw [pool_withCb, pool_mark]) rfl
  have o11 : (sRunEntry ir inp).coldRawPool = (sExtStore ir inp).coldRawPool := by
    unfold sRunEntry runEntryPhase; exact pool_if (by rw [pool_withCb, pool_mark, pool_withCb, pool_unpack]) rfl
  have o12 : (sMidEntry ir inp).coldRawPool = (sRunEntry ir inp).coldRawPool := by
    unfold sMidEntry midEntryPhase; exact pool_if (by rw [pool_withCb, pool_mark]) rfl
  have hE : (sExtStore ir inp).coldRawPool = (sFault ir inp).coldRawPool := by
    rw [o10, o9, o8, o7, o6, o5, o4, o3, o2, o1]
  have hM : (sMidEntry ir inp).coldRawPool = (sFault ir inp).coldRawPool := by rw [o12, o11, hE]
  refine ⟨?_, hM, hE⟩
  unfold sFaultTable faultTablePhase
  dsimp only
  rw [pool_withCb, pool_mark]
  unfold sCore
  rw [pool_core, hM]

section

variable {ir : PackedIrProg} {plan : MachPlan}

/-- The pool the image holds. -/
abbrev endPool (ir : PackedIrProg) (plan : MachPlan) : ColdPool := (sFaultTable ir (drvInp plan)).coldRawPool

theorem pool_start : (hotStart ir (drvInp plan)).coldRawPool = ColdPool.init ir.numSlots := by
  unfold hotStart
  rw [pool_withCb]

/-- From the state in front of a descriptor to the image. -/
theorem pool_ooc {j : Nat} (hj : j ≤ (drvInp plan).info.coldOocDescs.size) :
    PoolLe (sOoc ir (drvInp plan) j).coldRawPool (endPool ir plan) := by
  have h1 := (oocW ir (drvInp plan) j ((drvInp plan).info.coldOocDescs.size - j)).tasks.pool
  rw [Nat.add_sub_cancel' hj] at h1
  have h2 := (restW ir (drvInp plan)).tasks.pool
  rw [show endPool ir plan = _ from (pool_tail ir (drvInp plan)).1]
  exact h1.trans h2

theorem pool_front (j : Nat) : PoolLe (ColdPool.init ir.numSlots) (sOoc ir (drvInp plan) j).coldRawPool := by
  have h1 := (hotW ir (drvInp plan) 0 (drvInp plan).headers.size).tasks.pool
  rw [Nat.zero_add] at h1
  have h2 := (deoptW ir (drvInp plan)).tasks.pool
  have h3 := (oocW ir (drvInp plan) 0 j).tasks.pool
  rw [Nat.zero_add] at h3
  rw [← pool_start (plan := plan)]
  exact (h1.trans h2).trans h3

/-! ## The pool in the image -/

variable (h : DriverFits ir plan)
include h

local notation "hf" => fixedIds_lt h
local notation "hk" => skip_fault ir (drvInp plan)

theorem st_core : Stage ir (drvInp plan) (sCore ir (drvInp plan)) :=
  (st_midEntry h).next ir _ (r_core ir _ hf hk h.small) (small_of_reach (t_core ir _ hf hk).reach h.small).2

theorem st_faultTable : Stage ir (drvInp plan) (sFaultTable ir (drvInp plan)) :=
  (st_core h).next ir _ (r_faultTable ir _ hf hk) (small_of_reach (t_faultTable ir _ hf hk).reach h.small).2

/-- A fixed id has an entry in the final table. -/
theorem fixed_lt {k : Nat} (hk' : k < 20) : (ir.numSlots + k).toUInt32.toNat < (compileX64CodeBuf ir plan).2.size := by
  rw [fixed_toNat ir (drvInp plan) hf hk', final_size]
  have h1 := (stage_fault h).base
  have h2 := (tail_all h).reach.tab.size
  unfold fixedIds at h1
  omega

omit h in
theorem pool_cb : (sPool ir (drvInp plan)).cb =
    ((sFaultTable ir (drvInp plan)).cb.emitByteArray (endPool ir plan).words).emitByteArray (endPool ir plan).refs := by
  unfold sPool poolPhase
  dsimp only
  rw [withCb_cb, markTargetHere_cb, pool_mark]

theorem pool_small : (endPool ir plan).words.size + (endPool ir plan).refs.size < 2 ^ 31 := by
  have h1 := (r_end ir (drvInp plan) hf hk).tab.cb.le
  rw [pool_cb] at h1
  have h2 : (compileX64CodeBuf ir plan).1.bytes.size = (sEnd ir (drvInp plan)).cb.bytes.size := by rw [(compiled_cb ir plan).1]
  have h3 := h.bytes
  rw [bytes_size, bytes_size] at h1
  omega

theorem endDict : Dict (endPool ir plan) :=
  (((pool_front (ir := ir) (plan := plan) 0).trans (pool_ooc (Nat.zero_le _))).dict
    (by have := pool_small h; omega)) (dict_init _)

theorem words_pos : 0 < (endPool ir plan).words.size := by
  have := (endDict h).zero.1
  exact this

/-- Everything in front of the pool relaxes to an offset inside the image. -/
theorem inside_late {b : CodeBuf} (hw : CodeBufFixupsWf b) (hg : Grew b (sFaultTable ir (drvInp plan)).cb) :
    x64RemapOff (compileX64CodeBuf ir plan).1 (compileX64CodeBuf ir plan).2 b.bytes.size < (compileX64 ir plan).code.size := by
  have hE := (r_end ir (drvInp plan) hf hk).tab.cb
  have hgs : Grew ((sFaultTable ir (drvInp plan)).cb.emitByteArray (endPool ir plan).words) (sEnd ir (drvInp plan)).cb := by
    refine Grew.trans ?_ hE
    rw [pool_cb]; infer_instance
  have h1 := inside_first h (st_faultTable h).tab.wf (b₁ := (sFaultTable ir (drvInp plan)).cb.emitByteArray (endPool ir plan).words)
    (by rcases (sFaultTable ir (drvInp plan)).cb with ⟨_, _, _⟩; rfl) (by
      have := words_pos h
      rw [bytes_size]; omega) hgs
  exact Nat.lt_of_le_of_lt (remap_mono (wf_compiled h) _ hg.le (valid_of_cursor hw (ext_compiled h hw
    (hg.trans ((r_pool ir _ hf hk).tab.cb.trans hE))))) h1

theorem compiled_pool : LabelAt ir plan (ir.numSlots + 17) (sFaultTable ir (drvInp plan)).cb (sPool ir (drvInp plan)).cb := by
  refine label_phase h (k := 17) (by decide) (by decide) (st_faultTable h) (t_pool ir _ hf hk) (r_pool ir _ hf hk).tab.cb
    (fun hs hlt => ?_) (inside_late h (st_faultTable h).tab.wf (Grew.refl _))
  unfold sPool poolPhase
  dsimp only
  rw [withCb_tasks, mark_size]
  exact ⟨rfl, mark_get (tid := (ir.numSlots + 17).toUInt32) hs hlt⟩

omit h in
theorem get_right (x y : ByteArray) {i : Nat} (hi : i < y.size) : (x ++ y).get! (x.size + i) = y.get! i := by
  show (x ++ y).data[x.size + i]! = y.data[i]!
  have ex : x.data.size = x.size := rfl
  have h1 : x.size + i < (x ++ y).data.size := by
    have : (x ++ y).data.size = (x ++ y).size := rfl
    rw [this, ByteArray.size_append]; omega
  have h2 : i < y.data.size := hi
  rw [getElem!_pos (x ++ y).data _ h1, getElem!_pos y.data _ h2]
  simp only [ByteArray.data_append]
  rw [Array.getElem_append_right (by omega)]
  congr 1; omega

omit h in
/-- Two blocks of data that were emitted without a fixup. -/
theorem sits_of_emitted {b b' : CodeBuf} {img w r : ByteArray} {k : Nat} (hb : b'.bytes = b.bytes ++ w ++ r)
    (E : EmittedAt b b' img k) : Sits img k w ∧ Sits img (k + w.size) r := by
  obtain ⟨-, e2, e3⟩ := E
  have hsz : b'.bytes.size - b.bytes.size = w.size + r.size := by
    rw [hb, ByteArray.size_append, ByteArray.size_append]; omega
  rw [hsz] at e2 e3
  have h1 : ∀ (x y : ByteArray) (i : Nat), i < x.size → (x ++ y).get! i = x.get! i := fun x y i hi =>
    (isPrefix_byteArray_append x y).2 i hi
  refine ⟨⟨by omega, fun i hi => ?_⟩, ⟨by omega, fun i hi => ?_⟩⟩
  · rw [e3 i (by omega), hb, h1 _ _ _ (by rw [ByteArray.size_append]; omega), get_right _ _ hi]
  · rw [Nat.add_assoc, e3 _ (by omega), hb, ← Nat.add_assoc, ← ByteArray.size_append, get_right _ _ hi]

/-- **The pool in the image**: the words at its label, the references behind them. -/
theorem pool_sits : Sits (compileX64 ir plan).code (finalAt ir plan (ir.numSlots + 17)) (endPool ir plan).words ∧
    Sits (compileX64 ir plan).code (finalAt ir plan (ir.numSlots + 17) + (endPool ir plan).words.size) (endPool ir plan).refs := by
  have L := compiled_pool h
  have hb : (sPool ir (drvInp plan)).cb.bytes =
      (sFaultTable ir (drvInp plan)).cb.bytes ++ (endPool ir plan).words ++ (endPool ir plan).refs := by
    rw [pool_cb]
    generalize (sFaultTable ir (drvInp plan)).cb = b
    rcases b with ⟨_, _, _⟩; rfl
  have hx : (sPool ir (drvInp plan)).cb.fixups = (sFaultTable ir (drvInp plan)).cb.fixups := by
    rw [pool_cb]
    generalize (sFaultTable ir (drvInp plan)).cb = b
    rcases b with ⟨_, _, _⟩; rfl
  have E := (emittedAt_final (compileX64CodeBuf ir plan).2 (mkFixedTargets ir.numSlots).pcTable L.wf hx
    (r_pool ir _ hf hk).tab.cb.le L.ext (wf_compiled h)).1
  have e0 : finalAt ir plan (ir.numSlots + 17) = x64RemapOff (compileX64CodeBuf ir plan).1 (compileX64CodeBuf ir plan).2
      (sFaultTable ir (drvInp plan)).cb.bytes.size := by unfold finalAt; rw [L.offset]
  rw [e0]
  exact sits_of_emitted hb E

/-- **The stream of a run**, wherever in the emission it was appended. -/
theorem compiled_stream {p q : ColdPool} {toks : List Token} (hq : Issued p toks q) (hp : Dict p) (hle : PoolLe q (endPool ir plan)) :
    StreamAt (compileX64 ir plan).code (finalAt ir plan (ir.numSlots + 17)) toks
      (finalAt ir plan (ir.numSlots + 17) + (endPool ir plan).words.size + p.refs.size.toUInt32.toNat) := by
  have hs := pool_small h
  have h1 := hle.words.1
  have h2 := hle.refs.1
  have S := X64ColdSim.Issued.streamed hq hp (by omega)
  obtain ⟨s1, s2⟩ := pool_sits h
  have h3 := S.refs.1
  rw [show p.refs.size.toUInt32.toNat = p.refs.size from Nat.mod_eq_of_lt (by omega)]
  exact S.read hle.words s1 (s2.mono hle.refs)

/-! ## The stepper in the image -/

/-- The first own id of the stepper. -/
abbrev coreN (ir : PackedIrProg) (plan : MachPlan) : Nat := (sMidEntry ir (drvInp plan)).targetOffs.size

/-- The table the stepper starts with. -/
abbrev coreO (ir : PackedIrProg) (plan : MachPlan) : Array UInt32 :=
  ((sMidEntry ir (drvInp plan)).markTargetHere (drvTargets ir (drvInp plan)).coldStepCore).targetOffs

/-- The listed stepper of a program. -/
abbrev coreList (ir : PackedIrProg) (plan : MachPlan) : List L :=
  coreL (coreN ir plan) (ir.numSlots + 17).toUInt32 (ir.numSlots + 1).toUInt32 (ir.numSlots + 2).toUInt32 (ir.numSlots + 0).toUInt32
    (midConfig ir (drvInp plan)) (endPool ir plan).words.size (x64FrameBias ir plan.cfg)

/-- The program has cold machinery: runs, or indirect calls. -/
def HasCore (ir : PackedIrProg) (plan : MachPlan) : Prop :=
  (hasRuns (sExtStore ir (drvInp plan)) || (drvInp plan).info.hasCallReg) = true

omit h in
theorem core_state (hc : HasCore ir plan) : ((sCore ir (drvInp plan)).cb, (sCore ir (drvInp plan)).targetOffs) =
    emitX64ColdStepperCore (sMidEntry ir (drvInp plan)).cb (coreO ir plan) (ir.numSlots + 17).toUInt32 (ir.numSlots + 1).toUInt32
      (ir.numSlots + 2).toUInt32 (ir.numSlots + 0).toUInt32 (midConfig ir (drvInp plan)) (endPool ir plan).words.size
      (x64FrameBias ir plan.cfg) := by
  have hp : (endPool ir plan).words = ((sMidEntry ir (drvInp plan)).markTargetHere (drvTargets ir (drvInp plan)).coldStepCore).coldRawPool.words := by
    rw [pool_mark, show endPool ir plan = _ from (pool_tail ir (drvInp plan)).1, (pool_tail ir (drvInp plan)).2.1]
  have hb : ((sMidEntry ir (drvInp plan)).markTargetHere (drvTargets ir (drvInp plan)).coldStepCore).cb = (sMidEntry ir (drvInp plan)).cb :=
    markTargetHere_cb _ _
  unfold sCore corePhase
  rw [ite_eq_left (show (hasRuns (sExtStore ir (drvInp plan)) || (drvInp plan).info.hasCallReg) = true from hc), hp, ← hb]
  unfold coreO
  generalize (sMidEntry ir (drvInp plan)).markTargetHere (drvTargets ir (drvInp plan)).coldStepCore = m
  rcases m with ⟨⟨_, _, _, _, _, _, _, _, _, _⟩, _⟩
  rfl

omit h in
theorem core_emitted (hc : HasCore ir plan) : EmL (coreN ir plan) ((sMidEntry ir (drvInp plan)).cb, coreO ir plan)
    ((sCore ir (drvInp plan)).cb, (sCore ir (drvInp plan)).targetOffs) (coreList ir plan) := by
  have hn : (coreO ir plan).size = coreN ir plan := mark_size _ _
  obtain ⟨c, hE⟩ := core_el (sMidEntry ir (drvInp plan)).cb (coreO ir plan) (ir.numSlots + 17).toUInt32 (ir.numSlots + 1).toUInt32
    (ir.numSlots + 2).toUInt32 (ir.numSlots + 0).toUInt32 (midConfig ir (drvInp plan)) (endPool ir plan).words.size
    (x64FrameBias ir plan.cfg)
  rw [← core_state hc, hn] at hE
  exact hE.out

theorem coreN_ge : ir.numSlots + 20 ≤ coreN ir plan := by
  show ir.numSlots + 20 ≤ (sMidEntry ir (drvInp plan)).targetOffs.size
  have := (st_midEntry h).base
  unfold fixedIds at this
  omega

/-- The stepper's label is where the stepper starts. -/
theorem core_label (hc : HasCore ir plan) : LabelAt ir plan (ir.numSlots + 16) (sMidEntry ir (drvInp plan)).cb (sCore ir (drvInp plan)).cb := by
  have T := t_core ir (drvInp plan) hf hk
  have hS := small_of_reach T.reach h.small
  have hst := st_midEntry h
  have hge := coreN_ge h
  have E := core_emitted hc
  have hn : (coreO ir plan).size = coreN ir plan := mark_size _ _
  have hsz : (sCore ir (drvInp plan)).targetOffs.size = coreN ir plan + allocs (labs (coreList ir plan)) := by
    have := E.offs
    rw [show (sCore ir (drvInp plan)).targetOffs = _ from this, bind_size, hn]
  have hlt : ir.numSlots + 16 < (sCore ir (drvInp plan)).targetOffs.size := by omega
  have e16 := fixed_toNat ir (drvInp plan) hf (k := 16) (by decide)
  refine label_mk h hst.tab.wf (r_core ir _ hf hk h.small).tab.cb T.reach.tab.cb (Nat.lt_of_lt_of_le hlt T.reach.tab.size) ?_
    (Or.inl (Nat.le_add_right _ _)) fun e => by rw [e]; exact inside_late h hst.tab.wf ((r_core ir _ hf hk h.small).tab.cb.trans (r_faultTable ir _ hf hk).tab.cb)
  rw [tail_keep T hlt (not_at_ne (by decide)), show (sCore ir (drvInp plan)).targetOffs = _ from E.offs,
    bind_keep (coreN ir plan) (coreList ir plan) 0 [] _ (coreO ir plan) (core_chk _ _ _ _ _ _ _ _) hn (by rw [Nat.add_zero, ← hsz]; exact hS.1) _
      (by rw [hn]; omega) (Or.inl (by omega))]
  have := mark_get (st := sMidEntry ir (drvInp plan)) (tid := (ir.numSlots + 16).toUInt32) hst.skip
    (by rw [e16]; show _ < coreN ir plan; omega)
  rwa [e16] at this

/-- `LAt` as a structure, so that nothing walks down the listing. -/
structure Listed (img : ByteArray) (off : UInt32 → Nat) (n k : Nat) (is : List L) : Prop where
  lat : LAt img off n k is

omit h in
theorem link_at {n : Nat} {b b' cb : CodeBuf} {o o' : Array UInt32} {is : List L} (offs : Array UInt32) (ptid : UInt32)
    (h : EmL n (b, o) (b', o') is) (hn : o.size = n) (hc : chk 0 [] (labs is) = true) (h32 : o'.size < 2 ^ 32)
    (hw : CodeBufFixupsWf b) (ext : X64Ext b' cb) (wf : X64RelaxFixupsWf cb)
    (htgt : ∀ opc t, Item.rel opc t ∈ code is → t.toNat < offs.size ∧ offs[t.toNat]!.toNat ≤ cb.bytes.size)
    (hkeep : ∀ j, n ≤ j → j < o'.size → offs[j]! = o'[j]!) {img : ByteArray} {off : UInt32 → Nat} {k : Nat}
    (e1 : img = (finalizeX64CodeBuf cb offs ptid).1) (e2 : off = fun t => x64RemapOff cb offs offs[t.toNat]!.toNat)
    (e3 : k = x64RemapOff cb offs b.bytes.size) : Listed img off n k is := by
  subst e1 e2 e3; exact ⟨h.link offs ptid hn hc h32 hw ext wf htgt hkeep⟩

/- From here on the unifier must not walk down the listing. -/
attribute [local irreducible] LAt

omit h in
theorem coreAt_of_listed {img : ByteArray} {off : UInt32 → Nat} {n k : Nat} {pool tl ts epi : UInt32}
    {mid : Option X64ColdMidConfig} {dict bias : Nat} (h : Listed img off n k (coreL n pool tl ts epi mid dict bias))
    (hend : EndsIn img k (coreL n pool tl ts epi mid dict bias)) : ∃ kD, CoreAt img off n pool tl ts epi mid dict bias k kD :=
  coreAt_of_lat h.lat hend

omit h in
theorem ends_at {n : Nat} {b b' cb : CodeBuf} {o o' : Array UInt32} {is : List L} (offs : Array UInt32)
    (h : EmL n (b, o) (b', o') is) (h32 : b'.bytes.size < 2 ^ 32) (hw : CodeBufFixupsWf b) (ext : X64Ext b' cb)
    (wf : X64RelaxFixupsWf cb) {img : ByteArray} {k : Nat} (e3 : k = x64RemapOff cb offs b.bytes.size)
    (hin : x64RemapOff cb offs b'.bytes.size < img.size) : EndsIn img k is := by
  subst e3
  have fs : FixedSpan b b' := h.bytes.fixedSpan h32
  have hz : b'.bytes.size = b.bytes.size + codeLen is := h.bytes.size
  have hend := fixedSpan_rigid offs hw fs ext wf fs.size (Nat.le_refl _)
  rw [hend] at hin
  exact ⟨by omega⟩

/-- **The listed stepper stands in the image**, and ends inside it. -/
theorem core_placed (hc : HasCore ir plan) :
    Listed (compileX64 ir plan).code (land ir plan) (coreN ir plan) (finalAt ir plan (ir.numSlots + 16)) (coreList ir plan) ∧
      EndsIn (compileX64 ir plan).code (finalAt ir plan (ir.numSlots + 16)) (coreList ir plan) := by
  have T := t_core ir (drvInp plan) hf hk
  have hS := small_of_reach T.reach h.small
  have hst := st_midEntry h
  have hge := coreN_ge h
  have E := core_emitted hc
  have L := core_label h hc
  have hn : (coreO ir plan).size = coreN ir plan := mark_size _ _
  have hsz : (sCore ir (drvInp plan)).targetOffs.size = coreN ir plan + allocs (labs (coreList ir plan)) := by
    rw [show (sCore ir (drvInp plan)).targetOffs = _ from E.offs, bind_size, hn]
  have hfin : (sCore ir (drvInp plan)).targetOffs.size ≤ (compileX64CodeBuf ir plan).2.size := by
    rw [final_size]; exact T.reach.tab.size
  obtain ⟨a1, a2⟩ := core_allocs (coreN ir plan) (ir.numSlots + 17).toUInt32 (ir.numSlots + 1).toUInt32
    (ir.numSlots + 2).toUInt32 (ir.numSlots + 0).toUInt32 (midConfig ir (drvInp plan)) (endPool ir plan).words.size (x64FrameBias ir plan.cfg)
  have own : ∀ k, k < allocs (labs (coreList ir plan)) → (lid (coreN ir plan) k).toNat < (compileX64CodeBuf ir plan).2.size := fun k hk' => by
    rw [lid_toNat (by have := hS.1; omega)]; omega
  have aims := aims_core (P := fun t => t.toNat < (compileX64CodeBuf ir plan).2.size) (n := coreN ir plan)
    (pool := (ir.numSlots + 17).toUInt32) (tl := (ir.numSlots + 1).toUInt32) (ts := (ir.numSlots + 2).toUInt32)
    (epi := (ir.numSlots + 0).toUInt32) (mid := midConfig ir (drvInp plan)) (endPool ir plan).words.size (x64FrameBias ir plan.cfg)
    (fun k hk' => own k (Nat.lt_of_lt_of_le hk' a1)) (fun mc hm k hk' => own k (Nat.lt_of_lt_of_le hk' (a2 mc hm)))
    (fixed_lt h (by decide)) (fixed_lt h (by decide)) (fixed_lt h (by decide)) (fixed_lt h (by decide)) (fun mc hm => by
      unfold midConfig at hm
      split at hm
      · cases hm
        exact ⟨fixed_lt h (k := 8) (by decide), fixed_lt h (k := 7) (by decide), fixed_lt h (k := 19) (by decide),
          fixed_lt h (k := 16) (by decide), fixed_lt h (k := 9) (by decide)⟩
      · cases hm)
  have g1 : ∀ opc t, Item.rel opc t ∈ code (coreList ir plan) → t.toNat < (compileX64CodeBuf ir plan).2.size ∧
      (compileX64CodeBuf ir plan).2[t.toNat]!.toNat ≤ (compileX64CodeBuf ir plan).1.bytes.size := fun opc t hm => by
    have h1 : t.toNat < (compileX64CodeBuf ir plan).2.size := aims opc t hm
    exact ⟨h1, (compiled_valid h _ h1).1⟩
  have g2 : ∀ j, coreN ir plan ≤ j → j < (sCore ir (drvInp plan)).targetOffs.size →
      (compileX64CodeBuf ir plan).2[j]! = (sCore ir (drvInp plan)).targetOffs[j]! := fun j h1 h2 => by
    have hj : ir.numSlots + 20 ≤ j := Nat.le_trans hge h1
    rw [final_get (Or.inl (by omega)), tail_keep T h2 (not_at_ge (by decide) hj)]
  have g3 : chk 0 [] (labs (coreList ir plan)) = true := core_chk _ _ _ _ _ _ _ _
  have wf := wf_compiled h
  have e0 : finalAt ir plan (ir.numSlots + 16) = x64RemapOff (compileX64CodeBuf ir plan).1 (compileX64CodeBuf ir plan).2
      (sMidEntry ir (drvInp plan)).cb.bytes.size := by unfold finalAt; rw [L.offset]
  exact ⟨link_at (compileX64CodeBuf ir plan).2 (mkFixedTargets ir.numSlots).pcTable E hn g3 hS.1 hst.tab.wf L.ext wf g1 g2 rfl rfl e0,
    ends_at (compileX64CodeBuf ir plan).2 E hS.2 hst.tab.wf L.ext wf e0
      (inside_late h (st_core h).tab.wf (r_faultTable ir _ hf hk).tab.cb)⟩

/-- **The stepper of a compiled program**, on every host that serves store faults. -/
theorem compiled_coldImage (hc : HasCore ir plan) {arch : X64Arch} {a : X64Abi} {sys : SyscallHandler}
    {H : HostCallContract ir.version arch.profile (oracleEnv a) sys} (hS : ServesFaults H)
    (hgap : plan.cfg.enableStackFrameGaps = false) (himg : (compileX64 ir plan).code.size ≤ a.codeLen) :
    ColdImage arch H plan.cfg (compileX64 ir plan).code (land ir plan) (coreN ir plan) (ir.numSlots + 16).toUInt32
      (ir.numSlots + 17).toUInt32 (ir.numSlots + 1).toUInt32 (ir.numSlots + 2).toUInt32 (ir.numSlots + 0).toUInt32
      (midConfig ir (drvInp plan)) (endPool ir plan).words.size (x64FrameBias ir plan.cfg) := by
  obtain ⟨c1, c2⟩ := core_placed h hc
  have hsz : (compileX64 ir plan).code.size < 2 ^ 31 :=
    Nat.lt_of_le_of_lt (finalize_size_le (wf_compiled h) _ _) h.bytes
  have hl := X64CompiledHelpers.compiled_loadsAt (env := oracleEnv a) h arch.profile hgap himg
  have hs := X64CompiledHelpers.compiled_storesAt h hS hgap himg hsz
  have e : ∀ {k : Nat}, k < 20 → land ir plan (ir.numSlots + k).toUInt32 = finalAt ir plan (ir.numSlots + k) := fun hk' => land_fixed h hk'
  exact {
    at_ := by rw [e (by decide)]; exact coreAt_of_listed c1 c2
    coreIn := by rw [e (by decide)]; exact (core_label h hc).inside
    poolIn := by rw [e (by decide)]; exact (compiled_pool h).inside
    tlIn := by rw [e (by decide)]; exact (compiled_translateLoad h).inside
    tsIn := by rw [e (by decide)]; exact (compiled_translateStore h).inside
    epiIn := by rw [e (by decide)]; exact (compiled_epilogue h).inside
    biasLt := Nat.lt_of_le_of_lt (x64FrameBias_bound _ _) (by decide)
    dictLt := by have := pool_small h; omega
    epil := ⟨_, epilogueAt_compiled h⟩
    loads := by rw [e (by decide)]; exact hl
    stores := by rw [e (by decide)]; exact hs }

#trjitt_verify_axioms compiled_coldImage
#trjitt_verify_axioms pool_sits
#trjitt_verify_axioms compiled_stream

end

end Trjitt.Backend.X64ColdCompiled
