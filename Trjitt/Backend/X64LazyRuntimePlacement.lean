import Trjitt.Backend.X64LazyProbeProofs

/-!
# The helpers' code in the linked runtime image

`X64LazyStageProofs` says where each helper of `X64Lazy.runtime` starts. Here the placement
predicates the helper theorems assume are derived for the linked image itself, at the offsets the
returned table holds, and the probe contracts are restated for that image.
-/

namespace Trjitt.Backend.X64Lazy

open BitVec
open ZellicX86 ZellicX86.Decode
open Trjitt.Sbpf Trjitt.Ir
open Trjitt.Tactics Trjitt.Tactics.ZellicX86Sim Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Encoder Trjitt.Emit.X64Step Trjitt.Emit.X64Stepper Trjitt.Emit.MemAndCallSim
open Trjitt.Backend Trjitt.Backend.X64CodeBuf Trjitt.Backend.X64Proofs
open Trjitt.Backend.IndexedWinGuard Trjitt.Backend.TargetCfgSim
open X64IsaLemmas X64Emit X64EmitOps

section Image

variable (ir : PackedIrProg) (owner callback table : UInt64)

/-- Where the runtime image may be mapped, and that it is shorter than 2 GiB. -/
structure ImgOk (base : Addr) : Prop where
  small : (runtimeState ir owner callback table).cb.bytes.size < 2 ^ 31
  mapped : base.toNat + (runtimeState ir owner callback table).cb.bytes.size < 2 ^ 47

/-- `b` is a checkpoint of the runtime's emission trace. -/
structure InImg (b : CodeBuf) : Prop where
  pre : Appends AnyId (initial 0).cb b
  post : Appends AnyId b (runtimeState ir owner callback table).cb

variable {ir owner callback table}

theorem ImgOk.patch {base : Addr} (_ : ImgOk ir owner callback table base) : PatchingHelpersAppend :=
  patchingHelpersAppend

theorem InImg.wf {b : CodeBuf} {base : Addr} (h : InImg ir owner callback table b)
    (hi : ImgOk ir owner callback table base) : CodeBufFixupsWf b :=
  h.pre.wf (by have := h.post.size_le; have := hi.small; omega) (codeBufFixupsWf_initial 0)

theorem InImg.mid {b c d : CodeBuf} (hb : InImg ir owner callback table b)
    (hd : InImg ir owner callback table d) (h1 : Appends AnyId b c) (h2 : Appends AnyId c d) :
    InImg ir owner callback table c := ⟨hb.pre.trans h1, h2.trans hd.post⟩

theorem runtime_size : (runtime ir owner callback table).1.size =
    (runtimeState ir owner callback table).cb.bytes.size := by
  rw [runtime_eq]; exact applyX64Rel32Fixups_size _ _

/-- A fixup-free run of the trace is in the image verbatim. -/
theorem img_slice {base : Addr} (hi : ImgOk ir owner callback table base) {b b' : CodeBuf}
    {bs : List UInt8} (hb : InImg ir owner callback table b) (hb' : InImg ir owner callback table b')
    (hfix : b'.fixups = b.fixups) (hbytes : b'.bytes = CodeBuf.pushBytes b.bytes bs) :
    CodeBuf.SliceAt (runtime ir owner callback table).1 b.bytes.size bs :=
  runtime_sliceAt_of_pure_span ir owner callback table (hb.wf hi) hfix
    (hb'.post.extends (by have := hi.small; omega)) (Nat.le_refl _)
    (by rw [hbytes]; exact CodeBuf.sliceAt_pushBytes _ _)

theorem addr_canonical {base : Addr} {n k : Nat} (h : base.toNat + n < 2 ^ 47) (hk : k ≤ n)
    (la57 : Bool) : Addr.canonical la57 (Addr.add base k) = true := by
  apply canonical_of_lt
  simp only [Addr.add, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem rel32Fixup_size (b : CodeBuf) (id : UInt32) (kind : UInt8) :
    (b.emitRel32Fixup id kind).bytes.size = b.bytes.size + 4 := by
  have h := emitU32LE_bytes { b with fixupData := CodeBuf.pushFixup b.fixupData b.bytes.size.toUInt32 id kind } 0
  change (CodeBuf.emitU32LE _ 0).bytes.size = _
  rw [h, CodeBuf.pushBytes_size]; rfl

theorem InImg.final (h : Appends AnyId (initial 0).cb (runtimeState ir owner callback table).cb) :
    InImg ir owner callback table (runtimeState ir owner callback table).cb := ⟨h, .refl _ _⟩

/-- A conditional branch of the trace, short-form candidate or not, is linked to the position of
    its label. -/
theorem img_jcc {base : Addr} (hi : ImgOk ir owner callback table base) (feat : Features)
    {b : CodeBuf} {cc : X64Cond} {id : UInt32} {kind : UInt8} {o : Nat}
    (hk : kind ≠ fixupKindPcTableEntry)
    (hb : InImg ir owner callback table b)
    (hb' : InImg ir owner callback table
      (((b.emitU8 0x0F).emitU8 ((0x80 + cc.code).toUInt8)).emitRel32Fixup id kind))
    (hid : id.toNat < (runtimeState ir owner callback table).targetOffs.size)
    (hT : (runtimeState ir owner callback table).targetOffs[id.toNat]! = o.toUInt32)
    (ho : o ≤ (runtimeState ir owner callback table).cb.bytes.size) :
    X64JccResolved (runtime ir owner callback table).1 base feat b.bytes.size 6 o cc := by
  have hsm := hi.small
  have hle := hb'.post.size_le
  have hsz : (((b.emitU8 0x0F).emitU8 ((0x80 + cc.code).toUInt8)).emitRel32Fixup id kind).bytes.size =
      b.bytes.size + 6 := by
    rw [rel32Fixup_size, emitU8_size, emitU8_size]
  have hoN : ((runtimeState ir owner callback table).targetOffs[id.toNat]!).toNat = o := by
    rw [hT]; exact nat_toUInt32_toNat (by omega)
  rw [runtime_eq]
  have hs2 : CodeBuf.SliceAt ((b.emitU8 0x0F).emitU8 (0x80 + cc.code).toUInt8).bytes b.bytes.size
      [0x0F, (0x80 + cc.code).toUInt8] := by
    have h1 := CodeBuf.sliceAt_mono (CodeBuf.isPrefix_emitU8 (b.emitU8 0x0F) (0x80 + cc.code).toUInt8)
      (CodeBuf.sliceAt_emitU8 b 0x0F)
    have h2 := CodeBuf.sliceAt_emitU8 (b.emitU8 0x0F) (0x80 + cc.code).toUInt8
    rw [emitU8_size] at h2
    exact sliceAt_append h1 h2
  have h := applyX64Rel32Fixups_sliceAt_opcode_plus_rel32 (b₀ := b)
    (b₁ := (b.emitU8 0x0F).emitU8 (0x80 + cc.code).toUInt8)
    (cb := (runtimeState ir owner callback table).cb)
    (targetOffs := (runtimeState ir owner callback table).targetOffs) (pcTableTargetId := 0)
    (tgtId := id) (kind := kind) (opcBytes := [0x0F, (0x80 + cc.code).toUInt8]) (hb.wf hi)
    (by rw [emitU8_fixups, emitU8_fixups]) (by rw [emitU8_size, emitU8_size]; rfl) hs2
    (by rw [emitU8_size, emitU8_size]; omega) (hb'.post.extends (by omega))
    ((InImg.final (hb.pre.trans hb.post)).wf hi) hk hid
  rw [emitU8_size, emitU8_size, hoN] at h
  exact jccResolved_of_slice h (rel32_ofInt_target base (b.bytes.size + 1 + 1 + 4) _ (by omega)
    (by omega)) (addr_canonical hi.mapped ho _)

/-! ## Stages of the image -/

theorem rtSteps_length : (rtSteps ir owner callback table).length = 29 := rfl

theorem appends_entry : Appends AnyId (initial 0).cb (rtEntry ir).cb := appends_rtEntry ir

theorem rtStage_succ (i : Nat) (hi : i < (rtSteps ir owner callback table).length) :
    rtStage ir owner callback table (i + 1) =
      runStage (rtStage ir owner callback table i) (rtSteps ir owner callback table)[i] := by
  unfold rtStage
  rw [← List.take_append_getElem hi, List.foldl_append]; rfl

/-- The buffer in front of every stage is a checkpoint of the trace. -/
theorem stage_img (hp : PatchingHelpersAppend) (i : Nat) :
    InImg ir owner callback table (rtStage ir owner callback table i).cb := by
  have hall := rtSteps_ok ir owner callback table hp
  constructor
  · have h := (foldl_stage ((rtSteps ir owner callback table).take i) (rtEntry ir)
      (fun p h => hall p (List.mem_of_mem_take h)) (rtEntry_ok ir)
      (by rw [rtEntry_offs_size, List.length_take, rtSteps_length]; omega)).2.1
    exact (appends_rtEntry ir).trans h
  · have hsz := (foldl_stage ((rtSteps ir owner callback table).take i) (rtEntry ir)
      (fun p h => hall p (List.mem_of_mem_take h)) (rtEntry_ok ir)
      (by rw [rtEntry_offs_size, List.length_take, rtSteps_length]; omega)).2.2.1
    rw [rtEntry_offs_size, List.length_take, rtSteps_length] at hsz
    have h := (foldl_stage ((rtSteps ir owner callback table).drop i)
      (rtStage ir owner callback table i) (fun p h => hall p (List.mem_of_mem_drop h))
      (rtStage_ok ir owner callback table hp i) (by
        rw [List.length_drop, rtSteps_length]; unfold rtStage; omega)).2.1
    rw [runtimeState_eq_fold]
    unfold rtStage at h ⊢
    rwa [← List.foldl_append, List.take_append_drop] at h

theorem stage_size_le (hp : PatchingHelpersAppend) (i : Nat) :
    (rtStage ir owner callback table i).targetOffs.size ≤
      ((rtSteps ir owner callback table).foldl runStage (rtEntry ir)).targetOffs.size := by
  have hall := rtSteps_ok ir owner callback table hp
  have key : ∀ (l : List (UInt32 × (EmitState → EmitState))) (st : EmitState),
      (∀ p ∈ l, p.1.toNat < 32 ∧ StageOk p.2) → RtOk st →
      st.targetOffs.size + 2 * l.length < 4096 →
      st.targetOffs.size ≤ (l.foldl runStage st).targetOffs.size := by
    intro l
    induction l with
    | nil => intro st _ _ _; exact Nat.le_refl _
    | cons p l ih =>
      intro st hl hok hsz
      obtain ⟨hp1, hl'⟩ := List.forall_mem_cons.mp hl
      simp only [List.length_cons] at hsz
      obtain ⟨g1, -, g3, -⟩ := foldl_stage [p] st (fun q hq => by
        rw [List.mem_singleton] at hq; subst hq; exact hp1) hok (by simp; omega)
      simp only [List.foldl_cons, List.foldl_nil, List.length_singleton] at g1 g3
      have hm : RtOk (st.markTargetHere p.1) := by
        refine ⟨by rw [markTargetHere_targets, hok.targets], ?_, ?_⟩ <;>
          rw [mark_offs hok.targets, array_set_bang_size]
        · exact hok.lo
        · exact hok.hi
      have h1 := (hp1.2.1.size _ hm).1
      rw [mark_offs hok.targets, array_set_bang_size] at h1
      rw [List.foldl_cons]
      exact Nat.le_trans h1 (ih (runStage st p) hl' g1 (by omega))
  have hsz := (foldl_stage ((rtSteps ir owner callback table).take i) (rtEntry ir)
      (fun p h => hall p (List.mem_of_mem_take h)) (rtEntry_ok ir)
      (by rw [rtEntry_offs_size, List.length_take, rtSteps_length]; omega)).2.2.1
  rw [rtEntry_offs_size, List.length_take, rtSteps_length] at hsz
  have h := key ((rtSteps ir owner callback table).drop i) (rtStage ir owner callback table i)
    (fun p h => hall p (List.mem_of_mem_drop h)) (rtStage_ok ir owner callback table hp i)
    (by rw [List.length_drop, rtSteps_length]; unfold rtStage; omega)
  unfold rtStage at h ⊢
  rwa [← List.foldl_append, List.take_append_drop] at h

/-- The table entry of stage `i`, as a byte offset. -/
def stageOff (ir : PackedIrProg) (owner callback table : UInt64) (i : Nat) : Nat :=
  (rtStage ir owner callback table i).cb.bytes.size

/-- **The helper table points at the helpers.** -/
theorem runtime_helper_offset {base : Addr} (hi : ImgOk ir owner callback table base) (i : Nat)
    (hlt : i < (rtSteps ir owner callback table).length) :
    ((runtime ir owner callback table).2[((rtSteps ir owner callback table)[i].1).toNat]!).toNat =
      stageOff ir owner callback table i := by
  rw [(runtime_stage_offsets_of ir owner callback table hi.patch i hlt).1]
  refine nat_toUInt32_toNat ?_
  have := (stage_img (ir := ir) (owner := owner) (callback := callback) (table := table) hi.patch
    i).post.size_le
  have := hi.small
  omega

/-- A stage with two labels of its own: the three pieces of code, and where the image's table
    binds the labels. `swap` is the order `emitRunProbe` binds them in. -/
theorem twoLabels_stage (hp : PatchingHelpersAppend) (i : Nat)
    (hlt : i < (rtSteps ir owner callback table).length)
    (f g h : UInt32 → UInt32 → CodeBuf → CodeBuf)
    (hbody : ∀ st, RtOk st → (rtSteps ir owner callback table)[i].2 st = twoLabels f g h st) :
    ∃ x y : UInt32,
      x.toNat < (runtimeState ir owner callback table).targetOffs.size ∧
      y.toNat < (runtimeState ir owner callback table).targetOffs.size ∧
      (rtStage ir owner callback table (i + 1)).cb =
        h x y (g x y (f x y (rtStage ir owner callback table i).cb)) ∧
      (runtimeState ir owner callback table).targetOffs[x.toNat]! =
        (f x y (rtStage ir owner callback table i).cb).bytes.size.toUInt32 ∧
      (runtimeState ir owner callback table).targetOffs[y.toNat]! =
        (g x y (f x y (rtStage ir owner callback table i).cb)).bytes.size.toUInt32 := by
  have hok := rtStage_ok ir owner callback table hp i
  have hid := (rtSteps_ok ir owner callback table hp _ (List.getElem_mem hlt)).1
  generalize hst : (rtStage ir owner callback table i).markTargetHere
    (rtSteps ir owner callback table)[i].1 = st at *
  have hm : RtOk st := by
    subst hst
    refine ⟨by rw [markTargetHere_targets, hok.targets], ?_, ?_⟩ <;>
      rw [mark_offs hok.targets, array_set_bang_size]
    · exact hok.lo
    · exact hok.hi
  have hcb : st.cb = (rtStage ir owner callback table i).cb := by
    subst hst; exact markTargetHere_cb _ _
  have hsucc : rtStage ir owner callback table (i + 1) = twoLabels f g h st := by
    rw [rtStage_succ i hlt, ← hbody st hm]; unfold runStage; rw [hst]
  have hoffs := twoLabels_offs f g h hm
  dsimp only at hoffs
  have hx := alloc_id hm
  obtain ⟨hy, -⟩ := hm.alloc2
  have hkeep := (runtime_stage_offsets_of ir owner callback table hp i hlt).2.2
  rw [runtime_helpers, hsucc] at hkeep
  have hfin : (runtimeState ir owner callback table).targetOffs.size ≥
      (twoLabels f g h st).targetOffs.size := by
    rw [← hsucc]
    have hall := rtSteps_ok ir owner callback table hp
    rw [runtimeState_eq_fold]
    exact stage_size_le hp (i + 1)
  have hsz : (twoLabels f g h st).targetOffs.size = st.targetOffs.size + 2 := by
    rw [hoffs]; simp only [array_set_bang_size, Array.size_push]
  have hlo := hm.lo
  refine ⟨st.allocTarget.2, st.allocTarget.1.allocTarget.2, by omega, by omega, ?_, ?_, ?_⟩
  · rw [hsucc, ← hcb]
    simp only [twoLabels, withCb_cb, markTargetHere_cb, allocTarget_cb]
  · rw [hx, hkeep _ hlo (by omega), hoffs, ← hcb, set_get_ne (by omega),
      set_get_self (by simp only [Array.size_push]; omega)]
  · rw [hy, hkeep _ (by omega) (by omega), hoffs, ← hcb,
      set_get_self (by simp only [array_set_bang_size, Array.size_push]; omega)]

/-! ## The probes in the image -/

theorem emitAlu32rr_bytes' (b : CodeBuf) (op : X64AluOp) (dst src : X64Reg) :
    (emitAlu32rr b op dst src).bytes =
      CodeBuf.pushBytes b.bytes ((alu32rr op dst src).map byteToU8) := emitAlu32rr_bytes b op dst src

def sgA (b : CodeBuf) : CodeBuf :=
  emitAlu32ri32 (emitShift64imm (emitMov64rr (emitPush64 b rcx) rcx rdx) .shr rcx 32) .cmp rcx 4
def sgB (d c : Int32) (b : CodeBuf) : CodeBuf :=
  let b := emitMov32rr b rax rdx
  let b := emitShift32imm b .shl rcx 4
  let b := if c == 1 then b else emitAlu64ri32 b .add rax c
  let b := emitAdd64rm b rcx rsp (frameOffEntryRsp + 16)
  emitCmp64rm b rax rcx (d + 8)
def sgD (d : Int32) (b : CodeBuf) : CodeBuf := emitRet (emitPop64 (emitAdd64rm b rdx rcx d) rcx)

theorem sgA_bytes (b : CodeBuf) : (sgA b).bytes = CodeBuf.pushBytes b.bytes
    ((Trjitt.Emit.X64Encoder.push64 rcx ++ (mov64rr rcx rdx ++
      (shift64imm .shr rcx 32 ++ alu32ri32 .cmp rcx 4))).map byteToU8) := by
  unfold sgA
  rw [emitAlu32ri32_bytes, emitShift64imm_bytes, emitMov64rr_bytes, emitPush64_bytes]
  simp only [CodeBuf.pushBytes_append, List.map_append]

theorem sgB_bytes (d c : Int32) (b : CodeBuf) : (sgB d c b).bytes = CodeBuf.pushBytes b.bytes
    ((mov32rr rax rdx ++ (shift32imm .shl rcx 4 ++ ((if c == 1 then [] else alu64ri32 .add rax c) ++
      (add64rm rcx rsp (frameOffEntryRsp + 16) ++ cmp64rm rax rcx (d + 8))))).map byteToU8) := by
  unfold sgB
  by_cases h1 : (c == 1) = true
  · simp only [h1, ↓reduceIte, List.nil_append]
    rw [emitCmp64rm_bytes, emitAdd64rm_bytes, emitShift32imm_bytes, emitMov32rr_bytes]
    simp only [CodeBuf.pushBytes_append, List.map_append]
  · simp only [Bool.eq_false_iff.mpr h1, Bool.false_eq_true, ↓reduceIte]
    rw [emitCmp64rm_bytes, emitAdd64rm_bytes, emitAlu64ri32_bytes, emitShift32imm_bytes,
      emitMov32rr_bytes]
    simp only [CodeBuf.pushBytes_append, List.map_append]

theorem sgD_bytes (d : Int32) (b : CodeBuf) : (sgD d b).bytes = CodeBuf.pushBytes b.bytes
    ((add64rm rdx rcx d ++ (Trjitt.Emit.X64Encoder.pop64 rcx ++ ret)).map byteToU8) := by
  unfold sgD
  rw [emitRet_bytes, emitPop64_bytes, emitAdd64rm_bytes]
  simp only [CodeBuf.pushBytes_append, List.map_append]

/-- The table a probe of mode `wr` reads. -/
def tblDisp (wr : Bool) : Int32 := if wr then frameOffWrWinTbl else frameOffRoWinTbl

theorem spanChunks_small (span : UInt32) (h : span < 0x80000000) :
    x64SpanSubChunks span = [Int32.ofUInt32 span] := by
  unfold x64SpanSubChunks; rw [ite_eq_left h]

theorem ofUInt32_beq_one (span : UInt32) : (Int32.ofUInt32 span == 1) = (span == 1) := by
  cases h : span == 1
  · have hne : span ≠ 1 := by intro heq; subst heq; cases h
    apply beq_eq_false_iff_ne.mpr
    intro heq
    apply hne
    have := congrArg Int32.toBitVec heq
    exact UInt32.eq_of_toBitVec_eq this
  · have heq : span = 1 := eq_of_beq h
    subst heq; rfl

theorem singletonHit_eq (wr : Bool) (span miss : UInt32) (h : span < 0x80000000) (b : CodeBuf) :
    singletonHit wr span miss b =
      sgD (tblDisp wr) (emitJccRelaxFixup (sgB (tblDisp wr) (Int32.ofUInt32 span)
        (emitJccRelaxFixup (sgA b) .a miss)) (if Int32.ofUInt32 span == 1 then .ae else .a) miss) := by
  unfold singletonHit emitProbeHit sgB sgA sgD tblDisp
  rw [ofUInt32_beq_one]
  by_cases h1 : (span == 1) = true
  · simp only [h1, ↓reduceIte, emitX64AddSpanChunks]
  · simp only [Bool.eq_false_iff.mpr h1, Bool.false_eq_true, ↓reduceIte, spanChunks_small span h,
      emitX64AddSpanChunks]

theorem jccFixup_size (b : CodeBuf) (cc : X64Cond) (id : UInt32) :
    (emitJccFixup b cc id).bytes.size = b.bytes.size + 6 := by
  unfold emitJccFixup; rw [rel32Fixup_size, emitU8_size, emitU8_size]

theorem jccRelax_size (b : CodeBuf) (cc : X64Cond) (id : UInt32) :
    (emitJccRelaxFixup b cc id).bytes.size = b.bytes.size + 6 := by
  unfold emitJccRelaxFixup; rw [rel32Fixup_size, emitU8_size, emitU8_size]

/-- **`emitSingleton`'s lookup is in the image** at the offset the helper table gives for it. -/
theorem runtime_singleton_loaded {base : Addr} (hi : ImgOk ir owner callback table base)
    (feat : Features) (i : Nat) (hlt : i < (rtSteps ir owner callback table).length)
    (wr : Bool) (span : UInt32) (hspan : span < 0x80000000)
    (hbody : (rtSteps ir owner callback table)[i].2 = fun st => emitSingleton st wr span rtT.epilogueCommon 0) :
    ∃ missOff, SingletonHitLoaded (runtime ir owner callback table).1 base feat (tblDisp wr)
      (Int32.ofUInt32 span) (stageOff ir owner callback table i) 6 6 missOff := by
  obtain ⟨miss, fault, hm, -, hcb, hT, -⟩ := twoLabels_stage hi.patch i hlt _ _ _
    (fun st hok => by rw [hbody]; exact emitSingleton_eq wr span st hok.targets)
  have h0 := stage_img (ir := ir) (owner := owner) (callback := callback) (table := table) hi.patch i
  have h9 := stage_img (ir := ir) (owner := owner) (callback := callback) (table := table) hi.patch
    (i + 1)
  rw [hcb] at h9
  unfold stageOff
  generalize (rtStage ir owner callback table i).cb = b at *
  have hsgB_app : ∀ {P : UInt32 → Prop} {b₀ x : CodeBuf} (d c : Int32) [Appends P b₀ x],
      Appends P b₀ (sgB d c x) := fun d c _ => by
    unfold sgB; by_cases h1 : (c == 1) = true <;> simp only [h1, ↓reduceIte] <;> infer_instance
  have hF : InImg ir owner callback table (singletonHit wr span miss b) := by
    refine h0.mid h9 ?_ ?_
    · rw [singletonHit_eq wr span miss hspan]; unfold sgA sgD; have := @hsgB_app; infer_instance
    · unfold singletonFault singletonMiss; infer_instance
  have hsz := hF.post.size_le
  rw [singletonHit_eq wr span miss hspan] at hF
  generalize hd : tblDisp wr = d at *
  generalize hc : Int32.ofUInt32 span = c at *
  have i1 : InImg ir owner callback table (sgA b) :=
    h0.mid hF (by unfold sgA; infer_instance) (by unfold sgD; have := @hsgB_app; infer_instance)
  have i2 : InImg ir owner callback table (emitJccRelaxFixup (sgA b) .a miss) :=
    i1.mid hF inferInstance (by unfold sgD; have := @hsgB_app; infer_instance)
  have i3 : InImg ir owner callback table (sgB d c (emitJccRelaxFixup (sgA b) .a miss)) :=
    i2.mid hF (hsgB_app d c) (by unfold sgD; infer_instance)
  have i4 := i3.mid hF (c := emitJccRelaxFixup (sgB d c (emitJccRelaxFixup (sgA b) .a miss))
    (if c == 1 then .ae else .a) miss) inferInstance (by unfold sgD; infer_instance)
  have s1 : (sgA b).bytes.size = b.bytes.size + 1 + 10 := by
    rw [sgA_bytes, CodeBuf.pushBytes_size, List.length_map]; rfl
  have s2 := jccRelax_size (sgA b) .a miss
  generalize hb2 : emitJccRelaxFixup (sgA b) .a miss = b2 at *
  have s3 : (sgB d c b2).bytes.size = b2.bytes.size + 5 +
      (if c == 1 then [] else alu64ri32 .add rax c).length +
      5 + (cmp64rm rax rcx (d + 8)).length := by
    rw [sgB_bytes, CodeBuf.pushBytes_size, List.length_map]
    simp only [List.length_append]
    rw [show (mov32rr rax rdx).length = 2 from rfl, show (shift32imm .shl rcx 4).length = 3 from rfl,
      show (add64rm rcx rsp (frameOffEntryRsp + 16)).length = 5 from rfl]
    omega
  have s4 := jccRelax_size (sgB d c b2) (if c == 1 then .ae else .a) miss
  have fx : ∀ {x y : CodeBuf}, Appends (fun _ => False) x y → y.fixups = x.fixups :=
    fun h => h.fixups_eq
  refine ⟨(singletonHit wr span miss b).bytes.size, ?_, ?_, ?_, ?_, ?_⟩
  · exact img_slice hi h0 i1 (fx (by unfold sgA; infer_instance)) (sgA_bytes b)
  · rw [← s1]; exact img_jcc hi feat (kind := fixupKindJccRelax) (by decide) i1 (by rw [← hb2] at i2; exact i2) hm hT hsz
  · rw [← s1, ← s2]
    exact img_slice hi i2 i3 (fx (hsgB_app d c)) (sgB_bytes d c b2)
  · rw [← s1, ← s2, ← s3]
    exact img_jcc hi feat (kind := fixupKindJccRelax) (by decide) i3 i4 hm hT hsz
  · rw [← s1, ← s2, ← s3, ← s4]
    exact img_slice hi i4 hF (fx (by unfold sgD; infer_instance)) (sgD_bytes d _)

/-- Stage index of the single-access probe for a mode and width. -/
def singletonStage (wr : Bool) (w : MemWidth) : Nat :=
  (if wr then 18 else 14) + match w with | .b1 => 0 | .b2 => 1 | .b4 => 2 | .b8 => 3

theorem singletonStage_step (wr : Bool) (w : MemWidth) :
    ∃ h : singletonStage wr w < (rtSteps ir owner callback table).length,
      (rtSteps ir owner callback table)[singletonStage wr w] =
        (probeId 0 wr w, fun st => emitSingleton st wr w.bytes.toUInt32 rtT.epilogueCommon 0) := by
  cases wr <;> cases w <;> exact ⟨by rw [rtSteps_length]; decide, rfl⟩

/-- **Every single-access probe of the linked runtime honours `ProbeContract`**, at the address
    the helper table gives for its id: the hypothesis `memory_load_simulates` and
    `probeCall_establishes_runInv` take. -/
theorem runtime_singleton_contract (prof : Profile) (cfg : AgaveConfig) (ver : Version)
    (arena : NativeArena) (hdisj : NativeArenaDisjoint arena)
    (hi : ImgOk ir owner callback table arena.codeSpan.base)
    (hlen : (runtime ir owner callback table).1.size ≤ arena.codeSpan.len)
    (hg : cfg.enableStackFrameGaps = false) (wr : Bool) (w : MemWidth) :
    ProbeContract prof arena (runtime ir owner callback table).1
      (Addr.add arena.codeSpan.base
        ((runtime ir owner callback table).2[(probeId 0 wr w).toNat]!).toNat) wr
      (fun spanArg lw => spanArg = none ∧ lw.span = w.bytes.toNat)
      (ProbeExtra ver cfg arena prof.feat) := by
  obtain ⟨hlt, hstep⟩ := singletonStage_step (ir := ir) (owner := owner) (callback := callback)
    (table := table) wr w
  have hoff := runtime_helper_offset hi _ hlt
  rw [hstep] at hoff
  rw [hoff]
  obtain ⟨missOff, hL⟩ := runtime_singleton_loaded hi prof.feat _ hlt wr w.bytes.toUInt32
    (by cases w <;> decide) (by rw [hstep])
  have hw : w.bytes.toUInt32.toNat = w.bytes.toNat := by cases w <;> rfl
  have h := singleton_hit_contract prof ver cfg arena _ wr w.bytes.toUInt32 (tblDisp wr)
    (Int32.ofUInt32 w.bytes.toUInt32) _ 6 6 missOff hdisj hlen hg (by cases w <;> decide)
    (by cases wr <;> decide) (by cases wr <;> decide) (by cases w <;> decide) hL
  rw [hw] at h
  exact h

/-- `twoLabels_stage` for a stage that binds its second label first. -/
theorem twoLabelsSwap_stage (hp : PatchingHelpersAppend) (i : Nat)
    (hlt : i < (rtSteps ir owner callback table).length)
    (f g h : UInt32 → UInt32 → CodeBuf → CodeBuf)
    (hbody : ∀ st, RtOk st → (rtSteps ir owner callback table)[i].2 st = twoLabelsSwap f g h st) :
    ∃ x y : UInt32,
      x.toNat < (runtimeState ir owner callback table).targetOffs.size ∧
      y.toNat < (runtimeState ir owner callback table).targetOffs.size ∧
      (rtStage ir owner callback table (i + 1)).cb =
        h x y (g x y (f x y (rtStage ir owner callback table i).cb)) ∧
      (runtimeState ir owner callback table).targetOffs[y.toNat]! =
        (f x y (rtStage ir owner callback table i).cb).bytes.size.toUInt32 ∧
      (runtimeState ir owner callback table).targetOffs[x.toNat]! =
        (g x y (f x y (rtStage ir owner callback table i).cb)).bytes.size.toUInt32 := by
  have hok := rtStage_ok ir owner callback table hp i
  generalize hst : (rtStage ir owner callback table i).markTargetHere
    (rtSteps ir owner callback table)[i].1 = st at *
  have hm : RtOk st := by
    subst hst
    refine ⟨by rw [markTargetHere_targets, hok.targets], ?_, ?_⟩ <;>
      rw [mark_offs hok.targets, array_set_bang_size]
    · exact hok.lo
    · exact hok.hi
  have hcb : st.cb = (rtStage ir owner callback table i).cb := by
    subst hst; exact markTargetHere_cb _ _
  have hsucc : rtStage ir owner callback table (i + 1) = twoLabelsSwap f g h st := by
    rw [rtStage_succ i hlt, ← hbody st hm]; unfold runStage; rw [hst]
  have hoffs := twoLabelsSwap_offs f g h hm
  dsimp only at hoffs
  have hx := alloc_id hm
  obtain ⟨hy, -⟩ := hm.alloc2
  have hkeep := (runtime_stage_offsets_of ir owner callback table hp i hlt).2.2
  rw [runtime_helpers, hsucc] at hkeep
  have hfin : (runtimeState ir owner callback table).targetOffs.size ≥
      (twoLabelsSwap f g h st).targetOffs.size := by
    rw [← hsucc, runtimeState_eq_fold]
    exact stage_size_le hp (i + 1)
  have hsz : (twoLabelsSwap f g h st).targetOffs.size = st.targetOffs.size + 2 := by
    rw [hoffs]; simp only [array_set_bang_size, Array.size_push]
  have hlo := hm.lo
  refine ⟨st.allocTarget.2, st.allocTarget.1.allocTarget.2, by omega, by omega, ?_, ?_, ?_⟩
  · rw [hsucc, ← hcb]
    simp only [twoLabelsSwap, withCb_cb, markTargetHere_cb, allocTarget_cb]
  · rw [hy, hkeep _ (by omega) (by omega), hoffs, ← hcb, set_get_ne (by omega),
      set_get_self (by simp only [Array.size_push]; omega)]
  · rw [hx, hkeep _ hlo (by omega), hoffs, ← hcb,
      set_get_self (by simp only [array_set_bang_size, Array.size_push]; omega)]

def rgA (b : CodeBuf) : CodeBuf := emitAlu32rr (emitPush64 b rcx) .add rax rdx
def rgB (b : CodeBuf) : CodeBuf :=
  emitAlu32ri32 (emitShift64imm (emitMov64rr b rcx rdx) .shr rcx 32) .cmp rcx 4
def rgC (d : Int32) (b : CodeBuf) : CodeBuf :=
  emitCmp64rm (emitAdd64rm (emitShift32imm b .shl rcx 4) rcx rsp (frameOffEntryRsp + 16)) rax rcx
    (d + 8)
def rgM1 (b : CodeBuf) : CodeBuf := emitCmp64rm b rax rcx (frameOffRoWinTbl + 8)
def rgM2 (b : CodeBuf) : CodeBuf :=
  emitCmp64rm (emitMov64rm b rax rcx frameOffRoWinTbl) rax rcx frameOffWrWinTbl
def rgMid (both : Bool) (miss : UInt32) (b : CodeBuf) : CodeBuf :=
  if both then emitJccFixup (rgM2 (emitJccFixup (rgM1 b) .a miss)) .ne miss else b

instance appends_rgMid {b₀ : CodeBuf} (both : Bool) (miss : UInt32) (b : CodeBuf)
    [Appends AnyId b₀ b] : Appends AnyId b₀ (rgMid both miss b) := by
  unfold rgMid rgM1 rgM2; cases both <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> infer_instance

theorem rgA_bytes (b : CodeBuf) : (rgA b).bytes = CodeBuf.pushBytes b.bytes
    ((Trjitt.Emit.X64Encoder.push64 rcx ++ alu32rr .add rax rdx).map byteToU8) := by
  unfold rgA; rw [emitAlu32rr_bytes', emitPush64_bytes]
  simp only [CodeBuf.pushBytes_append, List.map_append]

theorem rgB_bytes (b : CodeBuf) : (rgB b).bytes = CodeBuf.pushBytes b.bytes
    ((mov64rr rcx rdx ++ (shift64imm .shr rcx 32 ++ alu32ri32 .cmp rcx 4)).map byteToU8) := by
  unfold rgB; rw [emitAlu32ri32_bytes, emitShift64imm_bytes, emitMov64rr_bytes]
  simp only [CodeBuf.pushBytes_append, List.map_append]

theorem rgC_bytes (d : Int32) (b : CodeBuf) : (rgC d b).bytes = CodeBuf.pushBytes b.bytes
    ((shift32imm .shl rcx 4 ++ (add64rm rcx rsp (frameOffEntryRsp + 16) ++
      cmp64rm rax rcx (d + 8))).map byteToU8) := by
  unfold rgC; rw [emitCmp64rm_bytes, emitAdd64rm_bytes, emitShift32imm_bytes]
  simp only [CodeBuf.pushBytes_append, List.map_append]

theorem rgM2_bytes (b : CodeBuf) : (rgM2 b).bytes = CodeBuf.pushBytes b.bytes
    ((mov64rm rax rcx frameOffRoWinTbl ++ cmp64rm rax rcx frameOffWrWinTbl).map byteToU8) := by
  unfold rgM2; rw [emitCmp64rm_bytes, emitMov64rm_bytes]
  simp only [CodeBuf.pushBytes_append, List.map_append]

/-- Access mode of the run probe with id `runProbe 0 access`: whether it checks the write table,
    and whether it checks the read table too. -/
theorem runProbeHit_eq (access : UInt8) (wr both : Bool)
    (h : (access, wr, both) = (1, false, false) ∨ (access, wr, both) = (2, true, false) ∨
      (access, wr, both) = (3, true, true)) (miss ext : UInt32) (b : CodeBuf) :
    runProbeHit access miss ext b =
      sgD (tblDisp wr) (rgMid both miss (emitJccFixup (rgC (tblDisp wr)
        (emitJccFixup (rgB (emitJccFixup (rgA b) .b ext)) .a ext)) .a ext)) := by
  rcases h with h | h | h <;> cases h <;> rfl

/-- **`emitRunProbe`'s lookup is in the image** at the offset the helper table gives for it. -/
theorem runtime_run_loaded {base : Addr} (hi : ImgOk ir owner callback table base)
    (feat : Features) (i : Nat) (hlt : i < (rtSteps ir owner callback table).length)
    (access : UInt8) (wr both : Bool)
    (hacc : (access, wr, both) = (1, false, false) ∨ (access, wr, both) = (2, true, false) ∨
      (access, wr, both) = (3, true, true))
    (hbody : (rtSteps ir owner callback table)[i].2 = fun st => emitRunProbe st access) :
    ∃ missOff extOff offF, RunHitLoaded (runtime ir owner callback table).1 base feat (tblDisp wr)
      both (stageOff ir owner callback table i) 6 6 6 6 6 missOff extOff offF := by
  obtain ⟨miss, ext, hm, he, hcb, hTe, hTm⟩ := twoLabelsSwap_stage hi.patch i hlt _ _ _
    (fun st hok => by rw [hbody]; exact emitRunProbe_eq access st hok.targets)
  have h0 := stage_img (ir := ir) (owner := owner) (callback := callback) (table := table) hi.patch i
  have h9 := stage_img (ir := ir) (owner := owner) (callback := callback) (table := table) hi.patch
    (i + 1)
  rw [hcb] at h9
  unfold stageOff
  generalize (rtStage ir owner callback table i).cb = b at *
  have aHit : Appends AnyId b (runProbeHit access miss ext b) := by
    rw [runProbeHit_eq access wr both hacc]; unfold rgA rgB rgC sgD; infer_instance
  have aExt : Appends AnyId (runProbeHit access miss ext b)
      (runProbeExternal access miss (runProbeHit access miss ext b)) := by
    unfold runProbeExternal; infer_instance
  have aMiss : Appends AnyId (runProbeExternal access miss (runProbeHit access miss ext b))
      (runProbeMiss (runProbeExternal access miss (runProbeHit access miss ext b))) := by
    unfold runProbeMiss; infer_instance
  have hG := (h0.mid h9 (aHit.trans aExt) aMiss).post.size_le
  have hF : InImg ir owner callback table (runProbeHit access miss ext b) :=
    h0.mid h9 aHit (aExt.trans aMiss)
  have hsz := hF.post.size_le
  generalize (runProbeExternal access miss (runProbeHit access miss ext b)).bytes.size = mo at *
  generalize (runProbeHit access miss ext b).bytes.size = eo at *
  rw [runProbeHit_eq access wr both hacc] at hF
  generalize tblDisp wr = d at *
  have i1 : InImg ir owner callback table (rgA b) :=
    h0.mid hF (by unfold rgA; infer_instance) (by unfold rgB rgC sgD; infer_instance)
  have i2 := i1.mid hF (c := emitJccFixup (rgA b) .b ext) inferInstance
    (by unfold rgB rgC sgD; infer_instance)
  have s1 : (rgA b).bytes.size = b.bytes.size + 1 + 2 := by
    rw [rgA_bytes, CodeBuf.pushBytes_size, List.length_map]; rfl
  have s2 := jccFixup_size (rgA b) .b ext
  have j1 := img_jcc hi feat (kind := fixupKindRel32) (by decide) i1 i2 he hTe hsz
  generalize emitJccFixup (rgA b) .b ext = b2 at *
  have i3 := i2.mid hF (c := rgB b2) (by unfold rgB; infer_instance)
    (by unfold rgC sgD; infer_instance)
  have i4 := i3.mid hF (c := emitJccFixup (rgB b2) .a ext) inferInstance
    (by unfold rgC sgD; infer_instance)
  have s3 : (rgB b2).bytes.size = b2.bytes.size + 10 := by
    rw [rgB_bytes, CodeBuf.pushBytes_size, List.length_map]; rfl
  have s4 := jccFixup_size (rgB b2) .a ext
  have j2 := img_jcc hi feat (kind := fixupKindRel32) (by decide) i3 i4 he hTe hsz
  generalize emitJccFixup (rgB b2) .a ext = b4 at *
  have i5 := i4.mid hF (c := rgC d b4) (by unfold rgC; infer_instance) (by unfold sgD; infer_instance)
  have i6 := i5.mid hF (c := emitJccFixup (rgC d b4) .a ext) inferInstance
    (by unfold sgD; infer_instance)
  have s5 : (rgC d b4).bytes.size = b4.bytes.size + 8 + (cmp64rm rax rcx (d + 8)).length := by
    rw [rgC_bytes, CodeBuf.pushBytes_size, List.length_map]
    simp only [List.length_append]
    rw [show (shift32imm .shl rcx 4).length = 3 from rfl,
      show (add64rm rcx rsp (frameOffEntryRsp + 16)).length = 5 from rfl]
    omega
  have s6 := jccFixup_size (rgC d b4) .a ext
  have j3 := img_jcc hi feat (kind := fixupKindRel32) (by decide) i5 i6 he hTe hsz
  generalize emitJccFixup (rgC d b4) .a ext = b6 at *
  have i7 := i6.mid hF (c := rgMid both miss b6) inferInstance (by unfold sgD; infer_instance)
  have fx : ∀ {x y : CodeBuf}, Appends (fun _ => False) x y → y.fixups = x.fixups :=
    fun h => h.fixups_eq
  -- the read-table check
  have hmid : (both = true →
      CodeBuf.SliceAt (runtime ir owner callback table).1 b6.bytes.size
        ((cmp64rm rax rcx (frameOffRoWinTbl + 8)).map byteToU8) ∧
      X64JccResolved (runtime ir owner callback table).1 base feat (b6.bytes.size + 4) 6 mo .a ∧
      CodeBuf.SliceAt (runtime ir owner callback table).1 (b6.bytes.size + 4 + 6)
        ((mov64rm rax rcx frameOffRoWinTbl ++ cmp64rm rax rcx frameOffWrWinTbl).map byteToU8) ∧
      X64JccResolved (runtime ir owner callback table).1 base feat (b6.bytes.size + 4 + 6 + 11) 6 mo
        .ne) ∧
      (rgMid both miss b6).bytes.size = b6.bytes.size + (if both then 4 + 6 + 11 + 6 else 0) := by
    cases both with
    | false => exact ⟨fun h => (by cases h), rfl⟩
    | true =>
      have hdef : rgMid true miss b6 = emitJccFixup (rgM2 (emitJccFixup (rgM1 b6) .a miss)) .ne miss :=
        rfl
      rw [hdef] at i7 ⊢
      have k1 := i6.mid i7 (c := rgM1 b6) (by unfold rgM1; infer_instance)
        (by unfold rgM2; infer_instance)
      have k2 := k1.mid i7 (c := emitJccFixup (rgM1 b6) .a miss) inferInstance
        (by unfold rgM2; infer_instance)
      have t1 : (rgM1 b6).bytes.size = b6.bytes.size + 4 := by
        unfold rgM1; rw [emitCmp64rm_bytes, CodeBuf.pushBytes_size, List.length_map]; rfl
      have t2 := jccFixup_size (rgM1 b6) .a miss
      have l1 := img_jcc hi feat (kind := fixupKindRel32) (by decide) k1 k2 hm hTm hG
      have a1 := img_slice hi i6 k1 (fx (by unfold rgM1; infer_instance)) (emitCmp64rm_bytes b6 _ _ _)
      generalize emitJccFixup (rgM1 b6) .a miss = c2 at *
      have k3 := k2.mid i7 (c := rgM2 c2) (by unfold rgM2; infer_instance) inferInstance
      have t3 : (rgM2 c2).bytes.size = c2.bytes.size + 11 := by
        rw [rgM2_bytes, CodeBuf.pushBytes_size, List.length_map]; rfl
      have t4 := jccFixup_size (rgM2 c2) .ne miss
      have l2 := img_jcc hi feat (kind := fixupKindRel32) (by decide) k3 i7 hm hTm hG
      refine ⟨fun _ => ⟨a1, by rw [← t1]; exact l1, ?_, ?_⟩, by rw [t4, t3, t2, t1]; rfl⟩
      · rw [← t1, ← t2]
        exact img_slice hi k2 k3 (fx (by unfold rgM2; infer_instance)) (rgM2_bytes c2)
      · rw [← t1, ← t2, ← t3]; exact l2
  refine ⟨mo, eo, (rgMid both miss b6).bytes.size, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact img_slice hi h0 i1 (fx (by unfold rgA; infer_instance)) (rgA_bytes b)
  · rw [← s1]; exact j1
  · rw [← s1, ← s2]; exact img_slice hi i2 i3 (fx (by unfold rgB; infer_instance)) (rgB_bytes b2)
  · rw [← s1, ← s2, ← s3]; exact j2
  · rw [← s1, ← s2, ← s3, ← s4]
    exact img_slice hi i4 i5 (fx (by unfold rgC; infer_instance)) (rgC_bytes d b4)
  · rw [← s1, ← s2, ← s3, ← s4, ← s5]; exact j3
  · rw [← s1, ← s2, ← s3, ← s4, ← s5, ← s6]; exact hmid.1
  · rw [hmid.2, s6, s5, s4, s3, s2, s1]
  · exact img_slice hi i7 hF (fx (by unfold sgD; infer_instance)) (sgD_bytes d _)

/-- **Every run probe of the linked runtime honours `ProbeContract`**, for the three access modes
    `scanRun` can produce: reads (1), writes (2) and mixed runs (3). -/
theorem runtime_run_contract (prof : Profile) (cfg : AgaveConfig) (ver : Version)
    (arena : NativeArena) (hdisj : NativeArenaDisjoint arena)
    (hi : ImgOk ir owner callback table arena.codeSpan.base)
    (hlen : (runtime ir owner callback table).1.size ≤ arena.codeSpan.len)
    (hg : cfg.enableStackFrameGaps = false) (access : UInt8) (wr both : Bool)
    (hacc : (access, wr, both) = (1, false, false) ∨ (access, wr, both) = (2, true, false) ∨
      (access, wr, both) = (3, true, true)) :
    ProbeContract prof arena (runtime ir owner callback table).1
      (Addr.add arena.codeSpan.base
        ((runtime ir owner callback table).2[(runProbe 0 access).toNat]!).toNat) wr
      (fun spanArg lw => ∃ sp, spanArg = some sp ∧ lw.span = sp.toNat ∧ 0 < lw.span)
      (ProbeExtra ver cfg arena prof.feat) := by
  have hstep : ∃ i, ∃ h : i < (rtSteps ir owner callback table).length,
      (rtSteps ir owner callback table)[i] = (runProbe 0 access, fun st => emitRunProbe st access) := by
    rcases hacc with h | h | h <;> cases h
    · exact ⟨24, by rw [rtSteps_length]; decide, rfl⟩
    · exact ⟨25, by rw [rtSteps_length]; decide, rfl⟩
    · exact ⟨26, by rw [rtSteps_length]; decide, rfl⟩
  obtain ⟨i, hlt, hstep⟩ := hstep
  have hoff := runtime_helper_offset hi _ hlt
  rw [hstep] at hoff
  rw [hoff]
  obtain ⟨missOff, extOff, offF, hL⟩ := runtime_run_loaded hi prof.feat _ hlt access wr both hacc
    (by rw [hstep])
  exact run_hit_contract prof ver cfg arena _ wr both
    (by rcases hacc with h | h | h <;> cases h <;> simp) (tblDisp wr) _ 6 6 6 6 6 missOff extOff offF
    hdisj hlen hg (by cases wr <;> decide) (by cases wr <;> decide) hL

/-! ## The dispatchers, the meter helper and the exits in the image -/

/-- `img_slice` as the placement predicate the helper theorems use. -/
theorem img_emitted {base : Addr} (hi : ImgOk ir owner callback table base) {b b' : CodeBuf}
    {bs : List UInt8} (hb : InImg ir owner callback table b) (hb' : InImg ir owner callback table b')
    (hfix : b'.fixups = b.fixups) (hbytes : b'.bytes = CodeBuf.pushBytes b.bytes bs) :
    EmittedAt b b' (runtime ir owner callback table).1 b.bytes.size :=
  EmittedAt.of_sliceAt_eq hbytes (img_slice hi hb hb' hfix hbytes)

/-- A `jmp` to a helper of the runtime lands on that helper's stage. -/
theorem img_jmp {base : Addr} (hi : ImgOk ir owner callback table base) (feat : Features)
    {b : CodeBuf} (j : Nat) (hj : j < (rtSteps ir owner callback table).length)
    (hb : InImg ir owner callback table b)
    (hb' : InImg ir owner callback table
      (emitJmpFixup b (rtSteps ir owner callback table)[j].1)) :
    X64JmpResolved (runtime ir owner callback table).1 base feat b.bytes.size
      (Addr.add base (stageOff ir owner callback table j)) := by
  have hoff := runtime_helper_offset hi j hj
  rw [runtime_helpers] at hoff
  have hsm := hi.small
  have hsj : stageOff ir owner callback table j ≤
      (runtimeState ir owner callback table).cb.bytes.size := (stage_img hi.patch j).post.size_le
  have hsz : b.bytes.size + 5 ≤ (runtimeState ir owner callback table).cb.bytes.size := by
    have h := hb'.post.size_le
    unfold emitJmpFixup at h
    rwa [rel32Fixup_size, emitU8_size] at h
  have hid := (rtSteps_ok ir owner callback table hi.patch _ (List.getElem_mem hj)).1
  have hsize := stage_size_le (ir := ir) (owner := owner) (callback := callback) (table := table)
    hi.patch 0
  rw [← runtimeState_eq_fold] at hsize
  have h0 : (rtStage ir owner callback table 0).targetOffs.size = 32 := rtEntry_offs_size ir
  have h := runtime_jmp_resolved ir owner callback table (b := b) (hb.wf hi)
    ((InImg.final (hb.pre.trans hb.post)).wf hi) (hb'.post.extends (by omega)) (by omega) (by omega)
    (by rw [hoff]; omega) base feat (by rw [hoff]; exact addr_canonical hi.mapped hsj _)
  rwa [hoff] at h

/-- A conditional branch to a helper of the runtime. -/
theorem img_jcc_stage {base : Addr} (hi : ImgOk ir owner callback table base) (feat : Features)
    {b : CodeBuf} {cc : X64Cond} (j : Nat) (hj : j < (rtSteps ir owner callback table).length)
    (hb : InImg ir owner callback table b)
    (hb' : InImg ir owner callback table
      (emitJccFixup b cc (rtSteps ir owner callback table)[j].1)) :
    X64JccResolved (runtime ir owner callback table).1 base feat b.bytes.size 6
      (stageOff ir owner callback table j) cc := by
  have hid := (rtSteps_ok ir owner callback table hi.patch _ (List.getElem_mem hj)).1
  have hsize := stage_size_le (ir := ir) (owner := owner) (callback := callback) (table := table)
    hi.patch 0
  rw [← runtimeState_eq_fold] at hsize
  have h0 : (rtStage ir owner callback table 0).targetOffs.size = 32 := rtEntry_offs_size ir
  have hT := (runtime_stage_offsets_of ir owner callback table hi.patch j hj).1
  rw [runtime_helpers] at hT
  exact img_jcc hi feat (kind := fixupKindRel32) (by decide) hb hb' (by omega) hT
    (stage_img hi.patch j).post.size_le

/-- `mov r, imm; jmp helper` in the image. -/
theorem img_movJmp {base : Addr} (hi : ImgOk ir owner callback table base) (feat : Features)
    {b : CodeBuf} {r : X64Reg} {imm : UInt32} (j : Nat)
    (hj : j < (rtSteps ir owner callback table).length) (hb : InImg ir owner callback table b)
    (hb' : InImg ir owner callback table
      (emitJmpFixup (emitMov32ri b r imm) (rtSteps ir owner callback table)[j].1)) :
    MovJmpLoaded (runtime ir owner callback table).1 base feat b r imm b.bytes.size
      (Addr.add base (stageOff ir owner callback table j)) := by
  have i1 := hb.mid hb' (c := emitMov32ri b r imm) inferInstance inferInstance
  have hle := (inferInstance : Appends AnyId b (emitMov32ri b r imm)).size_le
  refine ⟨img_emitted hi hb i1 ((inferInstance : Appends (fun _ => False) b
    (emitMov32ri b r imm)).fixups_eq) (emitMov32ri_bytes b r imm), ?_⟩
  rw [Nat.add_sub_cancel' hle]
  exact img_jmp hi feat j hj i1 hb'

/-- **The slow or fast dispatcher's miss path and failure tail are in the image.** `b` is the
    checkpoint in front of the miss path; its offset is the `missOff` of the resolver theorems. -/
theorem img_resolverMiss {base : Addr} (hi : ImgOk ir owner callback table base) (feat : Features)
    (slow : Bool) (failed : UInt32) {b : CodeBuf} (hb : InImg ir owner callback table b)
    (h9 : InImg ir owner callback table
      (resolverFailedEmit rtT.epilogueCommon (resolverMissEmit owner callback slow failed b)))
    (hid : failed.toNat < (runtimeState ir owner callback table).targetOffs.size)
    (hT : (runtimeState ir owner callback table).targetOffs[failed.toNat]! =
      (resolverMissEmit owner callback slow failed b).bytes.size.toUInt32) :
    ResolverMissLoaded (runtime ir owner callback table).1 base feat b owner callback slow failed
      b.bytes.size 6 (resolverMissEmit owner callback slow failed b).bytes.size ∧
    ResolverFailedLoaded (runtime ir owner callback table).1 base feat
      (resolverMissEmit owner callback slow failed b)
      (resolverMissEmit owner callback slow failed b).bytes.size
      (Addr.add base (stageOff ir owner callback table 9)) := by
  have fx : ∀ {x y : CodeBuf}, Appends (fun _ => False) x y → y.fixups = x.fixups :=
    fun h => h.fixups_eq
  have aP : ∀ P : UInt32 → Prop, Appends P b (missPushed b) := fun P => by
    unfold missPushed missRegs; simp only [List.foldl]; infer_instance
  have aC : ∀ P : UInt32 → Prop, Appends P (missPushed b) (missCall owner callback slow b) := fun P => by
    unfold missCall; infer_instance
  have aO : ∀ P : UInt32 → Prop,
      Appends P (missCall owner callback slow b) (missPopped owner callback slow b) := fun P => by
    unfold missPopped missRegs
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, List.foldl]
    infer_instance
  have aT : ∀ P : UInt32 → Prop,
      Appends P (missPopped owner callback slow b) (resolverMissRun owner callback slow b) := fun P => by
    unfold resolverMissRun; infer_instance
  have aJ : Appends AnyId (resolverMissRun owner callback slow b)
      (emitJccFixup (resolverMissRun owner callback slow b) .e failed) := inferInstance
  have aE : ∀ P : UInt32 → Prop, Appends P (emitJccFixup (resolverMissRun owner callback slow b) .e failed)
      (resolverMissEmit owner callback slow failed b) := fun P => by
    rw [resolverMissEmit_eq]; infer_instance
  have aF : Appends AnyId (resolverMissEmit owner callback slow failed b)
      (resolverFailedEmit rtT.epilogueCommon (resolverMissEmit owner callback slow failed b)) := by
    unfold resolverFailedEmit; infer_instance
  have i5 := hb.mid h9 ((((((aP _).trans (aC _)).trans (aO _)).trans (aT _)).trans aJ).trans (aE _)) aF
  have i4 := hb.mid i5 (((((aP _).trans (aC _)).trans (aO _)).trans (aT _)).trans aJ) (aE _)
  have i3 := hb.mid i4 ((((aP _).trans (aC _)).trans (aO _)).trans (aT _)) aJ
  have i2 := hb.mid i3 (((aP _).trans (aC _)).trans (aO _)) (aT _)
  have i1 := hb.mid i2 ((aP _).trans (aC _)) (aO _)
  have i0 := hb.mid i1 (aP _) (aC _)
  have s0 := missPushed_size b
  have s1 := missCall_size owner callback slow b
  have s2 := missPopped_size owner callback slow b
  have s3 : (resolverMissRun owner callback slow b).bytes.size = b.bytes.size + 56 := by
    unfold resolverMissRun
    rw [emitTest64rr_bytes, CodeBuf.pushBytes_size, s2]; rfl
  have s4 := jccFixup_size (resolverMissRun owner callback slow b) .e failed
  constructor
  · have hpushes : ∃ bs, (missPushed b).bytes = CodeBuf.pushBytes b.bytes bs := by
      unfold missPushed missRegs
      simp only [List.foldl, emitPush64_bytes, ← CodeBuf.pushBytes_append]
      exact ⟨_, rfl⟩
    have hpops : ∃ bs, (missPopped owner callback slow b).bytes =
        CodeBuf.pushBytes (missCall owner callback slow b).bytes bs := by
      unfold missPopped missRegs
      simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, List.foldl,
        emitPop64_bytes, ← CodeBuf.pushBytes_append]
      exact ⟨_, rfl⟩
    obtain ⟨_, hpu⟩ := hpushes
    obtain ⟨_, hpo⟩ := hpops
    exact {
      pushes := img_emitted hi hb i0 (fx (aP _)) hpu
      args := by
        have h := img_emitted hi i0 i1 (fx (aC _)) (missCall_bytes owner callback slow b)
        rwa [s0] at h
      pops := by have h := img_emitted hi i1 i2 (fx (aO _)) hpo; rwa [s1] at h
      test := by
        have h := img_emitted hi i2 i3 (fx (aT _)) (emitTest64rr_bytes _ rax rax)
        rwa [s2] at h
      jcc := by
        have h := img_jcc hi feat (kind := fixupKindRel32) (by decide) i3 i4 hid hT i5.post.size_le
        rwa [s3] at h
      jmp := by
        have h := img_emitted hi i4 i5 (fx (aE _))
          (by rw [resolverMissEmit_eq]; exact emitJmpReg_bytes _ rax)
        rwa [s4, s3] at h }
  · generalize resolverMissEmit owner callback slow failed b = bf at *
    have j1 := i5.mid h9 (c := emitMov32rr bf rcx rdx) inferInstance
      (by unfold resolverFailedEmit; infer_instance)
    have hs : (emitMov32rr bf rcx rdx).bytes.size = bf.bytes.size + 2 := by
      rw [emitMov32rr_bytes, CodeBuf.pushBytes_size, List.length_map]; rfl
    refine ⟨img_emitted hi i5 j1 (fx inferInstance) (emitMov32rr_bytes bf rcx rdx), ?_⟩
    have h := img_movJmp hi feat (r := rax) (imm := 0xffffffff) 9 (by rw [rtSteps_length]; decide) j1 h9
    rwa [hs] at h

/-- **The fast dispatcher is in the image**: lookup, miss path and failure tail, where
    `lazy_dispatch_sound` and the resolver theorems expect them, at the offset the helper table
    gives for `pcTable`. -/
theorem runtime_dispatch_loaded {base : Addr} (hi : ImgOk ir owner callback table base)
    (feat : Features) :
    ∃ (b bm bf : CodeBuf) (miss failed : UInt32),
      ResolverFastLoaded (runtime ir owner callback table).1 base feat b table miss
        (stageOff ir owner callback table 0) 6 6 bm.bytes.size ∧
      ResolverMissLoaded (runtime ir owner callback table).1 base feat bm owner callback false failed
        bm.bytes.size 6 bf.bytes.size ∧
      ResolverFailedLoaded (runtime ir owner callback table).1 base feat bf bf.bytes.size
        (Addr.add base (stageOff ir owner callback table 9)) := by
  obtain ⟨miss, failed, hm, hf, hcb, hTm, hTf⟩ := twoLabels_stage (ir := ir)
    (owner := owner) (callback := callback) (table := table) hi.patch 0
    (by rw [rtSteps_length]; decide) (fun miss _ => resolverFastEmit table miss)
    (fun _ failed => resolverMissEmit owner callback false failed)
    (fun _ _ => resolverFailedEmit rtT.epilogueCommon) (fun st hok => by
      change resolver st owner callback table false = _
      unfold resolver twoLabels
      dsimp only
      rw [allocTarget_targets, allocTarget_targets, hok.targets]
      rfl)
  have h0 := stage_img (ir := ir) (owner := owner) (callback := callback) (table := table) hi.patch 0
  have h9 := stage_img (ir := ir) (owner := owner) (callback := callback) (table := table) hi.patch 1
  rw [hcb] at h9
  unfold stageOff
  generalize (rtStage ir owner callback table 0).cb = b at *
  have aFast : Appends AnyId b (resolverFastEmit table miss b) := by
    unfold resolverFastEmit; infer_instance
  have aRest : Appends AnyId (resolverFastEmit table miss b) (resolverFailedEmit rtT.epilogueCommon
      (resolverMissEmit owner callback false failed (resolverFastEmit table miss b))) := by
    unfold resolverFailedEmit resolverMissEmit
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, List.foldl]
    infer_instance
  have hF := h0.mid h9 aFast aRest
  obtain ⟨hMiss, hFail⟩ := img_resolverMiss hi feat false failed hF h9 hf hTf
  refine ⟨b, resolverFastEmit table miss b, _, miss, failed, ?_, hMiss, hFail⟩
  have fx : ∀ {x y : CodeBuf}, Appends (fun _ => False) x y → y.fixups = x.fixups :=
    fun h => h.fixups_eq
  have hsz := hF.post.size_le
  rw [resolverFastEmit_eq] at hF
  have i1 := h0.mid hF (c := resolverFastA table b) (by unfold resolverFastA; infer_instance)
    (by unfold resolverFastB; infer_instance)
  have i2 := i1.mid hF (c := emitJccFixup (resolverFastA table b) .e miss) inferInstance
    (by unfold resolverFastB; infer_instance)
  have i3 := i2.mid hF (c := resolverFastB (emitJccFixup (resolverFastA table b) .e miss))
    (by unfold resolverFastB; infer_instance) inferInstance
  have i4 := i3.mid hF
    (c := emitJccFixup (resolverFastB (emitJccFixup (resolverFastA table b) .e miss)) .e miss)
    inferInstance inferInstance
  have l1 := (show Appends AnyId b (resolverFastA table b) by
    unfold resolverFastA; infer_instance).size_le
  have l2 := (show Appends AnyId (emitJccFixup (resolverFastA table b) .e miss)
    (resolverFastB (emitJccFixup (resolverFastA table b) .e miss)) by
      unfold resolverFastB; infer_instance).size_le
  have s1 := jccFixup_size (resolverFastA table b) .e miss
  have s2 := jccFixup_size (resolverFastB (emitJccFixup (resolverFastA table b) .e miss)) .e miss
  refine ⟨img_emitted hi h0 i1 (fx (by unfold resolverFastA; infer_instance))
    (resolverFastA_bytes table b), ?_, ?_, ?_, ?_⟩
  · rw [Nat.add_sub_cancel' l1]
    exact img_jcc hi feat (kind := fixupKindRel32) (by decide) i1 i2 hm hTm hsz
  · rw [Nat.add_sub_cancel' l1, ← s1]
    exact img_emitted hi i2 i3 (fx (by unfold resolverFastB; infer_instance)) (resolverFastB_bytes _)
  · rw [Nat.add_sub_cancel' l1, ← s1, Nat.add_sub_cancel' l2]
    exact img_jcc hi feat (kind := fixupKindRel32) (by decide) i3 i4 hm hTm hsz
  · rw [Nat.add_sub_cancel' l1, ← s1, Nat.add_sub_cancel' l2, ← s2, resolverFastEmit_eq]
    exact img_emitted hi i4 hF (fx inferInstance) (emitJmpReg_bytes _ rax)

/-- **The slow dispatcher is in the image** at the offset the helper table gives for
    `coldStepCore`. -/
theorem runtime_slowDispatch_loaded {base : Addr} (hi : ImgOk ir owner callback table base)
    (feat : Features) :
    ∃ (b bf : CodeBuf) (failed : UInt32), b.bytes.size = stageOff ir owner callback table 2 ∧
      ResolverMissLoaded (runtime ir owner callback table).1 base feat b owner callback true failed
        b.bytes.size 6 bf.bytes.size ∧
      ResolverFailedLoaded (runtime ir owner callback table).1 base feat bf bf.bytes.size
        (Addr.add base (stageOff ir owner callback table 9)) := by
  obtain ⟨miss, failed, -, hf, hcb, -, hTf⟩ := twoLabels_stage (ir := ir)
    (owner := owner) (callback := callback) (table := table) hi.patch 2
    (by rw [rtSteps_length]; decide) (fun _ _ b => b)
    (fun _ failed => resolverMissEmit owner callback true failed)
    (fun _ _ => resolverFailedEmit rtT.epilogueCommon) (fun st hok => by
      change resolver st owner callback table true = _
      unfold resolver twoLabels
      dsimp only
      rw [allocTarget_targets, allocTarget_targets, hok.targets]
      simp only [↓reduceIte, withCb_id]
      rfl)
  have h0 := stage_img (ir := ir) (owner := owner) (callback := callback) (table := table) hi.patch 2
  have h9 := stage_img (ir := ir) (owner := owner) (callback := callback) (table := table) hi.patch 3
  rw [hcb] at h9
  obtain ⟨h1, h2⟩ := img_resolverMiss hi feat true failed h0 h9 hf hTf
  exact ⟨_, _, failed, rfl, h1, h2⟩

/-- A stage that only emits code. -/
theorem code_stage (i : Nat) (hlt : i < (rtSteps ir owner callback table).length)
    (f : CodeBuf → CodeBuf) (hf : (rtSteps ir owner callback table)[i].2 = fun st => st.withCb f) :
    (rtStage ir owner callback table (i + 1)).cb = f (rtStage ir owner callback table i).cb := by
  rw [rtStage_succ i hlt]
  unfold runStage
  rw [hf]
  dsimp only
  rw [withCb_cb, markTargetHere_cb]

/-- **The block-debit helper is in the image** at the offset of `oocStepWide`, and the slow
    dispatcher starts right behind it, where `debitBlock_call_underfunded` falls through to. -/
theorem runtime_debit_loaded {base : Addr} (hi : ImgOk ir owner callback table base) :
    ∃ b : CodeBuf, EmittedAt b (oocStepWideEmit b) (runtime ir owner callback table).1
        (stageOff ir owner callback table 1) ∧
      stageOff ir owner callback table 2 = stageOff ir owner callback table 1 + 24 := by
  have h1 := stage_img (ir := ir) (owner := owner) (callback := callback) (table := table) hi.patch 1
  have h2 := stage_img (ir := ir) (owner := owner) (callback := callback) (table := table) hi.patch 2
  have hcb : (rtStage ir owner callback table 2).cb =
      oocStepWideEmit (rtStage ir owner callback table 1).cb :=
    code_stage 1 (by rw [rtSteps_length]; decide) _ rfl
  unfold stageOff
  rw [hcb] at h2 ⊢
  refine ⟨_, img_emitted hi h1 h2 ((show Appends (fun _ => False) _ _ by
    unfold oocStepWideEmit; infer_instance).fixups_eq) (oocStepWideEmit_bytes _), ?_⟩
  rw [oocStepWideEmit_bytes, CodeBuf.pushBytes_size, List.length_map]; rfl

/-- **The guest-exit helper is in the image**, its branch linked to the common epilogue. -/
theorem runtime_exit_loaded {base : Addr} (hi : ImgOk ir owner callback table base)
    (feat : Features) :
    ∃ b : CodeBuf, OocPureWideLoaded (runtime ir owner callback table).1 base feat b
      rtT.epilogueCommon (stageOff ir owner callback table 7) 6
      (stageOff ir owner callback table 9) := by
  have h1 := stage_img (ir := ir) (owner := owner) (callback := callback) (table := table) hi.patch 7
  have h2 := stage_img (ir := ir) (owner := owner) (callback := callback) (table := table) hi.patch 8
  have hcb : (rtStage ir owner callback table 8).cb =
      oocPureWideEmit rtT.epilogueCommon (rtStage ir owner callback table 7).cb :=
    code_stage 7 (by rw [rtSteps_length]; decide) _ rfl
  rw [hcb, oocPureWideEmit_eq] at h2
  refine ⟨(rtStage ir owner callback table 7).cb, ?_⟩
  change OocPureWideLoaded _ _ _ _ _ (rtStage ir owner callback table 7).cb.bytes.size _ _
  generalize (rtStage ir owner callback table 7).cb = b at *
  have i1 := h1.mid h2 (c := oocPureWideHead b) (by unfold oocPureWideHead; infer_instance)
    inferInstance
  have i2 := i1.mid h2 (c := emitJccFixup (oocPureWideHead b) .e rtT.epilogueCommon) inferInstance
    inferInstance
  have hle := (show Appends AnyId b (oocPureWideHead b) by
    unfold oocPureWideHead; infer_instance).size_le
  have s1 := jccFixup_size (oocPureWideHead b) .e rtT.epilogueCommon
  refine ⟨img_emitted hi h1 i1 ((show Appends (fun _ => False) b (oocPureWideHead b) by
    unfold oocPureWideHead; infer_instance).fixups_eq) (oocPureWideHead_bytes b), ?_, ?_⟩
  · rw [Nat.add_sub_cancel' hle]
    exact img_jcc_stage hi feat 9 (by rw [rtSteps_length]; decide) i1 i2
  · rw [Nat.add_sub_cancel' hle, ← s1, oocPureWideEmit_eq]
    exact img_emitted hi i2 h2 ((inferInstance : Appends (fun _ => False) _ _).fixups_eq)
      (emitX64ExitPopRet_bytes _)

/-- `overrunStub` at any checkpoint of the trace. -/
theorem img_overrun {base : Addr} (hi : ImgOk ir owner callback table base) (feat : Features)
    {b : CodeBuf} (h1 : InImg ir owner callback table b)
    (h2 : InImg ir owner callback table
      (overrunStubEmit ir.numSlots rtT.oocPureShared rtT.epilogueCommon b)) :
    SlowMeterLoaded (runtime ir owner callback table).1 base feat b rtT.oocPureShared ir.numSlots
        b.bytes.size 6 (stageOff ir owner callback table 28) ∧
      MovJmpLoaded (runtime ir owner callback table).1 base feat
        (slowMeterEmit rtT.oocPureShared ir.numSlots b) rax ExitCode.executionOverrun.toUInt32
        (b.bytes.size + ((slowMeterHead b ir.numSlots).bytes.size - b.bytes.size) + 6 + 4)
        (Addr.add base (stageOff ir owner callback table 9)) := by
  rw [overrunStubEmit_eq] at h2
  have aH : Appends (fun _ => False) b (slowMeterHead b ir.numSlots) := by
    unfold slowMeterHead; infer_instance
  have i1 := h1.mid h2 (c := slowMeterHead b ir.numSlots) (aH.mono fun _ h => h.elim)
    (by rw [slowMeterEmit_eq]; infer_instance)
  have i2 := i1.mid h2 (c := emitJccFixup (slowMeterHead b ir.numSlots) .le rtT.oocPureShared)
    inferInstance (by rw [slowMeterEmit_eq]; infer_instance)
  have i3 := i2.mid h2 (c := slowMeterEmit rtT.oocPureShared ir.numSlots b)
    (by rw [slowMeterEmit_eq]; infer_instance) inferInstance
  have hle := aH.size_le
  have s1 := jccFixup_size (slowMeterHead b ir.numSlots) .le rtT.oocPureShared
  have s2 : (slowMeterEmit rtT.oocPureShared ir.numSlots b).bytes.size =
      (emitJccFixup (slowMeterHead b ir.numSlots) .le rtT.oocPureShared).bytes.size + 4 := by
    rw [slowMeterEmit_eq, emitAlu64ri32_bytes, CodeBuf.pushBytes_size, List.length_map]; rfl
  constructor
  · refine ⟨img_emitted hi h1 i1 aH.fixups_eq (slowMeterHead_bytes b _), ?_, ?_⟩
    · rw [Nat.add_sub_cancel' hle]
      exact img_jcc_stage hi feat 28 (by rw [rtSteps_length]; decide) i1 i2
    · rw [Nat.add_sub_cancel' hle, ← s1, slowMeterEmit_eq]
      rw [slowMeterEmit_eq] at i3
      exact img_emitted hi i2 i3 ((inferInstance : Appends (fun _ => False) _ _).fixups_eq)
        (emitAlu64ri32_bytes _ _ _ _)
  · rw [Nat.add_sub_cancel' hle, ← s1, ← s2]
    exact img_movJmp hi feat (r := rax) 9 (by rw [rtSteps_length]; decide) i3 h2

/-- **The two halting tails are in the image**: `overrunStub` (charge one unit, then report the
    overrun, or fall to out of compute) and `oocPureShared`. -/
theorem runtime_halts_loaded {base : Addr} (hi : ImgOk ir owner callback table base)
    (feat : Features) :
    ∃ b bs : CodeBuf,
      SlowMeterLoaded (runtime ir owner callback table).1 base feat b rtT.oocPureShared ir.numSlots
        (stageOff ir owner callback table 27) 6 (stageOff ir owner callback table 28) ∧
      MovJmpLoaded (runtime ir owner callback table).1 base feat
        (slowMeterEmit rtT.oocPureShared ir.numSlots b) rax ExitCode.executionOverrun.toUInt32
        (stageOff ir owner callback table 27 + ((slowMeterHead b ir.numSlots).bytes.size -
          b.bytes.size) + 6 + 4) (Addr.add base (stageOff ir owner callback table 9)) ∧
      MovJmpLoaded (runtime ir owner callback table).1 base feat bs rax
        ExitCode.outOfCompute.toUInt32 (stageOff ir owner callback table 28)
        (Addr.add base (stageOff ir owner callback table 9)) := by
  have h1 := stage_img (ir := ir) (owner := owner) (callback := callback) (table := table) hi.patch 27
  have h2 := stage_img (ir := ir) (owner := owner) (callback := callback) (table := table) hi.patch 28
  have h3 := stage_img (ir := ir) (owner := owner) (callback := callback) (table := table) hi.patch 29
  have f27 : (rtSteps ir owner callback table)[27]'(by rw [rtSteps_length]; decide) =
      (rtT.overrunStub, fun st => st.withCb
        (overrunStubEmit ir.numSlots rtT.oocPureShared rtT.epilogueCommon)) := rfl
  have f28 : (rtSteps ir owner callback table)[28]'(by rw [rtSteps_length]; decide) =
      (rtT.oocPureShared, fun st => st.withCb fun b =>
        emitJmpFixup (emitMov32ri b rax ExitCode.outOfCompute.toUInt32) rtT.epilogueCommon) := rfl
  have hcb := code_stage (ir := ir) (owner := owner) (callback := callback) (table := table) 27
    (by rw [rtSteps_length]; decide) (overrunStubEmit ir.numSlots rtT.oocPureShared rtT.epilogueCommon) (congrArg Prod.snd f27)
  have hcb3 := code_stage (ir := ir) (owner := owner) (callback := callback) (table := table) 28
    (by rw [rtSteps_length]; decide) (fun b => emitJmpFixup
      (emitMov32ri b rax ExitCode.outOfCompute.toUInt32) rtT.epilogueCommon) (congrArg Prod.snd f28)
  rw [show (29 : Nat) = 28 + 1 from rfl, hcb3] at h3
  have hTail := img_movJmp hi feat (r := rax) 9 (by rw [rtSteps_length]; decide) h2 h3
  rw [show (28 : Nat) = 27 + 1 from rfl, hcb] at h2
  obtain ⟨a1, a2⟩ := img_overrun hi feat h1 h2
  exact ⟨_, _, a1, a2, hTail⟩

#trjitt_verify_axioms runtime_helper_offset
#trjitt_verify_axioms twoLabels_stage
#trjitt_verify_axioms runtime_singleton_contract
#trjitt_verify_axioms runtime_run_contract
#trjitt_verify_axioms runtime_dispatch_loaded
#trjitt_verify_axioms runtime_slowDispatch_loaded
#trjitt_verify_axioms runtime_debit_loaded
#trjitt_verify_axioms runtime_exit_loaded
#trjitt_verify_axioms runtime_halts_loaded

end Image
end Trjitt.Backend.X64Lazy
