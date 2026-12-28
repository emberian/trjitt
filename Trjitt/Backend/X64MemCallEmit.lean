-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Backend.X64MemCall
import Trjitt.Backend.X64MemFrontEmit
import Trjitt.Backend.X64DriverWalk

/-!
# Emission, Size Bound, & Growth Laws for `Trjitt.Backend.X64MemCall`

Proves:
- `memCall_emits`: `X64MemCall.emit` appends `memCallItems k deepest bias load store pro`.
- `memCall_callees`: each `Item.rel` fixup in `memCallItems` targets `load`, `store`, or `pro`.
- `grew_memCall`: `Grew b (X64MemCall.emit b k deepest bias load store pro)`.
- `memCall_size_le`: `(X64MemCall.emit b k deepest bias load store pro).bytes.size ≤ b.bytes.size + 1536`
  unconditionally for every `k : X64MemCall.Key`, `deepest : UInt8`, `bias : Nat`.
-/

namespace Trjitt.Backend.X64MemCall
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

open ZellicX86 Trjitt.Sbpf
open Trjitt.Emit.X64Encoder
open Trjitt.Backend Trjitt.Backend.X64CodeBuf Trjitt.Backend.X64EmitOps
open Trjitt.Backend.X64CallKit Trjitt.Backend.X64OpSimCall
open Trjitt.Backend.X64SsePubkey Trjitt.Backend.X64MemFill Trjitt.Backend.X64XmmProofs
open Trjitt.Backend.X64MemRoutine
open Trjitt.Backend.X64BranchSites Trjitt.Backend.X64DriverWalk
open Trjitt.Tactics.FrameSpec (CodeBuf)

/-! ## 1. `asmLen` & `resolve` Size Lemmas -/

/-- Total emitted byte length of an `Asm` list. -/
def asmLen (cs : List Asm) : Nat := (cs.map Asm.len).sum

@[simp] theorem asmLen_nil : asmLen [] = 0 := rfl
@[simp] theorem asmLen_cons (c : Asm) (cs : List Asm) : asmLen (c :: cs) = c.len + asmLen cs := rfl
theorem asmLen_append (a b : List Asm) : asmLen (a ++ b) = asmLen a + asmLen b := by
  simp [asmLen]

theorem itemsLen_resolve (L : Nat → Nat) : ∀ (k : Nat) (cs : List Asm),
    itemsLen (resolve L k cs) = asmLen cs
  | _, [] => rfl
  | k, .ins bs :: cs => by
    have ih := itemsLen_resolve L (k + bs.length) cs
    simp only [resolve, itemsLen, asmLen, List.map_cons, List.sum_cons, Item.len, Asm.len] at ih ⊢
    omega
  | k, .jcc cc l :: cs => by
    have ih := itemsLen_resolve L (k + 6) cs
    have h6 : (jccRel32 cc (toward (k + 6) (L l))).length = 6 := by simp [jccRel32, le32i, le32]
    simp only [resolve, itemsLen, asmLen, List.map_cons, List.sum_cons, Item.len, Asm.len, h6] at ih ⊢
    omega
  | k, .jmp l :: cs => by
    have ih := itemsLen_resolve L (k + 5) cs
    have h5 : (jmpRel32 (toward (k + 5) (L l))).length = 5 := by simp [jmpRel32, le32i, le32]
    simp only [resolve, itemsLen, asmLen, List.map_cons, List.sum_cons, Item.len, Asm.len, h5] at ih ⊢
    omega
  | k, .lbl _ :: cs => by
    have ih := itemsLen_resolve L k cs
    simp only [resolve, itemsLen, asmLen, List.map_cons, List.sum_cons, Asm.len] at ih ⊢
    omega
  | k, .call t :: cs => by
    have ih := itemsLen_resolve L (k + 5) cs
    simp only [resolve, itemsLen, asmLen, List.map_cons, List.sum_cons, Item.len, Asm.len,
      List.length_cons, List.length_nil] at ih ⊢
    omega

theorem emitPiece_size (l s : UInt32) (b : CodeBuf) (i : Item) :
    (emitPiece l s b i).bytes.size = b.bytes.size + i.len := by
  cases i with
  | ins bs =>
    simp [emitPiece, emitX64List_bytes, CodeBuf.pushBytes_size, Item.len]
  | rel opc t =>
    unfold emitPiece
    rw [emitRel32Fixup_size, emitX64List_bytes, CodeBuf.pushBytes_size, List.length_map]
    simp [Item.len, Nat.add_assoc]

theorem foldl_emitPiece_size (l s : UInt32) : ∀ (is : List Item) (b : CodeBuf),
    (is.foldl (emitPiece l s) b).bytes.size = b.bytes.size + itemsLen is
  | [], b => by simp [itemsLen]
  | i :: is, b => by
    simp only [List.foldl_cons, foldl_emitPiece_size, emitPiece_size, itemsLen, List.map_cons,
      List.sum_cons]
    omega

theorem emit_size (b : CodeBuf) (k : Key) (deepest : UInt8) (bias : Nat) (load store pro : UInt32) :
    (emit b k deepest bias load store pro).bytes.size =
      b.bytes.size + asmLen (code k deepest bias 0 1) + 5 := by
  unfold emit
  rw [emitRel32Fixup_size, emitX64List_bytes, CodeBuf.pushBytes_size, foldl_emitPiece_size,
    itemsLen_resolve, asmLen_append]
  simp [asmLen, Asm.len]

/-! ## 2. Aiming, `memCall_emits`, & `memCall_callees` -/

theorem map_aim_quiet_of (l s : UInt32) (cs : List Asm) (h : ∀ c ∈ cs, c.quiet = true) :
    cs.map (aimAsm l s) = cs :=
  map_aim_quiet cs (List.all_eq_true.mpr h)

private theorem quiet_movePieces : ∀ (f : Nat) (ps : List Nat),
    ∀ c ∈ movePieces f ps, c.quiet = true
  | 0, _, _, hc => nomatch hc
  | f + 1, ps, c, hc => by
    unfold movePieces at hc
    split at hc
    · exact nomatch hc
    · rcases List.mem_append.mp hc with hc | hc
      · rcases List.mem_append.mp hc with hc | hc
        · rcases List.mem_map.mp hc with ⟨_, _, rfl⟩; rfl
        · rcases List.mem_map.mp hc with ⟨_, _, rfl⟩; rfl
      · exact quiet_movePieces f _ c hc

private theorem quiet_moveBody (n : Nat) : ∀ c ∈ moveBody n, c.quiet = true := by
  unfold moveBody
  split
  · split <;> (intro c hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; rcases hc with rfl | rfl | rfl | rfl <;> rfl)
  · split
    · exact quiet_movePieces _ _
    · intro c hc
      rcases List.mem_append.mp hc with hc | hc
      · rcases List.mem_append.mp hc with hc | hc
        · rcases List.mem_append.mp hc with hc | hc
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; rcases hc with rfl | rfl <;> rfl
          · exact quiet_movePieces _ _ c hc
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; rcases hc with rfl | rfl | rfl | rfl <;> rfl
      · dsimp only at hc
        split at hc
        · exact nomatch hc
        · split at hc
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; rcases hc with rfl | rfl <;> rfl
          · exact quiet_movePieces _ _ c hc

private theorem quiet_setBody (n : Nat) (k : UInt8) : ∀ c ∈ setBody n k, c.quiet = true := by
  unfold setBody
  intro c hc
  rcases List.mem_append.mp hc with hc | hc
  · split at hc
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; rfl
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; rcases hc with rfl | rfl | rfl <;> rfl
  · split at hc
    · rcases List.mem_map.mp hc with ⟨_, _, rfl⟩; rfl
    · rcases List.mem_append.mp hc with hc | hc
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
      · dsimp only at hc
        split at hc
        · exact nomatch hc
        · split at hc
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; rfl
          · rcases List.mem_map.mp hc with ⟨_, _, rfl⟩; rfl

private theorem quiet_cmpBody (n : Nat) (res : Int32) :
    (∀ c ∈ (cmpBody n res).1, c.quiet = true) ∧ (∀ c ∈ (cmpBody n res).2, c.quiet = true) := by
  unfold cmpBody
  constructor
  · intro c hc
    rcases List.mem_append.mp hc with hc | hc
    · rcases List.mem_append.mp hc with hc | hc
      · rcases List.mem_append.mp hc with hc | hc
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; rcases hc with rfl | rfl | rfl | rfl <;> rfl
        · rcases List.mem_flatten.mp hc with ⟨xs, hxs, hcx⟩
          rcases List.mem_map.mp hxs with ⟨⟨d, i⟩, _, rfl⟩
          rcases List.mem_append.mp hcx with hcx | hcx
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hcx; rcases hcx with rfl | rfl | rfl <;> rfl
          · split at hcx
            · exact nomatch hcx
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at hcx; subst hcx; rfl
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; rcases hc with rfl | rfl | rfl <;> rfl
    · simp only [doneCmp, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · intro c hc
    rcases List.mem_append.mp hc with hc | hc
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    · simp only [storeCmp, doneCmp, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem quiet_findExtWay (va out : X64Reg) (store : Bool) (n disp : Int32)
    (lHere lMissWay lBack : Nat) :
    ∀ c ∈ findExtWay va out store n disp lHere lMissWay lBack, c.quiet = true := by
  intro c hc
  simp only [findExtWay] at hc
  rcases List.mem_append.mp hc with hc | hc
  · rcases List.mem_append.mp hc with hc | hc
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    · cases store
      · simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hc
        subst hc; rfl
      · simp only [↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> rfl

private theorem quiet_find (va out : X64Reg) (s : Side) (store : Bool) (n : Int32) (l : Nat) :
    (∀ c ∈ (find va out s store n l).1, c.quiet = true) ∧
    (∀ c ∈ (find va out s store n l).2, c.quiet = true) := by
  cases s with
  | frame =>
    refine ⟨fun c hc => ?_, fun _ hc => nomatch hc⟩
    simp only [find, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl <;> rfl
  | region i =>
    refine ⟨fun c hc => ?_, fun _ hc => nomatch hc⟩
    simp only [find, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  | any =>
    constructor
    · intro c hc
      simp only [find, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    · intro c hc
      simp only [find] at hc
      rcases List.mem_append.mp hc with hc | hc
      · exact quiet_findExtWay va out store n ctxOffRegionGuess l (l + 20) (l + 1) c hc
      · exact quiet_findExtWay va out store n ctxOffRegionGuessHi (l + 20) lOut (l + 1) c hc

private theorem quiet_gate : ∀ c ∈ gate, c.quiet = true := by
  intro c hc; simp only [gate, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl <;> rfl

private theorem quiet_depth (d : UInt8) : ∀ c ∈ depth d, c.quiet = true := by
  intro c hc; simp only [depth, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl <;> rfl

private theorem quiet_budget (u : Nat) : ∀ c ∈ budget u, c.quiet = true := by
  intro c hc; simp only [budget, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl <;> rfl

private theorem quiet_cmpAlign : ∀ c ∈ cmpAlign, c.quiet = true := by
  intro c hc; simp only [cmpAlign, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl <;> rfl

private theorem quiet_overlap (n : Int32) : ∀ c ∈ overlap n, c.quiet = true := by
  intro c hc; simp only [overlap, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem quiet_doneDst (u : Nat) : ∀ c ∈ doneDst u, c.quiet = true := by
  intro c hc; simp only [doneDst, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl <;> rfl

private theorem quiet_look (va out : X64Reg) (tbl : Int32) (ext back : Nat) :
    ∀ c ∈ look va out tbl ext back, c.quiet = true := by
  intro c hc; simp only [look, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem wholeCode_aim (k : Kind) (deepest : UInt8) (res : Int32) (l s : UInt32) :
    (wholeCode k deepest res 0 1).map (aimAsm l s) = wholeCode k deepest res l s := by
  have h0 : aim l s 0 = l := by unfold aim; simp
  have h1 : aim l s 1 = s := by unfold aim; simp
  have hq : ∀ cs : List Asm, (∀ c ∈ cs, c.quiet = true) → cs.map (aimAsm l s) = cs := map_aim_quiet_of l s
  unfold wholeCode
  cases k <;> simp only [List.map_append, List.map_cons, List.map_nil, aimAsm, frame, clearCmp,
    storeCmp, doneCmp, doneDst, cmpAlign,
    viaExt_aim, h0, h1, copyMove_quiet, setFill_quiet, cmpDiff_quiet,
    hq _ quiet_gate, hq _ (quiet_depth _), hq _ (quiet_budget _), hq _ quiet_cmpAlign,
    hq _ (quiet_look _ _ _ _ _), hq _ (quiet_doneDst _)]

theorem code_aim (k : Key) (deepest : UInt8) (bias : Nat) (l s : UInt32) :
    (code k deepest bias 0 1).map (aimAsm l s) = code k deepest bias l s := by
  have hq : ∀ cs : List Asm, (∀ c ∈ cs, c.quiet = true) → cs.map (aimAsm l s) = cs := map_aim_quiet_of l s
  unfold code
  dsimp only
  split
  · exact wholeCode_aim k.kind deepest _ l s
  · cases hk : k.kind
    · simp only [List.map_append, hq _ quiet_gate, hq _ (quiet_depth _), hq _ (quiet_budget _),
        hq _ (quiet_find _ _ _ _ _ _).1, hq _ (quiet_find _ _ _ _ _ _).2,
        hq _ (quiet_moveBody _), hq _ (quiet_doneDst _)]
      split <;> simp [hq _ (quiet_overlap _)]
    · simp only [List.map_append, hq _ quiet_gate, hq _ (quiet_depth _), hq _ (quiet_budget _),
        hq _ (quiet_find _ _ _ _ _ _).1, hq _ (quiet_find _ _ _ _ _ _).2,
        hq _ (quiet_moveBody _), hq _ (quiet_doneDst _)]
      split <;> simp [hq _ (quiet_overlap _)]
    · simp only [List.map_append, hq _ quiet_gate, hq _ (quiet_depth _), hq _ (quiet_budget _),
        hq _ (quiet_find _ _ _ _ _ _).1, hq _ (quiet_find _ _ _ _ _ _).2,
        hq _ (quiet_setBody _ _), hq _ (quiet_doneDst _)]
    · simp only [List.map_append, hq _ quiet_gate, hq _ (quiet_depth _), hq _ (quiet_budget _),
        hq _ quiet_cmpAlign,
        hq _ (quiet_find _ _ _ _ _ _).1, hq _ (quiet_find _ _ _ _ _ _).2,
        hq _ (quiet_cmpBody _ _).1, hq _ (quiet_cmpBody _ _).2]

/-- **The production emitter appends `memCallItems`.** -/
theorem memCall_emits (b : CodeBuf) (k : Key) (deepest : UInt8) (bias : Nat) (load store pro : UInt32) :
    Emits b (emit b k deepest bias load store pro) (memCallItems k deepest bias load store pro) := by
  unfold emit memCallItems
  have hcs : (code k deepest bias 0 1 ++ [Asm.lbl lOut]).map (aimAsm load store) =
      code k deepest bias load store ++ [Asm.lbl lOut] := by
    simp [code_aim, aimAsm]
  have hlbl : (fun x => labelAt x 0 (code k deepest bias load store ++ [Asm.lbl lOut])) =
      (fun x => labelAt x 0 (code k deepest bias 0 1 ++ [Asm.lbl lOut])) := funext fun x => by
    rw [← hcs, labelAt_aim]
  have hres : (resolve (fun x => labelAt x 0 (code k deepest bias 0 1 ++ [Asm.lbl lOut])) 0
      (code k deepest bias 0 1 ++ [Asm.lbl lOut])).map (aimItem load store) =
      resolve (fun x => labelAt x 0 (code k deepest bias load store ++ [Asm.lbl lOut])) 0
        (code k deepest bias load store ++ [Asm.lbl lOut]) := by
    rw [hlbl, ← resolve_aim, hcs]
  have hp := pieces_emit load store (resolve (fun x => labelAt x 0 (code k deepest bias 0 1 ++ [Asm.lbl lOut])) 0
    (code k deepest bias 0 1 ++ [Asm.lbl lOut])) b
  rw [hres] at hp
  exact hp.trans ((Emits.refl _).rel (tid := pro) (emitX64List_bytes _ [0xE9#8]) rfl)

/-- Every `Item.rel` fixup targets `load`, `store` or `pro`. Local branches
    resolved to instruction bytes are `Item.ins` and fall outside this statement. -/
theorem memCall_callees (k : Key) (deepest : UInt8) (bias : Nat) (load store pro : UInt32)
    (opc : List Byte) (t : UInt32) (h : Item.rel opc t ∈ memCallItems k deepest bias load store pro) :
    t = load ∨ t = store ∨ t = pro := by
  unfold memCallItems at h
  rcases List.mem_append.mp h with h | h
  · have hcs : (code k deepest bias 0 1 ++ [Asm.lbl lOut]).map (aimAsm load store) =
        code k deepest bias load store ++ [Asm.lbl lOut] := by simp [code_aim, aimAsm]
    have hlbl : (fun x => labelAt x 0 (code k deepest bias load store ++ [Asm.lbl lOut])) =
        (fun x => labelAt x 0 (code k deepest bias 0 1 ++ [Asm.lbl lOut])) := funext fun x => by
      rw [← hcs, labelAt_aim]
    rw [hlbl, ← hcs, resolve_aim] at h
    obtain ⟨i, -, hi⟩ := List.mem_map.mp h
    cases i with
    | ins _ => exact nomatch hi
    | rel _ x =>
      simp only [aimItem, Item.rel.injEq] at hi
      rw [← hi.2]
      unfold aim
      split
      · exact .inl rfl
      · exact .inr (.inl rfl)
  · simp only [List.mem_cons, List.not_mem_nil, or_false, Item.rel.injEq] at h
    exact .inr (.inr h.2)

/-! ## 3. `Grew` Law -/

instance grew_memCall {b₀ : CodeBuf} (b : CodeBuf) (k : Key) (deepest : UInt8) (bias : Nat)
    (load store pro : UInt32) [h : Grew b₀ b] :
    Grew b₀ (emit b k deepest bias load store pro) := by
  unfold emit
  haveI := grew_pieces load store (resolve (fun x => labelAt x 0 (code k deepest bias 0 1 ++ [Asm.lbl lOut])) 0
    (code k deepest bias 0 1 ++ [Asm.lbl lOut])) b
  exact h.trans inferInstance

/-! ## 4. Unconditional Byte-Size Bound (`≤ 1536` Bytes) -/

private theorem rexOpt_len (r x b : Bool) : (rexOpt r x b).length ≤ 1 := by
  cases r <;> cases x <;> cases b <;> decide

private theorem encodeMemRM_len_le6 (reg : Nat) (base : X64Reg) (disp : Int32) :
    (encodeMemRM reg base disp).length ≤ 6 := by
  unfold encodeMemRM
  have hle4 : (le32i disp).length = 4 := by simp [le32i, le32]
  dsimp only
  split
  · split
    · simp
    · simp
  · split
    · split <;> simp
    · split <;> simp [hle4]

private theorem movupsRm_len (x : Fin 8) (base : X64Reg) (disp : Int32) :
    (movupsRm x base disp).length ≤ 8 := by
  simp only [movupsRm, List.length_append, List.length_cons, List.length_nil]
  have := encodeMemRM_len_le6 x.val base disp; omega

private theorem movupsMr_len (base : X64Reg) (disp : Int32) (x : Fin 8) :
    (movupsMr base disp x).length ≤ 8 := by
  simp only [movupsMr, List.length_append, List.length_cons, List.length_nil]
  have := encodeMemRM_len_le6 x.val base disp; omega

private theorem memOp_len {r base : X64Reg} {disp : Int32} :
    (mov64rm r base disp).length ≤ 8 ∧ (mov64mr base disp r).length ≤ 8 ∧
    (cmp64rm r base disp).length ≤ 8 ∧ (sub64rm r base disp).length ≤ 8 ∧
    (add64rm r base disp).length ≤ 8 ∧ (mov32rm r base disp).length ≤ 8 ∧
    (mov32mr base disp r).length ≤ 8 ∧ (xor64rm r base disp).length ≤ 8 := by
  have h := encodeMemRM_len_le6 r.val base disp
  have hrex := rexOpt_len (decide (r.val ≥ 8)) false (decide (base.val ≥ 8))
  simp only [mov64rm, mov64mr, cmp64rm, sub64rm, add64rm, mov32rm, mov32mr, xor64rm,
    List.length_append, List.length_cons, List.length_nil]
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

private theorem mov32mi_len (base : X64Reg) (disp : Int32) (imm : UInt32) :
    (mov32mi base disp imm).length ≤ 12 := by
  have h1 := encodeMemRM_len_le6 0 base disp
  have h2 : (le32 imm).length = 4 := by simp [le32]
  have h3 := rexOpt_len false false (decide (base.val ≥ 8))
  simp only [mov32mi, List.length_append, List.length_cons, List.length_nil, h2]
  omega

private theorem alu64ri32_len (op : X64AluOp) (r : X64Reg) (i : Int32) :
    (alu64ri32 op r i).length ≤ 7 := by
  have h4 : (le32i i).length = 4 := by simp [le32i, le32]
  unfold alu64ri32
  split <;> simp [h4]

private theorem alu32ri32_len (op : X64AluOp) (r : X64Reg) (i : Int32) :
    (alu32ri32 op r i).length ≤ 7 := by
  have h4 : (le32i i).length = 4 := by simp [le32i, le32]
  have hrex := rexOpt_len false false (decide (r.val ≥ 8))
  unfold alu32ri32
  split <;> simp only [List.length_append, List.length_cons, List.length_nil, h4] <;> omega

private theorem mov32rr_len (d s : X64Reg) : (mov32rr d s).length ≤ 3 := by
  have hrex := rexOpt_len (decide (s.val ≥ 8)) false (decide (d.val ≥ 8))
  simp only [mov32rr, List.length_append, List.length_cons, List.length_nil]; omega

private theorem shift32imm_len (op : X64ShiftOp) (d : X64Reg) (c : UInt8) :
    (shift32imm op d c).length ≤ 4 := by
  have hrex := rexOpt_len false false (decide (d.val ≥ 8))
  simp only [shift32imm, List.length_append, List.length_cons, List.length_nil]; omega

private theorem pieces_len (w n : Nat) : (pieces w n).length ≤ n / w + 1 := by
  unfold pieces
  split <;> simp

private theorem map_len_le {α : Type} (f : α → Asm) (B : Nat) (hf : ∀ x, (f x).len ≤ B) :
    ∀ xs : List α, asmLen (xs.map f) ≤ B * xs.length
  | [] => by simp
  | x :: xs => by
    simp only [List.map_cons, asmLen_cons, List.length_cons, Nat.mul_succ]
    have := hf x
    have := map_len_le f B hf xs
    omega

private theorem movePieces_len : ∀ (f : Nat) (ps : List Nat),
    asmLen (movePieces f ps) ≤ 16 * ps.length
  | 0, _ => by simp [movePieces]
  | f + 1, ps => by
    unfold movePieces
    split
    · simp
    · rw [asmLen_append, asmLen_append]
      have h1 : asmLen ((ps.take 8).zipIdx.map fun (d, i) => Asm.ins (movupsRm (xmm i) rcx (Int32.ofNat d))) ≤
          8 * (ps.take 8).zipIdx.length :=
        map_len_le (fun (d, i) => Asm.ins (movupsRm (xmm i) rcx (Int32.ofNat d))) 8
          (fun ⟨d, i⟩ => by simpa [Asm.len] using movupsRm_len (xmm i) rcx (Int32.ofNat d)) _
      have h2 : asmLen ((ps.take 8).zipIdx.map fun (d, i) => Asm.ins (movupsMr rdx (Int32.ofNat d) (xmm i))) ≤
          8 * (ps.take 8).zipIdx.length :=
        map_len_le (fun (d, i) => Asm.ins (movupsMr rdx (Int32.ofNat d) (xmm i))) 8
          (fun ⟨d, i⟩ => by simpa [Asm.len] using movupsMr_len rdx (Int32.ofNat d) (xmm i)) _
      have h3 := movePieces_len f (ps.drop 8)
      simp only [List.length_zipIdx, List.length_take, List.length_drop] at h1 h2 h3
      exact Nat.le_trans (Nat.add_le_add (Nat.add_le_add h1 h2) h3) (by omega)

private theorem moveBody_len (n : Nat) : asmLen (moveBody n) ≤ 300 := by
  unfold moveBody
  split
  · split
    · simp only [asmLen, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Asm.len]
      have := memOp_len (r := rax) (base := rcx) (disp := 0)
      have := memOp_len (r := rax) (base := rdx) (disp := 0)
      omega
    · simp only [asmLen, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Asm.len]
      have := memOp_len (r := rax) (base := rcx) (disp := 0)
      have := memOp_len (r := rbx) (base := rcx) (disp := Int32.ofNat (n - 8))
      have := memOp_len (r := rax) (base := rdx) (disp := 0)
      have := memOp_len (r := rbx) (base := rdx) (disp := Int32.ofNat (n - 8))
      omega
  · split
    · rename_i hle
      have h1 := movePieces_len 3 (pieces 16 n)
      have h2 := pieces_len 16 n
      omega
    · rw [asmLen_append, asmLen_append, asmLen_append]
      have hmov32 : ∀ v, (mov32ri rax v).length = 5 := fun v => by
        simp [mov32ri, le32, rexOpt]; decide
      have h1 : asmLen [.ins (mov32ri rax (UInt32.ofNat (n / 64))), .lbl 60] ≤ 8 := by
        simp [asmLen, Asm.len, hmov32]
      have h2 : asmLen (movePieces 1 (pieces 16 64)) ≤ 80 := by
        have := movePieces_len 1 (pieces 16 64); have := pieces_len 16 64; omega
      have h3 : asmLen [.ins (alu64ri32 .add rcx 64), .ins (alu64ri32 .add rdx 64),
          .ins (alu32ri32 .sub rax 1), .jcc .ne 60] ≤ 30 := by
        simp only [asmLen, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Asm.len]
        have := alu64ri32_len .add rcx 64; have := alu64ri32_len .add rdx 64
        have := alu32ri32_len .sub rax 1; omega
      have h4 : asmLen (let r := n % 64; if r == 0 then []
          else if r < 16 then [.ins (movupsRm 0 rcx (Int32.ofInt ((r : Int) - 16))),
            .ins (movupsMr rdx (Int32.ofInt ((r : Int) - 16)) 0)]
          else movePieces 1 (pieces 16 r)) ≤ 80 := by
        dsimp only
        split
        · simp
        · split
          · simp only [asmLen, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Asm.len]
            have := movupsRm_len 0 rcx (Int32.ofInt (((n % 64 : Nat) : Int) - 16))
            have := movupsMr_len rdx (Int32.ofInt (((n % 64 : Nat) : Int) - 16)) 0
            omega
          · have hr : n % 64 < 64 := Nat.mod_lt n (by decide)
            have := movePieces_len 1 (pieces 16 (n % 64))
            have := pieces_len 16 (n % 64)
            omega
      omega

private theorem setBody_len (n : Nat) (c : UInt8) : asmLen (setBody n c) ≤ 220 := by
  unfold setBody
  dsimp only
  rw [asmLen_append]
  have hmov32 : ∀ v, (mov32ri rax v).length = 5 := fun v => by
    simp [mov32ri, le32, rexOpt]; decide
  have h1 : asmLen (if c == 0 then [.ins (xorps 0 0)]
      else [.ins (mov64ri rax (0x0101010101010101 * c.toUInt64)),
            .ins (movqXmmFromGprBytes 0 rax), .ins (punpcklqdq 0 0)]) ≤ 24 := by
    split <;> simp [asmLen, Asm.len, xorps, mov64ri, le64, movqXmmFromGprBytes, punpcklqdq]
  have h2 : asmLen (if n ≤ 256 then (pieces 16 n).map fun (d : Nat) => Asm.ins (movupsMr rdx (Int32.ofInt (d : Int)) 0)
      else [.ins (mov32ri rax (UInt32.ofNat (n / 64))), .lbl 60,
            .ins (movupsMr rdx (Int32.ofInt 0) 0), .ins (movupsMr rdx (Int32.ofInt 16) 0),
            .ins (movupsMr rdx (Int32.ofInt 32) 0), .ins (movupsMr rdx (Int32.ofInt 48) 0),
            .ins (alu64ri32 .add rdx 64), .ins (alu32ri32 .sub rax 1), .jcc .ne 60] ++
           (let r := n % 64; if r == 0 then [] else if r < 16 then [.ins (movupsMr rdx (Int32.ofInt ((r : Int) - 16)) 0)]
            else (pieces 16 r).map fun (d : Nat) => Asm.ins (movupsMr rdx (Int32.ofInt (d : Int)) 0))) ≤ 160 := by
    split
    · rename_i hle
      have := map_len_le (fun (d : Nat) => Asm.ins (movupsMr rdx (Int32.ofInt (d : Int)) 0)) 8
        (fun _ => movupsMr_len _ _ _) (pieces 16 n)
      have := pieces_len 16 n
      omega
    · rw [asmLen_append]
      have ha : asmLen [.ins (mov32ri rax (UInt32.ofNat (n / 64))), .lbl 60,
          .ins (movupsMr rdx (Int32.ofInt 0) 0), .ins (movupsMr rdx (Int32.ofInt 16) 0),
          .ins (movupsMr rdx (Int32.ofInt 32) 0), .ins (movupsMr rdx (Int32.ofInt 48) 0),
          .ins (alu64ri32 .add rdx 64), .ins (alu32ri32 .sub rax 1), .jcc .ne 60] ≤ 64 := by
        simp only [asmLen, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Asm.len]
        have := movupsMr_len rdx (Int32.ofInt 0) 0; have := movupsMr_len rdx (Int32.ofInt 16) 0
        have := movupsMr_len rdx (Int32.ofInt 32) 0; have := movupsMr_len rdx (Int32.ofInt 48) 0
        have := alu64ri32_len .add rdx 64; have := alu32ri32_len .sub rax 1
        have := hmov32 (UInt32.ofNat (n / 64))
        omega
      have hb : asmLen (let r := n % 64; if r == 0 then []
          else if r < 16 then [.ins (movupsMr rdx (Int32.ofInt ((r : Int) - 16)) 0)]
          else (pieces 16 r).map fun (d : Nat) => Asm.ins (movupsMr rdx (Int32.ofInt (d : Int)) 0)) ≤ 40 := by
        dsimp only
        split
        · simp
        · split
          · simp only [asmLen, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Asm.len]
            have := movupsMr_len rdx (Int32.ofInt (((n % 64 : Nat) : Int) - 16)) 0
            omega
          · have hr : n % 64 < 64 := Nat.mod_lt n (by decide)
            have := map_len_le (fun (d : Nat) => Asm.ins (movupsMr rdx (Int32.ofInt (d : Int)) 0)) 8
              (fun _ => movupsMr_len _ _ _) (pieces 16 (n % 64))
            have := pieces_len 16 (n % 64)
            omega
      omega
  exact Nat.le_trans (Nat.add_le_add h1 h2) (by decide)

private theorem movzx16rm_len (r base : X64Reg) (disp : Int32) :
    (movzx16rm r base disp).length ≤ 9 := by
  have h := encodeMemRM_len_le6 r.val base disp
  have hrex := rexOpt_len (decide (r.val ≥ 8)) false (decide (base.val ≥ 8))
  simp only [movzx16rm, List.length_append, List.length_cons, List.length_nil]
  omega

private theorem findExtWay_len (va out : X64Reg) (store : Bool) (n disp : Int32)
    (lHere lMissWay lBack : Nat) :
    asmLen (findExtWay va out store n disp lHere lMissWay lBack) ≤ 170 := by
  have h2 := alu64ri32_len .add out n
  have h3 := alu64ri32_len .sub out n
  unfold findExtWay
  rw [asmLen_append, asmLen_append]
  have ha : asmLen [.lbl lHere, .ins (mov64rr out va), .ins (shift64imm .shr out guessShift),
      .ins (alu32ri32 .and out guessMask), .ins (add64rm out rsp 16),
      .ins (movzx16rm rax out disp), .ins (mov64rm out rsp 16),
      .ins (cmp64rm rax out ctxOffExtRegionsCount), .jcc .ae lMissWay,
      .ins (shift64imm .shl rax 5), .ins (add64rm rax out ctxOffExtRegionsPtr),
      .ins (mov64rr out va), .ins (sub64rm out rax 0), .jcc .b lMissWay,
      .ins (alu64ri32 .add out n), .ins (cmp64rm out rax 8), .jcc .a lMissWay] ≤ 115 := by
    simp only [asmLen, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Asm.len]
    have := memOp_len (r := out) (base := rsp) (disp := 16)
    have := movzx16rm_len rax out disp
    have := memOp_len (r := rax) (base := out) (disp := ctxOffExtRegionsCount)
    have := memOp_len (r := rax) (base := out) (disp := ctxOffExtRegionsPtr)
    have := memOp_len (r := out) (base := rax) (disp := 0)
    have := memOp_len (r := out) (base := rax) (disp := 8)
    have := alu32ri32_len .and out guessMask
    have : (mov64rr out va).length = 3 := rfl
    have : (shift64imm .shr out guessShift).length = 4 := rfl
    have : (shift64imm .shl rax 5).length = 4 := rfl
    omega
  have hb : asmLen (if store then
        [.ins (mov32rm out rax 24), .ins (alu32ri32 .and out 3), .ins (alu32ri32 .cmp out 1),
         .jcc .ne lMissWay, .ins (mov64rr out va), .ins (sub64rm out rax 0)]
      else [.ins (alu64ri32 .sub out n)]) ≤ 40 := by
    cases store
    · simp only [Bool.false_eq_true, ↓reduceIte, asmLen, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, Asm.len]; omega
    · simp only [↓reduceIte, asmLen, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, Asm.len]
      have := memOp_len (r := out) (base := rax) (disp := 24)
      have := memOp_len (r := out) (base := rax) (disp := 0)
      have := alu32ri32_len .and out 3
      have := alu32ri32_len .cmp out 1
      have : (mov64rr out va).length = 3 := rfl
      omega
  have hc : asmLen [.ins (add64rm out rax 16), .jmp lBack] ≤ 14 := by
    simp only [asmLen, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Asm.len]
    have := memOp_len (r := out) (base := rax) (disp := 16)
    omega
  omega

private theorem find_len (va out : X64Reg) (s : Side) (store : Bool) (n : Int32) (l : Nat) :
    asmLen (find va out s store n l).1 + asmLen (find va out s store n l).2 ≤ 420 := by
  have h1 := alu64ri32_len .add rax n
  cases s with
  | frame =>
    simp only [find, asmLen, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Asm.len]
    have := memOp_len (r := out) (base := rsp) (disp := 56)
    have := memOp_len (r := out) (base := out) (disp := 88)
    have : (alu64rr .add out va).length = 3 := rfl
    omega
  | region i =>
    simp only [find, asmLen, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Asm.len]
    have := memOp_len (r := out) (base := rsp) (disp := 56)
    have := memOp_len (r := rax) (base := out) (disp := tblOf store + 16 * Int32.ofNat i.toNat + 8)
    have := memOp_len (r := out) (base := out) (disp := tblOf store + 16 * Int32.ofNat i.toNat)
    have := mov32rr_len rax va
    have : (alu64rr .add out va).length = 3 := rfl
    omega
  | any =>
    have hfirst : asmLen (find va out .any store n l).1 ≤ 80 := by
      simp only [find, asmLen, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Asm.len]
      have hm1 := memOp_len (r := out) (base := rsp) (disp := 56)
      have hm2 := memOp_len (r := rax) (base := out) (disp := tblOf store + 8)
      have hm3 := memOp_len (r := out) (base := out) (disp := tblOf store)
      have ha1 := alu32ri32_len .cmp out 4
      have hr1 : (mov64rr out va).length = 3 := rfl
      have hr2 := mov32rr_len rax va
      have hr3 : (alu64rr .add out va).length = 3 := rfl
      have hs1 : (shift64imm .shr out 32).length = 4 := rfl
      have hs2 := shift32imm_len .shl out 4
      omega
    have hsecond : asmLen (find va out .any store n l).2 ≤ 340 := by
      unfold find; dsimp only; rw [asmLen_append]
      have hw0 := findExtWay_len va out store n ctxOffRegionGuess l (l + 20) (l + 1)
      have hw1 := findExtWay_len va out store n ctxOffRegionGuessHi (l + 20) lOut (l + 1)
      omega
    omega

private theorem cmpBody_len (n : Nat) (res : Int32) :
    asmLen (cmpBody n res).1 + asmLen (cmpBody n res).2 ≤ 340 := by
  unfold cmpBody
  dsimp only
  have hfl : ∀ xs : List (List Asm), (∀ x ∈ xs, asmLen x ≤ 24) → asmLen xs.flatten ≤ 24 * xs.length := by
    intro xs hxs
    induction xs with
    | nil => simp
    | cons x xs ih =>
      rw [List.flatten_cons, asmLen_append, List.length_cons, Nat.mul_succ]
      have h1 := hxs x List.mem_cons_self
      have h2 := ih fun y hy => hxs y (List.mem_cons_of_mem _ hy)
      omega
  have hps : (pieces 16 (min n 64)).length ≤ 5 := by
    have := pieces_len 16 (min n 64); omega
  have hone : asmLen (((pieces 16 (min n 64)).zipIdx.map fun (d, i) =>
      [.ins (movupsRm (xmm (i + 1)) rdx (Int32.ofNat d)),
       .ins (movupsRm 7 rcx (Int32.ofNat d)),
       .ins (pcmpeqb (xmm (i + 1)) 7)] ++
      (if i == 0 then [] else [.ins (pand 1 (xmm (i + 1)))])).flatten) ≤ 120 := by
    have h := hfl (((pieces 16 (min n 64)).zipIdx.map fun (d, i) =>
        [.ins (movupsRm (xmm (i + 1)) rdx (Int32.ofNat d)),
         .ins (movupsRm 7 rcx (Int32.ofNat d)),
         .ins (pcmpeqb (xmm (i + 1)) 7)] ++
        (if i == 0 then [] else [.ins (pand 1 (xmm (i + 1)))]))) (fun x hx => by
      rcases List.mem_map.mp hx with ⟨⟨d, i⟩, _, rfl⟩
      rw [asmLen_append]
      have ha := movupsRm_len (xmm (i + 1)) rdx (Int32.ofNat d)
      have hb := movupsRm_len 7 rcx (Int32.ofNat d)
      have hc : (pcmpeqb (xmm (i + 1)) 7).length = 4 := rfl
      have hd : asmLen (if i == 0 then [] else [.ins (pand 1 (xmm (i + 1)))]) ≤ 4 := by
        split <;> simp [asmLen, Asm.len, pand]
      simp only [asmLen, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Asm.len] at hd ⊢
      omega)
    rw [List.length_map, List.length_zipIdx] at h
    omega
  have h1 : asmLen [clearCmp res, .ins (mov64rm rax rdx 0), .ins (xor64rm rax rcx 0), .jcc .ne 71] ≤ 36 := by
    simp only [clearCmp, asmLen, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Asm.len]
    have := mov32mi_len rbp res 0
    have := memOp_len (r := rax) (base := rdx) (disp := 0)
    have := memOp_len (r := rax) (base := rcx) (disp := 0)
    omega
  have h2 : asmLen [.ins (pmovmskb 1), .ins (alu32ri32 .sub rax 0xFFFF), .jcc .ne 70] ≤ 18 := by
    simp only [asmLen, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Asm.len]
    have : (pmovmskb 1).length = 4 := rfl
    have := alu32ri32_len .sub rax 0xFFFF
    omega
  have h3 : asmLen (doneCmp (mov64rr rbx rax)) ≤ 36 := by
    simp only [doneCmp, asmLen, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Asm.len]
    have := memOp_len (r := rsp) (base := rsp) (disp := -96)
    have := memOp_len (r := r9) (base := rsp) (disp := 40)
    have := alu64ri32_len .sub r15 18
    have := alu64ri32_len .add r9 4092
    have : (mov64rr rbx rax).length = 3 := rfl
    have : (ret : List Byte).length = 1 := rfl
    omega
  have h4 : asmLen [.lbl 70, .ins (mov64rm rax rdx 0), .ins (xor64rm rax rcx 0), .jcc .ne 71,
      .ins (alu64ri32 .add rdx 8), .ins (alu64ri32 .add rcx 8), .jmp 70,
      .lbl 71, .ins (bsf64rr rax rax), .ins (shift32imm .shr rax 3),
      .ins (alu64rr .add rdx rax), .ins (alu64rr .add rcx rax),
      .ins (movzx8rm rax rdx 0), .ins (movzx8rm rcx rcx 0), .ins (alu32rr .sub rax rcx)] ≤ 72 := by
    simp only [asmLen, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Asm.len]
    have := memOp_len (r := rax) (base := rdx) (disp := 0)
    have := memOp_len (r := rax) (base := rcx) (disp := 0)
    have := alu64ri32_len .add rdx 8; have := alu64ri32_len .add rcx 8
    have : (bsf64rr rax rax).length = 4 := rfl
    have : (shift32imm .shr rax 3).length = 3 := rfl
    have : (alu64rr .add rdx rax).length = 3 := rfl
    have : (alu64rr .add rcx rax).length = 3 := rfl
    have : (movzx8rm rax rdx 0).length ≤ 6 := by decide
    have : (movzx8rm rcx rcx 0).length ≤ 6 := by decide
    have : (alu32rr .sub rax rcx).length = 2 := rfl
    omega
  have h5 : asmLen (storeCmp res) ≤ 46 := by
    simp only [storeCmp, doneCmp, asmLen, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Asm.len]
    have := memOp_len (r := rax) (base := rbp) (disp := res)
    have := memOp_len (r := rsp) (base := rsp) (disp := -96)
    have := memOp_len (r := r9) (base := rsp) (disp := 40)
    have := alu64ri32_len .sub r15 18
    have := alu64ri32_len .add r9 4092
    have : (movsxd rbx rax).length = 3 := rfl
    have : (ret : List Byte).length = 1 := rfl
    omega
  simp only [asmLen_append]
  have hfst : asmLen [clearCmp res, .ins (mov64rm rax rdx 0), .ins (xor64rm rax rcx 0), .jcc .ne 71] +
      asmLen (((pieces 16 (min n 64)).zipIdx.map fun (d, i) =>
        [.ins (movupsRm (xmm (i + 1)) rdx (Int32.ofNat d)),
         .ins (movupsRm 7 rcx (Int32.ofNat d)),
         .ins (pcmpeqb (xmm (i + 1)) 7)] ++
        (if i == 0 then [] else [.ins (pand 1 (xmm (i + 1)))])).flatten) +
      asmLen [.ins (pmovmskb 1), .ins (alu32ri32 .sub rax 0xFFFF), .jcc .ne 70] +
      asmLen (doneCmp (mov64rr rbx rax)) ≤ 210 :=
    Nat.le_trans (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h1 hone) h2) h3) (by decide)
  exact Nat.le_trans (Nat.add_le_add hfst (Nat.add_le_add h4 h5)) (by decide)

private theorem doneDst_len (u : Nat) : asmLen (doneDst u) ≤ 12 := by
  simp only [doneDst, asmLen, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Asm.len]
  have := alu64ri32_len .sub r15 (Int32.ofNat u)
  have : (mov64rr rbx rdi).length = 3 := rfl
  have : (ret : List Byte).length = 1 := rfl
  omega

private theorem wholeCode_len (k : Kind) (deepest : UInt8) (res : Int32) :
    asmLen (wholeCode k deepest res 0 1) ≤ 1200 := by
  have h_gate : asmLen gate ≤ 30 := by decide +kernel
  have h_depth : asmLen (depth deepest) = 12 := by simp [depth, asmLen, Asm.len, cmpRsp8]
  have h_budget : asmLen (budget k.units) ≤ 13 := by
    simp only [budget, asmLen, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Asm.len]
    have := alu64ri32_len .cmp r15 (Int32.ofNat k.units); omega
  have h_align : asmLen cmpAlign ≤ 20 := by decide +kernel
  have h_copyMove : asmLen copyMove ≤ 400 := by decide +kernel
  have h_setFill : asmLen setFill ≤ 120 := by decide +kernel
  have h_cmpDiff : asmLen cmpDiff ≤ 120 := by decide +kernel
  have h_look1 : asmLen (look rdi rdx 136 20 21) ≤ 60 := by decide +kernel
  have h_look2 : asmLen (look rsi rbx 56 22 23) ≤ 60 := by decide +kernel
  have h_look3 : asmLen (look rdi rdx 136 28 29) ≤ 60 := by decide +kernel
  have h_look4 : asmLen (look rdi rdx 56 24 25) ≤ 60 := by decide +kernel
  have h_look5 : asmLen (look rsi rbx 56 26 27) ≤ 60 := by decide +kernel
  have h_ext1 : asmLen (viaExt rdi rdx 1 20 21) ≤ 40 := by decide +kernel
  have h_ext2 : asmLen (viaExt rsi rbx 0 22 23) ≤ 40 := by decide +kernel
  have h_ext3 : asmLen (viaExt rdi rdx 1 28 29) ≤ 40 := by decide +kernel
  have h_ext4 : asmLen (viaExt rdi rdx 0 24 25) ≤ 40 := by decide +kernel
  have h_ext5 : asmLen (viaExt rsi rbx 0 26 27) ≤ 40 := by decide +kernel
  have h_ent : asmLen [.ins (push64 rax), .ins (movqXmmFromGprBytes 1 rcx),
      .ins (movqXmmFromGprBytes 2 rbx), frame, .ins (alu64ri32 .cmp r8 memLimit), .jcc .ae lMiss] ≤ 40 := by
    decide +kernel
  have h_undo : asmLen [.lbl lMiss, .ins (movqGprFromXmmBytes rcx 1),
      .ins (movqGprFromXmmBytes rbx 2), .ins (pop64 rax), .jmp lOut] ≤ 24 := by
    decide +kernel
  have h_ovw : asmLen [.ins (test64rr r8 r8), .jcc .e lMiss,
      .ins (mov64rr rax rdi), .ins (alu64rr .sub rax rsi), .ins (alu64rr .cmp rax r8), .jcc .b lMiss,
      .ins (mov64rr rax rsi), .ins (alu64rr .sub rax rdi), .ins (alu64rr .cmp rax r8), .jcc .b lMiss] ≤ 48 := by
    decide +kernel
  have h_ge8 : asmLen [.ins (alu64ri32 .cmp r8 8), .jcc .b lMiss] ≤ 16 := by decide +kernel
  have h_lpop : asmLen [.lbl lDone, .ins (alu64ri32 .add rsp 8)] ≤ 8 := by decide +kernel
  have h_lpopSet : asmLen [.lbl lDone, .ins (alu64ri32 .add rsp 8), .ins (alu32ri32 .and rsi 255)] ≤ 16 := by
    decide +kernel
  have h_pop1 : asmLen [.ins (alu64ri32 .add rsp 8)] ≤ 8 := by decide +kernel
  have h_clear : (clearCmp res).len ≤ 12 := mov32mi_len rbp res 0
  have h_store : asmLen (storeCmp res) ≤ 46 := by
    simp only [storeCmp, doneCmp, asmLen, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Asm.len]
    have := memOp_len (r := rax) (base := rbp) (disp := res)
    have := memOp_len (r := rsp) (base := rsp) (disp := -96)
    have := memOp_len (r := r9) (base := rsp) (disp := 40)
    have := alu64ri32_len .sub r15 18
    have := alu64ri32_len .add r9 4092
    have : (movsxd rbx rax).length = 3 := rfl
    have : (ret : List Byte).length = 1 := rfl
    omega
  have h_done := doneDst_len k.units
  unfold wholeCode
  cases k
  · simp only [asmLen_append, asmLen_nil]
    omega
  · simp only [asmLen_append, asmLen_nil]
    omega
  · simp only [asmLen_append, asmLen_nil]
    omega
  · simp only [asmLen_append, asmLen_cons, asmLen_nil]
    rw [show (Asm.ins (push64 rax)).len + ((Asm.ins (movqXmmFromGprBytes 1 rcx)).len +
        ((Asm.ins (movqXmmFromGprBytes 2 rbx)).len + (frame.len +
        ((Asm.ins (alu64ri32 .cmp r8 memLimit)).len + ((Asm.jcc .ae lMiss).len + 0))))) =
        asmLen [.ins (push64 rax), .ins (movqXmmFromGprBytes 1 rcx),
          .ins (movqXmmFromGprBytes 2 rbx), frame, .ins (alu64ri32 .cmp r8 memLimit), .jcc .ae lMiss] from rfl]
    rw [show (Asm.ins (alu64ri32 .cmp r8 8)).len + ((Asm.jcc .b lMiss).len + 0) =
        asmLen [.ins (alu64ri32 .cmp r8 8), .jcc .b lMiss] from rfl]
    rw [show (Asm.ins (alu64ri32 .add rsp 8)).len + 0 = asmLen [.ins (alu64ri32 .add rsp 8)] from rfl]
    rw [show (Asm.lbl lMiss).len + ((Asm.ins (movqGprFromXmmBytes rcx 1)).len +
        ((Asm.ins (movqGprFromXmmBytes rbx 2)).len + ((Asm.ins (pop64 rax)).len + ((Asm.jmp lOut).len + 0)))) =
        asmLen [.lbl lMiss, .ins (movqGprFromXmmBytes rcx 1),
          .ins (movqGprFromXmmBytes rbx 2), .ins (pop64 rax), .jmp lOut] from rfl]
    omega

theorem code_len_le (k : Key) (deepest : UInt8) (bias : Nat) :
    asmLen (code k deepest bias 0 1) ≤ 1450 := by
  have h_gate : asmLen gate ≤ 30 := by decide +kernel
  have h_depth : asmLen (depth deepest) = 12 := by simp [depth, asmLen, Asm.len, cmpRsp8]
  have h_budget : asmLen (budget k.kind.units) ≤ 13 := by
    simp only [budget, asmLen, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Asm.len]
    have := alu64ri32_len .cmp r15 (Int32.ofNat k.kind.units); omega
  have h_align : asmLen cmpAlign ≤ 20 := by decide +kernel
  have h_done := doneDst_len k.kind.units
  have h_ov : ∀ i32 : Int32, asmLen (overlap i32) ≤ 26 := fun i32 => by
    simp only [overlap, asmLen, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Asm.len]
    have := alu64ri32_len .add rax (i32 - 1); have := alu64ri32_len .cmp rax (2 * i32 - 2)
    have : (mov64rr rax rdi).length = 3 := rfl
    have : (alu64rr .sub rax rsi).length = 3 := rfl
    omega
  unfold code
  dsimp only
  split
  · exact Nat.le_trans (wholeCode_len k.kind deepest _) (by decide)
  · cases hk : k.kind
    · simp only [asmLen_append, h_gate, h_depth]
      have hf1 := find_len rdi rdx k.dst true (Int32.ofNat k.len.toNat) 80
      have hf2 := find_len rsi rcx k.src false (Int32.ofNat k.len.toNat) 82
      have hm := moveBody_len k.len.toNat
      have ho : asmLen (if k.apart then [] else overlap (Int32.ofNat k.len.toNat)) ≤ 26 := by
        split
        · simp
        · exact h_ov _
      rw [hk] at h_budget h_done
      omega
    · simp only [asmLen_append, h_gate, h_depth]
      have hf1 := find_len rdi rdx k.dst true (Int32.ofNat k.len.toNat) 80
      have hf2 := find_len rsi rcx k.src false (Int32.ofNat k.len.toNat) 82
      have hm := moveBody_len k.len.toNat
      have ho : asmLen (if k.apart then [] else overlap (Int32.ofNat k.len.toNat)) ≤ 26 := by
        split
        · simp
        · exact h_ov _
      rw [hk] at h_budget h_done
      omega
    · simp only [asmLen_append, h_gate, h_depth]
      have hf1 := find_len rdi rdx k.dst true (Int32.ofNat k.len.toNat) 80
      have hs := setBody_len k.len.toNat k.fill
      rw [hk] at h_budget h_done
      omega
    · simp only [asmLen_append, h_gate, h_depth, h_align]
      have hf1 := find_len rdi rdx k.dst false (Int32.ofNat k.len.toNat) 80
      have hf2 := find_len rsi rcx k.src false (Int32.ofNat k.len.toNat) 82
      have hc := cmpBody_len k.len.toNat (Int32.ofNat (4092 + bias))
      rw [hk] at h_budget
      omega

/-- Every emitted wrapper memory routine fits inside the `1536`-byte shared-stub budget. -/
theorem memCall_size_le (b : CodeBuf) (k : Key) (deepest : UInt8) (bias : Nat)
    (load store pro : UInt32) :
    (emit b k deepest bias load store pro).bytes.size ≤ b.bytes.size + 1536 := by
  rw [emit_size]
  have := code_len_le k deepest bias
  omega

#trjitt_verify_axioms memCall_emits
#trjitt_verify_axioms memCall_callees
#trjitt_verify_axioms memCall_size_le

end Trjitt.Backend.X64MemCall
