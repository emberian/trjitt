import Trjitt.Backend.X64ColdList

/-!
# The emitter writes the listed stepper
-/

namespace Trjitt.Backend.X64ColdSim

open BitVec ZellicX86 ZellicX86.Decode Trjitt.Sbpf Trjitt.Ir
open Trjitt.Tactics Trjitt.Tactics.ZellicX86Sim Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Encoder Trjitt.Emit.X64Step Trjitt.Emit.X64Stepper
open Trjitt.Backend Trjitt.Backend.X64IsaLemmas
open Trjitt.Backend.X64CodeBuf Trjitt.Backend.X64EmitOps Trjitt.Backend.X64Emit
open Trjitt.Backend.X64Proofs Trjitt.Backend.X64ColdStepper Trjitt.Backend.ColdOp
open Trjitt.Backend.X64CallKit Trjitt.Backend.X64OpSimCall
open Trjitt.Backend.TargetCfgSim Trjitt.Backend.CodeSep
open Trjitt.Backend.X64SliceSim Trjitt.Backend.X64BranchSites Trjitt.Backend.X64OpSimTrap

set_option maxHeartbeats 2000000
set_option maxRecDepth 16384

/-- `EL` from an emission that is only known by its result. -/
theorem EL.trans {n c c' : Nat} {p q r : CodeBuf × Array UInt32} {xs ys : List L} (h : EL n p q xs c)
    (h' : EL n q r ys c') : EL n p r (xs ++ ys) c' := ⟨h.out.trans h'.out, h'.size⟩

theorem EL.cast {n c c' : Nat} {p q : CodeBuf × Array UInt32} {xs ys : List L} (h : EL n p q xs c)
    (e : xs = ys) (e' : c = c') : EL n p q ys c' := e ▸ e' ▸ h

section

variable {n : Nat} {p : CodeBuf × Array UInt32}

/-- A dispatch case: its tag, its body and what the body appends. -/
structure Case where
  tag  : UInt8
  body : CodeBuf → CodeBuf
  ys   : List Item

def Case.Ok (x : Case) : Prop := ∀ b, Emits b (x.body b) x.ys

/-- Cases emitted one behind the other, with the same exit. -/
def runCases (done : UInt32) (q : CodeBuf × Array UInt32) (l : List Case) : CodeBuf × Array UInt32 :=
  l.foldl (fun q x => emitX64ColdCase q x.tag x.body done) q

theorem runCases_el (done : UInt32) (l : List Case) (hl : ∀ x ∈ l, x.Ok) :
    ∀ {q : CodeBuf × Array UInt32} {xs : List L} {c : Nat}, EL n p q xs c →
      EL n p (runCases done q l) (xs ++ casesL n done c (l.map fun x => (x.tag, x.ys))) (c + l.length) := by
  induction l with
  | nil => intro q xs c h; exact h.cast (by simp [casesL]) rfl
  | cons x l ih =>
    intro q xs c h
    haveI : ∀ b, Em b (x.body b) x.ys := fun b => ⟨hl x List.mem_cons_self b⟩
    haveI := h
    have h1 : EL n p (emitX64ColdCase q x.tag x.body done) (xs ++ caseL n c x.tag x.ys done) (c + 1) := inferInstance
    exact (ih (fun y hy => hl y (List.mem_cons_of_mem _ hy)) h1).cast
      (by simp only [List.map_cons, casesL, List.append_assoc]) (by simp only [List.length_cons]; omega)

/-- Close `Emits b (body b) ys` for one case. -/
macro "caseok" : tactic => `(tactic|
  (intro b; try dsimp only
   refine Emits.via ?_; simp only [List.append_assoc, List.cons_append, List.nil_append] <;> rfl))

def sdivHead (tag : UInt8) (w32 : Bool) (z v next idv : UInt32) (b : CodeBuf) : CodeBuf :=
  let b := emitAlu32ri32 b .cmp rax (Int32.ofInt tag.toNat)
  let b := emitJccFixup b .ne next
  let b := if w32 then emitTest32rr b r13 r13 else emitTest64rr b r13 r13
  let b := emitJccFixup b .e z
  let b := if w32 then emitAlu32ri32 b .cmp r13 (-1) else emitAlu64ri32 b .cmp r13 (-1)
  let b := emitJccFixup b .ne idv
  let b := if w32 then emitAlu32ri32 b .cmp r12 (Int32.ofUInt32 0x80000000)
    else emitAlu64rr (emitMov64ri b rax 0x8000000000000000) .cmp r12 rax
  emitJccFixup b .e v

def sdivTail (w32 m : Bool) (l : UInt32) (b : CodeBuf) : CodeBuf :=
  let b := if w32 then emitMov32rr b rax r12 else emitMov64rr b rax r12
  let b := if w32 then emitCdq b else emitCqo b
  let b := if w32 then emitIdiv32 b r13 else emitIdiv64 b r13
  let b := if w32 then emitMov32rr b r12 (if m then rdx else rax) else emitMov64rr b r12 (if m then rdx else rax)
  emitJmpFixup b l

/-- `emitSignedDivMod64` and `emitSignedDivMod32` of the emitter. -/
def sdivCase (q : CodeBuf × Array UInt32) (tag : UInt8) (w32 m : Bool) (l z v : UInt32) : CodeBuf × Array UInt32 :=
  let next := q.2.size.toUInt32
  let idv := (q.2.push 0).size.toUInt32
  let r := (sdivHead tag w32 z v next idv q.1).recordTarget ((q.2.push 0).push 0) idv
  (sdivTail w32 m l r.1).recordTarget r.2 next

theorem sdiv_el {q : CodeBuf × Array UInt32} {xs : List L} {c : Nat} (h : EL n p q xs c) (tag : UInt8)
    (w32 m : Bool) (l z v : UInt32) :
    EL n p (sdivCase q tag w32 m l z v) (xs ++ sdivL n c tag w32 m z v l) (c + 2) := by
  obtain ⟨b, o⟩ := q
  have hs : o.size = n + c := h.size
  unfold sdivCase
  dsimp only
  rw [Array.size_push, hs, show n + c + 1 = n + (c + 1) from rfl]
  have h1 := el_alloc (el_alloc h)
  have eh : ∀ b, Emits b (sdivHead tag w32 z v (lid n c) (lid n (c + 1)) b)
      ([.ins (alu32ri32 .cmp rax (Int32.ofInt tag.toNat)), jc .ne (lid n c),
        .ins (if w32 then test32rr r13 r13 else test64rr r13 r13), jc .e z,
        .ins (if w32 then alu32ri32 .cmp r13 (-1) else alu64ri32 .cmp r13 (-1)), jc .ne (lid n (c + 1))] ++
      (if w32 then [.ins (alu32ri32 .cmp r12 (Int32.ofUInt32 0x80000000))]
        else [.ins (mov64ri rax 0x8000000000000000), .ins (alu64rr .cmp r12 rax)]) ++ [jc .e v]) := by
    unfold sdivHead
    cases w32 <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> caseok
  have et : ∀ b, Emits b (sdivTail w32 m l b)
      [.ins (if w32 then mov32rr rax r12 else mov64rr rax r12), .ins (if w32 then cdq else cqo),
       .ins (if w32 then idiv32 r13 else idiv64 r13),
       .ins (if w32 then mov32rr r12 (if m then rdx else rax) else mov64rr r12 (if m then rdx else rax)), jm l] := by
    unfold sdivTail
    cases w32 <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> caseok
  have h2 := el_mark (⟨h1.out.items (eh b), h1.size⟩ : EL n p (_, (o.push 0).push 0) _ (c + 1 + 1)) (c + 1)
  rw [CodeBuf.recordTarget_eq] at h2 ⊢
  have h3 := el_mark (⟨h2.out.items (et _), h2.size⟩ : EL n p (_, _) _ (c + 1 + 1)) c
  exact h3.cast (by cases w32 <;> simp [sdivL]) rfl

/-! ### The groups of cases -/

def grp64a (z : UInt32) : List Case :=
  [⟨coldOpcAdd64, fun b => emitAlu64rr b .add r12 r13, [.ins (alu64rr .add r12 r13)]⟩,
   ⟨coldOpcSub64, fun b => emitAlu64rr b .sub r12 r13, [.ins (alu64rr .sub r12 r13)]⟩,
   ⟨coldOpcSub64Rev, fun b => emitMov64rr (emitAlu64rr (emitMov64rr b rdx r13) .sub rdx r12) r12 rdx,
     [.ins (mov64rr rdx r13), .ins (alu64rr .sub rdx r12), .ins (mov64rr r12 rdx)]⟩,
   ⟨coldOpcMul64, fun b => emitImul64rr b r12 r13, [.ins (imul64rr r12 r13)]⟩,
   ⟨coldOpcDiv64, fun b => emitMov64rr (emitDiv64 (emitAlu32rr (emitMov64rr (emitJccFixup (emitTest64rr b r13 r13) .e z)
     rax r12) .xor rdx rdx) r13) r12 rax, udiv64 r13 rax z⟩,
   ⟨coldOpcDiv64Zext, fun b => emitMov64rr (emitDiv64 (emitAlu32rr (emitMov64rr (emitJccFixup (emitTest64rr b r14 r14) .e z)
     rax r12) .xor rdx rdx) r14) r12 rax, udiv64 r14 rax z⟩,
   ⟨coldOpcOr64, fun b => emitAlu64rr b .or r12 r13, [.ins (alu64rr .or r12 r13)]⟩,
   ⟨coldOpcAnd64, fun b => emitAlu64rr b .and r12 r13, [.ins (alu64rr .and r12 r13)]⟩,
   ⟨coldOpcLsh64, fun b => emitShift64cl (emitMov32rr b rcx r13) .shl r12, [.ins (mov32rr rcx r13), .ins (shift64cl .shl r12)]⟩,
   ⟨coldOpcRsh64, fun b => emitShift64cl (emitMov32rr b rcx r13) .shr r12, [.ins (mov32rr rcx r13), .ins (shift64cl .shr r12)]⟩,
   ⟨coldOpcNeg64, fun b => emitNeg64 b r12, [.ins (neg64 r12)]⟩,
   ⟨coldOpcMod64, fun b => emitMov64rr (emitDiv64 (emitAlu32rr (emitMov64rr (emitJccFixup (emitTest64rr b r13 r13) .e z)
     rax r12) .xor rdx rdx) r13) r12 rdx, udiv64 r13 rdx z⟩,
   ⟨coldOpcMod64Zext, fun b => emitMov64rr (emitDiv64 (emitAlu32rr (emitMov64rr (emitJccFixup (emitTest64rr b r14 r14) .e z)
     rax r12) .xor rdx rdx) r14) r12 rdx, udiv64 r14 rdx z⟩,
   ⟨coldOpcXor64, fun b => emitAlu64rr b .xor r12 r13, [.ins (alu64rr .xor r12 r13)]⟩,
   ⟨coldOpcMov64, fun b => emitMov64rr b r12 r13, [.ins (mov64rr r12 r13)]⟩,
   ⟨coldOpcArsh64, fun b => emitShift64cl (emitMov32rr b rcx r13) .sar r12, [.ins (mov32rr rcx r13), .ins (shift64cl .sar r12)]⟩]

def grp64b : List Case :=
  [⟨coldOpcHor64, fun b => emitAlu64rr (emitShift64imm (emitMov64rr b rdx r14) .shl rdx 32) .or r12 rdx,
     [.ins (mov64rr rdx r14), .ins (shift64imm .shl rdx 32), .ins (alu64rr .or r12 rdx)]⟩,
   ⟨coldOpcUhmul64, fun b => emitMov64rr (emitMul64 (emitCmovcc64rr (emitTest32ri32 (emitMov64rr (emitMov64rr b rax r12)
      rcx r13) r10 0x80) .e rcx r14) rcx) r12 rdx,
     [.ins (mov64rr rax r12), .ins (mov64rr rcx r13), .ins (test32ri32 r10 0x80), .ins (cmovcc64rr .e rcx r14),
      .ins (mul64 rcx), .ins (mov64rr r12 rdx)]⟩,
   ⟨coldOpcShmul64, fun b => emitMov64rr (emitImul64Wide (emitMov64rr b rax r12) r13) r12 rdx,
     [.ins (mov64rr rax r12), .ins (imul64Wide r13), .ins (mov64rr r12 rdx)]⟩]

def grp32 (z : UInt32) : List Case :=
  [⟨coldOpcAdd32, fun b => emitAlu32rr b .add r12 r13, [.ins (alu32rr .add r12 r13)]⟩,
   ⟨coldOpcSub32, fun b => emitAlu32rr b .sub r12 r13, [.ins (alu32rr .sub r12 r13)]⟩,
   ⟨coldOpcSub32Rev, fun b => emitMov32rr (emitAlu32rr (emitMov32rr b rdx r13) .sub rdx r12) r12 rdx,
     [.ins (mov32rr rdx r13), .ins (alu32rr .sub rdx r12), .ins (mov32rr r12 rdx)]⟩,
   ⟨coldOpcMul32, fun b => emitImul32rr b r12 r13, [.ins (imul32rr r12 r13)]⟩,
   ⟨coldOpcDiv32, fun b => emitMov32rr (emitDiv32 (emitAlu32rr (emitMov32rr (emitJccFixup (emitTest32rr b r13 r13) .e z)
     rax r12) .xor rdx rdx) r13) r12 rax, udiv32 rax z⟩,
   ⟨coldOpcOr32, fun b => emitAlu32rr b .or r12 r13, [.ins (alu32rr .or r12 r13)]⟩,
   ⟨coldOpcAnd32, fun b => emitAlu32rr b .and r12 r13, [.ins (alu32rr .and r12 r13)]⟩,
   ⟨coldOpcLsh32, fun b => emitShift32cl (emitMov32rr b rcx r13) .shl r12, [.ins (mov32rr rcx r13), .ins (shift32cl .shl r12)]⟩,
   ⟨coldOpcRsh32, fun b => emitShift32cl (emitMov32rr b rcx r13) .shr r12, [.ins (mov32rr rcx r13), .ins (shift32cl .shr r12)]⟩,
   ⟨coldOpcNeg32, fun b => emitNeg32 b r12, [.ins (neg32 r12)]⟩,
   ⟨coldOpcMod32, fun b => emitMov32rr (emitDiv32 (emitAlu32rr (emitMov32rr (emitJccFixup (emitTest32rr b r13 r13) .e z)
     rax r12) .xor rdx rdx) r13) r12 rdx, udiv32 rdx z⟩,
   ⟨coldOpcXor32, fun b => emitAlu32rr b .xor r12 r13, [.ins (alu32rr .xor r12 r13)]⟩,
   ⟨coldOpcMov32, fun b => emitMov32rr b r12 r13, [.ins (mov32rr r12 r13)]⟩,
   ⟨coldOpcArsh32, fun b => emitShift32cl (emitMov32rr b rcx r13) .sar r12, [.ins (mov32rr rcx r13), .ins (shift32cl .sar r12)]⟩]

def grpMemA : List Case := [⟨coldOpcNop, fun b => b, []⟩]
def grpMemB : List Case :=
  [⟨coldOpcLddw, fun b => emitAlu64ri32 (emitMov64mr (emitLea64Sib (emitMov64rm b r12 rdx 8) rdx rbx r11
      ⟨3, by decide⟩ 0) rdx 0 r12) .add rsi 2,
     [.ins (mov64rm r12 rdx 8), .ins (lea64Sib rdx rbx r11 ⟨3, by decide⟩ 0), .ins (mov64mr rdx 0 r12),
      .ins (alu64ri32 .add rsi 2)]⟩]
def grpEnd1 : List Case :=
  [⟨coldOpcLe16, fun b => emitMovzx16_64 b r12 r12, [.ins (movzx16_64 r12 r12)]⟩,
   ⟨coldOpcLe32, fun b => emitMov32rr b r12 r12, [.ins (mov32rr r12 r12)]⟩]
def grpLe64 : List Case := [⟨coldOpcLe64, fun b => b, []⟩]
def grpEnd2 : List Case :=
  [⟨coldOpcBe16, fun b => emitMovzx16_64 (emitRor16imm b r12 8) r12 r12, [.ins (ror16imm r12 8), .ins (movzx16_64 r12 r12)]⟩,
   ⟨coldOpcBe32, fun b => emitBswap32 b r12, [.ins (bswap32 r12)]⟩,
   ⟨coldOpcBe64, fun b => emitBswap64 b r12, [.ins (bswap64 r12)]⟩]
def grpLd (av tl : UInt32) : List Case :=
  [⟨coldOpcLdx1, ldBody .b1 av tl, ldxItems .b1 av tl⟩, ⟨coldOpcLdx2, ldBody .b2 av tl, ldxItems .b2 av tl⟩,
   ⟨coldOpcLdx4, ldBody .b4 av tl, ldxItems .b4 av tl⟩, ⟨coldOpcLdx8, ldBody .b8 av tl, ldxItems .b8 av tl⟩]
def grpSt (av ts : UInt32) : List Case :=
  [⟨coldOpcSt1, stBody .b1 av ts, stItems .b1 av ts⟩, ⟨coldOpcSt2, stBody .b2 av ts, stItems .b2 av ts⟩,
   ⟨coldOpcSt4, stBody .b4 av ts, stItems .b4 av ts⟩, ⟨coldOpcSt8, stBody .b8 av ts, stItems .b8 av ts⟩]

/-- Check a literal group case by case. -/
macro "grpok" : tactic => `(tactic|
  (simp only [List.forall_mem_cons]
   repeat' (first | refine And.intro ?_ ?_ | exact fun _ h => absurd h List.not_mem_nil)
   all_goals caseok))

theorem grp64a_ok (z : UInt32) : ∀ x ∈ grp64a z, x.Ok := by unfold grp64a udiv64; grpok
theorem grp64b_ok : ∀ x ∈ grp64b, x.Ok := by unfold grp64b; grpok
theorem grp32_ok (z : UInt32) : ∀ x ∈ grp32 z, x.Ok := by unfold grp32 udiv32; grpok
theorem grpMem_ok : ∀ x ∈ grpMemA ++ grpMemB ++ grpEnd1 ++ grpLe64 ++ grpEnd2, x.Ok := by
  unfold grpMemA grpMemB grpEnd1 grpLe64 grpEnd2
  simp only [List.cons_append, List.nil_append]
  grpok

theorem ldBody_emits (w : MemWidth) (av tl : UInt32) (b : CodeBuf) : Emits b (ldBody w av tl b) (ldxItems w av tl) :=
  (em_ld w av tl b).out

theorem grpLd_ok (av tl : UInt32) : ∀ x ∈ grpLd av tl, x.Ok := by
  unfold grpLd
  simp only [List.forall_mem_cons]
  exact ⟨ldBody_emits .b1 av tl, ldBody_emits .b2 av tl, ldBody_emits .b4 av tl, ldBody_emits .b8 av tl,
    fun _ h => absurd h List.not_mem_nil⟩

theorem stBody_emits (w : MemWidth) (av ts : UInt32) (b : CodeBuf) : Emits b (stBody w av ts b) (stItems w av ts) :=
  (em_st w av ts b).out

theorem grpSt_ok (av ts : UInt32) : ∀ x ∈ grpSt av ts, x.Ok := by
  unfold grpSt
  simp only [List.forall_mem_cons]
  exact ⟨stBody_emits .b1 av ts, stBody_emits .b2 av ts, stBody_emits .b4 av ts, stBody_emits .b8 av ts,
    fun _ h => absurd h List.not_mem_nil⟩

/-- The closure of `emitX64ColdAlu64Cases`. -/
def sdiv64Raw (l z v : UInt32) (s : CodeBuf × Array UInt32) (tag : UInt8) (isMod : Bool) : CodeBuf × Array UInt32 :=
    let (bIn, oIn) := s
    let (nextLbl, o1) := allocLbl oIn
    let (doIdivLbl, o2) := allocLbl o1
    let b := emitAlu32ri32 bIn .cmp rax (Int32.ofInt tag.toNat)
    let b := emitJccFixup b .ne nextLbl
    let b := emitTest64rr b r13 r13
    let b := emitJccFixup b .e z
    let b := emitAlu64ri32 b .cmp r13 (-1)
    let b := emitJccFixup b .ne doIdivLbl
    let b := emitMov64ri b rax 0x8000000000000000
    let b := emitAlu64rr b .cmp r12 rax
    let b := emitJccFixup b .e v
    let (b, o2) := b.recordTarget o2 doIdivLbl
    let b := emitMov64rr b rax r12
    let b := emitCqo b
    let b := emitIdiv64 b r13
    let b := emitMov64rr b r12 (if isMod then rdx else rax)
    let b := emitJmpFixup b l
    b.recordTarget o2 nextLbl

/-- The closure of `emitX64ColdAlu32Cases`. -/
def sdiv32Raw (l z v : UInt32) (s : CodeBuf × Array UInt32) (tag : UInt8) (isMod : Bool) : CodeBuf × Array UInt32 :=
    let (bIn, oIn) := s
    let (nextLbl, o1) := allocLbl oIn
    let (doIdivLbl, o2) := allocLbl o1
    let b := emitAlu32ri32 bIn .cmp rax (Int32.ofInt tag.toNat)
    let b := emitJccFixup b .ne nextLbl
    let b := emitTest32rr b r13 r13
    let b := emitJccFixup b .e z
    let b := emitAlu32ri32 b .cmp r13 (-1)
    let b := emitJccFixup b .ne doIdivLbl
    let b := emitAlu32ri32 b .cmp r12 (Int32.ofUInt32 0x80000000)
    let b := emitJccFixup b .e v
    let (b, o2) := b.recordTarget o2 doIdivLbl
    let b := emitMov32rr b rax r12
    let b := emitCdq b
    let b := emitIdiv32 b r13
    let b := emitMov32rr b r12 (if isMod then rdx else rax)
    let b := emitJmpFixup b l
    b.recordTarget o2 nextLbl

theorem sdiv64Raw_eq (l z v : UInt32) (s : CodeBuf × Array UInt32) (tag : UInt8) (m : Bool) :
    sdiv64Raw l z v s tag m = sdivCase s tag false m l z v := by
  obtain ⟨b, o⟩ := s
  simp only [sdiv64Raw, sdivCase, sdivHead, sdivTail, allocLbl, CodeBuf.recordTarget_eq, Bool.false_eq_true, ↓reduceIte]

theorem sdiv32Raw_eq (l z v : UInt32) (s : CodeBuf × Array UInt32) (tag : UInt8) (m : Bool) :
    sdiv32Raw l z v s tag m = sdivCase s tag true m l z v := by
  obtain ⟨b, o⟩ := s
  simp only [sdiv32Raw, sdivCase, sdivHead, sdivTail, allocLbl, CodeBuf.recordTarget_eq, ↓reduceIte]

theorem alu64_eq (q : CodeBuf × Array UInt32) (l z v : UInt32) : emitX64ColdAlu64Cases q l z v =
    runCases l (sdivCase (sdivCase (runCases l q (grp64a z)) coldOpcSdiv64 false false l z v)
      coldOpcSmod64 false true l z v) grp64b := by
  rw [← sdiv64Raw_eq, ← sdiv64Raw_eq]
  simp only [runCases, grp64a, grp64b, List.foldl]
  unfold emitX64ColdAlu64Cases
  rfl

theorem alu32_eq (q : CodeBuf × Array UInt32) (l z v : UInt32) : emitX64ColdAlu32Cases q l z v =
    sdivCase (sdivCase (runCases l q (grp32 z)) coldOpcSdiv32 true false l z v)
      coldOpcSmod32 true true l z v := by
  rw [← sdiv32Raw_eq, ← sdiv32Raw_eq]
  simp only [runCases, grp32, List.foldl]
  unfold emitX64ColdAlu32Cases
  rfl

/-- The body of the emitter's store case. -/
def stRaw (av ts : UInt32) (w : MemWidth) (b : CodeBuf) : CodeBuf :=
      let b := emitMov64rr b rax r12
      let b := emitAlu64rr b .add rax rbp
      let b := emitMov64rr b rdx rax
      let b := emitMov32ri b rcx w.bytes.toUInt32
      let b := emitMov32ri b r14 w.bytes.toUInt32
      let b := emitAlu64ri32 b .cmp r8 1
      let jbePreOff := b.bytes.size
      let b := emitJccRel8 b .be 0
      let b := emitAlu64rr b .add x64Cu r9
      let afterPreOff := b.bytes.size
      let preDelta : Int := (afterPreOff : Int) - ((jbePreOff + 2 : Nat) : Int)
      let b := b.withBytes fun bytes => bytes.set! (jbePreOff + 1) (Int8.ofInt preDelta).toUInt8
      let b := emitCallFixup b ts
      let b := emitAlu64ri32 b .cmp r8 1
      let jbePostOff := b.bytes.size
      let b := emitJccRel8 b .be 0
      let b := emitAlu64rr b .sub x64Cu r9
      let afterPostOff := b.bytes.size
      let postDelta : Int := (afterPostOff : Int) - ((jbePostOff + 2 : Nat) : Int)
      let b := b.withBytes fun bytes => bytes.set! (jbePostOff + 1) (Int8.ofInt postDelta).toUInt8
      let b := emitTest64rr b rax rax
      let b := emitJccFixup b .e av
      match w with
      | .b1 => emitMov8mr b rax 0 r13
      | .b2 => emitMov16mr b rax 0 r13
      | .b4 => emitMov32mr b rax 0 r13
      | .b8 => emitMov64mr b rax 0 r13

def ldRaw (av tl : UInt32) (w : MemWidth) (b : CodeBuf) : CodeBuf :=
  let b := emitMov64rr b rax r13
  let b := emitAlu64rr b .add rax rbp
  let b := emitMov64rr b rdx rax
  let b := emitMov32ri b rcx w.bytes.toUInt32
  let b := emitMov32ri b r14 w.bytes.toUInt32
  let b := emitAlu64ri32 b .cmp r8 1
  let jbePreOff := b.bytes.size
  let b := emitJccRel8 b .be 0
  let b := emitAlu64rr b .add x64Cu r9
  let afterPreOff := b.bytes.size
  let preDelta : Int := (afterPreOff : Int) - ((jbePreOff + 2 : Nat) : Int)
  let b := b.withBytes fun bytes => bytes.set! (jbePreOff + 1) (Int8.ofInt preDelta).toUInt8
  let b := emitCallFixup b tl
  let b := emitAlu64ri32 b .cmp r8 1
  let jbePostOff := b.bytes.size
  let b := emitJccRel8 b .be 0
  let b := emitAlu64rr b .sub x64Cu r9
  let afterPostOff := b.bytes.size
  let postDelta : Int := (afterPostOff : Int) - ((jbePostOff + 2 : Nat) : Int)
  let b := b.withBytes fun bytes => bytes.set! (jbePostOff + 1) (Int8.ofInt postDelta).toUInt8
  let b := emitTest64rr b rax rax
  let b := emitJccFixup b .e av
  match w with
  | .b1 => emitMovzx8rm b r12 rax 0
  | .b2 => emitMovzx16rm b r12 rax 0
  | .b4 => emitMov32rm b r12 rax 0
  | .b8 => emitMov64rm b r12 rax 0

theorem ldRaw_eq (av tl : UInt32) (w : MemWidth) : ldRaw av tl w = ldBody w av tl := by
  funext b
  simp only [ldRaw, ldBody, stCall, Bool.false_eq_true, ↓reduceIte]
  cases w <;> rfl

theorem stRaw_eq (av ts : UInt32) (w : MemWidth) : stRaw av ts w = stBody w av ts := by
  funext b
  simp only [stRaw, stBody, stCall, Bool.false_eq_true, ↓reduceIte]
  cases w <;> rfl

theorem mem_eq (q : CodeBuf × Array UInt32) (l1 l2 l3 l4 l5 l6 l7 : UInt32) :
    emitX64ColdMemAndEndianCases q l1 l2 l3 l4 l5 l6 l7 =
      runCases l3 (runCases l2 (runCases l2 (runCases l3 (runCases l2 (runCases l1 (runCases l3 q grpMemA) grpMemB)
        grpEnd1) grpLe64) grpEnd2) (grpLd l4 l6)) (grpSt l5 l7) := by
  simp only [runCases, grpMemA, grpMemB, grpEnd1, grpLe64, grpEnd2, grpLd, grpSt, List.foldl, ← ldRaw_eq, ← stRaw_eq]
  unfold emitX64ColdMemAndEndianCases
  rfl

variable {q : CodeBuf × Array UInt32} {xs : List L} {c : Nat}

theorem alu64_el (h : EL n p q xs c) (l z v : UInt32) :
    EL n p (emitX64ColdAlu64Cases q l z v) (xs ++ alu64L n c l z v) (c + 23) := by
  rw [alu64_eq]
  exact (runCases_el l _ grp64b_ok (sdiv_el (sdiv_el (runCases_el l _ (grp64a_ok z) h) coldOpcSdiv64 false false l z v)
    coldOpcSmod64 false true l z v)).cast (by simp only [alu64L, List.append_assoc]; rfl) rfl

theorem alu32_el (h : EL n p q xs c) (l z v : UInt32) :
    EL n p (emitX64ColdAlu32Cases q l z v) (xs ++ alu32L n c l z v) (c + 18) := by
  rw [alu32_eq]
  exact (sdiv_el (sdiv_el (runCases_el l _ (grp32_ok z) h) coldOpcSdiv32 true false l z v)
    coldOpcSmod32 true true l z v).cast (by simp only [alu32L, List.append_assoc]; rfl) rfl

theorem mem_el (h : EL n p q xs c) (l1 l2 l3 l4 l5 l6 l7 : UInt32) :
    EL n p (emitX64ColdMemAndEndianCases q l1 l2 l3 l4 l5 l6 l7) (xs ++ memL n c l1 l2 l3 l4 l5 l6 l7) (c + 16) := by
  rw [mem_eq]
  have ok := grpMem_ok
  simp only [List.forall_mem_append] at ok
  obtain ⟨⟨⟨⟨o1, o2⟩, o3⟩, o4⟩, o5⟩ := ok
  exact (runCases_el l3 _ (grpSt_ok l5 l7) (runCases_el l2 _ (grpLd_ok l4 l6) (runCases_el l2 _ o5 (runCases_el l3 _ o4
    (runCases_el l2 _ o3 (runCases_el l1 _ o2 (runCases_el l3 _ o1 h))))))).cast
      (by simp only [memL, List.append_assoc]; rfl) rfl

/-! ### Mid-block cases -/

def condCases (w32 : Bool) (taken : UInt32) : List Case :=
  ⟨3, fun b => emitJccFixup (if w32 then emitTest32rr b r12 r13 else emitTest64rr b r12 r13) .ne taken,
    [.ins (if w32 then test32rr r12 r13 else test64rr r12 r13), jc .ne taken]⟩ ::
  ([(0, X64Cond.e), (1, .a), (2, .ae), (4, .ne), (5, .g), (6, .ge), (7, .b), (8, .be), (9, .l), (10, .le)].map
    fun x : UInt8 × X64Cond => ⟨x.1, fun b => emitJccFixup (if w32 then emitAlu32rr b .cmp r12 r13 else
      emitAlu64rr b .cmp r12 r13) x.2 taken, [.ins (if w32 then alu32rr .cmp r12 r13 else alu64rr .cmp r12 r13), jc x.2 taken]⟩)

theorem condCases_ok (w32 : Bool) (taken : UInt32) : ∀ x ∈ condCases w32 taken, x.Ok := by
  unfold condCases
  cases w32 <;> simp only [List.map_cons, List.map_nil, Bool.false_eq_true, ↓reduceIte] <;> grpok

theorem condCases_tab (w32 : Bool) (taken : UInt32) :
    (condCases w32 taken).map (fun x => (x.tag, x.ys)) = condTab w32 taken := by
  cases w32 <;> rfl

def jccDisp (q : CodeBuf × Array UInt32) (w32 : Bool) (taken nottaken : UInt32) : CodeBuf × Array UInt32 :=
  let r := runCases nottaken (emitCmovcc64rr (emitTest32ri32 (emitMov32rr q.1 rax rcx) r10 0x80) .ne rax r14, q.2)
    (condCases w32 taken)
  (emitJmpFixup r.1 nottaken, r.2)

/-- The `.set` test of `emitX64ColdJccDispatch`. -/
def setRaw (is32 : Bool) (t nt : UInt32) (b : CodeBuf) (o : Array UInt32) : CodeBuf × Array UInt32 :=
  let (lblNotSet, o) := allocLbl o
  let b := emitAlu32ri32 b .cmp rax 3
  let b := emitJccFixup b .ne lblNotSet
  let b := if is32 then emitTest32rr b r12 r13 else emitTest64rr b r12 r13
  let b := emitJccFixup b .ne t
  let b := emitJmpFixup b nt
  b.recordTarget o lblNotSet

/-- One step of the fold in `emitX64ColdJccDispatch`. -/
def condRaw (is32 : Bool) (t nt : UInt32) : CodeBuf × Array UInt32 → UInt8 × X64Cond → CodeBuf × Array UInt32 :=
  fun (bCur, oCur) (code, cc) =>
    let (nextLbl, o1) := allocLbl oCur
    let b1 := emitAlu32ri32 bCur .cmp rax (Int32.ofInt code.toNat)
    let b2 := emitJccFixup b1 .ne nextLbl
    let b3 := if is32 then emitAlu32rr b2 .cmp r12 r13 else emitAlu64rr b2 .cmp r12 r13
    let b4 := emitJccFixup b3 cc t
    let b5 := emitJmpFixup b4 nt
    b5.recordTarget o1 nextLbl

theorem jccDisp_raw (b : CodeBuf) (o : Array UInt32) (is32 : Bool) (t nt : UInt32) :
    emitX64ColdJccDispatch (b, o) is32 t nt =
      (let r := List.foldl (condRaw is32 t nt) (setRaw is32 t nt
          (emitCmovcc64rr (emitTest32ri32 (emitMov32rr b rax rcx) r10 0x80) .ne rax r14) o)
        [(0, .e), (1, .a), (2, .ae), (4, .ne), (5, .g), (6, .ge), (7, .b), (8, .be), (9, .l), (10, .le)]
       (emitJmpFixup r.1 nt, r.2)) := by
  unfold emitX64ColdJccDispatch setRaw condRaw
  dsimp only [allocLbl]

theorem setRaw_eq (is32 : Bool) (t nt : UInt32) (b : CodeBuf) (o : Array UInt32) : setRaw is32 t nt b o =
    emitX64ColdCase (b, o) 3 (fun b => emitJccFixup (if is32 then emitTest32rr b r12 r13 else emitTest64rr b r12 r13)
      .ne t) nt := rfl

theorem condRaw_eq (is32 : Bool) (t nt : UInt32) (q : CodeBuf × Array UInt32) (x : UInt8 × X64Cond) :
    condRaw is32 t nt q x = emitX64ColdCase q x.1 (fun b => emitJccFixup (if is32 then emitAlu32rr b .cmp r12 r13 else
      emitAlu64rr b .cmp r12 r13) x.2 t) nt := rfl

theorem jccDisp_eq (q : CodeBuf × Array UInt32) (w32 : Bool) (t nt : UInt32) :
    emitX64ColdJccDispatch q w32 t nt = jccDisp q w32 t nt := by
  obtain ⟨b, o⟩ := q
  rw [jccDisp_raw, setRaw_eq]
  simp only [jccDisp, runCases, condCases, List.foldl_cons, List.foldl_nil, List.map_cons, List.map_nil, condRaw_eq]

theorem jccDisp_el {q : CodeBuf × Array UInt32} {xs : List L} {c : Nat} (h : EL n p q xs c) (w32 : Bool)
    (t nt : UInt32) : EL n p (jccDisp q w32 t nt) (xs ++ jccL n c w32 t nt) (c + 11) := by
  obtain ⟨b, o⟩ := q
  have e : ∀ b, Emits b (emitCmovcc64rr (emitTest32ri32 (emitMov32rr b rax rcx) r10 0x80) .ne rax r14) jccHead := by
    unfold jccHead; caseok
  have h1 := runCases_el nt _ (condCases_ok w32 t) (⟨h.out.items (e b), h.size⟩ : EL n p (_, o) _ c)
  rw [condCases_tab] at h1
  unfold jccDisp
  dsimp only
  generalize runCases nt _ (condCases w32 t) = r at h1 ⊢
  obtain ⟨b1, o1⟩ := r
  exact (⟨h1.out.items (en_jmp b1 nt).out, h1.size⟩ : EL n p (emitJmpFixup b1 nt, o1) _ _).cast
    (by simp only [jccL, List.append_assoc, List.map_cons, List.map_nil]) rfl

def jccCase (q : CodeBuf × Array UInt32) (tag : UInt8) (w32 : Bool) (t nt : UInt32) : CodeBuf × Array UInt32 :=
  let r := jccDisp (emitJccFixup (emitAlu32ri32 q.1 .cmp rax (Int32.ofInt tag.toNat)) .ne q.2.size.toUInt32, q.2.push 0) w32 t nt
  r.1.recordTarget r.2 q.2.size.toUInt32

theorem jccCase_el {q : CodeBuf × Array UInt32} {xs : List L} {c : Nat} (h : EL n p q xs c) (tag : UInt8) (w32 : Bool)
    (t nt : UInt32) : EL n p (jccCase q tag w32 t nt) (xs ++ jccCaseL n c tag w32 t nt) (c + 12) := by
  obtain ⟨b, o⟩ := q
  have hs : o.size = n + c := h.size
  have e : ∀ b, Emits b (emitJccFixup (emitAlu32ri32 b .cmp rax (Int32.ofInt tag.toNat)) .ne (lid n c))
      [.ins (alu32ri32 .cmp rax (Int32.ofInt tag.toNat)), jc .ne (lid n c)] := by caseok
  have h1 := el_alloc h
  have h2 := jccDisp_el (⟨h1.out.items (e b), h1.size⟩ : EL n p (_, o.push 0) _ (c + 1)) w32 t nt
  unfold jccCase
  dsimp only
  rw [hs]
  generalize jccDisp _ w32 t nt = r at h2 ⊢
  exact (el_mark h2 c).cast (by simp only [jccCaseL, List.append_assoc, List.map_cons, List.map_nil,
    List.cons_append, List.nil_append]) rfl

def exitCase (q : CodeBuf × Array UInt32) (bias : Nat) (top : UInt32) : CodeBuf × Array UInt32 :=
  let next := q.2.size.toUInt32
  let b := emitJccFixup (emitAlu32ri32 q.1 .cmp rax (Int32.ofInt coldOpcExit.toNat)) .ne next
  let b := emitJccFixup (emitTest64rr (emitMov64rm b rax rsp (frameOffCallDepth + 8)) rax rax) .e top
  (emitX64ExitPopRet 5 0 (emitAlu64ri32 (emitX64ReloadGuestRegs bias b) .add rsp 8)).recordTarget (q.2.push 0) next

theorem exitCase_el {q : CodeBuf × Array UInt32} {xs : List L} {c : Nat} (h : EL n p q xs c) (bias : Nat)
    (top : UInt32) : EL n p (exitCase q bias top) (xs ++ exitCaseL n c bias top) (c + 1) := by
  obtain ⟨b, o⟩ := q
  have hs : o.size = n + c := h.size
  unfold exitCase
  dsimp only
  rw [hs]
  haveI h1 := el_alloc h
  exact (el_mark (inferInstance : EL n p (emitX64ExitPopRet 5 0 _, o.push 0) _ _) c).cast
    (by simp only [exitCaseL, List.append_assoc, List.map_cons, List.map_nil, List.cons_append, List.nil_append]) rfl

def cImm (bias : Nat) (mc : X64ColdMidConfig) (empty depth : UInt32) : Case :=
  ⟨coldOpcCallImm, fun b =>
    let b := emitImm64Compact b rdx mc.numSlots.toUInt64
    let b := emitAlu64rr b .cmp r14 rdx
    let b := emitJccFixup b .ae empty
    let b := emitMov64rm b rax rsp (frameOffCallDepth + 8)
    let b := emitAlu64ri32 b .cmp rax (maxDepth mc)
    let b := emitJccFixup b .ae depth
    let b := emitLea64Disp b rax rsi 1
    let b := emitMov64mr b rsp (frameOffWin0Spill + 8) rax
    let b := emitMov64mr b rsp (frameOffWin1Spill + 8) r14
    let b := emitX64ReloadGuestRegs bias b
    emitAlu64ri32 b .add rsp 8, callImmItems bias mc empty depth⟩

def cSys (bias : Nat) (tramp : UInt32) : Case :=
  ⟨coldOpcCallSys, fun b =>
    let b := emitLea64Disp b rax rsi 1
    let b := emitMov64mr b rsp (frameOffWin0Spill + 8) rax
    let b := emitMov32rr b rax r14
    let b := emitMov32rr b rcx rsi
    let b := emitX64ReloadGuestRegs bias b
    let b := emitAlu64ri32 b .add rsp 8
    let b := emitCallFixup b tramp
    emitMov64rm b rdx rsp frameOffWin0Spill, callSysItems bias tramp⟩

def cReg (bias : Nat) (mc : X64ColdMidConfig) (depth inv : UInt32) : Case :=
  ⟨coldOpcCallReg, fun b =>
    let b := emitMov64rm b rax rsp (frameOffCallDepth + 8)
    let b := emitAlu64ri32 b .cmp rax (maxDepth mc)
    let b := emitJccFixup b .ae depth
    let b := emitMov64rr b rax r12
    let b := emitImm64Compact b rdx mc.cfg.textVaddr
    let b := emitAlu64rr b .sub rax rdx
    let b := emitJccFixup b .b inv
    let b := emitShift64imm b .shr rax 3
    let b := emitImm64Compact b rdx mc.numSlots.toUInt64
    let b := emitAlu64rr b .cmp rax rdx
    let b := emitJccFixup b .ae inv
    let b := emitLea64Disp b rdx rsi 1
    let b := emitMov64mr b rsp (frameOffWin0Spill + 8) rdx
    let b := emitMov64mr b rsp (frameOffWin1Spill + 8) rax
    let b := emitX64ReloadGuestRegs bias b
    emitAlu64ri32 b .add rsp 8, callRegItems bias mc depth inv⟩

theorem cImm_ok (bias : Nat) (mc : X64ColdMidConfig) (e d : UInt32) : (cImm bias mc e d).Ok := by
  unfold cImm callImmItems; caseok
theorem cSys_ok (bias : Nat) (t : UInt32) : (cSys bias t).Ok := by unfold cSys callSysItems; caseok
theorem cReg_ok (bias : Nat) (mc : X64ColdMidConfig) (d i : UInt32) : (cReg bias mc d i).Ok := by
  unfold cReg callRegItems; caseok

theorem single_ok {x : Case} (h : x.Ok) : ∀ y ∈ [x], y.Ok := by
  intro y hy; rw [List.mem_singleton.mp hy]; exact h

/-- One conditional-branch case as `emitX64ColdMidCases` writes it. -/
def jccRaw (l1 l2 : UInt32) (tag : UInt8) (is32 : Bool) (b : CodeBuf) (o : Array UInt32) : CodeBuf × Array UInt32 :=
  let (next, o) := allocLbl o
  let b := emitAlu32ri32 b .cmp rax (Int32.ofInt tag.toNat)
  let b := emitJccFixup b .ne next
  let (b, o) := emitX64ColdJccDispatch (b, o) is32 l1 l2
  b.recordTarget o next

theorem jccRaw_eq (l1 l2 : UInt32) (tag : UInt8) (is32 : Bool) (b : CodeBuf) (o : Array UInt32) :
    jccRaw l1 l2 tag is32 b o = jccCase (b, o) tag is32 l1 l2 := by
  unfold jccRaw jccCase
  dsimp only [allocLbl]
  rw [jccDisp_eq]

theorem mid_raw (bias : Nat) (q : CodeBuf × Array UInt32) (mc : X64ColdMidConfig) (l1 l2 l3 l4 l5 l6 l7 l8 : UInt32) :
    emitX64ColdMidCases bias q mc l1 l2 l3 l4 l5 l6 l7 l8 =
      let q := emitX64ColdCase (emitX64ColdCase q coldOpcEmpty (fun b => b) l6) coldOpcJa (fun b => b) l1
      let q := jccRaw l1 l2 coldOpcJcc64 false q.1 q.2
      let q := jccRaw l1 l2 coldOpcJcc32 true q.1 q.2
      let q := emitX64ColdCase q coldOpcCallImm (cImm bias mc l6 l7).body l3
      let q := if mc.hasSyscalls then emitX64ColdCase q coldOpcCallSys (cSys bias mc.syscallTrampTgt).body l4 else q
      let q := emitX64ColdCase q coldOpcCallReg (cReg bias mc l7 l8).body l3
      exitCase q bias l5 := by
  unfold emitX64ColdMidCases jccRaw exitCase cImm cSys cReg
  simp only [emitX64ExitPopRet_five]
  dsimp only [allocLbl]
  generalize emitX64ColdCase (emitX64ColdCase q coldOpcEmpty (fun b => b) l6) coldOpcJa (fun b => b) l1 = q1
  obtain ⟨b1, o1⟩ := q1
  dsimp only
  generalize emitX64ColdJccDispatch (emitJccFixup (emitAlu32ri32 b1 .cmp rax (Int32.ofInt coldOpcJcc64.toNat)) .ne
    o1.size.toUInt32, o1.push 0) false l1 l2 = q2
  obtain ⟨b2, o2⟩ := q2
  dsimp only
  generalize b2.recordTarget o2 o1.size.toUInt32 = q3
  obtain ⟨b3, o3⟩ := q3
  dsimp only
  generalize emitX64ColdJccDispatch (emitJccFixup (emitAlu32ri32 b3 .cmp rax (Int32.ofInt coldOpcJcc32.toNat)) .ne
    o3.size.toUInt32, o3.push 0) true l1 l2 = q4
  obtain ⟨b4, o4⟩ := q4
  dsimp only
  generalize b4.recordTarget o4 o3.size.toUInt32 = q5
  cases mc.hasSyscalls <;> rfl

theorem mid_eq (bias : Nat) (q : CodeBuf × Array UInt32) (mc : X64ColdMidConfig) (l1 l2 l3 l4 l5 l6 l7 l8 : UInt32) :
    emitX64ColdMidCases bias q mc l1 l2 l3 l4 l5 l6 l7 l8 =
      let q := runCases l1 (runCases l6 q [⟨coldOpcEmpty, fun b => b, []⟩]) [⟨coldOpcJa, fun b => b, []⟩]
      let q := jccCase (jccCase q coldOpcJcc64 false l1 l2) coldOpcJcc32 true l1 l2
      let q := runCases l3 q [cImm bias mc l6 l7]
      let q := if mc.hasSyscalls then runCases l4 q [cSys bias mc.syscallTrampTgt] else q
      exitCase (runCases l3 q [cReg bias mc l7 l8]) bias l5 := by
  rw [mid_raw]
  simp only [jccRaw_eq, runCases, List.foldl_cons, List.foldl_nil, cImm, cSys, cReg]

theorem mid_el {q : CodeBuf × Array UInt32} {xs : List L} {c : Nat} (h : EL n p q xs c) (bias : Nat)
    (mc : X64ColdMidConfig) (l1 l2 l3 l4 l5 l6 l7 l8 : UInt32) :
    EL n p (emitX64ColdMidCases bias q mc l1 l2 l3 l4 l5 l6 l7 l8)
      (xs ++ midL n c bias mc l1 l2 l3 l4 l5 l6 l7 l8) (c + 29 + sysN mc) := by
  rw [mid_eq]
  dsimp only
  have idok : ∀ t, (⟨t, fun b => b, []⟩ : Case).Ok := fun t b => Emits.refl b
  have h1 := runCases_el l3 _ (single_ok (cImm_ok bias mc l6 l7)) (jccCase_el (jccCase_el (runCases_el l1 _
    (single_ok (idok coldOpcJa)) (runCases_el l6 _ (single_ok (idok coldOpcEmpty)) h)) coldOpcJcc64 false l1 l2)
      coldOpcJcc32 true l1 l2)
  by_cases hs : mc.hasSyscalls = true
  · simp only [hs, ↓reduceIte]
    have h2 := exitCase_el (runCases_el l3 _ (single_ok (cReg_ok bias mc l7 l8)) (runCases_el l4 _
      (single_ok (cSys_ok bias mc.syscallTrampTgt)) h1)) bias l5
    exact h2.cast (by simp only [midL, sysN, hs, ↓reduceIte, List.append_assoc]; rfl)
      (by simp only [sysN, hs, ↓reduceIte, List.length_cons, List.length_nil])
  · simp only [hs, Bool.false_eq_true, ↓reduceIte]
    have h2 := exitCase_el (runCases_el l3 _ (single_ok (cReg_ok bias mc l7 l8)) h1) bias l5
    exact h2.cast (by simp only [midL, sysN, hs, Bool.false_eq_true, ↓reduceIte, List.append_assoc, List.nil_append]; rfl)
      (by simp only [sysN, hs, Bool.false_eq_true, ↓reduceIte, List.length_cons, List.length_nil])

end

/-! ### Code around the dispatch, as the emitter writes it -/

def sSpill (coldPoolTgt : UInt32) (q : CodeBuf × Array UInt32) : CodeBuf × Array UInt32 :=
  let (buf, o) := q
  let buf := emitPush64 buf rax
  let buf := emitMov64rm buf rax rsp (frameOffCtx + 16)
  let buf := emitMov64mr buf rax 0  rbx
  let buf := emitMov64mr buf rax 8  rdi
  let buf := emitMov64mr buf rax 16 rsi
  let buf := emitMov64mr buf rax 24 r8
  let buf := emitMov64mr buf rax 32 r9
  let buf := emitMov64mr buf rax 40 r10
  let buf := emitMov64mr buf rax 48 r11
  let buf := emitMov64mr buf rax 56 r12
  let buf := emitMov64mr buf rax 64 r13
  let buf := emitMov64mr buf rax 72 r14
  let buf := emitMov64rm buf r8 rsp (frameOffGuestR10 + 16)
  let buf := emitMov64mr buf rax 80 r8
  let buf := emitMov64rr buf rbx rax
  let buf := emitPop64 buf rdi
  let buf := emitLeaRipFixup buf rax coldPoolTgt
  let buf := emitAlu64rr buf .add rdi rax
  let buf := emitMov64rr buf rsi rdx
  let buf := emitMov64rr buf r9 rcx
  let buf := emitMov64rm buf r8 rsp 0
  (buf, o)

def sFetch (l : Nat → UInt32) (coldPoolTgt : UInt32) (midCfg? : Option X64ColdMidConfig) (dictBytes : Nat) (q : CodeBuf × Array UInt32) : CodeBuf × Array UInt32 :=
  let (buf, o) := q
  let buf := emitMov64rr buf rdx rdi
  let buf := emitAlu64ri32 buf .cmp r8 1
  let buf := emitJccFixup buf .e (l 26)
  let buf := emitMov32ri buf rax dictBytes.toUInt32
  let buf := emitAlu64rr buf .add rdi rax
  let (buf, o) := buf.recordTarget o (l 0)
  let buf := emitMovzx16rm buf rax rdi 0
  let buf := emitAlu64ri32 buf .add rdi 2
  let buf := emitAlu32ri32 buf .cmp rax 65535
  let buf := emitJccFixup buf .ne (l 27)
  let buf := emitMov32rm buf rax rdi 0
  let buf := emitAlu64ri32 buf .add rdi 4
  let (buf, o) := buf.recordTarget o (l 27)
  let buf := emitLeaRipFixup buf rdx coldPoolTgt
  let buf := emitLea64Sib buf rdx rdx rax ⟨3, by decide⟩ 0
  let (buf, o) := buf.recordTarget o (l 26)
  let buf := emitMovzx8rm buf r10 rdx 0
  let buf := emitAlu64ri32 buf .cmp r8 1
  let buf := emitJccFixup buf .a (l 2)
  let buf := emitTest64rr buf x64Cu x64Cu
  let buf := emitJccFixup buf .le (l 10)
  let buf := emitTest32rr buf r10 r10
  let buf := emitJccFixup buf .ne (l 1)
  let buf :=
    match midCfg? with
    | none => emitJmpFixup buf (l 10)
    | some _ =>
      let b1 := emitTest64rr buf r8 r8
      let b2 := emitJccFixup b1 .e (l 10)
      emitJmpFixup b2 (l 17)
  let (buf, o) := buf.recordTarget o (l 1)
  let buf := emitAlu64ri32 buf .sub x64Cu 1
  let buf := emitJmpFixup buf (l 3)
  let (buf, o) := buf.recordTarget o (l 2)
  let buf := emitTest32rr buf r10 r10
  let buf := emitJccFixup buf .e (l 9)
  let buf := emitAlu64ri32 buf .sub r9 1
  let (buf, o) := buf.recordTarget o (l 3)
  let buf := emitMovzx8rm buf r11 rdx 1
  let buf := emitMov32rr buf rcx r11
  let buf := emitAlu32ri32 buf .and r11 0x0F
  let buf := emitShift32imm buf .shr rcx 4
  let buf := emitMovzx16rm buf rax rdx 2
  let buf := emitMovsx16_64 buf rbp rax
  let buf := emitMov32rm buf r14 rdx 4
  let buf := emitMov64rmSib buf r12 rbx r11 ⟨3, by decide⟩ 0
  let buf := emitTest32ri32 buf r10 0x80
  let buf := emitJccFixup buf .e (l 4)
  let buf := emitMov64rmSib buf r13 rbx rcx ⟨3, by decide⟩ 0
  let buf := emitJmpFixup buf (l 5)
  let (buf, o) := buf.recordTarget o (l 4)
  let buf := emitMovsxd buf r13 r14
  let (buf, o) := buf.recordTarget o (l 5)
  let buf := emitMov32rr buf rax r10
  let buf := emitAlu32ri32 buf .and rax 0x3F
  (buf, o)

def sNext (l : Nat → UInt32) (midCfg? : Option X64ColdMidConfig) (q : CodeBuf × Array UInt32) : CodeBuf × Array UInt32 :=
  let (buf, o) := q
  let buf := emitJmpFixup buf (l 10)
  let (buf, o) := buf.recordTarget o (l 6)
  let buf := emitTest32ri32 buf r10 0x40
  let buf := emitJccFixup buf .e (l 7)
  let buf := emitMovsxd buf r12 r12
  let (buf, o) := buf.recordTarget o (l 7)
  let buf := emitLea64Sib buf rdx rbx r11 ⟨3, by decide⟩ 0
  let buf := emitMov64mr buf rdx 0 r12
  let (buf, o) := buf.recordTarget o (l 8)
  let buf := emitAlu64ri32 buf .add rsi 1
  let (buf, o) := buf.recordTarget o (l 28)
  let buf := if midCfg?.isSome then
      emitJccFixup (emitAlu64ri32 buf .cmp r8 1) .e (l 17)
    else buf
  let buf := emitJmpFixup buf (l 0)
  (buf, o)

def sOoc (l : Nat → UInt32) (bias : Nat) (epilogueCommon : UInt32) (q : CodeBuf × Array UInt32) : CodeBuf × Array UInt32 :=
  let (buf, o) := q
  let (buf, o) := buf.recordTarget o (l 9)
  let buf := emitX64ReloadGuestRegs bias buf
  let buf := emitRet buf
  let (buf, o) := buf.recordTarget o (l 10)
  let buf := emitMov64rr buf rcx rsi
  let buf := emitMov32ri buf rax ExitCode.outOfCompute.toUInt32
  let buf := emitX64ReloadGuestRegs bias buf
  let buf := emitAlu64ri32 buf .add rsp 8
  let buf := emitJmpFixup buf epilogueCommon
  (buf, o)

def sDiv (l : Nat → UInt32) (bias : Nat) (epilogueCommon : UInt32) (q : CodeBuf × Array UInt32) : CodeBuf × Array UInt32 :=
  let (buf, o) := q
  let (buf, o) := buf.recordTarget o (l 11)
  let buf := emitMov32ri buf rax faultKindDivZero.toUInt32
  let buf := emitJmpFixup buf (l 13)
  let (buf, o) := buf.recordTarget o (l 12)
  let buf := emitMov32ri buf rax faultKindDivOverflow.toUInt32
  let (buf, o) := buf.recordTarget o (l 13)
  let buf := emitMov32mr buf rbx ctxOffFaultKind rax
  let buf := emitMov32mi buf rbx ctxOffFaultLen 0
  let buf := emitAlu64ri32 buf .cmp r8 1
  let (lblDivNoRef, o) := allocLbl o
  let buf := emitJccFixup buf .be lblDivNoRef
  let buf := emitAlu64rr buf .add x64Cu r9
  let (buf, o) := buf.recordTarget o lblDivNoRef
  let buf := emitMov64rr buf rcx rsi
  let buf := emitMov32ri buf rax ExitCode.divByZeroOrOverflow.toUInt32
  let buf := emitX64ReloadGuestRegs bias buf
  let buf := emitAlu64ri32 buf .add rsp 8
  let buf := emitJmpFixup buf epilogueCommon
  (buf, o)

def sAv (l : Nat → UInt32) (bias : Nat) (epilogueCommon : UInt32) (q : CodeBuf × Array UInt32) : CodeBuf × Array UInt32 :=
  let (buf, o) := q
  let (buf, o) := buf.recordTarget o (l 14)
  let buf := emitMov32ri buf rax faultKindLoadAv.toUInt32
  let buf := emitJmpFixup buf (l 16)
  let (buf, o) := buf.recordTarget o (l 15)
  let buf := emitMov32ri buf rax faultKindStoreAv.toUInt32
  let (buf, o) := buf.recordTarget o (l 16)
  let buf := emitMov64mr buf rbx ctxOffFaultVaddr rdx
  let buf := emitMov32mr buf rbx ctxOffFaultLen r14
  let buf := emitMov32mr buf rbx ctxOffFaultKind rax
  let buf := emitAlu64ri32 buf .cmp r8 1
  let (lblAvNoRef, o) := allocLbl o
  let buf := emitJccFixup buf .be lblAvNoRef
  let buf := emitAlu64rr buf .add x64Cu r9
  let (buf, o) := buf.recordTarget o lblAvNoRef
  let buf := emitMov64rr buf rcx rsi
  let buf := emitMov32ri buf rax ExitCode.accessViolation.toUInt32
  let buf := emitX64ReloadGuestRegs bias buf
  let buf := emitAlu64ri32 buf .add rsp 8
  let buf := emitJmpFixup buf epilogueCommon
  (buf, o)

def sJump (l : Nat → UInt32) (bias : Nat) (coldPoolTgt : UInt32) (mc : X64ColdMidConfig) (q : CodeBuf × Array UInt32) : CodeBuf × Array UInt32 :=
  let (buf, o) := q
  let (buf, o) := buf.recordTarget o (l 18)
  let buf := emitAlu64ri32 buf .add rsi 1
  let buf := emitAlu64rr buf .add rsi rbp
  let buf := emitJmpFixup buf (l 17)
  let (buf, o) := buf.recordTarget o (l 19)
  let buf := emitAlu64ri32 buf .add rsi 1
  let (buf, o) := buf.recordTarget o (l 17)
  let (lblMidJumpInB, o) := allocLbl o
  let (lblMidJumpHot, o) := allocLbl o
  let buf := emitImm64Compact buf rax mc.numSlots.toUInt64
  let buf := emitAlu64rr buf .cmp rsi rax
  let buf := emitJccFixup buf .b lblMidJumpInB
  let buf := emitTest64rr buf x64Cu x64Cu
  let buf := emitJccFixup buf .le (l 10)
  let buf := emitX64ReloadGuestRegs bias buf
  let buf := emitAlu64ri32 buf .add rsp 8
  let buf := emitJmpFixup buf mc.overrunStubTgt
  let (buf, o) := buf.recordTarget o lblMidJumpInB
  let buf := lookupCallPc buf rsi mc.pcTableTgt
  let buf := emitTest32rr buf rax rax
  let buf := emitJccFixup buf .s lblMidJumpHot
  let buf := emitAlu32ri32 buf .and rax 0x3FFFFFFF
  let buf := emitShift64imm buf .shl rax 3
  let buf := emitLeaRipFixup buf rdx coldPoolTgt
  let buf := emitAlu64rr buf .add rdx rax
  let buf := emitJmpFixup buf (l 26)
  let (buf, o) := buf.recordTarget o lblMidJumpHot
  let buf := emitMovsxd buf rax rax
  let buf := emitAlu64rr buf .add rax rcx
  let buf := emitX64ReloadGuestRegs bias buf
  let buf := emitAlu64ri32 buf .add rsp 8
  let buf := emitJmpReg buf rax
  (buf, o)

def sDisp (l : Nat → UInt32) (epilogueCommon : UInt32) (mc : X64ColdMidConfig) (q : CodeBuf × Array UInt32) : CodeBuf × Array UInt32 :=
  let (buf, o) := q
  let (buf, o) := buf.recordTarget o (l 20)
  let buf := emitMov64rm buf rdx rsp frameOffWin1Spill
  let buf := emitMov64rm buf rax rsp frameOffCallDepth
  let buf := emitX64RsbCallPcTableSeq mc.ver mc.cfg buf mc.pcTableTgt mc.coldMidTgt
  let buf := emitMov64rm buf rdx rsp frameOffWin0Spill
  let (buf, o) := buf.recordTarget o (l 21)
  let (lblHotDispInB, o) := allocLbl o
  let (lblHotDispOoc, o) := allocLbl o
  let (lblHotDispHot, o) := allocLbl o
  let buf := emitImm64Compact buf rax mc.numSlots.toUInt64
  let buf := emitAlu64rr buf .cmp rdx rax
  let buf := emitJccFixup buf .b lblHotDispInB
  let buf := emitTest64rr buf x64Cu x64Cu
  let buf := emitJccFixup buf .le lblHotDispOoc
  let buf := emitJmpFixup buf mc.overrunStubTgt
  let (buf, o) := buf.recordTarget o lblHotDispOoc
  let buf := emitMov64rr buf rcx rdx
  let buf := emitMov32ri buf rax ExitCode.outOfCompute.toUInt32
  let buf := emitJmpFixup buf epilogueCommon
  let (buf, o) := buf.recordTarget o lblHotDispInB
  let buf := lookupCallPc buf rdx mc.pcTableTgt
  let buf := emitTest32rr buf rax rax
  let buf := emitJccFixup buf .s lblHotDispHot
  let buf := emitAlu32ri32 buf .and rax 0x3FFFFFFF
  let buf := emitShift64imm buf .shl rax 3
  let buf := emitMov32ri buf rcx 1
  let buf := emitPush64 buf rcx
  let buf := emitAlu32rr buf .xor rcx rcx
  let buf := emitJmpFixup buf mc.coldStepCoreTgt
  let (buf, o) := buf.recordTarget o lblHotDispHot
  let buf := emitMovsxd buf rax rax
  let buf := emitAlu64rr buf .add rax rcx
  let buf := emitJmpReg buf rax
  (buf, o)

def sMidHalt (l : Nat → UInt32) (bias : Nat) (epilogueCommon : UInt32) (q : CodeBuf × Array UInt32) : CodeBuf × Array UInt32 :=
  let (buf, o) := q
  let (buf, o) := buf.recordTarget o (l 22)
  let buf := emitMov64rr buf rcx rsi
  let buf := emitAlu32rr buf .xor rax rax
  let buf := emitX64ReloadGuestRegs bias buf
  let buf := emitAlu64ri32 buf .add rsp 8
  let buf := emitJmpFixup buf epilogueCommon
  let (buf, o) := buf.recordTarget o (l 23)
  let buf := emitMov32mi buf rbx ctxOffFaultKind faultKindUnsupported.toUInt32
  let buf := emitMov32mi buf rbx ctxOffFaultLen 0
  let buf := emitMov64rr buf rcx rsi
  let buf := emitMov32ri buf rax ExitCode.invalidCallTarget.toUInt32
  let buf := emitX64ReloadGuestRegs bias buf
  let buf := emitAlu64ri32 buf .add rsp 8
  let buf := emitJmpFixup buf epilogueCommon
  let (buf, o) := buf.recordTarget o (l 24)
  let buf := emitMov32mi buf rbx ctxOffFaultKind 0
  let buf := emitMov32mi buf rbx ctxOffFaultLen 0
  let buf := emitMov64rr buf rcx rsi
  let buf := emitMov32ri buf rax ExitCode.callDepthExceeded.toUInt32
  let buf := emitX64ReloadGuestRegs bias buf
  let buf := emitAlu64ri32 buf .add rsp 8
  let buf := emitJmpFixup buf epilogueCommon
  let (buf, o) := buf.recordTarget o (l 25)
  let buf := emitMov32mi buf rbx ctxOffFaultKind 0
  let buf := emitMov32mi buf rbx ctxOffFaultLen 0
  let buf := emitMov64rr buf rcx rsi
  let buf := emitMov32ri buf rax ExitCode.invalidCallTarget.toUInt32
  let buf := emitX64ReloadGuestRegs bias buf
  let buf := emitAlu64ri32 buf .add rsp 8
  let buf := emitJmpFixup buf epilogueCommon
  (buf, o)

instance en_lookup (b : CodeBuf) (t : UInt32) (r : X64Reg) :
    EN b (lookupCallPc b r t) (lookupItems t r) := ⟨lookup_emits b t r⟩

instance en_rsb (ver : Version) (cfg : AgaveConfig) (b : CodeBuf) (table cold : UInt32) :
    EN b (emitX64RsbCallPcTableSeq ver cfg b table cold) (indirectFrameItems (x64CallFrameStep ver cfg) ++
      (lookupItems table ++ (dispatchItems cold ++ popItems .indirect))) := ⟨rsbPcTable_emits b ver cfg table cold⟩

theorem rec_size (b : CodeBuf) (o : Array UInt32) (id : UInt32) : (b.recordTarget o id).2.size = o.size := by
  rw [CodeBuf.recordTarget_eq, Array.set!_eq_setIfInBounds]; exact Array.size_setIfInBounds

instance el_eta {n c : Nat} {p q : CodeBuf × Array UInt32} {xs : List L} [h : EL n p q xs c] :
    EL n p (q.1, q.2) xs c := h

instance el_record {n c : Nat} {p : CodeBuf × Array UInt32} {b : CodeBuf} {o : Array UInt32} {xs : List L}
    [h : EL n p (b, o) xs c] (k : Nat) : EL n p (b.recordTarget o (lid n k)) (xs ++ [.lab k]) c := el_mark h k

instance (priority := low) el_al {n c : Nat} {p : CodeBuf × Array UInt32} {b : CodeBuf} {o : Array UInt32}
    {xs : List L} [h : EL n p (b, o) xs c] : EL n p (b, o.push 0) (xs ++ [.al]) (c + 1) := el_alloc h

/-- Close `_ = _` between two ways of listing the same code. -/
macro "elist" ds:Lean.Parser.Tactic.simpLemma,* : tactic => `(tactic|
  (simp only [$ds,*, lid, List.append_assoc, List.cons_append, List.nil_append, List.append_nil, List.map_cons,
    List.map_nil, List.map_append, Bool.false_eq_true, ↓reduceIte]))

section

variable {n c : Nat} {p q : CodeBuf × Array UInt32} {xs : List L}

theorem spill_el (h : EL n p q xs c) (pool : UInt32) :
    EL n p (sSpill pool q) (xs ++ (spillItems pool).map .i) c := by
  obtain ⟨b, o⟩ := q
  unfold sSpill
  dsimp only
  refine EL.cast inferInstance ?_ rfl
  elist spillItems

theorem fetch_el (h : EL n p q xs c) (pool : UInt32) (mid : Option X64ColdMidConfig) (dict : Nat) :
    EL n p (sFetch (lid n) pool mid dict q) (xs ++ ((entryItems n dict).map .i ++
    [.lab 0] ++ (fetchItems n).map .i ++ [.lab 27] ++ (indexItems pool).map .i ++ [.lab 26] ++
    (meterItems n mid.isSome).map .i ++ [.lab 1] ++ (chargeItems n).map .i ++ [.lab 2] ++ (deoptItems n).map .i ++
    [.lab 3] ++ (decodeItems n).map .i ++ [.lab 4, .i (.ins (movsxd r13 r14)), .lab 5,
      .i (.ins (mov32rr rax r10)), .i (.ins (alu32ri32 .and rax 0x3F))])) c := by
  obtain ⟨b, o⟩ := q
  cases mid <;> unfold sFetch <;> dsimp only [Option.isSome]
  · refine EL.cast inferInstance ?_ rfl
    elist entryItems, fetchItems, indexItems, meterItems, chargeItems, deoptItems, decodeItems
  · refine EL.cast inferInstance ?_ rfl
    elist entryItems, fetchItems, indexItems, meterItems, chargeItems, deoptItems, decodeItems

theorem next_el (h : EL n p q xs c) (mid : Option X64ColdMidConfig) :
    EL n p (sNext (lid n) mid q) (xs ++ nextL n mid.isSome) c := by
  obtain ⟨b, o⟩ := q
  cases mid <;> unfold sNext <;> dsimp only [Option.isSome] <;>
    simp only [Bool.false_eq_true, ↓reduceIte] <;> refine EL.cast inferInstance ?_ rfl <;> elist nextL

theorem ooc_el (h : EL n p q xs c) (bias : Nat) (epi : UInt32) :
    EL n p (sOoc (lid n) bias epi q) (xs ++ ([.lab 9] ++ (reloadItems bias).map .i ++
      [.i (.ins Trjitt.Emit.X64Encoder.ret), .lab 10] ++
      (leaveItems bias epi ExitCode.outOfCompute.toUInt32).map .i)) c := by
  obtain ⟨b, o⟩ := q
  unfold sOoc
  dsimp only
  refine EL.cast inferInstance ?_ rfl
  elist leaveItems

theorem div_el (h : EL n p q xs c) (bias : Nat) (epi : UInt32) :
    EL n p (sDiv (lid n) bias epi q) (xs ++ ([.lab 11, .i (.ins (mov32ri rax faultKindDivZero.toUInt32)),
      .i (jm (lid n 13)), .lab 12, .i (.ins (mov32ri rax faultKindDivOverflow.toUInt32)), .lab 13, .al,
      .i (.ins (mov32mr rbx ctxOffFaultKind rax)), .i (.ins (mov32mi rbx ctxOffFaultLen 0))] ++ refundL n c ++
      (leaveItems bias epi ExitCode.divByZeroOrOverflow.toUInt32).map .i)) (c + 1) := by
  obtain ⟨b, o⟩ := q
  have hs : o.size = n + c := h.size
  unfold sDiv
  dsimp only [allocLbl]
  simp only [rec_size, hs]
  refine EL.cast (xs := _) inferInstance ?_ rfl
  elist refundL, leaveItems

theorem av_el (h : EL n p q xs c) (bias : Nat) (epi : UInt32) :
    EL n p (sAv (lid n) bias epi q) (xs ++ ([.lab 14, .i (.ins (mov32ri rax faultKindLoadAv.toUInt32)),
      .i (jm (lid n 16)), .lab 15, .i (.ins (mov32ri rax faultKindStoreAv.toUInt32)), .lab 16, .al,
      .i (.ins (mov64mr rbx ctxOffFaultVaddr rdx)), .i (.ins (mov32mr rbx ctxOffFaultLen r14)),
      .i (.ins (mov32mr rbx ctxOffFaultKind rax))] ++ refundL n c ++
      (leaveItems bias epi ExitCode.accessViolation.toUInt32).map .i)) (c + 1) := by
  obtain ⟨b, o⟩ := q
  have hs : o.size = n + c := h.size
  unfold sAv
  dsimp only [allocLbl]
  simp only [rec_size, hs]
  refine EL.cast (xs := _) inferInstance ?_ rfl
  elist refundL, leaveItems

theorem jump_el (h : EL n p q xs c) (bias : Nat) (pool : UInt32) (mc : X64ColdMidConfig) :
    EL n p (sJump (lid n) bias pool mc q) (xs ++ jumpL n c bias pool mc) (c + 2) := by
  obtain ⟨b, o⟩ := q
  have hs : o.size = n + c := h.size
  unfold sJump
  dsimp only [allocLbl]
  simp only [rec_size, Array.size_push, hs, Nat.add_assoc]
  refine EL.cast (xs := _) inferInstance ?_ rfl
  elist jumpL

theorem disp_el (h : EL n p q xs c) (epi : UInt32) (mc : X64ColdMidConfig) :
    EL n p (sDisp (lid n) epi mc q) (xs ++ dispatchL n c epi mc) (c + 3) := by
  obtain ⟨b, o⟩ := q
  have hs : o.size = n + c := h.size
  unfold sDisp
  dsimp only [allocLbl]
  simp only [rec_size, Array.size_push, hs, Nat.add_assoc, Nat.reduceAdd]
  refine EL.cast (xs := _) inferInstance ?_ rfl
  elist dispatchL

theorem midHalt_el (h : EL n p q xs c) (bias : Nat) (epi : UInt32) :
    EL n p (sMidHalt (lid n) bias epi q) (xs ++ midHaltL bias epi) c := by
  obtain ⟨b, o⟩ := q
  unfold sMidHalt
  dsimp only
  refine EL.cast (xs := _) inferInstance ?_ rfl
  elist midHaltL, trapItems, leaveItems

/-! ### The whole -/

/-- `k` allocations. -/
def pushN (o : Array UInt32) : Nat → Array UInt32
  | 0 => o
  | k + 1 => (pushN o k).push 0

theorem pushN_size (o : Array UInt32) (k : Nat) : (pushN o k).size = o.size + k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pushN, Array.size_push, ih]; rfl

theorem pushN_el (b : CodeBuf) (o : Array UInt32) (k : Nat) :
    EL o.size (b, o) (b, pushN o k) (List.replicate k .al) k := by
  induction k with
  | zero => exact ⟨EmL.refl _ _, rfl⟩
  | succ k ih => exact (el_alloc ih).cast (List.replicate_succ' ..).symm rfl

/-- The stepper as a composition of its segments; `l k` is the id of label `k`. -/
def coreSeg (l : Nat → UInt32) (pool tl ts epi : UInt32) (mid : Option X64ColdMidConfig) (dict bias : Nat)
    (q : CodeBuf × Array UInt32) : CodeBuf × Array UInt32 :=
  let q := sFetch l pool mid dict (sSpill pool q)
  let q := emitX64ColdAlu64Cases q (l 7) (l 11) (l 12)
  let q := emitX64ColdAlu32Cases q (l 6) (l 11) (l 12)
  let q := emitX64ColdMemAndEndianCases q (l 28) (l 7) (l 8) (l 14) (l 15) tl ts
  let q := match mid with
    | none => q
    | some mc => emitX64ColdMidCases bias q mc (l 18) (l 19) (l 20) (l 21) (l 22) (l 23) (l 24) (l 25)
  let q := sAv l bias epi (sDiv l bias epi (sOoc l bias epi (sNext l mid q)))
  match mid with
  | none => q
  | some mc => sMidHalt l bias epi (sDisp l epi mc (sJump l bias pool mc q))

theorem core_seg (b : CodeBuf) (o : Array UInt32) (pool tl ts epi : UInt32) (mid : Option X64ColdMidConfig)
    (dict bias : Nat) : emitX64ColdStepperCore b o pool tl ts epi mid dict bias =
      coreSeg (fun k => (pushN o k).size.toUInt32) pool tl ts epi mid dict bias (b, pushN o 29) := by
  cases mid <;>
    dsimp only [emitX64ColdStepperCore, coreSeg, sSpill, sFetch, sNext, sOoc, sDiv, sAv, sJump, sDisp, sMidHalt,
      allocLbl, pushN, Option.isSome]

theorem core_el (b : CodeBuf) (o : Array UInt32) (pool tl ts epi : UInt32) (mid : Option X64ColdMidConfig)
    (dict bias : Nat) : ∃ c, EL o.size (b, o) (emitX64ColdStepperCore b o pool tl ts epi mid dict bias)
      (coreL o.size pool tl ts epi mid dict bias) c := by
  have hl : (fun k => (pushN o k).size.toUInt32) = lid o.size := by funext k; rw [pushN_size]
  rw [core_seg, hl]
  unfold coreSeg
  dsimp only
  have h1 := mem_el (alu32_el (alu64_el (fetch_el (spill_el (pushN_el b o 29) pool) pool mid dict)
    (lid o.size 7) (lid o.size 11) (lid o.size 12)) (lid o.size 6) (lid o.size 11) (lid o.size 12))
    (lid o.size 28) (lid o.size 7) (lid o.size 8) (lid o.size 14) (lid o.size 15) tl ts
  cases mid with
  | none =>
    have h2 := av_el (div_el (ooc_el (next_el h1 none) bias epi) bias epi) bias epi
    exact ⟨_, h2.cast (by simp only [coreL, headL, haltL, midEnd, Option.isSome, List.append_assoc, List.append_nil,
      List.nil_append]) rfl⟩
  | some mc =>
    have h2 := mid_el h1 bias mc (lid o.size 18) (lid o.size 19) (lid o.size 20) (lid o.size 21) (lid o.size 22)
      (lid o.size 23) (lid o.size 24) (lid o.size 25)
    have h3 := midHalt_el (disp_el (jump_el (av_el (div_el (ooc_el (next_el h2 (some mc)) bias epi) bias epi) bias epi)
      bias pool mc) epi mc) bias epi
    have hc : 29 + 23 + 18 + 16 + 29 + sysN mc = midEnd (some mc) := rfl
    rw [hc] at h3
    exact ⟨_, h3.cast (by simp only [coreL, headL, haltL, Option.isSome, List.append_assoc, Nat.add_assoc,
      Nat.reduceAdd]) rfl⟩

theorem dispatch_labs (n c : Nat) (epi : UInt32) (mc : X64ColdMidConfig) : labs (dispatchL n c epi mc) =
    [some 20, some 21, none, none, none, some (c + 1), some c, some (c + 2)] := by
  simp only [dispatchL, labs_append, labs_items, labs, List.nil_append, List.append_nil, List.cons_append]

/-- The stepper binds each of its labels once. -/
theorem core_chk (n : Nat) (pool tl ts epi : UInt32) (mid : Option X64ColdMidConfig) (dict bias : Nat) :
    chk 0 [] (labs (coreL n pool tl ts epi mid dict bias)) = true := by
  cases mid with
  | none => kernel_rfl
  | some mc =>
    obtain ⟨_, _, _, sysc, _, _, _, _, _⟩ := mc
    simp only [coreL, labs_append, dispatch_labs]
    cases sysc <;> kernel_rfl

end

#trjitt_verify_axioms core_el
#trjitt_verify_axioms core_chk

end Trjitt.Backend.X64ColdSim
