-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Decompile.KindTrim

/-!
# Notes do not depend on where the code is

A writer of code knows what its registers and words hold long before it knows at which slot an instruction will lie. `KSt.on σ p`: the same notes at slot
`p`. An instruction that does not jump does the same to them wherever it is (`qplain_at`).
-/

namespace Trjitt.Decompile.Kind
open Sbpf

def KSt.on (σ : KSt) (p : Nat) : KSt := { σ with pc := p }
def QSt.on (s : QSt) (p : Nat) : QSt := { s with st := s.st.on p }

/-- A result at another slot. -/
def onto (p : Nat) (q : KSt × GTree) : KSt × GTree := (q.1.on p, q.2)

section
variable (σ : KSt) (p : Nat)

theorem lose_on (op : AluOp) (d : Reg) (t : GTree) : (σ.on p).lose op d t = (σ.lose op d t).map (onto p) := by
  unfold KSt.lose; split <;> rfl

theorem bound_on (a : Vl) (lo hi : UInt64) : (σ.on p).bound a lo hi = (σ.bound a lo hi).on p := by
  unfold KSt.bound
  split
  · rfl
  · rw [show (σ.on p).span _ = σ.span _ from rfl]
    split
    · split <;> rfl
    · rfl

theorem under_on (x y : Vl) (d : Nat) : (σ.on p).under x y d = (σ.under x y d).on p := by
  unfold KSt.under
  rw [show (σ.on p).span = σ.span from rfl]
  cases σ.span x <;> cases σ.span y <;> dsimp only <;> (repeat' split) <;> simp only [bound_on]

theorem signed_on (a : Vl) (y : UInt64) : (σ.on p).signed a y = (σ.signed a y).on p := by
  unfold KSt.signed; split
  · exact bound_on ..
  · rfl

theorem unlike_on (a : Vl) (y : UInt64) : (σ.on p).unlike a y = (σ.unlike a y).on p := by
  unfold KSt.unlike
  rw [show (σ.on p).span = σ.span from rfl]
  split
  · (repeat' split) <;> first | exact bound_on .. | rfl
  · rfl

theorem gain_on (w32 : Bool) (op : AluOp) (a b : Vl) : (σ.on p).gain w32 op a b = (σ.gain w32 op a b).on p := by
  unfold KSt.gain
  rw [show (σ.on p).reach w32 op a b = σ.reach w32 op a b from rfl]
  split
  · split
    · exact bound_on { σ with n := σ.n + 1 } p _ _ _
    · rfl
  · rfl

theorem mild_on (ver : Version) (w32 imm : Bool) (op : AluOp) (d : Reg) (a b : Vl) (t : GTree) : (σ.on p).mild ver w32 imm op d a b t = (σ.mild ver w32 imm op d a b t).map (onto p) := by
  unfold KSt.mild
  rw [show (σ.on p).foldIn ver w32 imm op a b = σ.foldIn ver w32 imm op a b from rfl]
  split
  · rfl
  · exact lose_on ..

theorem stepAlu_on (ver : Version) (w32 imm : Bool) (op : AluOp) (d : Reg) (a b : Option Vl) (t : GTree) :
    stepAlu ver (σ.on p) w32 imm op d a b t = (stepAlu ver σ w32 imm op d a b t).map (onto p) := by
  unfold stepAlu
  split
  · split
    · rfl
    · split
      · split
        · rw [gain_on]; rfl
        · exact mild_on ..
      · split
        · rfl
        · exact mild_on ..
      · exact mild_on ..
  · exact lose_on ..

theorem eat_on (o : GOp) (t : GTree) : (σ.on p).eat o t = (σ.eat o t).map fun q => (q.1, q.2.1.on p, q.2.2) := by
  unfold KSt.eat
  split
  · split <;> rfl
  · rfl

theorem stepPart_on (w : MemWidth) (d : Reg) (x : Vl) (n i : Nat) (t : GTree) : stepPart (σ.on p) w d x n i t = (stepPart σ w d x n i t).map (onto p) := by
  unfold stepPart
  split
  · rfl
  · rename_i v c
    have h1 : (if i = 0 then some (Vl.v v c, σ.on p, t) else (σ.on p).eat (.alu false true .rsh (.v v c) (.k (8 * i).toUInt64)) t) =
        (if i = 0 then some (Vl.v v c, σ, t) else σ.eat (.alu false true .rsh (.v v c) (.k (8 * i).toUInt64)) t).map fun q => (q.1, q.2.1.on p, q.2.2) := by
      split
      · rfl
      · exact eat_on ..
    rw [h1]
    cases (if i = 0 then some (Vl.v v c, σ, t) else σ.eat (.alu false true .rsh (.v v c) (.k (8 * i).toUInt64)) t) with
    | none => rfl
    | some q =>
      simp only [Option.map_some, Option.bind_some]
      split
      · simp only [Option.map_some, onto]
        rw [show (q.2.1.on p).set d (some q.1) = (q.2.1.set d (some q.1)).on p from rfl, bound_on]
      · rw [eat_on]
        cases q.2.1.eat (maskOp q.1 w) q.2.2 with
        | none => rfl
        | some r =>
          simp only [Option.map_some, onto]
          rw [show (r.2.1.on p).set d (some r.1) = (r.2.1.set d (some r.1)).on p from rfl, bound_on]

theorem stepLoad_on (L : Lims) (w : MemWidth) (d : Reg) (a : Option Vl) (t : GTree) : stepLoad L (σ.on p) w d a t = (stepLoad L σ w d a t).map (onto p) := by
  unfold stepLoad
  split
  · rfl
  · rename_i a
    rw [show (σ.on p).find a w = σ.find a w from rfl, show (σ.on p).first L a w = σ.first L a w from rfl]
    split
    · rfl
    · split
      · rfl
      · have part : (match (σ.on p).around a w with
            | some (x, n, i) => match stepPart (σ.on p) w d x n i t with
              | some q => some q
              | none => some ((σ.on p).set d none, t)
            | none => match (σ.on p).span a with
              | some (l, h) => if L.own l (h + w.bytes.toNat - l) then some ((σ.on p).set d none, t) else none
              | none => none) = (match σ.around a w with
            | some (x, n, i) => match stepPart σ w d x n i t with
              | some q => some q
              | none => some (σ.set d none, t)
            | none => match σ.span a with
              | some (l, h) => if L.own l (h + w.bytes.toNat - l) then some (σ.set d none, t) else none
              | none => none).map (onto p) := by
          rw [show (σ.on p).around a w = σ.around a w from rfl, show (σ.on p).span a = σ.span a from rfl]
          cases σ.around a w with
          | none =>
            cases σ.span a with
            | none => rfl
            | some q => dsimp only; split <;> rfl
          | some q =>
            dsimp only
            rw [stepPart_on]
            cases stepPart σ w d q.1 q.2.1 q.2.2 t <;> rfl
        dsimp only
        split
        · rw [show (σ.on p).fresh a w.bytes.toNat = σ.fresh a w.bytes.toNat from rfl]
          split
          · simp only [Option.map_some, onto]
            rw [← bound_on]; rfl
          · exact part
        · exact part

theorem dropStore_on (L : Lims) (w : MemWidth) (a : Vl) (t : GTree) : dropStore L (σ.on p) w a t = (dropStore L σ w a t).map (onto p) := by
  unfold dropStore
  rw [show (σ.on p).span a = σ.span a from rfl]
  split
  · split <;> rfl
  · rfl

theorem stored_on (a : Vl) (w : MemWidth) (x : Vl) : (σ.on p).stored a w x = σ.stored a w x := by
  unfold KSt.stored
  split <;> rfl

theorem put_on (w : MemWidth) (a : Vl) (x : Option Vl) : (σ.on p).put w a x = (σ.put w a x).on p := by
  unfold KSt.put
  cases x with
  | none => rfl
  | some x => dsimp only; rw [stored_on]; rfl

theorem stepStore_on (L : Lims) (w : MemWidth) (a x : Option Vl) (t : GTree) : stepStore L (σ.on p) w a x t = (stepStore L σ w a x t).map (onto p) := by
  unfold stepStore
  split
  · split
    · split
      · rw [put_on]; rfl
      · rw [put_on]; exact dropStore_on ..
    · rw [put_on]; exact dropStore_on ..
  · rfl

/-! ## Instructions that do not jump -/

/-- One of the plain instructions; `none`: another one, or refused. -/
def kplain (ver : Version) (L : Lims) (i : Insn) (σ : KSt) (t : GTree) : Option (KSt × GTree) :=
  match i with
  | .alu64Imm op d imm => if d.toNat < 10 then stepAlu ver σ false true op d (if op = .mov then some (.k 0) else σ.reg d) (some (.k (sext32To64 imm))) t else none
  | .alu64Reg op d s => if d.toNat < 10 then stepAlu ver σ false false op d (if op = .mov then some (.k 0) else σ.reg d) (σ.reg s) t else none
  | .alu32Imm op d imm => if d.toNat < 10 then stepAlu ver σ true true op d (if op = .mov then some (.k 0) else σ.reg d) (some (.k (sext32To64 imm))) t else none
  | .alu32Reg op d s => if d.toNat < 10 then stepAlu ver σ true false op d (if op = .mov then some (.k 0) else σ.reg d) (σ.reg s) t else none
  | .endian e d => if d.toNat < 10 then endStep σ e d t else none
  | .lddw d c => if d.toNat < 10 then some (σ.set d (some (.k c)), t) else none
  | .ldx w d s off => if d.toNat < 10 then stepLoad L σ w d ((σ.reg s).map (·.plus (offV off))) t else none
  | .stx w d s off => stepStore L σ w ((σ.reg d).map (·.plus (offV off))) (σ.reg s) t
  | .stImm w d off imm => stepStore L σ w ((σ.reg d).map (·.plus (offV off))) (some (.k (sext32To64 imm))) t
  | _ => none

theorem endStep_on (e : EndianKind) (d : Reg) (t : GTree) : endStep (σ.on p) e d t = (endStep σ e d t).map (onto p) := by
  unfold endStep
  rw [show (σ.on p).reg d = σ.reg d from rfl]
  split
  · rfl
  · split <;> rfl
  · rfl

theorem kplain_on (ver : Version) (L : Lims) (i : Insn) (t : GTree) : kplain ver L i (σ.on p) t = (kplain ver L i σ t).map (onto p) := by
  unfold kplain
  split
  all_goals first
    | rfl
    | exact stepStore_on ..
    | (split
       · first | exact stepAlu_on .. | exact stepLoad_on .. | exact endStep_on .. | rfl
       · rfl)

end

/-- `kstep` on a plain instruction. -/
theorem kstep_plain {P : VerifiedProgram} {L : Lims} {i : Insn} {σ τ : KSt} {t u : GTree} (h : kplain P.version L i σ t = some (τ, u)) (hlt : σ.pc < P.numSlots) (hi : P.insns[σ.pc]! = some i) :
    kstep P L σ t = some (.one (τ.next (σ.pc + i.slots)) u) := by
  unfold kstep
  rw [ite_eq_right (by omega), hi]
  dsimp only
  cases i <;> simp only [kplain, reduceCtorEq] at h <;> dsimp only
  case stx | stImm => rw [h]; rfl
  case endian e d =>
    split at h
    · rename_i hd
      simp only [ite_eq_left hd]
      unfold endStep at h
      cases hr : σ.reg d with
      | none =>
        rw [hr] at h
        split at h
        · rename_i e; cases e
        · rename_i e; cases e
        · cases h; rfl
      | some a =>
        cases a with
        | k c => rw [hr] at h; cases h; rfl
        | v i c =>
          rw [hr] at h
          split at h
          · rename_i e; cases e
          · rename_i e
            cases e
            split at h
            · rename_i hc; cases h; dsimp only; rw [ite_eq_left hc]; rfl
            · rename_i hc; cases h; dsimp only; rw [ite_eq_right hc]; rfl
          · rename_i n1 n2
            cases h
            split
            · rename_i e; cases e
            · rename_i e; cases e; exact absurd rfl (n2 _ _ _ _ rfl)
            · rfl
    · cases h
  all_goals
    split at h
    · rename_i hd; simp only [ite_eq_left hd]; first | (rw [h]; rfl) | (cases h; rfl)
    · cases h

/-! ## What stays as it is -/

theorem bound_frames (σ : KSt) (a : Vl) (lo hi : UInt64) : (σ.bound a lo hi).frames = σ.frames := by
  rw [bound_only]

theorem gain_frames (σ : KSt) (w32 : Bool) (op : AluOp) (a b : Vl) : (σ.gain w32 op a b).frames = σ.frames := by
  unfold KSt.gain
  split
  · split
    · exact bound_frames ..
    · rfl
  · rfl

theorem stepPart_frames {σ τ : KSt} {w : MemWidth} {d : Reg} {x : Vl} {n i : Nat} {t u : GTree} (h : stepPart σ w d x n i t = some (τ, u)) : τ.frames = σ.frames := by
  have bf : ∀ (σ : KSt) (a : Vl) (lo hi : UInt64), (σ.bound a lo hi).frames = σ.frames := fun σ a lo hi => by
    rw [bound_only]
  have ef : ∀ {σ : KSt} {o : GOp} {t : GTree} {q : Vl × KSt × GTree}, σ.eat o t = some q → q.2.1.frames = σ.frames := fun h => by
    unfold KSt.eat at h; split at h
    · split at h <;> cases h; rfl
    · cases h
  unfold stepPart at h
  split at h
  · cases h; rfl
  · rw [Option.bind_eq_some_iff] at h
    obtain ⟨q, h1, h2⟩ := h
    have e1 : q.2.1.frames = σ.frames := by
      split at h1
      · cases h1; rfl
      · exact ef h1
    rw [Option.map_eq_some_iff] at h2
    obtain ⟨r, h2, h3⟩ := h2
    cases h3
    rw [bf]
    show r.2.1.frames = _
    split at h2
    · cases h2; exact e1
    · rw [ef h2, e1]

theorem kplain_frames {ver : Version} {L : Lims} {i : Insn} {σ τ : KSt} {t u : GTree} (h : kplain ver L i σ t = some (τ, u)) : τ.frames = σ.frames := by
  have lf : ∀ {op : AluOp} {d : Reg} {t : GTree}, σ.lose op d t = some (τ, u) → τ.frames = σ.frames := fun h => by
    unfold KSt.lose at h; split at h <;> cases h; rfl
  have mf : ∀ {w32 imm : Bool} {op : AluOp} {d : Reg} {a b : Vl} {t : GTree}, σ.mild ver w32 imm op d a b t = some (τ, u) → τ.frames = σ.frames := fun h => by
    unfold KSt.mild at h; split at h
    · cases h; rfl
    · exact lf h
  have af : ∀ {w32 imm : Bool} {op : AluOp} {d : Reg} {a b : Option Vl}, stepAlu ver σ w32 imm op d a b t = some (τ, u) → τ.frames = σ.frames := fun h => by
    unfold stepAlu at h
    split at h
    · split at h
      · cases h; rfl
      · split at h
        · split at h
          · cases h; exact gain_frames ..
          · exact mf h
        · split at h
          · cases h
          · exact mf h
        · exact mf h
    · exact lf h
  have df : ∀ {σ' : KSt} {w : MemWidth} {a : Vl}, σ'.frames = σ.frames → dropStore L σ' w a t = some (τ, u) → τ.frames = σ.frames := fun e h => by
    unfold dropStore at h
    split at h
    · split at h <;> cases h; exact e
    · cases h
  have sf : ∀ {w : MemWidth} {a x : Option Vl}, stepStore L σ w a x t = some (τ, u) → τ.frames = σ.frames := fun h => by
    unfold stepStore at h
    split at h
    · split at h
      · split at h
        · cases h; rfl
        · exact df (by rfl) h
      · exact df (by rfl) h
    · cases h
  have ldf : ∀ {w : MemWidth} {d : Reg} {a : Option Vl}, stepLoad L σ w d a t = some (τ, u) → τ.frames = σ.frames := fun {w d a} h => by
    unfold stepLoad at h
    split at h
    · cases h
    · rename_i a
      split at h
      · cases h; rfl
      · split at h
        · cases h; rfl
        · have part : (match σ.around a w with
              | some (x, n, i) => match stepPart σ w d x n i t with
                | some q => some q
                | none => some (σ.set d none, t)
              | none => match σ.span a with
                | some (l, h) => if L.own l (h + w.bytes.toNat - l) then some (σ.set d none, t) else none
                | none => none) = some (τ, u) → τ.frames = σ.frames := by
            intro h
            split at h
            · split at h
              · rename_i hp; cases h; exact stepPart_frames hp
              · cases h; rfl
            · split at h
              · split at h <;> cases h; rfl
              · cases h
          dsimp only at h
          split at h
          · split at h
            · cases h
              exact bound_frames ..
            · exact part h
          · exact part h
  unfold kplain at h
  split at h
  all_goals first
    | (cases h; done)
    | exact sf h
    | (split at h
       · first
         | exact af h
         | exact ldf h
         | (cases h; rfl)
         | (unfold endStep at h; split at h <;> first | (cases h; rfl) | (split at h <;> (cases h; rfl)))
       · cases h)

end Trjitt.Decompile.Kind
