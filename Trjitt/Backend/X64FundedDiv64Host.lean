-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Backend.X64FundedDiv64Run
import Trjitt.Backend.X64FundedDiv64Core
import Trjitt.Backend.X64FundedMulti3Window

/-!
# Checked host code computes the terms

`ops_sound`: code that `symAll` accepts leaves in each register the value of its term and writes the
words of its list, in order. It touches no register but those `work` names.
-/

set_option autoImplicit false
namespace Trjitt.Backend.X64FundedDiv64
open ZellicX86 Trjitt.Sbpf Trjitt.Decompile Trjitt.Decompile.Udiv128
open Trjitt.Emit.X64Encoder Trjitt.Emit.X64Step Trjitt.Tactics.ZellicX86Sim
open Trjitt.Backend.X64CodeBuf Trjitt.Backend.X64ConstDivSeq Trjitt.Backend.X64OpSimAlu32
open Trjitt.Backend.X64FundedMulti3.Native (Code Block regsCode Write)

variable {ρ : Nat → UInt64} {F : Facts} {p : Profile}

/-! ## Leading zeros by BSR -/

attribute [local trjitt_x86_decode_simp] ZellicX86.Decode.bit

theorem decode_bsr64rr (feat : Features) (fetch : Nat → Option Byte) (dst src : X64Reg)
    (hf : FetchMatches fetch (bsr64rr dst src)) :
    Decode.decode feat fetch = .ok ⟨.bit .bsr, 64, [.reg ⟨64, dst.val, false⟩, .reg ⟨64, src.val, false⟩], 4, none, false, none, false, 0⟩ := by
  have hb0 := hf 0 (by simp [bsr64rr]); have hb1 := hf 1 (by simp [bsr64rr])
  have hb2 := hf 2 (by simp [bsr64rr]); have hb3 := hf 3 (by simp [bsr64rr])
  simp only [bsr64rr, List.getElem_cons_zero, List.getElem_cons_succ] at hb0 hb1 hb2 hb3
  have hp := prefixes_rex_opc fetch _ _ hb0 hb1 (rexByte_bounds _ _ _ _) (by decide)
  trjitt_x86_decode

/-- `BSR r64, r64`. A zero source leaves the destination as it was. -/
theorem step_bsr64rr (prof : Profile) (s : State) (dst src : X64Reg) (htf : s.cpu.rflags.tf = false)
    (hcode : BytesAt prof.feat s s.cpu.rip (bsr64rr dst src)) :
    ExecSteps prof 1 s (fun s' => StateAt s s' (s.cpu.rip.add 4)
      (s.cpu.gpr.set dst (if s.cpu.gpr.get src = 0 then s.cpu.gpr.get dst else BitVec.ofNat 64 (highestSetBit (s.cpu.gpr.get src))))) := by
  refine ExecSteps.one_of_bytesAt htf hcode (fun f => decode_bsr64rr prof.feat f dst src) ?_
  dsimp only [exec, execBits, Sem.bsr, bitScan]
  trjitt_x86_req
  simp only [Prog.choice]
  trjitt_x86_req
  by_cases hx : s.cpu.gpr.get src = 0
  · have hx' : (s.cpu.gpr.get src).setWidth 64 = 0 := by rwa [BitVec.setWidth_eq]
    rw [ite_eq_left hx', ite_eq_left hx]
    change ReqAll _ (Prog.run _ _ (Prog.op (Op.getReg (regOf dst.val)) fun old => Prog.op (Op.setReg (regOf dst.val) old) fun _ =>
      Prog.op (Op.setFlags _) fun _ => Prog.pure Ctl.next) _)
    trjitt_x86_req
    exact ⟨_, rfl, ⟨rfl, rfl, rfl, htf, rfl, rfl, rfl, rfl⟩⟩
  · have hx' : ¬ (s.cpu.gpr.get src).setWidth 64 = 0 := by rwa [BitVec.setWidth_eq]
    simp only [hx', hx, ↓reduceIte]
    trjitt_x86_req
    refine ⟨_, rfl, ⟨rfl, rfl, rfl, htf, ?_, rfl, rfl, rfl⟩⟩
    simp

theorem highest_spec {w : Nat} {x : BitVec w} (h : x ≠ 0) :
    2 ^ highestSetBit x ≤ x.toNat ∧ x.toNat < 2 ^ (highestSetBit x + 1) := by
  unfold highestSetBit
  cases hf : (List.range w).reverse.find? (fun i => x.getLsbD i) with
  | none =>
    exfalso; apply h
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have := List.find?_eq_none.mp hf i (List.mem_reverse.mpr (List.mem_range.mpr hi))
    simpa using this
  | some i =>
    obtain ⟨h1, as, bs, h2, h3⟩ := List.find?_eq_some_iff_append.mp hf
    change 2 ^ i ≤ x.toNat ∧ x.toNat < 2 ^ (i + 1)
    refine ⟨Nat.ge_two_pow_of_testBit h1, Nat.lt_pow_two_of_testBit _ fun j hj => ?_⟩
    by_cases hw : j < w
    · have hm : j ∈ as ++ i :: bs := by rw [← h2]; exact List.mem_reverse.mpr (List.mem_range.mpr hw)
      have hp : (as ++ i :: bs).Pairwise (· > ·) := by rw [← h2, List.pairwise_reverse]; exact List.pairwise_lt_range
      rcases List.mem_append.mp hm with hm | hm
      · have := h3 j hm; rwa [Bool.not_eq_true'] at this
      · rcases List.mem_cons.mp hm with rfl | hm
        · omega
        · have := (List.pairwise_cons.mp (List.pairwise_append.mp hp).2.1).1 j hm
          omega
    · exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by decide) (by omega)))

theorem clz_bsr {x : UInt64} (h : x ≠ 0) :
    BitVec.ofNat 64 (highestSetBit x.toBitVec) ^^^ (63 : Int32).toBitVec.signExtend 64 = (clzF x).toBitVec := by
  obtain ⟨a, b⟩ := highest_spec (x := x.toBitVec) (fun e => h (UInt64.toBitVec_inj.mp e))
  obtain ⟨-, c, d⟩ := clzF_spec x
  obtain ⟨e, f⟩ := d h
  change 2 ^ highestSetBit x.toBitVec ≤ x.toNat at a
  change x.toNat < _ at b
  have g1 := (Nat.pow_lt_pow_iff_right (a := 2) (by decide)).mp (Nat.lt_of_le_of_lt a c)
  have g2 := (Nat.pow_lt_pow_iff_right (a := 2) (by decide)).mp (Nat.lt_of_le_of_lt f b)
  have key : ∀ n : Fin 64, BitVec.ofNat 64 (63 - n.val) ^^^ (63 : Int32).toBitVec.signExtend 64 = BitVec.ofNat 64 n.val := by decide
  rw [show highestSetBit x.toBitVec = 63 - (clzF x).toNat by omega, key ⟨(clzF x).toNat, by omega⟩]
  exact BitVec.ofNat_toNat ..|>.trans (BitVec.setWidth_eq _)

def iBsr (p : Profile) (d s : X64Reg) : RegInsn p :=
  .set1 (bsr64rr d s) d (fun g => if g.get s = 0 then g.get d else BitVec.ofNat 64 (highestSetBit (g.get s)))
    (fun x htf hb => step_bsr64rr p x d s htf hb)

def iShiftCl (p : Profile) (op : X64ShiftOp) (d : X64Reg) : RegInsn p :=
  .set1 (shift64cl op d) d (fun g => evalX64Shift op (g.get d) (((g.get rcx).setWidth 8).toNat % 64))
    (fun x htf hb => step_shift64cl p x op d htf hb)

theorem count_cl (x : UInt64) : (x.toBitVec.setWidth 8).toNat % 64 = (x &&& 63).toNat := by
  rw [BitVec.toNat_setWidth, and63_toNat]; change x.toNat % 2 ^ 8 % 64 = _; omega

def Reads (ρ : Nat → UInt64) (h : Host) (g : Gprs) : Prop := ∀ r, work r = true → g.get r = ((h r).den ρ).toBitVec

theorem hostOp_ne (op : AluOp) : (hostOp op).getD .add ≠ .cmp := by cases op <;> decide

def Op.code (p : Profile) : Op → Code p
  | .mov d s => regsCode [iMov64rr p d s] (fun _ => ⟨trivial, trivial⟩)
  | .imm d v => if v < 0x100000000 then regsCode [iMov32ri p d v.toUInt32] (fun _ => ⟨trivial, trivial⟩)
      else regsCode [iMovabs p d v] (fun _ => ⟨trivial, trivial⟩)
  | .alu .mul d s => regsCode [iImul64rr p d s] (fun _ => ⟨trivial, trivial⟩)
  | .alu op d s => regsCode [iAlu64rr p ((hostOp op).getD .add) (hostOp_ne op) d s] (fun _ => ⟨trivial, trivial⟩)
  | .add d v => regsCode [iAlu64ri p .add (by decide) d v] (fun _ => ⟨trivial, trivial⟩)
  | .shr d n => regsCode [iShift64imm p .shr d n] (fun _ => ⟨trivial, trivial⟩)
  | .clz d s => regsCode [iBsr p d s, iAlu64ri p .xor (by decide) d 63] (fun _ => ⟨trivial, trivial, trivial⟩)
  | .neg d => regsCode [iNeg64 p d] (fun _ => ⟨trivial, trivial⟩)
  | .shift left d => regsCode [iShiftCl p (if left then .shl else .shr) d] (fun _ => ⟨trivial, trivial⟩)
  | .put _ _ => regsCode [] (fun _ => trivial)

def block (p : Profile) (bias disp : Int32) : List Op → Block p
  | [] => .done
  | .put c s :: os => .put (cellDisp bias disp c) s (block p bias disp os)
  | o :: os => .math (o.code p) (block p bias disp os)

theorem code_bytes (bias disp : Int32) (o : Op) (h : ∀ c s, o ≠ .put c s) : (o.code p).bytes = o.bytes bias disp := by
  cases o with
  | mov d s => exact List.append_nil (mov64rr d s)
  | imm d v =>
    change (if v < 0x100000000 then regsCode [iMov32ri p d v.toUInt32] _ else regsCode [iMovabs p d v] _).bytes = immBytes d v
    unfold immBytes
    by_cases hv : v < 0x100000000
    · rw [ite_eq_left hv, ite_eq_left hv]; exact List.append_nil (mov32ri d v.toUInt32)
    · rw [ite_eq_right hv, ite_eq_right hv]; exact List.append_nil (mov64ri d v)
  | alu op d s =>
    cases op <;> first
      | exact List.append_nil (imul64rr d s)
      | exact List.append_nil (alu64rr _ d s)
  | add d v => exact List.append_nil (alu64ri32 .add d v)
  | shr d n => exact List.append_nil (shift64imm .shr d n)
  | clz d s => exact congrArg (bsr64rr d s ++ ·) (List.append_nil (alu64ri32 .xor d 63))
  | neg d => exact List.append_nil (neg64 d)
  | shift left d => exact List.append_nil (shift64cl _ d)
  | put c s => exact absurd rfl (h c s)

theorem block_bytes (bias disp : Int32) (os : List Op) : (block p bias disp os).bytes = opsBytes bias disp os := by
  induction os with
  | nil => rfl
  | cons o os ih =>
    unfold opsBytes
    rw [List.flatMap_cons, ← opsBytes, ← ih]
    have math (h : ∀ c s, o ≠ .put c s) (e : block p bias disp (o :: os) = .math (o.code p) (block p bias disp os)) :
        (block p bias disp (o :: os)).bytes = o.bytes bias disp ++ (block p bias disp os).bytes := by
      rw [e, ← code_bytes (p := p) bias disp o h]; rfl
    cases o with
    | put c s => rfl
    | _ => exact math (by intro _ _ h; cases h) rfl

theorem set_reads {h : Host} {g : Gprs} (H : Reads ρ h g) (d : X64Reg) (hd : work d = true) {t : T} {v : BitVec 64} (e : v = (t.den ρ).toBitVec) :
    Reads ρ (h.set d t) (g.set d v) := by
  intro r hr
  rw [Host.get_set _ hd hr]
  split
  · rename_i he; subst he; rw [gprs_get_set_self]; exact e
  · rename_i hne; rw [gprs_get_set_ne _ (fun h => hne h.symm)]; exact H r hr

/-- One register instruction. -/
theorem code_sound (hF : Holds ρ F) {h h' : Host} {l l' : Cells} {o : Op} (ho : ∀ c s, o ≠ .put c s)
    (e : sym F h l o = some (h', l')) {g : Gprs} (H : Reads ρ h g) :
    l' = l ∧ Reads ρ h' ((o.code p).run g) ∧ ∀ r, work r = false → ((o.code p).run g).get r = g.get r := by
  have keep {d : X64Reg} (hd : work d = true) (v : BitVec 64) : ∀ r, work r = false → (g.set d v).get r = g.get r :=
    fun r hr => gprs_get_set_ne _ (fun h => by rw [h, hr] at hd; cases hd) _
  have alu {op : AluOp} {a b t : T} (h : aluT false F op a b = some t) :
      evalAlu64 .v0 op false (a.den ρ) (b.den ρ) = some (t.den ρ) :=
    aluT_sound (fun h => by cases h) hF (fun h => by cases h) h
  cases o with
  | mov d s =>
    rw [sym] at e
    split at e
    · rename_i hc
      obtain ⟨hd, hs⟩ := Bool.and_eq_true_iff.mp hc
      cases e
      exact ⟨rfl, set_reads H d hd (H s hs), keep hd _⟩
    · cases e
  | imm d v =>
    rw [sym] at e
    split at e
    · rename_i hd
      cases e
      rw [Op.code]
      split
      · rename_i hv
        refine ⟨rfl, set_reads H d hd ?_, keep hd _⟩
        have hv := UInt64.lt_iff_toNat_lt.mp hv
        apply BitVec.eq_of_toNat_eq
        change (v.toUInt32.toBitVec.setWidth 64).toNat = v.toNat
        rw [BitVec.toNat_setWidth]
        change v.toNat % 2 ^ 32 % 2 ^ 64 = _
        rw [show (0x100000000 : UInt64).toNat = 2 ^ 32 from rfl] at hv
        omega
      · exact ⟨rfl, set_reads H d hd rfl, keep hd _⟩
    · cases e
  | alu op d s =>
    rw [sym] at e
    split at e
    · rename_i hc
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hc
      obtain ⟨⟨hd, hs⟩, hop⟩ := hc
      obtain ⟨t, ht, e⟩ := Option.map_eq_some_iff.mp e
      cases e
      have hv := alu ht
      have hd' := H d hd
      have hs' := H s hs
      cases op <;> first
        | (simp only [evalAlu64, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hv
           refine ⟨rfl, set_reads H d hd ?_, keep hd _⟩
           rw [← hv]
           dsimp only [hostOp, Option.getD_some, evalX64Alu]
           rw [hd', hs']
           rfl)
        | (exfalso; revert hop; decide)
    · cases e
  | add d v =>
    rw [sym] at e
    split at e
    · rename_i hd
      cases e
      refine ⟨rfl, set_reads H d hd ?_, keep hd _⟩
      rw [den_mkAdd]
      change g.get d + v.toBitVec.signExtend 64 = _
      rw [H d hd]
      rfl
    · cases e
  | shr d n =>
    rw [sym] at e
    split at e
    · rename_i hc
      obtain ⟨hd, hn⟩ := Bool.and_eq_true_iff.mp hc
      have hn := UInt8.lt_iff_toNat_lt.mp (of_decide_eq_true hn)
      rw [show (64 : UInt8).toNat = 64 from rfl] at hn
      obtain ⟨t, ht, e⟩ := Option.map_eq_some_iff.mp e
      cases e
      have hv := alu ht
      simp only [evalAlu64, Option.some.injEq] at hv
      refine ⟨rfl, set_reads H d hd ?_, keep hd _⟩
      rw [← hv]
      change (g.get d) >>> (n.toNat % 64) = _
      rw [H d hd]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ushiftRight]
      change _ = (((h d).den ρ) >>> (n.toUInt64 &&& 63)).toNat
      rw [UInt64.toNat_shiftRight, UInt64.toNat_and]
      change _ = _ >>> ((n.toUInt64.toNat &&& 63) % 64)
      rw [show n.toUInt64.toNat = n.toNat from rfl, show (63 : Nat) = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
      rw [show (2 ^ 6 : Nat) = 64 from rfl, Nat.mod_mod]
      rfl
    · cases e
  | clz d s =>
    rw [sym] at e
    split at e
    · rename_i hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨⟨hd, hs⟩, hl⟩ := hc
      cases e
      have hz := look_eqz hF hl
      have hx : (h s).den ρ ≠ 0 := of_decide_eq_false hz
      have hx' : g.get s ≠ 0 := by rw [H s hs]; exact fun e => hx (UInt64.toBitVec_inj.mp e)
      have hr : ((Op.clz d s).code p).run g = (g.set d (BitVec.ofNat 64 (highestSetBit (g.get s)))).set d
          (BitVec.ofNat 64 (highestSetBit (g.get s)) ^^^ (63 : Int32).toBitVec.signExtend 64) := by
        change (g.set d _).set d (evalX64Alu .xor ((g.set d _).get d) _) = _
        simp only [hx', ↓reduceIte, gprs_get_set_self]; rfl
      rw [hr]
      refine ⟨rfl, ?_, fun r hr => (keep hd _ r hr |> fun k => by
        rw [gprs_get_set_ne _ (fun h => by rw [h, hr] at hd; cases hd)]; exact k)⟩
      intro r hr
      rw [Host.get_set _ hd hr]
      split
      · rename_i he; subst he
        rw [gprs_get_set_self, H s hs]; exact clz_bsr hx
      · rename_i hne
        rw [gprs_get_set_ne _ (fun h => hne h.symm), gprs_get_set_ne _ (fun h => hne h.symm)]; exact H r hr
    · cases e
  | neg d =>
    rw [sym] at e
    split at e
    · rename_i hd
      cases e
      refine ⟨rfl, set_reads H d hd ?_, keep hd _⟩
      rw [den_mkNeg]
      change 0 - g.get d = _
      rw [H d hd]; rfl
    · cases e
  | shift left d =>
    rw [sym] at e
    split at e
    · rename_i hd
      obtain ⟨t, ht, e⟩ := Option.map_eq_some_iff.mp e
      cases e
      have hv := alu ht
      refine ⟨rfl, set_reads H d hd ?_, keep hd _⟩
      change evalX64Shift (if left then .shl else .shr) (g.get d) (((g.get rcx).setWidth 8).toNat % 64) = _
      rw [H d hd, H rcx (by decide), count_cl]
      cases left <;> simp only [evalAlu64, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hv ⊢ <;> rw [← hv]
      · apply BitVec.eq_of_toNat_eq
        refine (BitVec.toNat_ushiftRight _ _).trans (Eq.trans ?_ (UInt64.toNat_shiftRight _ _).symm)
        rw [and63_toNat, Nat.mod_mod]; rfl
      · apply BitVec.eq_of_toNat_eq
        refine (BitVec.toNat_shiftLeft ..).trans (Eq.trans ?_ (UInt64.toNat_shiftLeft _ _).symm)
        rw [and63_toNat, Nat.mod_mod]; rfl
    · cases e
  | put c s => exact absurd rfl (ho c s)

theorem ops_sound (hF : Holds ρ F) (bias disp : Int32) : ∀ {os : List Op} {h h' : Host} {l l' : Cells} {g : Gprs},
    symAll F h l os = some (h', l') → Reads ρ h g →
    Reads ρ h' ((block p bias disp os).finish g) ∧
    (∀ r, work r = false → ((block p bias disp os).finish g).get r = g.get r) ∧
    ∃ l2 : Cells, l' = l ++ l2 ∧ (block p bias disp os).writes g =
      l2.map fun x => (g.rbp + (cellDisp bias disp x.1).toBitVec.signExtend 64, (x.2.den ρ).toBitVec) := by
  intro os
  induction os with
  | nil =>
    intro h h' l l' g e H
    cases e
    exact ⟨H, fun _ _ => rfl, [], (List.append_nil _).symm, rfl⟩
  | cons o os ih =>
    intro h h' l l' g e H
    rw [symAll] at e
    split at e
    · rename_i h1 l1 h1e
      by_cases hp : ∃ c s, o = .put c s
      · obtain ⟨c, s, rfl⟩ := hp
        rw [sym] at h1e
        split at h1e
        · rename_i hs
          cases h1e
          obtain ⟨a1, a2, l2, a3, a4⟩ := ih (g := g) e H
          refine ⟨a1, a2, (c, h s) :: l2, by rw [a3, List.append_assoc]; rfl, ?_⟩
          rw [block, Block.writes, a4, List.map_cons, H s hs]
        · cases h1e
      · have hp' : ∀ c s, o ≠ .put c s := fun c s h => hp ⟨c, s, h⟩
        obtain ⟨rfl, b1, b2⟩ := code_sound (p := p) hF hp' h1e H
        obtain ⟨a1, a2, l2, a3, a4⟩ := ih e b1
        have hbp : ((o.code p).run g).rbp = g.rbp := b2 rbp (by decide)
        have eb : block p bias disp (o :: os) = .math (o.code p) (block p bias disp os) := by
          cases o <;> first | rfl | exact absurd rfl (hp' _ _)
        rw [eb, Block.finish, Block.writes]
        refine ⟨a1, fun r hr => (a2 r hr).trans (b2 r hr), l2, a3, ?_⟩
        rw [a4, hbp]
    · cases e

#trjitt_verify_axioms ops_sound

/-- **What `check` accepts**: the six registers and all the words of the walk's last state. -/
theorem check_sound {byReg div : Bool} {os : List Op} {e : Cur} (hc : check F byReg div os e = true) (hF : Holds ρ F)
    (bias disp : Int32) {g : Gprs} (H : Reads ρ (host0 byReg div) g) :
    let g' := (block p bias disp os).finish g
    (g'.rbx = ((e.regs 0).den ρ).toBitVec ∧ g'.rdi = ((e.regs 1).den ρ).toBitVec ∧ g'.rsi = ((e.regs 2).den ρ).toBitVec ∧
      g'.r8 = ((e.regs 3).den ρ).toBitVec ∧ g'.r9 = ((e.regs 4).den ρ).toBitVec ∧ g'.r10 = ((e.regs 5).den ρ).toBitVec) ∧
    (∀ r, work r = false → g'.get r = g.get r) ∧
    (block p bias disp os).writes g =
      e.cells.map fun x => (g.rbp + (cellDisp bias disp x.1).toBitVec.signExtend 64, (x.2.den ρ).toBitVec) := by
  unfold check at hc
  split at hc
  · cases hc
  · rename_i h l he
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨⟨⟨⟨⟨c0, c1⟩, c2⟩, c3⟩, c4⟩, c5⟩, c6⟩ := hc
    obtain ⟨a1, a2, l2, a3, a4⟩ := ops_sound (p := p) hF bias disp he H
    rw [List.nil_append] at a3
    subst a3
    rw [c0] at a4
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, a2, a4⟩
    · rw [← c1]; exact a1 rbx rfl
    · rw [← c2]; exact a1 rdi rfl
    · rw [← c3]; exact a1 rsi rfl
    · rw [← c4]; exact a1 r8 rfl
    · rw [← c5]; exact a1 r9 rfl
    · rw [← c6]; exact a1 r10 rfl

#trjitt_verify_axioms check_sound
end Trjitt.Backend.X64FundedDiv64
