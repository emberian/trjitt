import Trjitt.Backend.X64MemRoutine
import Trjitt.Backend.X64MemFill
import Trjitt.Backend.X64ExtFastProofs
import Trjitt.Backend.X64RefreshProofs

/-!
# Runs over labelled code

`At` tracks a run at an offset of the memory routine: the general registers, and a condition `M` on
memory and vector registers that the run keeps. The rules for instructions that change registers
and for branches are stated once for every `M`; the code is given by the offsets of
`memItems 0 0`, which has the instructions of `memItems l s` at the same places.
-/

namespace Trjitt.Backend.X64MemRoutine
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

open BitVec ZellicX86 ZellicX86.Decode Trjitt.Sbpf
open Trjitt.Tactics Trjitt.Tactics.ZellicX86Sim Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Encoder Trjitt.Emit.X64Step Trjitt.Emit.X64Stepper
open Trjitt.Emit.MemAndCallSim
open Trjitt.Backend Trjitt.Backend.BitVecBridges Trjitt.Backend.X64IsaLemmas
open Trjitt.Backend.X64CodeBuf Trjitt.Backend.X64EmitOps
open Trjitt.Backend.X64StoreFault Trjitt.Backend.X64CallKit

/-! ## Instructions by offset -/

/-- The instruction at offset `o`. -/
def insAt : List Item → Nat → Option (List Byte)
  | [], _ => none
  | .ins bs :: is, o => if o = 0 then some bs else if o < bs.length then none else insAt is (o - bs.length)
  | .rel opc _ :: is, o => if o < opc.length + 4 then none else insAt is (o - (opc.length + 4))

theorem insAt_sound {img : ByteArray} {off : UInt32 → Nat} {is : List Item} {K o : Nat} {bs : List Byte}
    (h : ItemsAt img off K is) (hi : insAt is o = some bs) :
    CodeBuf.SliceAt img (K + o) (bs.map byteToU8) := by
  induction is generalizing K o with
  | nil => cases hi
  | cons i is ih =>
    cases i with
    | ins b =>
      unfold insAt at hi
      split at hi
      · rename_i h0; cases hi; subst h0; exact h.1
      · split at hi
        · cases hi
        · have := ih h.2 hi
          rwa [show K + b.length + (o - b.length) = K + o by omega] at this
    | rel p t =>
      unfold insAt at hi
      split at hi
      · cases hi
      · have := ih h.2 hi
        rwa [show K + p.length + 4 + (o - (p.length + 4)) = K + o by omega] at this

/-- The code with every call aimed at target 0. -/
def Asm.blank : Asm → Asm
  | .call _ => .call 0
  | c => c

theorem labelAt_blank (l k : Nat) (cs : List Asm) : labelAt l k (cs.map Asm.blank) = labelAt l k cs := by
  induction cs generalizing k with
  | nil => rfl
  | cons c cs ih =>
    cases c <;> simp only [List.map_cons, Asm.blank, labelAt, ih, Asm.len]

theorem insAt_blank (L : Nat → Nat) (k o : Nat) (cs : List Asm) :
    insAt (resolve L k (cs.map Asm.blank)) o = insAt (resolve L k cs) o := by
  induction cs generalizing k o with
  | nil => rfl
  | cons c cs ih =>
    cases c <;> simp only [List.map_cons, Asm.blank, resolve, insAt, ih]

theorem code_blank (l s tl l' s' tl' : UInt32) :
    (memCode l s tl).map Asm.blank = (memCode l' s' tl').map Asm.blank := by
  simp only [memCode, viaExt, viaExtLoad, lazyCopy2, lazyCmp1, lazyCmp2, lazyHead,
    List.map_append, List.map_cons, Asm.blank]

theorem items_blank (cs : List Asm) (o : Nat) : insAt (resolve (labelAt · 0 cs) 0 cs) o =
    insAt (resolve (labelAt · 0 (cs.map Asm.blank)) 0 (cs.map Asm.blank)) o := by
  rw [insAt_blank]
  congr 2
  funext x; exact (labelAt_blank _ _ _).symm

theorem memItems_blank (l s tl : UInt32) (o : Nat) :
    insAt (memItems l s tl) o = insAt (memItems 0 0 0) o := by
  unfold memItems
  rw [items_blank (memCode l s tl), items_blank (memCode 0 0 0), code_blank l s tl 0 0 0]

/-- `bs` is the instruction at offset `o` of the routine. -/
def Ins (o : Nat) (bs : List Byte) : Prop := insAt (memItems 0 0 0) o = some bs

/-- An instruction starts at offset `o` of the routine. -/
def Tgt (o : Nat) : Prop := 0 < ((insAt (memItems 0 0 0) o).getD []).length

instance (o : Nat) (bs : List Byte) : Decidable (Ins o bs) := inferInstanceAs (Decidable (_ = _))
instance (o : Nat) : Decidable (Tgt o) := inferInstanceAs (Decidable (_ < _))

/-! ## The tracked state -/

/-- At offset `k` of the code at `e`, with registers `g` and memory and vector registers in `M`. -/
def At (s0 : State) (e : Addr) (M : ZellicX86.Memory → VecRegs → Prop) (k : Nat) (g : Gprs) (s : State) : Prop :=
  ∃ mem vec cf zf, Is s0.cpu.pkru s0.cpu.rflags.df s ⟨e.add k, g, mem, vec, cf, zf⟩ ∧ M mem vec

/-- The routine is in place at `e` in every state the run reaches. -/
def Code (prof : Profile) (s0 : State) (e : Addr) (M : ZellicX86.Memory → VecRegs → Prop) : Prop :=
  ∀ {s k g o bs}, At s0 e M k g s → Ins o bs → BytesAt prof.feat s (e.add o) bs

section
variable {prof : Profile} {s0 s : State} {e : Addr} {M : ZellicX86.Memory → VecRegs → Prop} {k : Nat} {g : Gprs}

theorem At.gpr (h : At s0 e M k g s) : s.cpu.gpr = g := by
  obtain ⟨_, _, _, _, is, -⟩ := h
  exact is.gpr

theorem At.cast (h : At s0 e M k g s) {k' : Nat} {g' : Gprs} (hk : k = k') (hg : g = g') : At s0 e M k' g' s := by
  subst hk hg; exact h

/-- An instruction that changes general registers only. -/
theorem At.reg (h : At s0 e M k g s) {k' : Nat} {g' : Gprs}
    (hst : ∀ mem vec cf zf, Is s0.cpu.pkru s0.cpu.rflags.df s ⟨e.add k, g, mem, vec, cf, zf⟩ → M mem vec →
      ExecSteps prof 1 s (fun s' => ∃ cf' zf', Is s0.cpu.pkru s0.cpu.rflags.df s'
        ⟨e.add k', g', mem, vec, cf', zf'⟩)) :
    ExecSteps prof 1 s (At s0 e M k' g') := by
  obtain ⟨mem, vec, cf, zf, is, hM⟩ := h
  exact (hst mem vec cf zf is hM).mono fun s' ⟨x, y, h'⟩ => ⟨mem, vec, x, y, h', hM⟩

theorem canon_of_code (C : Code prof s0 e M) (h : At s0 e M k g s) {o : Nat} (ht : Tgt o) :
    Addr.canonical prof.feat.la57 (e.add o) = true := by
  unfold Tgt at ht
  cases hi : insAt (memItems 0 0 0) o with
  | none => rw [hi] at ht; exact absurd ht (by simp)
  | some bs =>
  rw [hi] at ht
  have := (C h hi 0 ht).1
  rwa [addr_add_zero] at this

theorem disp_exact {k kt : Nat} (d : Int32) (h : BitVec.ofNat 64 k + d.toBitVec.signExtend 64 = BitVec.ofNat 64 kt) :
    e.add k + d.toBitVec.signExtend 64 = e.add kt := tgt_abs e k kt _ h

/-- An instruction that sets the flags to `x`, `y`, and a conditional branch to `kt`. -/
theorem At.brTo (C : Code prof s0 e M) (h : At s0 e M k g s) (cc : X64Cond) (kt : Nat) {k1 : Nat} {g' : Gprs} {x y : Bool}
    (hst : ∀ mem vec cf zf, Is s0.cpu.pkru s0.cpu.rflags.df s ⟨e.add k, g, mem, vec, cf, zf⟩ → M mem vec →
      ExecSteps prof 1 s (fun s' => Is s0.cpu.pkru s0.cpu.rflags.df s' ⟨e.add k1, g', mem, vec, x, y⟩))
    (cj : Ins k1 (jccRel32 cc (toward (k1 + 6) kt)))
    (hd : BitVec.ofNat 64 (k1 + 6) + (toward (k1 + 6) kt).toBitVec.signExtend 64 = BitVec.ofNat 64 kt)
    (hcan : Addr.canonical prof.feat.la57 (e.add kt) = true) (hcc : ccTracked cc = true) :
    ExecSteps prof 2 s (At s0 e M (if ccVal cc x y then kt else k1 + 6) g') := by
  obtain ⟨mem, vec, cf, zf, is, hM⟩ := h
  refine ExecSteps.step (hst mem vec cf zf is hM) fun s1 is1 => ?_
  have h1 : At s0 e M k1 g' s1 := ⟨mem, vec, x, y, is1, hM⟩
  by_cases hv : ccVal cc x y = true
  · rw [ite_eq_left hv]
    exact (K.jcc32_taken is1 cc _ _ kt (C h1 cj) hcc hv (disp_exact _ hd) hcan rfl).mono
      fun _ h' => ⟨_, _, _, _, h', hM⟩
  · rw [ite_eq_right hv]
    exact (K.jcc32_fall is1 cc _ _ (C h1 cj) hcc (by simpa using hv) rfl).mono fun _ h' => ⟨_, _, _, _, h', hM⟩

/-- `At.brTo` for a target inside the routine. -/
theorem At.br (C : Code prof s0 e M) (h : At s0 e M k g s) (cc : X64Cond) (kt : Nat) {k1 : Nat} {g' : Gprs} {x y : Bool}
    (hst : ∀ mem vec cf zf, Is s0.cpu.pkru s0.cpu.rflags.df s ⟨e.add k, g, mem, vec, cf, zf⟩ → M mem vec →
      ExecSteps prof 1 s (fun s' => Is s0.cpu.pkru s0.cpu.rflags.df s' ⟨e.add k1, g', mem, vec, x, y⟩))
    (cj : Ins k1 (jccRel32 cc (toward (k1 + 6) kt)))
    (hd : BitVec.ofNat 64 (k1 + 6) + (toward (k1 + 6) kt).toBitVec.signExtend 64 = BitVec.ofNat 64 kt)
    (ct : Tgt kt) (hcc : ccTracked cc = true) :
    ExecSteps prof 2 s (At s0 e M (if ccVal cc x y then kt else k1 + 6) g') :=
  h.brTo C cc kt hst cj hd (canon_of_code C h ct) hcc

theorem At.jmp (C : Code prof s0 e M) (h : At s0 e M k g s) (kt : Nat)
    (cj : Ins k (jmpRel32 (toward (k + 5) kt)))
    (hd : BitVec.ofNat 64 (k + 5) + (toward (k + 5) kt).toBitVec.signExtend 64 = BitVec.ofNat 64 kt)
    (ct : Tgt kt) : ExecSteps prof 1 s (At s0 e M kt g) :=
  h.reg fun _ _ _ _ is _ => (K.jmp32 is _ _ kt (C h cj) (disp_exact _ hd) (canon_of_code C h ct) rfl).mono
    fun _ h' => ⟨_, _, h'⟩

theorem At.addrr (C : Code prof s0 e M) (h : At s0 e M k g s) (d r : X64Reg) (c : Ins k (alu64rr .add d r)) :
    ExecSteps prof 1 s (At s0 e M (k + 3) (g.set d (g.get d + g.get r))) :=
  h.reg fun _ _ _ _ is _ => (K.add64rr is d r _ (C h c) rfl).mono fun _ h' => ⟨_, _, h'⟩

theorem At.subrr (C : Code prof s0 e M) (h : At s0 e M k g s) (d r : X64Reg) (c : Ins k (alu64rr .sub d r)) :
    ExecSteps prof 1 s (At s0 e M (k + 3) (g.set d (g.get d - g.get r))) :=
  h.reg fun _ _ _ _ is _ => (K.sub64rr is d r _ (C h c) rfl).mono fun _ h' => ⟨_, _, h'⟩

theorem At.addri (C : Code prof s0 e M) (h : At s0 e M k g s) (d : X64Reg) (i : Int32) (c : Ins k (alu64ri32 .add d i)) :
    ExecSteps prof 1 s (At s0 e M (k + (alu64ri32 .add d i).length) (g.set d (g.get d + i.toBitVec.signExtend 64))) :=
  h.reg fun _ _ _ _ is _ => (K.add64ri is d i _ (C h c) rfl).mono fun _ h' => ⟨_, _, h'⟩

theorem At.subri (C : Code prof s0 e M) (h : At s0 e M k g s) (d : X64Reg) (i : Int32) (c : Ins k (alu64ri32 .sub d i)) :
    ExecSteps prof 1 s (At s0 e M (k + (alu64ri32 .sub d i).length) (g.set d (g.get d - i.toBitVec.signExtend 64))) :=
  h.reg fun _ _ _ _ is _ => (K.sub64ri is d i _ (C h c) rfl).mono fun _ h' => ⟨_, _, h'⟩

theorem At.movrr (C : Code prof s0 e M) (h : At s0 e M k g s) (d r : X64Reg) (c : Ins k (mov64rr d r)) :
    ExecSteps prof 1 s (At s0 e M (k + 3) (g.set d (g.get r))) :=
  h.reg fun _ _ _ _ is _ => (K.mov64rr is d r _ (C h c) rfl).mono fun _ h' => ⟨_, _, h'⟩

theorem At.mov32 (C : Code prof s0 e M) (h : At s0 e M k g s) (d r : X64Reg) (c : Ins k (mov32rr d r)) :
    ExecSteps prof 1 s (At s0 e M (k + (mov32rr d r).length) (g.set d (((g.get r).setWidth 32).setWidth 64))) :=
  h.reg fun _ _ _ _ is _ => (K.mov32rr is d r _ (C h c) rfl).mono fun _ h' => ⟨_, _, h'⟩

theorem At.shift (C : Code prof s0 e M) (h : At s0 e M k g s) (op : X64ShiftOp) (d : X64Reg) (i : UInt8)
    (c : Ins k (shift64imm op d i)) :
    ExecSteps prof 1 s (At s0 e M (k + 4) (g.set d (evalX64Shift op (g.get d) (i.toNat % 64)))) :=
  h.reg fun _ _ _ _ is _ => K.shift64imm is op d i _ (C h c) rfl

/-- `cmp r, imm; jcc`. -/
theorem At.cmpri (C : Code prof s0 e M) (h : At s0 e M k g s) (r : X64Reg) (i : Int32) (cc : X64Cond) (kt : Nat)
    (c : Ins k (alu64ri32 .cmp r i))
    (cj : Ins (k + (alu64ri32 .cmp r i).length) (jccRel32 cc (toward (k + (alu64ri32 .cmp r i).length + 6) kt)))
    (hd : BitVec.ofNat 64 (k + (alu64ri32 .cmp r i).length + 6) +
      (toward (k + (alu64ri32 .cmp r i).length + 6) kt).toBitVec.signExtend 64 = BitVec.ofNat 64 kt)
    (ct : Tgt kt) (hcc : ccTracked cc = true) :
    ExecSteps prof 2 s (At s0 e M (if ccVal cc (decide ((g.get r).toNat < (i.toBitVec.signExtend 64).toNat))
      (g.get r == i.toBitVec.signExtend 64) then kt else k + (alu64ri32 .cmp r i).length + 6) g) :=
  h.br C cc kt (fun _ _ _ _ is _ => K.cmp64ri is r i _ (C h c) rfl) cj hd ct hcc

/-- `cmp r, r'; jcc`. -/
theorem At.cmprr (C : Code prof s0 e M) (h : At s0 e M k g s) (r r' : X64Reg) (cc : X64Cond) (kt : Nat)
    (c : Ins k (alu64rr .cmp r r')) (cj : Ins (k + 3) (jccRel32 cc (toward (k + 3 + 6) kt)))
    (hd : BitVec.ofNat 64 (k + 3 + 6) + (toward (k + 3 + 6) kt).toBitVec.signExtend 64 = BitVec.ofNat 64 kt)
    (ct : Tgt kt) (hcc : ccTracked cc = true) :
    ExecSteps prof 2 s (At s0 e M (if ccVal cc (decide ((g.get r).toNat < (g.get r').toNat))
      (g.get r == g.get r') then kt else k + 3 + 6) g) :=
  h.br C cc kt (fun _ _ _ _ is _ => K.cmp64rr is r r' _ (C h c) rfl) cj hd ct hcc

/-- `sub r, imm; jcc`. -/
theorem At.subriJcc (C : Code prof s0 e M) (h : At s0 e M k g s) (r : X64Reg) (i : Int32) (cc : X64Cond) (kt : Nat)
    (c : Ins k (alu64ri32 .sub r i))
    (cj : Ins (k + (alu64ri32 .sub r i).length) (jccRel32 cc (toward (k + (alu64ri32 .sub r i).length + 6) kt)))
    (hd : BitVec.ofNat 64 (k + (alu64ri32 .sub r i).length + 6) +
      (toward (k + (alu64ri32 .sub r i).length + 6) kt).toBitVec.signExtend 64 = BitVec.ofNat 64 kt)
    (ct : Tgt kt) (hcc : ccTracked cc = true) :
    ExecSteps prof 2 s (At s0 e M (if ccVal cc (decide ((g.get r).toNat < (i.toBitVec.signExtend 64).toNat))
      (g.get r == i.toBitVec.signExtend 64) then kt else k + (alu64ri32 .sub r i).length + 6)
      (g.set r (g.get r - i.toBitVec.signExtend 64))) :=
  h.br C cc kt (fun _ _ _ _ is _ => K.sub64ri is r i _ (C h c) rfl) cj hd ct hcc

end

/-- A closed fact about the routine's bytes. -/
macro "mc" : tactic => `(tactic| decide +kernel)

/-- One rule of a run; the new state is put at the literal offset `n`, registers in field form. -/
macro "mrun " t:term " at " n:num " => " s:ident h:ident : tactic =>
  `(tactic| (refine ExecReach.trans (ExecReach.of_steps $t) fun $s $h => ?_
             replace $h := At.cast (k' := $n) $h (by decide +kernel) rfl
             kit_norm at $h))

#trjitt_verify_axioms memItems_blank
#trjitt_verify_axioms At.br
#trjitt_verify_axioms At.cmpri

end Trjitt.Backend.X64MemRoutine
