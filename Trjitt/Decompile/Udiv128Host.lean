-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Decompile.Udiv128Vm

/-!
# The certifier for a host

`intrinsicAt p f` answers for the VM with and without gaps between stack frames. `Pre.contiguous` and
`Pre.gapped` show that the contract's precondition is what a call finds on an ordinary stack: the frames fit, and
the output lies in a caller's frame.
-/

namespace Trjitt.Decompile.Udiv128
open Sbpf MemFrame Summary

/-- The program under the VM that leaves a gap between stack frames, or does not. -/
def withGaps (p : VerifiedProgram) (g : Bool) : VerifiedProgram := { p with cfg := { p.cfg with enableStackFrameGaps := g } }

/-- What the function at `f` is, whatever the VM does between stack frames. -/
def intrinsicAt (p : VerifiedProgram) (f : Nat) : Option Spec :=
  match certifyAt (withGaps p false) f with
  | none => none
  | some s => if certifyAt (withGaps p true) f = some s then some s else none

/-- The certificate holds on every machine that runs the program, with and without gaps between stack frames. -/
theorem intrinsicAt_in {p : VerifiedProgram} {f : Nat} {s : Spec} (h : intrinsicAt p f = some s) (g : Bool) (W : World (withGaps p g)) :
    CertIn W f s := by
  unfold intrinsicAt at h
  split at h
  · cases h
  · rename_i t ht
    split at h
    · rename_i hs; cases h
      cases g
      · exact certifyAt_sound W ht
      · exact certifyAt_sound W hs
    · cases h

theorem intrinsicAt_sound {p : VerifiedProgram} {f : Nat} {s : Spec} (h : intrinsicAt p f = some s) (g : Bool) (sys : SyscallHandler) :
    Certified (withGaps p g) sys f s := .of (intrinsicAt_in h g (vm _ sys))

/-- All of a program's, by the same measure. -/
def intrinsics (p : VerifiedProgram) : Specs :=
  let l := scan (withGaps p true)
  (scan (withGaps p false)).filter fun x => l.contains x

theorem intrinsics_sound {p : VerifiedProgram} {f : Nat} {s : Spec} (h : (f, s) ∈ intrinsics p) (g : Bool) (sys : SyscallHandler) :
    Certified (withGaps p g) sys f s := by
  unfold intrinsics at h
  obtain ⟨h1, h2⟩ := List.mem_filter.mp h
  cases g
  · exact .of (scan_sound _ f s h1)
  · exact .of (scan_sound _ f s (List.contains_iff_mem.mp h2))

/-! ## The precondition is what a call finds -/

variable {p : VerifiedProgram} {sys : SyscallHandler} {st : VmState} {d len : Nat} {sp ret : UInt64}

/-- A stack without gaps: `d + 1` frames up to `r10 + d * bump` lie in it, and the output in it below them. -/
theorem Pre.contiguous (hg : p.cfg.enableStackFrameGaps = false) 
    (hw : st.mem.stack.writable = true) (hv : st.mem.stack.vaddr.toNat + st.mem.stack.data.size < 2 ^ 64)
    (lo : st.mem.stack.vaddr.toNat + 4096 ≤ sp.toNat)
    (hi : sp.toNat + d * (bump p).toNat ≤ st.mem.stack.vaddr.toNat + st.mem.stack.data.size)
    (room : st.frames.size + d < p.cfg.maxCallDepth)
    (out : len = 0 ∨ st.mem.stack.vaddr.toNat ≤ ret.toNat ∧ ret.toNat + len + 4096 ≤ sp.toNat) :
    Pre (vm p sys) d len st sp ret st.mem := by
  have at' : ∀ a : UInt64, st.mem.stack.vaddr.toNat ≤ a.toNat → a.toNat + 8 ≤ st.mem.stack.vaddr.toNat + st.mem.stack.data.size →
      (stackAt p.cfg st.mem a 8).isSome := by
    intro a h1 h2
    have hge : a ≥ st.mem.stack.vaddr := UInt64.le_iff_toNat_le.mpr h1
    unfold stackAt MemRegion.offsetOf
    rw [ite_eq_left (by rw [hg]; rfl), ite_eq_left hge]
    dsimp only
    rw [UInt64.toNat_sub_of_le _ _ hge, show (8 : UInt64).toNat = 8 from rfl, ite_eq_left (by omega)]
    rfl
  have hr := ret.toNat_lt
  refine ⟨by omega, by omega, fun i hi' o ho => ⟨hw, ?_⟩, room, by omega, fun o ho _ => ?_, ?_⟩
  · have hm : i * (bump p).toNat ≤ d * (bump p).toNat := Nat.mul_le_mul_right _ hi'
    have e : (sp + UInt64.ofNat (i * (bump p).toNat) - 4096 + UInt64.ofNat o).toNat =
        sp.toNat + i * (bump p).toNat - 4096 + o := by
      have e1 : (sp + UInt64.ofNat (i * (bump p).toNat)).toNat = sp.toNat + i * (bump p).toNat := by
        rw [UInt64.toNat_add, UInt64.toNat_ofNat_of_lt' (show _ < 2 ^ 64 by omega)]; omega
      rw [UInt64.toNat_add, UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, e1]; show 4096 ≤ _; omega), e1,
        UInt64.toNat_ofNat_of_lt' (show o < 2 ^ 64 by omega), show (4096 : UInt64).toNat = 4096 from rfl]
      omega
    exact at' _ (by omega) (by omega)
  · rcases out with h | h
    · omega
    · have e : (ret + UInt64.ofNat o).toNat = ret.toNat + o := by
        rw [UInt64.toNat_add, UInt64.toNat_ofNat_of_lt' (show o < 2 ^ 64 by omega)]; omega
      exact stack_writable hw (at' _ (by omega) (by omega))
  · rcases out with h | h
    · exact .inl h
    · right; left; omega

/-- A stack with gaps: frame `k` of 4096 bytes starts at `8192 * k`; the callee's is frame `k`, and the output lies in
frame `j` before it. -/
theorem Pre.gapped (hg : p.cfg.enableStackFrameGaps = true) (hf : p.cfg.stackFrameSize = 4096) (hb : (bump p).toNat = 8192)
    (hw : st.mem.stack.writable = true) {k : Nat} (hv : st.mem.stack.vaddr.toNat + 8192 * (k + d + 1) < 2 ^ 64)
    (top : sp.toNat = st.mem.stack.vaddr.toNat + 8192 * k + 4096) (fit : 4096 * (k + d + 1) ≤ st.mem.stack.data.size)
    (room : st.frames.size + d < p.cfg.maxCallDepth)
    (out : len = 0 ∨ ∃ j x, j < k ∧ x + len ≤ 4096 ∧ ret.toNat = st.mem.stack.vaddr.toNat + 8192 * j + x) :
    Pre (vm p sys) d len st sp ret st.mem := by
  have at' : ∀ (a : UInt64) (j x : Nat), a.toNat = st.mem.stack.vaddr.toNat + 8192 * j + x → x + 8 ≤ 4096 → j ≤ k + d →
      (stackAt p.cfg st.mem a 8).isSome := by
    intro a j x h1 h2 h3
    have hge : a ≥ st.mem.stack.vaddr := UInt64.le_iff_toNat_le.mpr (by omega)
    unfold stackAt MemRegion.offsetOfGapped
    rw [ite_eq_right (by rw [hg]; decide), hf, ite_eq_right (by decide), ite_eq_left hge]
    dsimp only
    rw [UInt64.toNat_sub_of_le _ _ hge, show (8 : UInt64).toNat = 8 from rfl, h1,
      show st.mem.stack.vaddr.toNat + 8192 * j + x - st.mem.stack.vaddr.toNat = 4096 * (2 * j) + x by omega,
      show (4096 * (2 * j) + x) / 4096 = 2 * j by omega, show (4096 * (2 * j) + x) % 4096 = x by omega,
      show 2 * j % 2 = 0 by omega, show 2 * j / 2 = j by omega]
    rw [ite_eq_right (by simp; omega), ite_eq_left (by omega)]
    rfl
  have hr := ret.toNat_lt
  refine ⟨by omega, by rw [hb]; omega, fun i hi o ho => ⟨hw, ?_⟩, room, by rcases out with h | ⟨j, x, h1, h2, h3⟩ <;> omega, fun o ho _ => ?_, ?_⟩
  · refine at' _ (k + i) o ?_ ho (by omega)
    rw [hb]
    have e1 : (sp + UInt64.ofNat (i * 8192)).toNat = sp.toNat + i * 8192 := by
      rw [UInt64.toNat_add, UInt64.toNat_ofNat_of_lt' (show _ < 2 ^ 64 by omega)]; omega
    rw [UInt64.toNat_add, UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, e1]; show 4096 ≤ _; omega), e1,
      UInt64.toNat_ofNat_of_lt' (show o < 2 ^ 64 by omega), show (4096 : UInt64).toNat = 4096 from rfl]
    omega
  · rcases out with h | ⟨j, x, h1, h2, h3⟩
    · omega
    · refine stack_writable hw (at' _ j (x + o) ?_ (by omega) (by omega))
      rw [UInt64.toNat_add, UInt64.toNat_ofNat_of_lt' (show o < 2 ^ 64 by omega)]; omega
  · rcases out with h | ⟨j, x, h1, h2, h3⟩
    · exact .inl h
    · right; left; omega

namespace DivisionExample

/-- A funded call frame with 32 writable output bytes in the caller,
a frame for divmod and room for its nested helper. -/
def input (f : Nat) (num den : UInt64) : VmState := {
  pc := f, regs := #[0,0x200000000,num,0,den,0,0,0,0,0,0x200002000]
  frames := #[⟨0,0,0,0,0x200001000,0⟩], cu := 1000000
  mem := { (default : GuestMem) with stack := ⟨0x200000000, zeroByteArray 12288, true⟩ } }

theorem ready (hg : p.cfg.enableStackFrameGaps = false) (hb : (bump p).toNat = 4096)
    (hr : 2 < p.cfg.maxCallDepth) (f : Nat) (a b : UInt64) :
    let st := input f a b
    Pre (vm p sys) 1 32 st ((regs st).get 10) ((regs st).get 1) st.mem := by
  intro st
  have size : st.mem.stack.data.size = 12288 := by
    change (input f a b).mem.stack.data.size = 12288
    simp only [input]
    exact zeroByteArray_size 12288
  refine Pre.contiguous hg rfl ?_ ?_ ?_ hr (.inr ?_)
  · rw [size]; exact (by decide : 0x200000000 + 12288 < (2 : Nat) ^ 64)
  · exact (by decide : (0x200000000 : Nat) + 4096 ≤ 0x200002000)
  · rw [size, hb]; exact (by decide : (0x200002000 : Nat) + 1 * 4096 ≤ 0x200000000 + 12288)
  · exact ⟨Nat.le_refl _, by exact (by decide : (0x200000000 : Nat) + 32 + 4096 ≤ 0x200002000)⟩

/-- Every listed memory divmod on this stack configuration has real
funded instances. For 7 / 3 the quotient and remainder are 2 and 1.
With the extra zero certificate, 7 / 0 traps and 0 / 0 returns 1 and 0. -/
theorem scanOf_sound_nonvacuous {f : Nat} {s : Spec} (hit : (f, s) ∈ scan p)
    (kind : s.kind = .divmod) (mem : s.regs = false) (depth : s.depth = 1) (small : s.bound ≤ 1000000)
    (hg : p.cfg.enableStackFrameGaps = false) (hb : (bump p).toNat = 4096)
    (hr : 2 < p.cfg.maxCallDepth) :
    let good := input f 7 3
    let bad := input f 7 0
    let both := input f 0 0
    (∃ t, Reaches p sys good (s.steps (regs good)) t ∧ Returned good t ∧
      Post (vm p sys) s [2,0,1,0] (regs good) good.mem (regs t) t.mem) ∧
    (certZero p (scan p) f s = true →
      (∃ n t, n ≤ s.bound ∧ ∀ fuel, runFuel p sys (fuel + n) bad = .halt .divByZeroOrOverflow t) ∧
      ∃ n t, n ≤ s.bound ∧ Reaches p sys both n t ∧ Returned both t ∧
        Post (vm p sys) s [1,0,0,0] (regs both) both.mem (regs t) t.mem) := by
  intro good bad both
  have pre (a b : UInt64) : Pre (vm p sys) s.depth s.len (input f a b)
      ((regs (input f a b)).get 10) ((regs (input f a b)).get 1) (input f a b).mem := by
    rw [depth, show s.len = 32 by unfold Spec.len; rw [kind, mem]; rfl]
    exact ready hg hb hr f a b
  have pay (a b : UInt64) : Budget (input f a b) s.bound := by
    change (s.bound : Int) ≤ 1000000
    omega
  have nz : s.ok (regs good) := by
    intro _
    unfold Spec.arg
    rw [mem]
    exact (by decide : nat2 3 0 ≠ 0)
  have words : s.words (regs good) = [2,0,1,0] := by
    unfold Spec.words Spec.arg
    rw [kind, mem]
    change Kind.words .divmod 7 0 3 0 = _
    decide +kernel
  obtain ⟨t, _, run, ret, _, _, _, post⟩ := Certified.of (scan_sound (vm p sys) _ _ hit)
    good rfl (Nat.le_refl 1) rfl (pre 7 3) nz (pay 7 3)
  rw [words] at post
  refine ⟨⟨t, run, ret, post⟩, fun checked => ?_⟩
  have zero := CertifiedZero.of (certZero_sound (scan_sound (vm p sys)) checked)
  have z (a : UInt64) : bot2 s (regs (input f a 0)) = 0 := by
    unfold bot2 Spec.arg; rw [mem]; rfl
  obtain ⟨n, t, hn, reach, returned, _, finish⟩ :=
    (zero both rfl (Nat.le_refl 1) rfl (pre 0 0) (pay 0 0) (z 0)).1 (by unfold top2 Spec.arg; rw [mem]; rfl)
  exact ⟨(zero bad rfl (Nat.le_refl 1) rfl (pre 7 0) (pay 7 0) (z 7)).2
    (by unfold top2 Spec.arg; rw [mem]; exact (by decide : nat2 7 0 ≠ 0)), n, t, hn, reach, returned, finish⟩

end DivisionExample

#trjitt_verify_axioms DivisionExample.scanOf_sound_nonvacuous

/-! ## The shifts are shifts -/

/-- What `Kind.words` says of a shift by less than 128, as arithmetic. -/
theorem words_shl (a b s z : UInt64) (hs : s.toNat < 128) :
    Kind.words .shl a b s z = [lowW (nat2 a b * 2 ^ s.toNat), highW (nat2 a b * 2 ^ s.toNat)] := by
  obtain ⟨h1, h2⟩ := words_eq (shl_nat2 a b s hs)
  simp only [Kind.words, h1, h2]

theorem words_shr (a b s z : UInt64) (hs : s.toNat < 128) :
    Kind.words .shr a b s z = [lowW (nat2 a b / 2 ^ s.toNat), highW (nat2 a b / 2 ^ s.toNat)] := by
  have lo : Fn.shrLo.eval a b s 0 = lowW (nat2 a b / 2 ^ s.toNat) := by
    apply UInt64.toNat_inj.mp; rw [shrLo_toNat a b s hs, lowW_toNat]
  have hi : Fn.shrHi.eval b s 0 0 = highW (nat2 a b / 2 ^ s.toNat) := by
    apply UInt64.toNat_inj.mp
    have hb := b.toNat_lt
    have e : nat2 a b / 2 ^ s.toNat / 2 ^ 64 = b.toNat / 2 ^ s.toNat := by
      rw [Nat.div_div_eq_div_mul, Nat.mul_comm, ← Nat.div_div_eq_div_mul]
      congr 1
      have := a.toNat_lt
      unfold nat2; omega
    have hlt : b.toNat / 2 ^ s.toNat < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hb
    rw [highW_toNat, e, Nat.mod_eq_of_lt hlt]
    simp only [Fn.eval, and64]
    split
    · rw [shr_toNat, Nat.mod_eq_of_lt (by omega)]
    · rename_i h
      rw [Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hb (Nat.pow_le_pow_right (by decide) (by omega)))]; rfl
  simp only [Kind.words, lo, hi]

/-! ## As words -/

def Kind.code : Kind → UInt64
  | .mul => 1 | .shl => 2 | .shr => 3 | .divmod => 4 | .div => 5 | .rem => 6

def pushWord (b : ByteArray) (w : UInt64) : ByteArray :=
  (List.range 8).foldl (fun b i => b.push (w >>> (8 * i).toUInt64).toUInt8) b

/-- A record of the C interface (`TrjittIntrinsic`): entry, kind, whether arguments and results are in registers from r1
on and in r0 and r1, frames below its own, the most instructions. -/
def record (b : ByteArray) (x : Nat × Spec) : ByteArray :=
  [x.1.toUInt64, x.2.kind.code, if x.2.regs then 1 else 0, x.2.depth.toUInt64, x.2.bound.toUInt64].foldl pushWord b

def intrinsicsWords (p : VerifiedProgram) : ByteArray := (intrinsics p).foldl record .empty

#trjitt_verify_axioms intrinsicAt_sound
#trjitt_verify_axioms intrinsics_sound
#trjitt_verify_axioms words_shl
#trjitt_verify_axioms words_shr
#trjitt_verify_axioms Pre.contiguous
#trjitt_verify_axioms Pre.gapped

end Trjitt.Decompile.Udiv128
