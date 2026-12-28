-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Backend.X64MemCallFind
import Trjitt.Backend.X64MemCmp

/-!
# Proved Constant-Length Memory Bodies & Commit Epilogues (`Trjitt.Backend.X64MemCallBodies`)

Proves the constant-length fast-path bodies and commit epilogues of `X64MemCall`:
- `moveBody_run`: copies `n` bytes (`8 ≤ n < 2750`) from `rcx` to `rdx` into `Fill`.
- `setBody_run`: fills `n` bytes (`16 ≤ n < 2750`) at `rdx` with constant byte `c` into `Fill`.
- `cmpBody_run`: clears `[rbp + res]`, compares `n` bytes (`16 ≤ n ≤ 64`, `16 ∣ n`) at `rdx`/`rcx`
  via fast 8B pre-check + SSE2 `pcmpeqb`/`pand`/`pmovmskb` + mismatch scan, and commits.
- `doneDst_run` and `doneCmp_run` specify the debit, return registers and return address.
  The comparison frame allows stack scratch below the entry stack pointer, including the
  watermark slot. It leaves the final contents of that slot unspecified.
-/

namespace Trjitt.Backend.X64MemCall
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

open BitVec ZellicX86 ZellicX86.Decode Trjitt.Sbpf Trjitt.Ir
open Trjitt.Tactics Trjitt.Tactics.ZellicX86Sim Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Encoder Trjitt.Emit.X64Step Trjitt.Emit.X64Stepper
open Trjitt.Emit.MemAndCallSim
open Trjitt.Backend Trjitt.Backend.BitVecBridges Trjitt.Backend.X64IsaLemmas
open Trjitt.Backend.X64CodeBuf Trjitt.Backend.X64EmitOps Trjitt.Backend.X64Emit
open Trjitt.Backend.X64HostOracle
open Trjitt.Backend.X64StoreFault Trjitt.Backend.X64CallKit
open Trjitt.Backend.X64SsePubkey (getX setX getX_setX_self getX_setX_ne rd128 step_movups movupsRm
  byteMask byteMask_bit ofBytes_bit)
open Trjitt.Backend.X64MemFill (step_movupsMr movupsMr InBuf FillOk Fill SrcOk toBytesLE_readBytes
  toBytesLE_getElem filled_write)
open Trjitt.Backend.X64MemRoutine (Asm resolve labelAt toward At addr_up addr_down addr_plus
  keep_set Diff bsf_step lowest_spec word_byte byte_eq_iff sub_bytes bsf64rr)
open Trjitt.Backend.X64XmmProofs (movqXmmFromGprBytes)
open Trjitt.Backend.X64OpSimMem (step_mov32mi)

/-! ## 1. `pieces` Coverage & BitVec Helpers -/

theorem pieces_bounds {w n : Nat} (hw : 0 < w) (hwn : w ≤ n) :
    ∀ d ∈ pieces w n, d + w ≤ n := by
  intro d hd
  unfold pieces at hd
  rw [List.mem_append] at hd
  rcases hd with hd | hd
  · rw [List.mem_map] at hd
    obtain ⟨i, hi, rfl⟩ := hd
    rw [List.mem_range] at hi
    have h1 : (i + 1) * w = i * w + w := Nat.succ_mul i w
    have h2 : (i + 1) * w ≤ (n / w) * w := Nat.mul_le_mul_right w hi
    have h3 := Nat.div_mul_le_self n w
    omega
  · split at hd
    · cases hd
    · simp only [List.mem_singleton] at hd; subst hd; omega

theorem pieces_cover {w n : Nat} (hw : 0 < w) (hwn : w ≤ n) :
    ∀ i, i < n → ∃ d ∈ pieces w n, d ≤ i ∧ i < d + w := by
  intro i hi
  by_cases hq : i / w < n / w
  · refine ⟨(i / w) * w, ?_, ?_, ?_⟩
    · unfold pieces; rw [List.mem_append]; left
      exact List.mem_map.mpr ⟨i / w, List.mem_range.mpr hq, rfl⟩
    · exact Nat.div_mul_le_self i w
    · have := Nat.div_add_mod i w
      have := Nat.mod_lt i hw
      rw [Nat.mul_comm]; omega
  · have hrem : n % w ≠ 0 := by
      have := Nat.div_add_mod n w
      have := Nat.div_add_mod i w
      have := Nat.mod_lt i hw
      intro h0
      have : n = w * (n / w) := by omega
      have : i / w < n / w := Nat.div_lt_of_lt_mul (by omega)
      exact hq this
    refine ⟨n - w, ?_, ?_, by omega⟩
    · unfold pieces; rw [List.mem_append]; right
      simp [beq_eq_false_iff_ne.mpr hrem]
    · have := Nat.div_add_mod n w
      have := Nat.div_add_mod i w
      have := Nat.mod_lt n hw
      have : n / w ≤ i / w := by omega
      have : w * (n / w) ≤ w * (i / w) := Nat.mul_le_mul_left w this
      omega

theorem pieces_len_le {w n : Nat} : (pieces w n).length ≤ n / w + 1 := by
  unfold pieces
  rw [List.length_append, List.length_map, List.length_range]
  split <;> simp

private theorem sext_ofNat_lt {n : Nat} (hn : n < 2 ^ 31) :
    (Int32.ofNat n).toBitVec.signExtend 64 = BitVec.ofNat 64 n := by
  have h1 : ((Int32.ofNat n).toBitVec.signExtend 64).toInt = (Int32.ofNat n).toInt := by
    rw [BitVec.toInt_signExtend_of_le (by decide)]; rfl
  have h2 : (Int32.ofNat n).toInt = (n : Int) := by
    show (BitVec.ofNat 32 n).toInt = (n : Int)
    rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    simp [show 2 * n < 2 ^ 32 by omega]
  have h3 := h1.trans h2
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hlt := ((Int32.ofNat n).toBitVec.signExtend 64).isLt
  rw [BitVec.toInt_eq_toNat_cond] at h3
  split at h3 <;> omega

private theorem sext_neg_small {c : Nat} (hc : c ≤ 128) :
    (Int32.ofInt (-(c : Int))).toBitVec.signExtend 64 = -(BitVec.ofNat 64 c) := by
  have h1 : ((Int32.ofInt (-(c : Int))).toBitVec.signExtend 64).toInt = (Int32.ofInt (-(c : Int))).toInt := by
    rw [BitVec.toInt_signExtend_of_le (by decide)]; rfl
  have h2 : (Int32.ofInt (-(c : Int))).toInt = -(c : Int) := by
    rw [Int32.toInt_ofInt, show Int32.size = 2 ^ 32 from rfl,
      Int.bmod_eq_of_le (by omega) (by omega)]
  have h3 := h1.trans h2
  have h4 : (-(BitVec.ofNat 64 c)).toInt = -(c : Int) := by
    rw [BitVec.toInt_neg_of_ne_intMin (by
      intro heq; have := congrArg BitVec.toNat heq; simp [BitVec.toNat_intMin] at this; omega),
      BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    simp [show 2 * c < 2 ^ 64 by omega]
  exact BitVec.eq_of_toInt_eq (h3.trans h4.symm)

private theorem addr_add_ofNat (X : Addr) (base d : Nat) (hd : d < 2 ^ 31) :
    X.add base + (Int32.ofNat d).toBitVec.signExtend 64 = X.add (base + d) :=
  addr_up (sext_ofNat_lt hd) rfl

private theorem addr_add_intNat (X : Addr) (base d : Nat) (hd : d < 2 ^ 31) :
    X.add base + (Int32.ofInt (d : Int)).toBitVec.signExtend 64 = X.add (base + d) :=
  addr_up (sext_ofNat_lt hd) rfl

private theorem addr_sub_small (X : Addr) (base r : Nat) (hr1 : 1 ≤ r) (hr2 : r < 16) (hb : 16 ≤ base) :
    X.add base + (Int32.ofInt ((r : Int) - 16)).toBitVec.signExtend 64 = X.add (base + r - 16) := by
  have heq : (r : Int) - 16 = -((16 - r : Nat) : Int) := by omega
  rw [heq]
  exact addr_down (sext_neg_small (by omega)) (by omega)

/-- Predicate for image code bytes at offset `o`. -/
abbrev ImgSlice (img : ByteArray) : Nat → List Byte → Prop :=
  fun o bs => CodeBuf.SliceAt img o (bs.map byteToU8)

private theorem fill_jcc_step {prof : Profile} {s0 s : State} {img : ByteArray} {L : Nat → Nat}
    {e D : Addr} {n J k k1 l : Nat} {val : Nat → Byte} {g g' : Gprs} {done : Nat → Prop}
    {cc : X64Cond} {x y : Bool}
    (z : FillOk prof s0 e (ImgSlice img) D n) (h : Fill s0 e D n val (J + k) g done s)
    (hst : ∀ mem vec cf zf, Is s0.cpu.pkru s0.cpu.rflags.df s ⟨e.add (J + k), g, mem, vec, cf, zf⟩ →
      ExecSteps prof 1 s (fun s' => Is s0.cpu.pkru s0.cpu.rflags.df s' ⟨e.add (J + k1), g', mem, vec, x, y⟩))
    (cj : CodeBuf.SliceAt img (J + k1) ((jccRel32 cc (toward (k1 + 6) (L l))).map byteToU8))
    (hk1 : k1 + 6 < 2 ^ 30) (hl : L l < 2 ^ 30)
    (hcan : Addr.canonical prof.feat.la57 (e.add (J + L l)) = true) (hcc : ccTracked cc = true) :
    ExecSteps prof 2 s (Fill s0 e D n val (J + if ccVal cc x y then L l else k1 + 6) g' done) := by
  obtain ⟨mem, vec, cf, zf, is, fr, hv⟩ := h
  refine ExecSteps.step (hst mem vec cf zf is) fun s1 is1 => ?_
  have h1 : Fill s0 e D n val (J + k1) g' done s1 := ⟨mem, vec, x, y, is1, fr, hv⟩
  by_cases hval : ccVal cc x y = true
  · rw [ite_eq_left hval]
    exact (K.jcc32_taken is1 cc _ _ (J + L l) (h1.bytes z cj) hcc hval (toward_exact e hk1 hl) hcan rfl).mono
      fun _ h' => ⟨mem, vec, _, _, h', fr, hv⟩
  · rw [ite_eq_right hval]
    have hfall := K.jcc32_fall is1 cc _ _ (h1.bytes z cj) hcc (by simpa using hval) rfl
    rw [show J + k1 + 6 = J + (k1 + 6) by omega] at hfall
    exact hfall.mono fun _ h' => ⟨mem, vec, _, _, h', fr, hv⟩

private theorem xmm_val_lt {i : Nat} (hi : i < 8) : (xmm i).val = i := by
  unfold xmm; exact Nat.mod_eq_of_lt hi

private theorem zipIdx_props : ∀ (xs : List Nat) (start : Nat),
    (∀ p ∈ xs.zipIdx start, p.1 ∈ xs ∧ start ≤ p.2 ∧ p.2 < start + xs.length) ∧
    ((xs.zipIdx start).map Prod.snd).Nodup
  | [], _ => ⟨fun _ h => by simp at h, List.nodup_nil⟩
  | x :: xs, start => by
    obtain ⟨ih1, ih2⟩ := zipIdx_props xs (start + 1)
    refine ⟨fun p hp => ?_, ?_⟩
    · simp only [List.zipIdx_cons, List.mem_cons] at hp
      rcases hp with rfl | hp
      · exact ⟨by simp, Nat.le_refl _, by simp⟩
      · obtain ⟨hm, h1, h2⟩ := ih1 p hp
        exact ⟨by simp [hm], by omega, by simp; omega⟩
    · simp only [List.zipIdx_cons, List.map_cons, List.nodup_cons]
      refine ⟨fun hmem => ?_, ih2⟩
      rw [List.mem_map] at hmem
      obtain ⟨p, hp, heq⟩ := hmem
      have := (ih1 p hp).2.1
      omega

private theorem zipIdx_mem_fst {xs : List Nat} {d : Nat} (hd : d ∈ xs) :
    ∃ i, (d, i) ∈ xs.zipIdx := by
  have h : ∀ (ys : List Nat) (s : Nat), d ∈ ys → ∃ i, (d, i) ∈ ys.zipIdx s := by
    intro ys
    induction ys with
    | nil => intro _ h; cases h
    | cons y ys ih =>
      intro s h
      rw [List.mem_cons] at h
      rcases h with rfl | h
      · exact ⟨s, by simp⟩
      · obtain ⟨i, hi⟩ := ih (s + 1) h
        exact ⟨i, by simp [hi]⟩
  exact h xs 0 hd

/-! ## 2. `movePieces` and `moveBody_run` (`8 ≤ n < 2750`) -/

section MoveBody

variable {prof : Profile} {s0 s : State} {img : ByteArray} {off : UInt32 → Nat} {L : Nat → Nat}
  {e D S : Addr} {n J k : Nat} {val : Nat → Byte} {g : Gprs} {done : Nat → Prop}

/-- Run a sequence of `movupsRm (xmm i) rcx d` loads without changing memory or GPRs. -/
theorem loadBatch_run (z : FillOk prof s0 e (ImgSlice img) D n) (hs : SrcOk prof s0 D S n val)
    {base : Nat} (hcx : g.get rcx = S.add base) :
    ∀ (xs : List (Nat × Nat)) (k : Nat) (s : State) (mem : ZellicX86.Memory) (vec : VecRegs) (cf zf : Bool),
      Is s0.cpu.pkru s0.cpu.rflags.df s ⟨e.add (J + k), g, mem, vec, cf, zf⟩ →
      MemFrame (InBuf D n) s0.proc.mm.mem mem →
      (∀ i, i < n → done i → mem.readByte (D.add i) = val i) →
      (∀ p ∈ xs, p.2 < 8 ∧ base + p.1 + 16 ≤ n ∧ p.1 < 2 ^ 31) →
      (xs.map Prod.snd).Nodup →
      AsmAt img off L J k (xs.map fun (d, i) => .ins (movupsRm (xmm i) rcx (Int32.ofNat d))) →
      ExecReach prof s (fun s' => ∃ vec',
        Is s0.cpu.pkru s0.cpu.rflags.df s'
          ⟨e.add (J + (k + asmLen (xs.map fun (d, i) => .ins (movupsRm (xmm i) rcx (Int32.ofNat d))))),
           g, mem, vec', cf, zf⟩ ∧
        (∀ p ∈ xs, getX vec' p.2 = rd128 mem (S.add (base + p.1))) ∧
        (∀ j, j < 8 → j ∉ xs.map Prod.snd → getX vec' j = getX vec j)) := by
  intro xs
  induction xs with
  | nil =>
    intro k s mem vec cf zf is _ _ _ _ _
    exact ExecReach.refl ⟨vec, by simpa [asmLen] using is, ⟨fun _ hp => by simp at hp, fun _ _ _ => rfl⟩⟩
  | cons p xs ih =>
    intro k s mem vec cf zf is fr hv hbd hnd hc
    rcases p with ⟨d, i⟩
    simp only [List.map_cons, asmAt_cons_ins] at hc
    obtain ⟨c1, crest⟩ := hc
    have hp := hbd (d, i) (by simp)
    have hnd' : i ∉ xs.map Prod.snd ∧ (xs.map Prod.snd).Nodup := by
      simpa [List.map_cons, List.nodup_cons] using hnd
    have hfill : Fill s0 e D n val (J + k) g done s := ⟨mem, vec, cf, zf, is, fr, hv⟩
    have hr := hfill.perm (prof := prof) hs.read
    have b1 := hfill.bytes z c1
    have hstep := step_movups is (xmm i) rcx (Int32.ofNat d) ⟨S, n⟩ (base + d) (by decide) b1 hr
      (show base + d + 16 ≤ n by omega) (by rw [hcx]; exact addr_add_ofNat S base d hp.2.2)
    rw [addr_add_add, Nat.add_assoc] at hstep
    refine ExecReach.trans (ExecReach.of_steps hstep) fun s1 is1 => ?_
    have hrec := ih (k + (movupsRm (xmm i) rcx (Int32.ofNat d)).length) s1 mem
      (setX vec (xmm i).val (rd128 mem (S.add (base + d)))) cf zf is1 fr hv
      (fun q hq => hbd q (by simp [hq])) hnd'.2 crest
    refine hrec.mono fun s' ⟨vec', is', hget, hkeep⟩ => ⟨vec', ?_, ?_, ?_⟩
    · refine ⟨by rw [is'.rip]; exact congrArg e.add (by simp only [List.map_cons, asmLen_cons, Asm.len]; omega),
        is'.gpr, is'.mem, is'.vec, is'.cf, is'.zf, is'.tf, is'.ac, is'.df, is'.pkru, is'.shstk⟩
    · intro q hq
      rw [List.mem_cons] at hq
      rcases hq with rfl | hq
      · rw [hkeep i hp.1 hnd'.1, xmm_val_lt hp.1, getX_setX_self]
      · exact hget q hq
    · intro j hj hjn
      have hjne : j ≠ i ∧ j ∉ xs.map Prod.snd := by
        simpa [List.map_cons, List.mem_cons, _root_.not_or] using hjn
      rw [hkeep j hj hjne.2, xmm_val_lt hp.1]
      exact getX_setX_ne vec (fun he => hjne.1 (by
        have := congrArg Fin.val he
        simp [xmmOf, Nat.mod_eq_of_lt (by omega : j < 32), Nat.mod_eq_of_lt (by omega : i < 32)] at this
        exact this)) _

/-- Run a sequence of `movupsMr rdx d (xmm i)` stores into `Fill` using preloaded XMM regs. -/
theorem storeBatch_run (z : FillOk prof s0 e (ImgSlice img) D n) (hs : SrcOk prof s0 D S n val)
    {base : Nat} (hdx : g.get rdx = D.add base) :
    ∀ (xs : List (Nat × Nat)) (k : Nat) (s : State) (done : Nat → Prop)
      (mem : ZellicX86.Memory) (vec : VecRegs) (cf zf : Bool),
      Is s0.cpu.pkru s0.cpu.rflags.df s ⟨e.add (J + k), g, mem, vec, cf, zf⟩ →
      MemFrame (InBuf D n) s0.proc.mm.mem mem →
      (∀ i, i < n → done i → mem.readByte (D.add i) = val i) →
      (∀ p ∈ xs, p.2 < 8 ∧ base + p.1 + 16 ≤ n ∧ p.1 < 2 ^ 31 ∧
        getX vec p.2 = rd128 s0.proc.mm.mem (S.add (base + p.1))) →
      AsmAt img off L J k (xs.map fun (d, i) => .ins (movupsMr rdx (Int32.ofNat d) (xmm i))) →
      ExecReach prof s (Fill s0 e D n val
        (J + (k + asmLen (xs.map fun (d, i) => .ins (movupsMr rdx (Int32.ofNat d) (xmm i)))))
        g (fun j => done j ∨ ∃ p ∈ xs, base + p.1 ≤ j ∧ j < base + p.1 + 16)) := by
  intro xs
  induction xs with
  | nil =>
    intro k s done mem vec cf zf is fr hv _ _
    exact ExecReach.refl ⟨mem, vec, cf, zf, by simpa [asmLen] using is, fr,
      fun i hi hd => hv i hi (hd.resolve_right fun ⟨_, h, _⟩ => nomatch h)⟩
  | cons p xs ih =>
    intro k s done mem vec cf zf is fr hv hbd hc
    rcases p with ⟨d, i⟩
    simp only [List.map_cons, asmAt_cons_ins] at hc
    obtain ⟨c1, crest⟩ := hc
    have hp := hbd (d, i) (by simp)
    have hfill : Fill s0 e D n val (J + k) g done s := ⟨mem, vec, cf, zf, is, fr, hv⟩
    have hw := hfill.perm (prof := prof) z.write
    have b1 := hfill.bytes z c1
    have hstep := step_movupsMr is (xmm i) rdx (Int32.ofNat d) ⟨D, n⟩ (base + d) (by decide) b1 hw
      (show base + d + 16 ≤ n by omega) (by rw [hdx]; exact addr_add_ofNat D base d hp.2.2.1)
    rw [addr_add_add, Nat.add_assoc] at hstep
    let bs := toBytesLE (getX vec (xmm i).val) 16
    have hbs : bs.length = 16 := zellicX86_toBytesLE_length _ _
    have hbytes : ∀ j (hj : j < bs.length), bs[j] = val (base + d + j) := by
      intro j hj
      have hj' : j < 16 := by rw [hbs] at hj; exact hj
      dsimp only [bs]
      rw [toBytesLE_getElem, xmm_val_lt hp.1, hp.2.2.2]
      have hlen16 : j < (toBytesLE (ofBytesLE 128 (readBytes s0.proc.mm.mem (S.add (base + d)) 16)) 16).length := by
        rw [zellicX86_toBytesLE_length]; exact hj'
      have htb := toBytesLE_readBytes (w := 128) (n := 16) (by decide) s0.proc.mm.mem (S.add (base + d)) j hlen16
      exact ((toBytesLE_getElem _ _ _ hlen16).symm.trans htb).trans (by rw [addr_add_add, hs.val _ (by omega)])
    have hfw := filled_write (val := val) (done := done) z.canon fr hv
      (o := base + d) (bs := bs) (by rw [hbs]; exact hp.2.1) hbytes (fun j hj => by
        have hj' : j < 16 := by rw [hbs] at hj; exact hj
        have hm := mapped_of_spanPerm hw (o := base + d) (n := 16) (show base + d + 16 ≤ n by omega) j hj'
        rwa [is.mem] at hm)
    rw [hbs] at hfw
    refine ExecReach.trans (ExecReach.of_steps hstep) fun s1 is1 => ?_
    have hrec := ih (k + (movupsMr rdx (Int32.ofNat d) (xmm i)).length) s1
      (fun j => done j ∨ (base + d ≤ j ∧ j < base + d + 16))
      (writeBytes mem (D.add (base + d)) bs) vec cf zf
      is1 hfw.1 hfw.2 (fun q hq => hbd q (by simp [hq])) crest
    refine hrec.mono fun s' h' => h'.mono (by simp only [List.map_cons, asmLen_cons, Asm.len]; omega) rfl ?_
    intro j _ hj
    rcases hj with hj | ⟨q, hq, hq1, hq2⟩
    · exact Or.inl (Or.inl hj)
    · rw [List.mem_cons] at hq
      rcases hq with rfl | hq
      · exact Or.inl (Or.inr ⟨hq1, hq2⟩)
      · exact Or.inr ⟨q, hq, hq1, hq2⟩

/-- `movePieces f ps` copies every 16-byte chunk in `ps` (up to `8 * f` chunks) from `S + base` to `D + base`. -/
theorem movePieces_run (z : FillOk prof s0 e (ImgSlice img) D n) (hs : SrcOk prof s0 D S n val)
    {base : Nat} (hcx : g.get rcx = S.add base) (hdx : g.get rdx = D.add base) :
    ∀ (f : Nat) (ps : List Nat) (k : Nat) (s : State) (done : Nat → Prop),
      ps.length ≤ 8 * f →
      (∀ d ∈ ps, base + d + 16 ≤ n ∧ d < 2 ^ 31) →
      AsmAt img off L J k (movePieces f ps) →
      Fill s0 e D n val (J + k) g done s →
      ExecReach prof s (Fill s0 e D n val (J + (k + asmLen (movePieces f ps))) g
        (fun j => done j ∨ ∃ d ∈ ps, base + d ≤ j ∧ j < base + d + 16)) := by
  intro f
  induction f with
  | zero =>
    intro ps k s done hlen _ _ hf
    have hnil : ps = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hnil
    exact ExecReach.refl (hf.mono (by simp [movePieces, asmLen]) rfl fun j _ h =>
      h.resolve_right fun ⟨_, hm, _⟩ => nomatch hm)
  | succ f ih =>
    intro ps k s done hlen hbd hc hf
    cases ps with
    | nil =>
      exact ExecReach.refl (hf.mono (by simp [movePieces, asmLen]) rfl fun j _ h =>
        h.resolve_right fun ⟨_, hm, _⟩ => nomatch hm)
    | cons d0 ps0 =>
      let ps := d0 :: ps0
      have hne : ps.isEmpty = false := rfl
      have hmp : movePieces (f + 1) ps =
          (ps.take 8).zipIdx.map (fun (d, i) => .ins (movupsRm (xmm i) rcx (Int32.ofNat d))) ++
          (ps.take 8).zipIdx.map (fun (d, i) => .ins (movupsMr rdx (Int32.ofNat d) (xmm i))) ++
          movePieces f (ps.drop 8) := by
        simp [ps, movePieces]
      rw [hmp, asmAt_append, asmAt_append] at hc
      obtain ⟨⟨hc1, hc2⟩, hc3⟩ := hc
      obtain ⟨mem, vec, cf, zf, is, fr, hv⟩ := hf
      obtain ⟨hz1, hz2⟩ := zipIdx_props (ps.take 8) 0
      have htake_le : (ps.take 8).length ≤ 8 := List.length_take_le 8 ps
      have hbd_take : ∀ p ∈ (ps.take 8).zipIdx, p.2 < 8 ∧ base + p.1 + 16 ≤ n ∧ p.1 < 2 ^ 31 := by
        intro p hp
        obtain ⟨hm, _, hlt⟩ := hz1 p hp
        have hm' : p.1 ∈ ps := List.mem_of_mem_take hm
        have := hbd p.1 hm'
        exact ⟨by omega, this.1, this.2⟩
      have hld := loadBatch_run z hs hcx (ps.take 8).zipIdx k s mem vec cf zf is fr hv hbd_take hz2 hc1
      refine ExecReach.trans hld fun s1 ⟨vec1, is1, hget1, _⟩ => ?_
      have hrd_eq : ∀ p ∈ (ps.take 8).zipIdx,
          rd128 mem (S.add (base + p.1)) = rd128 s0.proc.mm.mem (S.add (base + p.1)) := by
        intro p hp
        have hp' := hbd_take p hp
        unfold rd128
        congr 1
        apply List.ext_getElem
        · simp [readBytes, byteAddrs]
        · intro j hj1 hj2
          have hj' : j < 16 := by simpa [readBytes, byteAddrs] using hj1
          simp only [readBytes, byteAddrs, List.getElem_map, List.getElem_range]
          rw [addr_add_add]
          exact fr.read _ (hs.apart _ (by omega))
      have hbd_st : ∀ p ∈ (ps.take 8).zipIdx, p.2 < 8 ∧ base + p.1 + 16 ≤ n ∧ p.1 < 2 ^ 31 ∧
          getX vec1 p.2 = rd128 s0.proc.mm.mem (S.add (base + p.1)) := by
        intro p hp
        have hp' := hbd_take p hp
        exact ⟨hp'.1, hp'.2.1, hp'.2.2, (hget1 p hp).trans (hrd_eq p hp)⟩
      have hst := storeBatch_run z hs hdx (ps.take 8).zipIdx _ s1 done mem vec1 cf zf is1 fr hv hbd_st hc2
      refine ExecReach.trans hst fun s2 h2 => ?_
      have h2' : Fill s0 e D n val (J + (k + asmLen
          (((ps.take 8).zipIdx.map fun (d, i) => .ins (movupsRm (xmm i) rcx (Int32.ofNat d))) ++
           ((ps.take 8).zipIdx.map fun (d, i) => .ins (movupsMr rdx (Int32.ofNat d) (xmm i))))))
          g (fun j => done j ∨ ∃ p ∈ (ps.take 8).zipIdx, base + p.1 ≤ j ∧ j < base + p.1 + 16) s2 := by
        exact h2.mono (by rw [asmLen_append]; omega) rfl (fun _ _ h => h)
      have hlen' : ps.length ≤ 8 * (f + 1) := hlen
      have hrec := ih (ps.drop 8) _ s2 _ (by rw [List.length_drop]; omega)
        (fun d hd => hbd d (List.mem_of_mem_drop hd)) hc3 h2'
      refine hrec.mono fun s3 h3 => h3.mono (by rw [hmp, asmLen_append, asmLen_append, asmLen_append]; omega) rfl ?_
      intro j _ hj
      rcases hj with hj | ⟨d, hd, h1, h2⟩
      · exact Or.inl (Or.inl hj)
      · have hsplit : ps = ps.take 8 ++ ps.drop 8 := (List.take_append_drop 8 ps).symm
        change d ∈ ps at hd
        rw [hsplit, List.mem_append] at hd
        rcases hd with hd | hd
        · obtain ⟨i, hi⟩ := zipIdx_mem_fst hd
          exact Or.inl (Or.inr ⟨(d, i), hi, h1, h2⟩)
        · exact Or.inr ⟨d, hd, h1, h2⟩

/-- 64-byte loop for `moveBody n` when `256 < n < 2750`. -/
private theorem move_loop64 (z : FillOk prof s0 e (ImgSlice img) D n) (hs : SrcOk prof s0 D S n val)
    (hn : n < 2750) (k60 : Nat) (hL60 : L 60 = k60)
    (hk60 : k60 + asmLen (movePieces 1 (pieces 16 64) ++
      [.ins (alu64ri32 .add rcx 64), .ins (alu64ri32 .add rdx 64),
       .ins (alu32ri32 .sub rax 1), .jcc .ne 60]) < 2 ^ 30)
    (hcan60 : Addr.canonical prof.feat.la57 (e.add (J + k60)) = true)
    (hc : AsmAt img off L J k60 (movePieces 1 (pieces 16 64) ++
      [.ins (alu64ri32 .add rcx 64), .ins (alu64ri32 .add rdx 64),
       .ins (alu32ri32 .sub rax 1), .jcc .ne 60])) :
    ∀ (m : Nat) (base : Nat) (s : State) (g : Gprs),
      1 ≤ m → base + 64 * m = 64 * (n / 64) →
      g.get rcx = S.add base → g.get rdx = D.add base → g.get rax = BitVec.ofNat 64 m →
      Fill s0 e D n val (J + k60) g (fun j => j < base) s →
      ExecReach prof s (fun s' => ∃ g', Keep [rax, rcx, rdx] g g' ∧
        g'.get rcx = S.add (64 * (n / 64)) ∧ g'.get rdx = D.add (64 * (n / 64)) ∧
        Fill s0 e D n val (J + (k60 + asmLen (movePieces 1 (pieces 16 64) ++
          [.ins (alu64ri32 .add rcx 64), .ins (alu64ri32 .add rdx 64),
           .ins (alu32ri32 .sub rax 1), .jcc .ne 60]))) g' (fun j => j < 64 * (n / 64)) s') := by
  intro m
  induction m with
  | zero => intro _ _ _ h; omega
  | succ m ih =>
    intro base s g _ hsum hcx hdx hax hf
    have hdiv_le : 64 * (n / 64) ≤ n := Nat.mul_div_le n 64
    have hcs := asmAt_append.mp hc
    obtain ⟨hc1, hc2⟩ := hcs
    rw [asmAt_cons_ins, asmAt_cons_ins, asmAt_cons_ins, asmAt_cons_jcc] at hc2
    obtain ⟨ca1, ca2, ca3, ca4, -⟩ := hc2
    have hmp := movePieces_run z hs hcx hdx 1 (pieces 16 64) k60 s (fun j => j < base)
      (by decide) (fun d hd => by have := pieces_bounds (w := 16) (n := 64) (by decide) (by decide) d hd; omega)
      hc1 hf
    refine ExecReach.trans hmp fun s1 h1 => ?_
    have h1' : Fill s0 e D n val (J + (k60 + asmLen (movePieces 1 (pieces 16 64)))) g
        (fun j => j < base + 64) s1 := by
      refine h1.mono rfl rfl fun j _ hj => ?_
      by_cases hlt : j < base
      · exact Or.inl hlt
      · right
        obtain ⟨d, hd, h1, h2⟩ := pieces_cover (w := 16) (n := 64) (by decide) (by decide) (j - base) (by omega)
        exact ⟨d, hd, by omega, by omega⟩
    refine ExecReach.trans (ExecReach.of_steps (h1'.reg fun _ _ _ _ is => by
      have st := K.add64ri is rcx 64 _ (h1'.bytes z ca1) rfl
      rw [hcx, addr_up (c := 64) (by decide +kernel) rfl, Nat.add_assoc] at st
      exact st.mono fun _ h => ⟨_, _, _, h⟩)) fun s2 h2 => ?_
    refine ExecReach.trans (ExecReach.of_steps (h2.reg fun _ _ _ _ is => by
      have st := K.add64ri is rdx 64 _ (h2.bytes z ca2) rfl
      rw [gprs_get_set_ne _ (by decide), hdx, addr_up (c := 64) (by decide +kernel) rfl, Nat.add_assoc] at st
      exact st.mono fun _ h => ⟨_, _, _, h⟩)) fun s3 h3 => ?_
    have hax3 : ((g.set rcx (S.add (base + 64))).set rdx (D.add (base + 64))).get rax = BitVec.ofNat 64 (m + 1) := by
      rw [gprs_get_set_ne _ (by decide), gprs_get_set_ne _ (by decide), hax]
    have hsub32 : (((BitVec.ofNat 64 (m + 1)).setWidth 32 - (1 : Int32).toBitVec).setWidth 64) =
        BitVec.ofNat 64 m := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_setWidth, BitVec.toNat_sub, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
          BitVec.toNat_ofNat, show (1 : Int32).toBitVec.toNat = 1 from rfl]
      omega
    have hzf32 : ((BitVec.ofNat 64 (m + 1)).setWidth 32 == (1 : Int32).toBitVec) = decide (m = 0) := by
      rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
      constructor
      · intro heq; have := congrArg BitVec.toNat heq
        rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, show (1 : Int32).toBitVec.toNat = 1 from rfl] at this
        omega
      · rintro rfl; decide +kernel
    have hkj : k60 + asmLen (movePieces 1 (pieces 16 64)) + (alu64ri32 .add rcx 64).length +
        (alu64ri32 .add rdx 64).length + (alu32ri32 .sub rax 1).length + 6 < 2 ^ 30 := by
      rw [asmLen_append] at hk60
      simp only [asmLen, List.map, List.sum_cons, List.sum_nil, Asm.len] at hk60 ⊢; omega
    have t4 := fill_jcc_step z h3 (cc := .ne) (l := 60)
      (fun _ _ _ _ is => by
        have st := step_sub32ri is rax 1 (h3.bytes z ca3)
        rw [hax3, hsub32, hzf32, Nat.add_assoc] at st; exact st)
      ca4 hkj (by rw [hL60]; omega) (by rw [hL60]; exact hcan60) rfl
    refine ExecReach.trans (ExecReach.of_steps t4) fun s4 h4 => ?_
    have kstep : Keep [rax, rcx, rdx] g
        (((g.set rcx (S.add (base + 64))).set rdx (D.add (base + 64))).set rax (BitVec.ofNat 64 m)) := by
      refine keep_set (keep_set (keep_set (Keep.refl _ _) (by simp)) (by simp)) (by simp)
    cases m with
    | zero =>
      simp only [ccVal, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h4
      refine ExecReach.refl ⟨_, kstep, ?_, ?_, ?_⟩
      · rw [gprs_get_set_ne _ (by decide), gprs_get_set_ne _ (by decide), gprs_get_set_self]
        exact congrArg S.add (by omega)
      · rw [gprs_get_set_ne _ (by decide), gprs_get_set_self]
        exact congrArg D.add (by omega)
      · refine h4.mono ?_ rfl (fun _ _ h => by omega)
        rw [asmLen_append]; simp only [asmLen, List.map, List.sum_cons, List.sum_nil, Asm.len]; omega
    | succ m' =>
      simp only [ccVal, decide_eq_false (Nat.succ_ne_zero m'), Bool.not_false, ↓reduceIte, hL60] at h4
      have hrec := ih (base + 64) s4 _ (by omega) (by omega)
        (by rw [gprs_get_set_ne _ (by decide), gprs_get_set_ne _ (by decide), gprs_get_set_self])
        (by rw [gprs_get_set_ne _ (by decide), gprs_get_set_self])
        (gprs_get_set_self _ _ _) h4
      exact hrec.mono fun s' ⟨g', kg', hcx', hdx', hf'⟩ => ⟨g', kstep.trans kg', hcx', hdx', hf'⟩

set_option maxHeartbeats 600000 in
/-- **Constant-length copy (`moveBody n`, `8 ≤ n < 2750`)**: copies `[S, S + n)` to `[D, D + n)`. -/
theorem moveBody_run (z : FillOk prof s0 e (ImgSlice img) D n) (hs : SrcOk prof s0 D S n val)
    (hn1 : 8 ≤ n) (hn2 : n < 2750)
    (hc : AsmAt img off L J k (moveBody n))
    (hk : k + asmLen (moveBody n) < 2 ^ 30)
    (hL60 : 256 < n → L 60 = k + (mov32ri rax (UInt32.ofNat (n / 64))).length)
    (hcan60 : 256 < n → Addr.canonical prof.feat.la57
      (e.add (J + (k + (mov32ri rax (UInt32.ofNat (n / 64))).length))) = true)
    (hcx : g.get rcx = S.add 0) (hdx : g.get rdx = D.add 0)
    (h0 : Fill s0 e D n val (J + k) g (fun _ => False) s) :
    ExecReach prof s (fun s' => ∃ g', Keep [rax, rcx, rdx, rbx] g g' ∧
      Fill s0 e D n val (J + (k + asmLen (moveBody n))) g' (fun _ => True) s') := by
  by_cases hlt16 : n < 16
  · by_cases h8 : n = 8
    · subst h8
      have hmb : moveBody 8 = [.ins (mov64rm rax rcx 0), .ins (mov64mr rdx 0 rax)] := rfl
      rw [hmb, asmAt_cons_ins, asmAt_cons_ins] at hc
      obtain ⟨c1, c2, -⟩ := hc
      have t := h0.copy8 z hs rcx rdx 0 0 (by decide) (by omega)
        (by rw [hcx]; exact addr_up (c := 0) (by decide +kernel) rfl)
        (by rw [hdx]; exact addr_up (c := 0) (by decide +kernel) rfl) c1 c2
      refine ExecReach.of_steps (t.mono fun s' ⟨v, hf'⟩ => ⟨g.set rax v,
        keep_set (Keep.refl _ _) (by simp), hf'.mono ?_ rfl fun i hi _ => Or.inr ⟨Nat.zero_le _, hi⟩⟩)
      rw [hmb]; simp only [asmLen, List.map, List.sum_cons, List.sum_nil, Asm.len]; omega
    · have hmb : moveBody n = [.ins (mov64rm rax rcx 0), .ins (mov64rm rbx rcx (Int32.ofNat (n - 8))),
          .ins (mov64mr rdx 0 rax), .ins (mov64mr rdx (Int32.ofNat (n - 8)) rbx)] := by
        unfold moveBody; simp [hlt16, beq_eq_false_iff_ne.mpr h8]
      rw [hmb, asmAt_cons_ins, asmAt_cons_ins, asmAt_cons_ins, asmAt_cons_ins] at hc
      obtain ⟨c1, c2, c3, c4, -⟩ := hc
      have hr0 := h0.perm (prof := prof) hs.read
      have b1 := h0.bytes z c1
      obtain ⟨mem0, vec0, cf0, zf0, is0, fr0, hv0⟩ := h0
      have s1_step := K.mov64rm is0 rax rcx 0 _ ⟨S, n⟩ 0 b1 hr0 (show 0 + 8 ≤ n by omega)
        (by rw [hcx]; exact addr_up (c := 0) (by decide +kernel) rfl) rfl
      rw [Nat.add_assoc] at s1_step
      refine ExecReach.trans (ExecReach.of_steps s1_step) fun s1 is1 => ?_
      have h1 : Fill s0 e D n val (J + (k + (mov64rm rax rcx 0).length)) (g.set rax (rd64 mem0 (S.add 0)))
          (fun _ => False) s1 := ⟨mem0, vec0, cf0, zf0, is1, fr0, hv0⟩
      have s2_step := K.mov64rm is1 rbx rcx (Int32.ofNat (n - 8)) _ ⟨S, n⟩ (n - 8) (h1.bytes z c2)
        (h1.perm (prof := prof) hs.read) (show n - 8 + 8 ≤ n by omega)
        (by rw [gprs_get_set_ne _ (by decide), hcx]; exact addr_add_ofNat S 0 (n - 8) (by omega) |>.trans (by simp)) rfl
      rw [Nat.add_assoc] at s2_step
      refine ExecReach.trans (ExecReach.of_steps s2_step) fun s2 is2 => ?_
      let g2 := (g.set rax (rd64 mem0 (S.add 0))).set rbx (rd64 mem0 (S.add (n - 8)))
      have h2 : Fill s0 e D n val (J + (k + (mov64rm rax rcx 0).length +
          (mov64rm rbx rcx (Int32.ofNat (n - 8))).length)) g2 (fun _ => False) s2 :=
        ⟨mem0, vec0, cf0, zf0, is2, fr0, hv0⟩
      have s3_step := h2.store z (o := 0) (m := 8) (by omega) fun mem' vec' cf' zf' is' fr' => by
        have em : mem' = mem0 := is'.mem.symm.trans is2.mem; subst em
        refine ⟨toBytesLE (rd64 mem' (S.add 0)) 8, zellicX86_toBytesLE_length _ _, fun j hj => ?_, ?_⟩
        · have hj' : j < 8 := by rwa [zellicX86_toBytesLE_length] at hj
          simp only [rd64]; rw [toBytesLE_readBytes (by decide)]; exact hs.byte fr' (by omega)
        · have st := K.mov64mr is' rdx 0 rax _ ⟨D, n⟩ 0 (h2.bytes z c3) (h2.perm (prof := prof) z.write)
            (show 0 + 8 ≤ n by omega) (by dsimp only [g2]; rw [gprs_get_set_ne _ (by decide), gprs_get_set_ne _ (by decide), hdx]; exact addr_up (c := 0) (by decide +kernel) rfl) rfl
          have hax2 : g2.get rax = rd64 mem' (S.add 0) := by dsimp only [g2]; rw [gprs_get_set_ne _ (by decide), gprs_get_set_self]
          rw [hax2, Nat.add_assoc] at st; exact st
      refine ExecReach.trans (ExecReach.of_steps s3_step) fun s3 h3 => ?_
      have s4_step := h3.store z (o := n - 8) (m := 8) (by omega) fun mem' vec' cf' zf' is' fr' => by
        refine ⟨toBytesLE (rd64 mem0 (S.add (n - 8))) 8, zellicX86_toBytesLE_length _ _, fun j hj => ?_, ?_⟩
        · have hj' : j < 8 := by rwa [zellicX86_toBytesLE_length] at hj
          simp only [rd64]; rw [toBytesLE_readBytes (by decide)]; exact hs.byte fr0 (by omega)
        · have st := K.mov64mr is' rdx (Int32.ofNat (n - 8)) rbx _ ⟨D, n⟩ (n - 8) (h3.bytes z c4)
            (h3.perm (prof := prof) z.write) (show n - 8 + 8 ≤ n by omega)
            (by dsimp only [g2]; rw [gprs_get_set_ne _ (by decide), gprs_get_set_ne _ (by decide), hdx]; exact (addr_add_ofNat D 0 (n - 8) (by omega)).trans (by simp)) rfl
          have hbx2 : g2.get rbx = rd64 mem0 (S.add (n - 8)) := by dsimp only [g2]; rw [gprs_get_set_self]
          rw [hbx2, Nat.add_assoc] at st; exact st
      refine ExecReach.of_steps (s4_step.mono fun s4 h4 => ⟨g2,
        keep_set (keep_set (Keep.refl _ _) (by simp)) (by simp), h4.mono ?_ rfl fun i hi _ => ?_⟩)
      · rw [hmb]; simp only [asmLen, List.map, List.sum_cons, List.sum_nil, Asm.len]; omega
      · by_cases hi8 : i < 8
        · exact Or.inl (Or.inr ⟨Nat.zero_le _, hi8⟩)
        · exact Or.inr ⟨by omega, by omega⟩
  · by_cases hle256 : n ≤ 256
    · have hmb : moveBody n = movePieces 3 (pieces 16 n) := by unfold moveBody; simp [hlt16, hle256]
      rw [hmb] at hc ⊢
      have hlen : (pieces 16 n).length ≤ 8 * 3 := by
        have := pieces_len_le (w := 16) (n := n); omega
      have hrun := movePieces_run z hs hcx hdx 3 (pieces 16 n) k s (fun _ => False) hlen
        (fun d hd => ⟨by have := pieces_bounds (w := 16) (n := n) (by decide) (by omega) d hd; omega,
          by have := pieces_bounds (w := 16) (n := n) (by decide) (by omega) d hd; omega⟩) hc h0
      refine hrun.mono fun s' h' => ⟨g, Keep.refl _ _, h'.mono rfl rfl fun i hi _ => ?_⟩
      right
      obtain ⟨d, hd, h1, h2⟩ := pieces_cover (w := 16) (n := n) (by decide) (by omega) i hi
      exact ⟨d, hd, by omega, by omega⟩
    · have hgt256 : 256 < n := by omega
      let preAsm : List Asm := [.ins (mov32ri rax (UInt32.ofNat (n / 64))), .lbl 60]
      let loopAsm : List Asm := movePieces 1 (pieces 16 64) ++
            [.ins (alu64ri32 .add rcx 64), .ins (alu64ri32 .add rdx 64),
             .ins (alu32ri32 .sub rax 1), .jcc .ne 60]
      let tailAsm : List Asm :=
          (let r := n % 64
           if r == 0 then []
           else if r < 16 then
             [.ins (movupsRm 0 rcx (Int32.ofInt ((r : Int) - 16))),
              .ins (movupsMr rdx (Int32.ofInt ((r : Int) - 16)) 0)]
           else movePieces 1 (pieces 16 r))
      have hmb : moveBody n = preAsm ++ loopAsm ++ tailAsm := by
        dsimp only [preAsm, loopAsm, tailAsm]
        unfold moveBody; simp [hlt16, hle256, List.append_assoc]
      rw [hmb] at hc hk ⊢
      rw [asmAt_append, asmAt_append] at hc
      obtain ⟨⟨hpre, hloop⟩, htail⟩ := hc
      dsimp only [preAsm] at hpre
      rw [asmAt_cons_ins, asmAt_cons_lbl] at hpre
      obtain ⟨c0, -⟩ := hpre
      have hpreLen : asmLen preAsm = (mov32ri rax (UInt32.ofNat (n / 64))).length := by
        simp [preAsm, asmLen, Asm.len]
      rw [hpreLen] at hloop
      refine ExecReach.trans (ExecReach.of_steps (h0.reg fun _ _ cf zf is => by
        have st := step_mov32ri is rax (UInt32.ofNat (n / 64)) (h0.bytes z c0)
        rw [Nat.add_assoc] at st; exact st.mono fun _ h => ⟨_, cf, zf, h⟩)) fun s1 h1 => ?_
      have hax1 : (g.set rax ((UInt32.ofNat (n / 64)).toBitVec.setWidth 64)).get rax = BitVec.ofNat 64 (n / 64) := by
        rw [gprs_get_set_self]
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
        show (BitVec.ofNat 32 (n / 64)).toNat % 2 ^ 64 = (n / 64) % 2 ^ 64
        rw [BitVec.toNat_ofNat]; omega
      have hpreloop : asmLen (preAsm ++ loopAsm) = (mov32ri rax (UInt32.ofNat (n / 64))).length + asmLen loopAsm := by
        rw [asmLen_append, hpreLen]
      have hbodylen : asmLen (preAsm ++ loopAsm ++ tailAsm) =
          (mov32ri rax (UInt32.ofNat (n / 64))).length + asmLen loopAsm + asmLen tailAsm := by
        rw [asmLen_append, hpreloop]
      have hloop_lt : k + (mov32ri rax (UInt32.ofNat (n / 64))).length + asmLen loopAsm < 2 ^ 30 := by
        rw [hbodylen] at hk; omega
      have hloop_run := move_loop64 z hs hn2 _ (hL60 hgt256) hloop_lt (hcan60 hgt256) hloop
        (n / 64) 0 s1 _ (by omega) (by omega)
        (by rw [gprs_get_set_ne _ (by decide), hcx]) (by rw [gprs_get_set_ne _ (by decide), hdx]) hax1
        (h1.mono rfl rfl fun _ _ h => nomatch h)
      refine ExecReach.trans hloop_run fun s2 ⟨g2, kg2, hcx2, hdx2, h2⟩ => ?_
      change Fill s0 e D n val (J + (k + (mov32ri rax (UInt32.ofNat (n / 64))).length + asmLen loopAsm)) g2 _ s2 at h2
      have kg2_full : Keep [rax, rcx, rdx, rbx] g g2 :=
        (keep_set (Keep.refl _ _) (by simp)).trans (kg2.mono (by intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; rcases hr with rfl | rfl | rfl <;> simp))
      have htail_pos : k + asmLen (preAsm ++ loopAsm) =
          k + (mov32ri rax (UInt32.ofNat (n / 64))).length + asmLen loopAsm := by
        rw [hpreloop, Nat.add_assoc]
      rw [htail_pos] at htail
      dsimp only [tailAsm] at htail
      by_cases hr0 : n % 64 = 0
      · have hbe : (n % 64 == 0) = true := beq_iff_eq.mpr hr0
        have htlen : asmLen tailAsm = 0 := by dsimp only [tailAsm]; simp only [hbe, ↓reduceIte, asmLen, List.map_nil, List.sum_nil]
        exact ExecReach.refl ⟨g2, kg2_full, h2.mono (by rw [hbodylen, htlen]; omega) rfl fun i hi _ => by omega⟩
      · have hbe : (n % 64 == 0) = false := beq_eq_false_iff_ne.mpr hr0
        simp only [hbe, Bool.false_eq_true, ↓reduceIte] at htail
        by_cases hr16 : n % 64 < 16
        · simp only [hr16, ↓reduceIte] at htail
          rw [asmAt_cons_ins, asmAt_cons_ins] at htail
          obtain ⟨ct1, ct2, -⟩ := htail
          have hsub_base : 16 ≤ 64 * (n / 64) := by omega
          have hcopy := h2.copy16 z hs rcx rdx (Int32.ofInt (((n % 64 : Nat) : Int) - 16)) (n - 16)
            (by decide) (by decide) (by omega)
            (by rw [hcx2]; exact (addr_sub_small S (64 * (n / 64)) (n % 64) (by omega) hr16 hsub_base).trans (by congr 1; omega))
            (by rw [hdx2]; exact (addr_sub_small D (64 * (n / 64)) (n % 64) (by omega) hr16 hsub_base).trans (by congr 1; omega))
            ct1 (by rwa [Nat.add_assoc])
          refine ExecReach.of_steps (hcopy.mono fun s3 h3 => ⟨g2, kg2_full, h3.mono ?_ rfl fun i hi _ => ?_⟩)
          · have htlen : asmLen tailAsm =
                (movupsRm 0 rcx (Int32.ofInt (((n % 64 : Nat) : Int) - 16))).length +
                (movupsMr rdx (Int32.ofInt (((n % 64 : Nat) : Int) - 16)) 0).length := by
              dsimp only [tailAsm]
              simp only [hbe, Bool.false_eq_true, ↓reduceIte, hr16, asmLen, List.map, List.sum_cons, List.sum_nil, Asm.len]; omega
            rw [hbodylen, htlen]; omega
          · by_cases hilt : i < 64 * (n / 64)
            · exact Or.inl hilt
            · exact Or.inr ⟨by omega, by omega⟩
        · simp only [hr16, ↓reduceIte] at htail
          have hrun_t := movePieces_run z hs hcx2 hdx2 1 (pieces 16 (n % 64)) _ s2 (fun j => j < 64 * (n / 64))
            (by have := pieces_len_le (w := 16) (n := n % 64); omega)
            (fun d hd => by have := pieces_bounds (w := 16) (n := n % 64) (by decide) (by omega) d hd; omega)
            htail h2
          have htlen : asmLen tailAsm = asmLen (movePieces 1 (pieces 16 (n % 64))) := by
            simp only [tailAsm, hbe, Bool.false_eq_true, ↓reduceIte, hr16]
          refine hrun_t.mono fun s3 h3 => ⟨g2, kg2_full, h3.mono (by rw [hbodylen, htlen]; omega) rfl fun i hi _ => ?_⟩
          by_cases hilt : i < 64 * (n / 64)
          · exact Or.inl hilt
          · right
            obtain ⟨d, hd, h1, h2⟩ := pieces_cover (w := 16) (n := n % 64) (by decide) (by omega) (i - 64 * (n / 64)) (by omega)
            exact ⟨d, hd, by omega, by omega⟩

end MoveBody

/-! ## 3. `setBody_run` (`16 ≤ n < 2750`) -/

section SetBody

/-- Every byte of the 128-bit vector `v` equals `c`. -/
def Splat128 (c : Byte) (v : BitVec 128) : Prop :=
  ∀ k, k < 16 → (v >>> (8 * k)).setWidth 8 = c

variable {prof : Profile} {s0 s : State} {img : ByteArray} {off : UInt32 → Nat} {L : Nat → Nat}
  {e D : Addr} {n J k : Nat} {g : Gprs} {done : Nat → Prop} {c : UInt8}

private theorem set16_step (z : FillOk prof s0 e (ImgSlice img) D n)
    (disp : Int32) (o : Nat) (ho : o + 16 ≤ n)
    (hea : g.get rdx + disp.toBitVec.signExtend 64 = D.add o)
    (hc : CodeBuf.SliceAt img (J + k) ((movupsMr rdx disp 0).map byteToU8))
    (mem : ZellicX86.Memory) (vec : VecRegs) (cf zf : Bool)
    (is : Is s0.cpu.pkru s0.cpu.rflags.df s ⟨e.add (J + k), g, mem, vec, cf, zf⟩)
    (fr : MemFrame (InBuf D n) s0.proc.mm.mem mem)
    (hv : ∀ i, i < n → done i → mem.readByte (D.add i) = c.toBitVec)
    (hsp : Splat128 c.toBitVec (getX vec 0)) :
    ExecSteps prof 1 s (fun s' =>
      Is s0.cpu.pkru s0.cpu.rflags.df s'
        ⟨e.add (J + (k + (movupsMr rdx disp 0).length)), g,
         writeBytes mem (D.add o) (toBytesLE (getX vec 0) 16), vec, cf, zf⟩ ∧
      MemFrame (InBuf D n) s0.proc.mm.mem (writeBytes mem (D.add o) (toBytesLE (getX vec 0) 16)) ∧
      (∀ i, i < n → done i ∨ (o ≤ i ∧ i < o + 16) →
        (writeBytes mem (D.add o) (toBytesLE (getX vec 0) 16)).readByte (D.add i) = c.toBitVec)) := by
  have hfill : Fill s0 e D n (fun _ => c.toBitVec) (J + k) g done s := ⟨mem, vec, cf, zf, is, fr, hv⟩
  have hw := hfill.perm (prof := prof) z.write
  have b1 := hfill.bytes z hc
  have hstep := step_movupsMr is 0 rdx disp ⟨D, n⟩ o (by decide) b1 hw ho hea
  rw [addr_add_add, Nat.add_assoc] at hstep
  have hfw := filled_write (val := fun _ => c.toBitVec) (done := done) z.canon fr hv
    (o := o) (bs := toBytesLE (getX vec 0) 16)
    (by rw [zellicX86_toBytesLE_length]; exact ho)
    (fun j hj => by
      have hj' : j < 16 := by rwa [zellicX86_toBytesLE_length] at hj
      rw [toBytesLE_getElem]; exact hsp j hj')
    (fun j hj => by
      have hj' : j < 16 := by rwa [zellicX86_toBytesLE_length] at hj
      have hm := mapped_of_spanPerm hw (o := o) (n := 16) ho j hj'
      rwa [is.mem] at hm)
  rw [zellicX86_toBytesLE_length] at hfw
  exact hstep.mono fun _ is' => ⟨is', hfw.1, hfw.2⟩

private theorem setPieces_run (z : FillOk prof s0 e (ImgSlice img) D n)
    {base : Nat} (hdx : g.get rdx = D.add base) :
    ∀ (ps : List Nat) (k : Nat) (s : State) (done : Nat → Prop)
      (mem : ZellicX86.Memory) (vec : VecRegs) (cf zf : Bool),
      Is s0.cpu.pkru s0.cpu.rflags.df s ⟨e.add (J + k), g, mem, vec, cf, zf⟩ →
      MemFrame (InBuf D n) s0.proc.mm.mem mem →
      (∀ i, i < n → done i → mem.readByte (D.add i) = c.toBitVec) →
      Splat128 c.toBitVec (getX vec 0) →
      (∀ d ∈ ps, base + d + 16 ≤ n ∧ d < 2 ^ 31) →
      AsmAt img off L J k (ps.map fun (d : Nat) => .ins (movupsMr rdx (Int32.ofInt (d : Int)) 0)) →
      ExecReach prof s (fun s' => ∃ mem',
        Is s0.cpu.pkru s0.cpu.rflags.df s'
          ⟨e.add (J + (k + asmLen (ps.map fun (d : Nat) => .ins (movupsMr rdx (Int32.ofInt (d : Int)) 0)))),
           g, mem', vec, cf, zf⟩ ∧
        MemFrame (InBuf D n) s0.proc.mm.mem mem' ∧
        (∀ i, i < n → (done i ∨ ∃ d ∈ ps, base + d ≤ i ∧ i < base + d + 16) →
          mem'.readByte (D.add i) = c.toBitVec)) := by
  intro ps
  induction ps with
  | nil =>
    intro k s done mem vec cf zf is fr hv _ _ _
    exact ExecReach.refl ⟨mem, by simpa [asmLen] using is, fr,
      fun i hi hd => hv i hi (hd.resolve_right fun ⟨_, hm, _⟩ => nomatch hm)⟩
  | cons d ps ih =>
    intro k s done mem vec cf zf is fr hv hsp hbd hc
    simp only [List.map_cons, asmAt_cons_ins] at hc
    obtain ⟨c1, crest⟩ := hc
    have hd := hbd d (by simp)
    have hstep := set16_step z (Int32.ofInt (d : Int)) (base + d) hd.1
      (by rw [hdx]; exact addr_add_intNat D base d hd.2) c1 mem vec cf zf is fr hv hsp
    refine ExecReach.trans (ExecReach.of_steps hstep) fun s1 ⟨is1, fr1, hv1⟩ => ?_
    have hrec := ih _ s1 (fun i => done i ∨ (base + d ≤ i ∧ i < base + d + 16)) _ vec cf zf
      is1 fr1 hv1 hsp (fun d' hd' => hbd d' (by simp [hd'])) crest
    refine hrec.mono fun s' ⟨mem', is', fr', hv'⟩ => ⟨mem', ?_, fr', ?_⟩
    · refine ⟨by rw [is'.rip]; exact congrArg e.add (by simp only [List.map_cons, asmLen_cons, Asm.len]; omega),
        is'.gpr, is'.mem, is'.vec, is'.cf, is'.zf, is'.tf, is'.ac, is'.df, is'.pkru, is'.shstk⟩
    · intro i hi hcov
      refine hv' i hi ?_
      rcases hcov with h1 | ⟨d', hd', h2, h3⟩
      · exact Or.inl (Or.inl h1)
      · rw [List.mem_cons] at hd'
        rcases hd' with rfl | hd'
        · exact Or.inl (Or.inr ⟨h2, h3⟩)
        · exact Or.inr ⟨d', hd', h2, h3⟩

private theorem set_loop64 (z : FillOk prof s0 e (ImgSlice img) D n)
    (hn : n < 2750) (k60 : Nat) (hL60 : L 60 = k60)
    (hk60 : k60 + asmLen ([.ins (movupsMr rdx 0 0), .ins (movupsMr rdx 16 0),
      .ins (movupsMr rdx 32 0), .ins (movupsMr rdx 48 0),
      .ins (alu64ri32 .add rdx 64), .ins (alu32ri32 .sub rax 1), .jcc .ne 60]) < 2 ^ 30)
    (hcan60 : Addr.canonical prof.feat.la57 (e.add (J + k60)) = true)
    (hc : AsmAt img off L J k60 [.ins (movupsMr rdx 0 0), .ins (movupsMr rdx 16 0),
      .ins (movupsMr rdx 32 0), .ins (movupsMr rdx 48 0),
      .ins (alu64ri32 .add rdx 64), .ins (alu32ri32 .sub rax 1), .jcc .ne 60]) :
    ∀ (m : Nat) (base : Nat) (s : State) (g : Gprs) (mem : ZellicX86.Memory) (vec : VecRegs) (cf zf : Bool),
      1 ≤ m → base + 64 * m = 64 * (n / 64) →
      g.get rdx = D.add base → g.get rax = BitVec.ofNat 64 m →
      Splat128 c.toBitVec (getX vec 0) →
      Is s0.cpu.pkru s0.cpu.rflags.df s ⟨e.add (J + k60), g, mem, vec, cf, zf⟩ →
      MemFrame (InBuf D n) s0.proc.mm.mem mem →
      (∀ i, i < n → i < base → mem.readByte (D.add i) = c.toBitVec) →
      ExecReach prof s (fun s' => ∃ g' mem' cf' zf', Keep [rax, rdx] g g' ∧
        g'.get rdx = D.add (64 * (n / 64)) ∧
        Is s0.cpu.pkru s0.cpu.rflags.df s'
          ⟨e.add (J + (k60 + asmLen [.ins (movupsMr rdx 0 0), .ins (movupsMr rdx 16 0),
            .ins (movupsMr rdx 32 0), .ins (movupsMr rdx 48 0),
            .ins (alu64ri32 .add rdx 64), .ins (alu32ri32 .sub rax 1), .jcc .ne 60])),
           g', mem', vec, cf', zf'⟩ ∧
        MemFrame (InBuf D n) s0.proc.mm.mem mem' ∧
        (∀ i, i < n → i < 64 * (n / 64) → mem'.readByte (D.add i) = c.toBitVec)) := by
  intro m
  induction m with
  | zero => intro _ _ _ _ _ _ _ h; omega
  | succ m ih =>
    intro base s g mem vec cf zf _ hsum hdx hax hsp is fr hv
    have hdiv_le : 64 * (n / 64) ≤ n := Nat.mul_div_le n 64
    rw [asmAt_cons_ins, asmAt_cons_ins, asmAt_cons_ins, asmAt_cons_ins,
        asmAt_cons_ins, asmAt_cons_ins, asmAt_cons_jcc] at hc
    obtain ⟨c0, c1, c2, c3, ca1, ca2, ca3, -⟩ := hc
    refine ExecReach.trans (ExecReach.of_steps (set16_step z 0 base (by omega)
      (by rw [hdx]; exact addr_up (c := 0) (by decide +kernel) rfl) c0 mem vec cf zf is fr hv hsp)) fun s1 ⟨is1, fr1, hv1⟩ => ?_
    refine ExecReach.trans (ExecReach.of_steps (set16_step z 16 (base + 16) (by omega)
      (by rw [hdx]; exact addr_up (c := 16) (by decide +kernel) rfl) c1 _ vec cf zf is1 fr1 hv1 hsp)) fun s2 ⟨is2, fr2, hv2⟩ => ?_
    refine ExecReach.trans (ExecReach.of_steps (set16_step z 32 (base + 32) (by omega)
      (by rw [hdx]; exact addr_up (c := 32) (by decide +kernel) rfl) c2 _ vec cf zf is2 fr2 hv2 hsp)) fun s3 ⟨is3, fr3, hv3⟩ => ?_
    refine ExecReach.trans (ExecReach.of_steps (set16_step z 48 (base + 48) (by omega)
      (by rw [hdx]; exact addr_up (c := 48) (by decide +kernel) rfl) c3 _ vec cf zf is3 fr3 hv3 hsp)) fun s4 ⟨is4, fr4, hv4⟩ => ?_
    have hv64 : ∀ i, i < n → i < base + 64 → _ := fun i hi hilt => hv4 i hi (by omega)
    have hfill4 : Fill s0 e D n (fun _ => c.toBitVec) _ g (fun i => i < base + 64) s4 :=
      ⟨_, vec, cf, zf, is4, fr4, hv64⟩
    have st_add := K.add64ri is4 rdx 64 _ (hfill4.bytes z ca1) rfl
    rw [hdx, addr_up (c := 64) (by decide +kernel) rfl, Nat.add_assoc] at st_add
    refine ExecReach.trans (ExecReach.of_steps st_add) fun s5 is5 => ?_
    have hfill5 : Fill s0 e D n (fun _ => c.toBitVec) _ (g.set rdx (D.add (base + 64)))
        (fun i => i < base + 64) s5 := ⟨_, vec, _, _, is5, fr4, hv64⟩
    have hax5 : (g.set rdx (D.add (base + 64))).get rax = BitVec.ofNat 64 (m + 1) := by
      rw [gprs_get_set_ne _ (by decide), hax]
    have hsub32 : (((BitVec.ofNat 64 (m + 1)).setWidth 32 - (1 : Int32).toBitVec).setWidth 64) =
        BitVec.ofNat 64 m := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_setWidth, BitVec.toNat_sub, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
          BitVec.toNat_ofNat, show (1 : Int32).toBitVec.toNat = 1 from rfl]
      omega
    have hzf32 : ((BitVec.ofNat 64 (m + 1)).setWidth 32 == (1 : Int32).toBitVec) = decide (m = 0) := by
      rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
      constructor
      · intro heq; have := congrArg BitVec.toNat heq
        rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, show (1 : Int32).toBitVec.toNat = 1 from rfl] at this
        omega
      · rintro rfl; decide +kernel
    have st_sub := step_sub32ri is5 rax 1 (hfill5.bytes z ca2)
    rw [hax5, hsub32, hzf32, Nat.add_assoc] at st_sub
    refine ExecReach.trans (ExecReach.of_steps st_sub) fun s6 is6 => ?_
    have hfill6 : Fill s0 e D n (fun _ => c.toBitVec) _ ((g.set rdx (D.add (base + 64))).set rax (BitVec.ofNat 64 m))
        (fun i => i < base + 64) s6 := ⟨_, vec, _, _, is6, fr4, hv64⟩
    have kstep : Keep [rax, rdx] g ((g.set rdx (D.add (base + 64))).set rax (BitVec.ofNat 64 m)) :=
      keep_set (keep_set (Keep.refl _ _) (by simp)) (by simp)
    have hkj : k60 + (movupsMr rdx 0 0).length + (movupsMr rdx 16 0).length +
        (movupsMr rdx 32 0).length + (movupsMr rdx 48 0).length +
        (alu64ri32 .add rdx 64).length + (alu32ri32 .sub rax 1).length + 6 < 2 ^ 30 := by
      simp only [asmLen, List.map, List.sum_cons, List.sum_nil, Asm.len] at hk60; omega
    cases m with
    | zero =>
      have hfall := K.jcc32_fall is6 .ne _ _ (hfill6.bytes z ca3) rfl (by simp [ccVal]) rfl
      exact ExecReach.of_steps (hfall.mono fun s7 is7 => ⟨_, _, _, _, kstep,
        by rw [gprs_get_set_ne _ (by decide), gprs_get_set_self]; exact congrArg D.add (by omega),
        ⟨by rw [is7.rip]; exact congrArg e.add (by simp only [asmLen, List.map, List.sum_cons, List.sum_nil, Asm.len]; omega),
         is7.gpr, is7.mem, is7.vec, is7.cf, is7.zf, is7.tf, is7.ac, is7.df, is7.pkru, is7.shstk⟩,
        fr4, fun i hi hilt => hv64 i hi (by omega)⟩)
    | succ m' =>
      have htake := K.jcc32_taken is6 .ne _ _ (J + L 60) (hfill6.bytes z ca3) rfl
        (by simp [ccVal, decide_eq_false (Nat.succ_ne_zero m')])
        (toward_exact e hkj (by rw [hL60]; omega)) (by rw [hL60]; exact hcan60) rfl
      rw [hL60] at htake
      refine ExecReach.trans (ExecReach.of_steps htake) fun s7 is7 => ?_
      have hrec := ih (base + 64) s7 _ _ vec _ _ (by omega) (by omega)
        (by rw [gprs_get_set_ne _ (by decide), gprs_get_set_self]) (gprs_get_set_self _ _ _)
        hsp is7 fr4 hv64
      exact hrec.mono fun s' ⟨g', mem', cf', zf', kg', hdx', is', fr', hv'⟩ =>
        ⟨g', mem', cf', zf', kstep.trans kg', hdx', is', fr', hv'⟩

set_option maxHeartbeats 600000 in
/-- **Constant-length fill (`setBody n c`, `16 ≤ n < 2750`)**: fills `[D, D + n)` with byte `c`. -/
theorem setBody_run (z : FillOk prof s0 e (ImgSlice img) D n)
    (hn1 : 16 ≤ n) (hn2 : n < 2750)
    (hc : AsmAt img off L J k (setBody n c))
    (hk : k + asmLen (setBody n c) < 2 ^ 30)
    (hL60 : 256 < n → L 60 = k +
      asmLen (if c == 0 then [.ins (xorps 0 0)]
              else [.ins (mov64ri rax (0x0101010101010101 * c.toUInt64)),
                    .ins (movqXmmFromGprBytes 0 rax), .ins (punpcklqdq 0 0)]) +
      (mov32ri rax (UInt32.ofNat (n / 64))).length)
    (hcan60 : 256 < n → Addr.canonical prof.feat.la57
      (e.add (J + (k +
        asmLen (if c == 0 then [.ins (xorps 0 0)]
                else [.ins (mov64ri rax (0x0101010101010101 * c.toUInt64)),
                      .ins (movqXmmFromGprBytes 0 rax), .ins (punpcklqdq 0 0)]) +
        (mov32ri rax (UInt32.ofNat (n / 64))).length))) = true)
    (hdx : g.get rdx = D.add 0)
    (h0 : Fill s0 e D n (fun _ => c.toBitVec) (J + k) g (fun _ => False) s) :
    ExecReach prof s (fun s' => ∃ g', Keep [rax, rdx] g g' ∧
      Fill s0 e D n (fun _ => c.toBitVec) (J + (k + asmLen (setBody n c))) g' (fun _ => True) s') := by
  let preAsm : List Asm := if c == 0 then [.ins (xorps 0 0)]
    else [.ins (mov64ri rax (0x0101010101010101 * c.toUInt64)),
          .ins (movqXmmFromGprBytes 0 rax), .ins (punpcklqdq 0 0)]
  let bodyAsm : List Asm := if n ≤ 256 then (pieces 16 n).map fun (d : Nat) => .ins (movupsMr rdx (Int32.ofInt (d : Int)) 0)
    else [.ins (mov32ri rax (UInt32.ofNat (n / 64))), .lbl 60,
          .ins (movupsMr rdx 0 0), .ins (movupsMr rdx 16 0), .ins (movupsMr rdx 32 0), .ins (movupsMr rdx 48 0),
          .ins (alu64ri32 .add rdx 64), .ins (alu32ri32 .sub rax 1), .jcc .ne 60] ++
         (let r := n % 64
          if r == 0 then []
          else if r < 16 then [.ins (movupsMr rdx (Int32.ofInt ((r : Int) - 16)) 0)]
          else (pieces 16 r).map fun (d : Nat) => .ins (movupsMr rdx (Int32.ofInt (d : Int)) 0))
  have hsb : setBody n c = preAsm ++ bodyAsm := rfl
  rw [hsb, asmAt_append] at hc
  obtain ⟨hpre, hbody⟩ := hc
  -- Step 1: preamble establishes Splat128 c.toBitVec (getX vec1 0)
  have hpre_run : ExecReach prof s (fun s1 => ∃ g1 mem1 vec1 cf1 zf1,
      Keep [rax, rdx] g g1 ∧ g1.get rdx = D.add 0 ∧ Splat128 c.toBitVec (getX vec1 0) ∧
      Is s0.cpu.pkru s0.cpu.rflags.df s1 ⟨e.add (J + (k + asmLen preAsm)), g1, mem1, vec1, cf1, zf1⟩ ∧
      MemFrame (InBuf D n) s0.proc.mm.mem mem1) := by
    obtain ⟨mem0, vec0, cf0, zf0, is0, fr0, hv0⟩ := h0
    have h0' : Fill s0 e D n (fun _ => c.toBitVec) (J + k) g (fun _ => False) s := ⟨mem0, vec0, cf0, zf0, is0, fr0, hv0⟩
    by_cases hc0 : c = 0
    · subst hc0
      have hp0 : preAsm = [.ins (xorps 0 0)] := rfl
      rw [hp0, asmAt_cons_ins] at hpre
      obtain ⟨c1, -⟩ := hpre
      have st := step_xorps is0 0 0 (h0'.bytes z c1)
      rw [Nat.add_assoc] at st
      exact ExecReach.of_steps (st.mono fun s1 is1 => ⟨g, mem0, _, cf0, zf0, Keep.refl _ _, hdx,
        fun j hj => by
          rw [show (0 : Fin 8).val = 0 from rfl, getX_setX_self, BitVec.xor_self]
          apply BitVec.eq_of_getLsbD_eq; intro b hb; simp [hb],
        ⟨by rw [is1.rip]; exact congrArg e.add (by simp [hp0, asmLen, Asm.len, xorps]),
         is1.gpr, is1.mem, is1.vec, is1.cf, is1.zf, is1.tf, is1.ac, is1.df, is1.pkru, is1.shstk⟩,
        fr0⟩)
    · have hne : (c == 0) = false := beq_eq_false_iff_ne.mpr hc0
      have hp1 : preAsm = [.ins (mov64ri rax (0x0101010101010101 * c.toUInt64)),
          .ins (movqXmmFromGprBytes 0 rax), .ins (punpcklqdq 0 0)] := by simp [preAsm, hne]
      rw [hp1, asmAt_cons_ins, asmAt_cons_ins, asmAt_cons_ins] at hpre
      obtain ⟨c1, c2, c3, -⟩ := hpre
      have st1 := X64Adequacy.KX.mov64ri is0 rax (0x0101010101010101 * c.toUInt64) _ (h0'.bytes z c1) rfl
      rw [Nat.add_assoc] at st1
      refine ExecReach.trans (ExecReach.of_steps st1) fun s1 is1 => ?_
      have h1 : Fill s0 e D n (fun _ => c.toBitVec) _ (g.set rax (0x0101010101010101 * c.toUInt64).toBitVec)
          (fun _ => False) s1 := ⟨mem0, vec0, cf0, zf0, is1, fr0, hv0⟩
      have st2 := K.movqXmmFromGpr is1 0 rax _ (h1.bytes z c2) rfl
      rw [gprs_get_set_self, Nat.add_assoc] at st2
      refine ExecReach.trans (ExecReach.of_steps st2) fun s2 is2 => ?_
      have h2 : Fill s0 e D n (fun _ => c.toBitVec) _ (g.set rax (0x0101010101010101 * c.toUInt64).toBitVec)
          (fun _ => False) s2 := ⟨mem0, _, cf0, zf0, is2, fr0, hv0⟩
      have st3 := step_punpcklqdq is2 0 0 (h2.bytes z c3)
      rw [Nat.add_assoc] at st3
      exact ExecReach.of_steps (st3.mono fun s3 is3 => ⟨g.set rax (0x0101010101010101 * c.toUInt64).toBitVec,
        mem0, _, cf0, zf0,
        keep_set (Keep.refl _ _) (by simp), by rw [gprs_get_set_ne _ (by decide), hdx],
        fun j hj => by
          rw [show (0 : Fin 8).val = 0 from rfl, getX_setX_self, punpcklqdq_dup64 _ hj]
          have hlo : (getX (vecSetXmmLo vec0 0 (0x0101010101010101 * c.toUInt64).toBitVec) 0 >>> (8 * (j % 8))).setWidth 8 =
              ((0x0101010101010101 * c.toUInt64).toBitVec >>> (8 * (j % 8))).setWidth 8 := by
            apply BitVec.eq_of_getLsbD_eq; intro b hb
            simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, hb, decide_true, Bool.true_and]
            have hlt64 : 8 * (j % 8) + b < 64 := by omega
            have hget : (getX (vecSetXmmLo vec0 0 (0x0101010101010101 * c.toUInt64).toBitVec) 0).getLsbD (8 * (j % 8) + b) =
                (0x0101010101010101 * c.toUInt64).toBitVec.getLsbD (8 * (j % 8) + b) := by
              simp only [getX, vecSetXmmLo, withZmm, show (0 : Fin 16).val = 0 from rfl, ↓reduceIte,
                BitVec.getLsbD_setWidth, show 8 * (j % 8) + b < 128 by omega, decide_true, Bool.true_and,
                BitVec.getLsbD_append, hlt64, ↓reduceIte]
            exact hget
          rw [hlo]
          exact splat64_byte c (by omega),
        ⟨by rw [is3.rip]; exact congrArg e.add (by simp only [hp1, asmLen, List.map, List.sum_cons, List.sum_nil, Asm.len,
              movqXmmFromGprBytes, punpcklqdq, List.length_cons, List.length_nil]; omega),
         is3.gpr, is3.mem, is3.vec, is3.cf, is3.zf, is3.tf, is3.ac, is3.df, is3.pkru, is3.shstk⟩,
        fr0⟩)
  -- Step 2: run bodyAsm
  refine ExecReach.trans hpre_run fun s1 ⟨g1, mem1, vec1, cf1, zf1, kg1, hdx1, hsp1, is1, fr1⟩ => ?_
  by_cases hle256 : n ≤ 256
  · have hb_eq : bodyAsm = (pieces 16 n).map fun (d : Nat) => .ins (movupsMr rdx (Int32.ofInt (d : Int)) 0) := by
      simp [bodyAsm, hle256]
    rw [hb_eq] at hbody
    have hrun := setPieces_run z hdx1 (pieces 16 n) (k + asmLen preAsm) s1 (fun _ => False)
      mem1 vec1 cf1 zf1 is1 fr1 (fun _ _ h => nomatch h) hsp1
      (fun d hd => by have := pieces_bounds (w := 16) (n := n) (by decide) hn1 d hd; omega) hbody
    refine hrun.mono fun s2 ⟨mem2, is2, fr2, hv2⟩ => ⟨g1, kg1, mem2, vec1, cf1, zf1, ?_, fr2, ?_⟩
    · refine ⟨by rw [is2.rip]; exact congrArg e.add (by rw [hsb, asmLen_append, hb_eq]; omega),
        is2.gpr, is2.mem, is2.vec, is2.cf, is2.zf, is2.tf, is2.ac, is2.df, is2.pkru, is2.shstk⟩
    · intro i hi _
      refine hv2 i hi (Or.inr ?_)
      obtain ⟨d, hd, h1, h2⟩ := pieces_cover (w := 16) (n := n) (by decide) hn1 i hi
      exact ⟨d, hd, by omega, by omega⟩
  · have hgt256 : 256 < n := by omega
    let hm0Asm : List Asm := [.ins (mov32ri rax (UInt32.ofNat (n / 64))), .lbl 60]
    let loopAsm : List Asm := [.ins (movupsMr rdx 0 0), .ins (movupsMr rdx 16 0), .ins (movupsMr rdx 32 0),
        .ins (movupsMr rdx 48 0), .ins (alu64ri32 .add rdx 64), .ins (alu32ri32 .sub rax 1), .jcc .ne 60]
    let tailAsm : List Asm :=
        (let r := n % 64
         if r == 0 then []
         else if r < 16 then [.ins (movupsMr rdx (Int32.ofInt ((r : Int) - 16)) 0)]
         else (pieces 16 r).map fun (d : Nat) => .ins (movupsMr rdx (Int32.ofInt (d : Int)) 0))
    have hb_eq : bodyAsm = hm0Asm ++ loopAsm ++ tailAsm := by
      dsimp only [hm0Asm, loopAsm, tailAsm]
      simp [bodyAsm, hle256]
    rw [hb_eq, asmAt_append, asmAt_append] at hbody
    obtain ⟨⟨hm0, hloop⟩, htail⟩ := hbody
    dsimp only [hm0Asm] at hm0
    rw [asmAt_cons_ins, asmAt_cons_lbl] at hm0
    obtain ⟨cm0, -⟩ := hm0
    have hm0Len : asmLen hm0Asm = (mov32ri rax (UInt32.ofNat (n / 64))).length := by simp [hm0Asm, asmLen, Asm.len]
    rw [hm0Len] at hloop
    have hblen : asmLen (setBody n c) = asmLen preAsm + (mov32ri rax (UInt32.ofNat (n / 64))).length +
        asmLen loopAsm + asmLen tailAsm := by
      rw [hsb, asmLen_append, hb_eq, asmLen_append, asmLen_append, hm0Len]; omega
    have hfill1 : Fill s0 e D n (fun _ => c.toBitVec) (J + (k + asmLen preAsm)) g1 (fun _ => False) s1 :=
      ⟨mem1, vec1, cf1, zf1, is1, fr1, fun _ _ h => nomatch h⟩
    have st_cnt := step_mov32ri is1 rax (UInt32.ofNat (n / 64)) (hfill1.bytes z cm0)
    rw [Nat.add_assoc] at st_cnt
    refine ExecReach.trans (ExecReach.of_steps st_cnt) fun s2 is2 => ?_
    have hax2 : (g1.set rax ((UInt32.ofNat (n / 64)).toBitVec.setWidth 64)).get rax = BitVec.ofNat 64 (n / 64) := by
      rw [gprs_get_set_self]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      show (BitVec.ofNat 32 (n / 64)).toNat % 2 ^ 64 = (n / 64) % 2 ^ 64
      rw [BitVec.toNat_ofNat]; omega
    have hloop_lt : k + asmLen preAsm + (mov32ri rax (UInt32.ofNat (n / 64))).length + asmLen loopAsm < 2 ^ 30 := by
      rw [hblen] at hk; omega
    have hloop_run := set_loop64 z hn2 _ (hL60 hgt256) hloop_lt (hcan60 hgt256) hloop
      (n / 64) 0 s2 _ mem1 vec1 cf1 zf1 (by omega) (by omega)
      (by rw [gprs_get_set_ne _ (by decide), hdx1]) hax2 hsp1 is2 fr1 (fun _ _ h => by omega)
    refine ExecReach.trans hloop_run fun s3 ⟨g3, mem3, cf3, zf3, kg3, hdx3, is3, fr3, hv3⟩ => ?_
    change Is s0.cpu.pkru s0.cpu.rflags.df s3
      ⟨e.add (J + (k + asmLen preAsm + (mov32ri rax (UInt32.ofNat (n / 64))).length + asmLen loopAsm)),
       g3, mem3, vec1, cf3, zf3⟩ at is3
    have kg3_all : Keep [rax, rdx] g g3 := (kg1.trans (keep_set (Keep.refl _ _) (by simp))).trans kg3
    have htail_pos : k + asmLen preAsm + asmLen (hm0Asm ++ loopAsm) =
        k + asmLen preAsm + (mov32ri rax (UInt32.ofNat (n / 64))).length + asmLen loopAsm := by
      rw [asmLen_append, hm0Len]; omega
    rw [htail_pos] at htail
    dsimp only [tailAsm] at htail
    by_cases hr0 : n % 64 = 0
    · have hbe : (n % 64 == 0) = true := beq_iff_eq.mpr hr0
      have htlen : asmLen tailAsm = 0 := by dsimp only [tailAsm]; simp only [hbe, ↓reduceIte, asmLen, List.map_nil, List.sum_nil]
      refine ExecReach.refl ⟨g3, kg3_all, mem3, vec1, cf3, zf3, ?_, fr3, fun i hi _ => hv3 i hi (by omega)⟩
      refine ⟨by rw [is3.rip]; exact congrArg e.add (by rw [hblen, htlen]; omega),
        is3.gpr, is3.mem, is3.vec, is3.cf, is3.zf, is3.tf, is3.ac, is3.df, is3.pkru, is3.shstk⟩
    · have hbe : (n % 64 == 0) = false := beq_eq_false_iff_ne.mpr hr0
      simp only [hbe, Bool.false_eq_true, ↓reduceIte] at htail
      by_cases hr16 : n % 64 < 16
      · simp only [hr16, ↓reduceIte] at htail
        rw [asmAt_cons_ins] at htail
        obtain ⟨ct1, -⟩ := htail
        have hst := set16_step z (Int32.ofInt (((n % 64 : Nat) : Int) - 16)) (n - 16) (by omega)
          (by rw [hdx3]; exact (addr_sub_small D (64 * (n / 64)) (n % 64) (by omega) hr16 (by omega)).trans (by congr 1; omega))
          ct1 mem3 vec1 cf3 zf3 is3 fr3 hv3 hsp1
        have htlen : asmLen tailAsm = (movupsMr rdx (Int32.ofInt (((n % 64 : Nat) : Int) - 16)) 0).length := by
          dsimp only [tailAsm]
          simp only [hbe, Bool.false_eq_true, ↓reduceIte, hr16, asmLen, List.map, List.sum_cons, List.sum_nil, Asm.len]; omega
        refine ExecReach.of_steps (hst.mono fun s4 ⟨is4, fr4, hv4⟩ => ⟨g3, kg3_all, _, vec1, cf3, zf3, ?_, fr4, fun i hi _ => ?_⟩)
        · refine ⟨by rw [is4.rip]; exact congrArg e.add (by rw [hblen, htlen]; omega),
            is4.gpr, is4.mem, is4.vec, is4.cf, is4.zf, is4.tf, is4.ac, is4.df, is4.pkru, is4.shstk⟩
        · exact hv4 i hi (by omega)
      · simp only [hr16, ↓reduceIte] at htail
        have hrun_t := setPieces_run z hdx3 (pieces 16 (n % 64)) _ s3 (fun i => i < 64 * (n / 64))
          mem3 vec1 cf3 zf3 is3 fr3 hv3 hsp1
          (fun d hd => by have := pieces_bounds (w := 16) (n := n % 64) (by decide) (by omega) d hd; omega) htail
        have htlen : asmLen tailAsm = asmLen ((pieces 16 (n % 64)).map fun (d : Nat) => .ins (movupsMr rdx (Int32.ofInt (d : Int)) 0)) := by
          dsimp only [tailAsm]
          simp only [hbe, Bool.false_eq_true, ↓reduceIte, hr16]
        refine hrun_t.mono fun s4 ⟨mem4, is4, fr4, hv4⟩ => ⟨g3, kg3_all, mem4, vec1, cf3, zf3, ?_, fr4, fun i hi _ => ?_⟩
        · refine ⟨by rw [is4.rip]; exact congrArg e.add (by rw [hblen, htlen]; omega),
            is4.gpr, is4.mem, is4.vec, is4.cf, is4.zf, is4.tf, is4.ac, is4.df, is4.pkru, is4.shstk⟩
        · refine hv4 i hi ?_
          by_cases hilt : i < 64 * (n / 64)
          · exact Or.inl hilt
          · right
            obtain ⟨d, hd, h1, h2⟩ := pieces_cover (w := 16) (n := n % 64) (by decide) (by omega) (i - 64 * (n / 64)) (by omega)
            exact ⟨d, hd, by omega, by omega⟩

end SetBody

/-! ## 4. Commit Epilogues (`doneDst_run` and `doneCmp_run`) -/

section Epilogues

variable {prof : Profile} {env : HostEnv} {img : ByteArray} {off : UInt32 → Nat} {L : Nat → Nat}
  {s0 s : State} {J k hp : Nat} {g : Gprs}

/-- **`doneDst units`**: debits `r15 -= units`, sets `rbx := rdi`, and returns via `ret`. -/
theorem doneDst_run {D : Addr} {n units : Nat} {val : Nat → Byte}
    (z : FillOk prof s0 env.code.base (ImgSlice img) D n)
    (henv : EnvOk prof.feat env s0) (hp1 : hp + 8 ≤ env.stack.len)
    (hapart : ∀ i, i < 8 → ¬ InBuf D n (Addr.add env.stack.base (hp + i)))
    (hret : Addr.canonical prof.feat.la57 (rd64 s0.proc.mm.mem (Addr.add env.stack.base hp)) = true)
    (hu : units < 2 ^ 31)
    (hc : AsmAt img off L J k (doneDst units))
    (hsp : g.get rsp = Addr.add env.stack.base hp)
    (h0 : Fill s0 env.code.base D n val (J + k) g (fun _ => True) s) :
    ExecReach prof s (fun s' => ∃ g' mem' vec' cf' zf',
      Is s0.cpu.pkru s0.cpu.rflags.df s'
        ⟨rd64 s0.proc.mm.mem (Addr.add env.stack.base hp), g', mem', vec', cf', zf'⟩ ∧
      MemFrame (InBuf D n) s0.proc.mm.mem mem' ∧
      (∀ i, i < n → mem'.readByte (D.add i) = val i) ∧
      Keep [rbx, rsp, r15] g g' ∧
      g'.get rsp = Addr.add env.stack.base (hp + 8) ∧
      g'.get rbx = g.get rdi ∧
      g'.get r15 = g.get r15 - BitVec.ofNat 64 units) := by
  unfold doneDst at hc
  rw [asmAt_cons_ins, asmAt_cons_ins, asmAt_cons_ins] at hc
  obtain ⟨c1, c2, c3, -⟩ := hc
  refine ExecReach.trans (ExecReach.of_steps (h0.reg fun _ _ _ _ is => by
    have st := K.sub64ri is r15 (Int32.ofNat units) _ (h0.bytes z c1) rfl
    rw [sext_ofNat_lt hu, Nat.add_assoc] at st
    exact st.mono fun _ h => ⟨_, _, _, h⟩)) fun s1 h1 => ?_
  refine ExecReach.trans (ExecReach.of_steps (h1.reg fun _ _ _ _ is => by
    have st := K.mov64rr is rbx rdi _ (h1.bytes z c2) rfl
    rw [gprs_get_set_ne _ (by decide), Nat.add_assoc] at st
    exact st.mono fun _ h => ⟨_, _, _, h⟩)) fun s2 h2 => ?_
  have b3 := h2.bytes z c3
  have p3 := h2.perm (prof := prof) henv.stack_read
  obtain ⟨mem, vec, cf, zf, is2, fr2, hv2⟩ := h2
  have hret_eq : rd64 mem (Addr.add env.stack.base hp) = rd64 s0.proc.mm.mem (Addr.add env.stack.base hp) :=
    fr2.rd64 fun i hi => by rw [addr_add_add]; exact hapart i hi
  have hsp2 : ((g.set r15 (g.get r15 - BitVec.ofNat 64 units)).set rbx (g.get rdi)).get rsp =
      Addr.add env.stack.base hp := by
    rw [gprs_get_set_ne _ (by decide), gprs_get_set_ne _ (by decide), hsp]
  refine ExecReach.of_steps ((K.ret is2 env.stack hp b3 p3 hp1 hsp2 (by rw [hret_eq]; exact hret)).mono fun s3 is3 => ?_)
  rw [hret_eq] at is3
  refine ⟨_, mem, vec, cf, zf, is3, fr2, fun i hi => hv2 i hi trivial, ?_,
    gprs_get_set_self _ _ _, ?_, ?_⟩
  · exact keep_set (keep_set (keep_set (Keep.refl _ _) (by simp)) (by simp)) (by simp)
  · rw [gprs_get_set_ne _ (by decide), gprs_get_set_self]
  · rw [gprs_get_set_ne _ (by decide), gprs_get_set_ne _ (by decide), gprs_get_set_self]

/-- Both result-extension forms of `doneCmp` return with the comparison result in
    `rbx`, the guest result address in `r9` and an 18-unit debit. The final frame
    permits writes below the entry stack pointer, including at `rsp - 96`. -/
theorem doneCmp_run {M : ZellicX86.Memory → VecRegs → Prop}
    (hload : CodeBuf.LoadedX64 prof.feat s0 env.code.base img) (hfit : img.size ≤ env.code.len)
    (hM_mem : ∀ {mem vec}, M mem vec → mem = s0.proc.mm.mem)
    (henv : EnvOk prof.feat env s0) (hp0 : 96 ≤ hp) (hp1 : hp + 48 ≤ env.stack.len)
    {r10 : UInt64}
    (hret_ok : Addr.canonical prof.feat.la57 (rd64 s0.proc.mm.mem (Addr.add env.stack.base hp)) = true)
    (hr10 : rd64 s0.proc.mm.mem (Addr.add env.stack.base (hp + 40)) = r10.toBitVec)
    {result : List Byte} {res64 : BitVec 64}
    (hres : (result = mov64rr rbx rax ∧ res64 = g.get rax) ∨
            (result = movsxd rbx rax ∧ res64 = ((g.get rax).setWidth 32).signExtend 64))
    (hc : AsmAt img off L J k (doneCmp result))
    (hsp : g.get rsp = Addr.add env.stack.base hp)
    (h0 : At s0 env.code.base M (J + k) g s) :
    ExecReach prof s (fun s' => ∃ g' mem' vec' cf' zf',
      Is s0.cpu.pkru s0.cpu.rflags.df s'
        ⟨rd64 s0.proc.mm.mem (Addr.add env.stack.base hp), g', mem', vec', cf', zf'⟩ ∧
      MemFrame (FastW env hp) s0.proc.mm.mem mem' ∧
      Keep [rbx, r9, rsp, r15] g g' ∧
      g'.get rsp = Addr.add env.stack.base (hp + 8) ∧
      g'.get rbx = res64 ∧
      g'.get r9 = (r10 + 4092).toBitVec ∧
      g'.get r15 = g.get r15 - 18) := by
  unfold doneCmp at hc
  rw [asmAt_cons_ins, asmAt_cons_ins, asmAt_cons_ins, asmAt_cons_ins, asmAt_cons_ins, asmAt_cons_ins] at hc
  obtain ⟨c1, c2, c3, c4, c5, c6, -⟩ := hc
  obtain ⟨mem0, vec0, cf0, zf0, is0, hM0⟩ := h0
  obtain rfl : mem0 = s0.proc.mm.mem := hM_mem hM0
  have hcode0 : ∀ {o bs}, CodeBuf.SliceAt img o (bs.map byteToU8) → BytesAt prof.feat s (Addr.add env.code.base o) bs := by
    intro o bs hs'
    have hb := bytesAt_of_sliceAt_x64 hload hs'
    intro i hi
    obtain ⟨hcan, hchk, hrd⟩ := hb i hi
    exact ⟨hcan, by rw [is0.mem, is0.pkru]; exact hchk, by rw [is0.mem]; exact hrd⟩
  have perm0 : ∀ {sp : HostSpan} {acc : Access}, X86SpanPerm prof.feat s0 sp acc → X86SpanPerm prof.feat s sp acc := by
    intro sp acc hspP i hi
    obtain ⟨hc', hk'⟩ := hspP i hi
    exact ⟨hc', by rw [is0.mem, is0.pkru]; exact hk'⟩
  -- Step 1: mov [rsp - 96], rsp (writes inside FastW env hp)
  have hst1 := K.mov64mr is0 rsp (-96) rsp _ env.stack (hp - 96) (hcode0 c1) (perm0 henv.stack_write) (by omega)
    (by rw [hsp]; exact addr_down (c := 96) (by decide +kernel) (by omega)) rfl
  rw [Nat.add_assoc] at hst1
  refine ExecReach.trans (ExecReach.of_steps hst1) fun s1 is1 => ?_
  let mem1 := writeBytes s0.proc.mm.mem (Addr.add env.stack.base (hp - 96)) (toBytesLE (g.get rsp) 8)
  have hfr1 : MemFrame (FastW env hp) s0.proc.mm.mem mem1 := by
    refine (MemFrame.refl henv.noalias).write _ _ fun j hj => Or.inl ?_
    have hj8 : j < 8 := by rwa [zellicX86_toBytesLE_length] at hj
    unfold StackBelow
    rw [addr_add_add, span_add_toNat henv.stack_canon (i := hp - 96 + j) (by omega)]
    exact ⟨by omega, by omega⟩
  have hload1 : CodeBuf.LoadedX64 prof.feat s1 env.code.base img :=
    loaded_of_frame (hi := hp) henv (by omega) hfit is1.pkru (by rw [is1.mem]; exact hfr1) hload
  have hperm_of : ∀ {t : State} {rip' : Addr} {g' : Gprs} {cf' zf' : Bool},
      Is s0.cpu.pkru s0.cpu.rflags.df t ⟨rip', g', mem1, vec0, cf', zf'⟩ →
      ∀ {sp : HostSpan} {acc : Access}, X86SpanPerm prof.feat s0 sp acc → X86SpanPerm prof.feat t sp acc := by
    intro t rip' g' cf' zf' ist sp acc hspP i hi
    obtain ⟨hc', hk'⟩ := hspP i hi
    exact ⟨hc', by rw [ist.mem, ist.pkru, hfr1.check]; exact hk'⟩
  have hcode_of : ∀ {t : State} {rip' : Addr} {g' : Gprs} {cf' zf' : Bool},
      Is s0.cpu.pkru s0.cpu.rflags.df t ⟨rip', g', mem1, vec0, cf', zf'⟩ →
      ∀ {o bs}, CodeBuf.SliceAt img o (bs.map byteToU8) → BytesAt prof.feat t (Addr.add env.code.base o) bs := by
    intro t rip' g' cf' zf' ist o bs hs'
    have hlt := loaded_of_frame (hi := hp) henv (by omega) hfit ist.pkru (by rw [ist.mem]; exact hfr1) hload
    exact bytesAt_of_sliceAt_x64 hlt hs'
  -- Step 2: sub r15, 18
  have hst2 := K.sub64ri is1 r15 18 _ (hcode_of is1 c2) rfl
  rw [show (18 : Int32).toBitVec.signExtend 64 = (18 : BitVec 64) by decide +kernel, Nat.add_assoc] at hst2
  refine ExecReach.trans (ExecReach.of_steps hst2) fun s2 is2 => ?_
  -- Step 3: result (mov rbx, rax OR movsxd rbx, eax)
  have hst3 : ExecSteps prof 1 s2 (fun s3 => ∃ cf3 zf3, Is s0.cpu.pkru s0.cpu.rflags.df s3
      ⟨Addr.add env.code.base (J + (k + (mov64mr rsp (-96) rsp).length + (alu64ri32 .sub r15 18).length + result.length)),
       (g.set r15 (g.get r15 - 18)).set rbx res64, mem1, vec0, cf3, zf3⟩) := by
    rcases hres with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have st := K.mov64rr is2 rbx rax _ (hcode_of is2 c3) rfl
      rw [gprs_get_set_ne _ (by decide), show (3 : Nat) = (mov64rr rbx rax).length from rfl, Nat.add_assoc] at st
      exact st.mono fun _ h => ⟨_, _, h⟩
    · have st := KY.movsxd is2 rbx rax (hcode_of is2 c3)
      rw [gprs_get_set_ne _ (by decide), show (3 : Nat) = (movsxd rbx rax).length from rfl, Nat.add_assoc] at st
      exact st.mono fun _ h => ⟨_, _, h⟩
  refine ExecReach.trans (ExecReach.of_steps hst3) fun s3 ⟨cf3, zf3, is3⟩ => ?_
  -- Step 4: mov r9, [rsp + 40]
  have hsp3 : ((g.set r15 (g.get r15 - 18)).set rbx res64).get rsp = Addr.add env.stack.base hp := by
    rw [gprs_get_set_ne _ (by decide), gprs_get_set_ne _ (by decide), hsp]
  have hr10_1 : rd64 mem1 (Addr.add env.stack.base (hp + 40)) = r10.toBitVec :=
    (hfr1.rd64 (fastW_above henv (by omega) (by omega))).trans hr10
  have hst4 := K.mov64rm is3 r9 rsp 40 _ env.stack (hp + 40) (hcode_of is3 c4) (hperm_of is3 henv.stack_read)
    (by omega) (by rw [hsp3]; exact addr_up (c := 40) (by decide +kernel) rfl) rfl
  rw [hr10_1, Nat.add_assoc] at hst4
  refine ExecReach.trans (ExecReach.of_steps hst4) fun s4 is4 => ?_
  -- Step 5: add r9, 4092
  have hst5 := K.add64ri is4 r9 4092 _ (hcode_of is4 c5) rfl
  rw [gprs_get_set_self, show (4092 : Int32).toBitVec.signExtend 64 = (4092 : UInt64).toBitVec by decide +kernel,
      Nat.add_assoc] at hst5
  refine ExecReach.trans (ExecReach.of_steps hst5) fun s5 is5 => ?_
  -- Step 6: ret
  have hsp5 : ((((g.set r15 (g.get r15 - 18)).set rbx res64).set r9 r10.toBitVec).set r9 (r10.toBitVec + (4092 : UInt64).toBitVec)).get rsp =
      Addr.add env.stack.base hp := by
    rw [gprs_get_set_ne _ (by decide), gprs_get_set_ne _ (by decide), hsp3]
  have hret1 : rd64 mem1 (Addr.add env.stack.base hp) = rd64 s0.proc.mm.mem (Addr.add env.stack.base hp) :=
    hfr1.rd64 (fastW_above henv (Nat.le_refl _) (by omega))
  have hst6 := K.ret is5 env.stack hp (hcode_of is5 c6) (hperm_of is5 henv.stack_read) (by omega) hsp5
    (by rw [hret1]; exact hret_ok)
  refine ExecReach.of_steps (hst6.mono fun s6 is6 => ?_)
  rw [hret1] at is6
  refine ⟨_, mem1, vec0, _, _, is6, hfr1, ?_, gprs_get_set_self _ _ _, ?_, ?_, ?_⟩
  · exact keep_set (keep_set (keep_set (keep_set (keep_set (Keep.refl _ _) (by simp)) (by simp)) (by simp)) (by simp)) (by simp)
  · rw [gprs_get_set_ne _ (by decide), gprs_get_set_ne _ (by decide), gprs_get_set_ne _ (by decide), gprs_get_set_self]
  · rw [gprs_get_set_ne _ (by decide), gprs_get_set_self]; rfl
  · rw [gprs_get_set_ne _ (by decide), gprs_get_set_ne _ (by decide), gprs_get_set_ne _ (by decide),
        gprs_get_set_ne _ (by decide), gprs_get_set_self]

end Epilogues

/-! ## 5. Constant-Length Compare (`cmpBody_run`, `16 ≤ n ≤ 64`, `16 ∣ n`) -/

section CmpBody

private theorem rd128_lane (mem : ZellicX86.Memory) (a : Addr) {b : Nat} (hb : b < 16) :
    lane 8 (rd128 mem a) b = mem.readByte (a.add b) := by
  have hlen : b < (toBytesLE (ofBytesLE 128 (readBytes mem a 16)) 16).length := by
    rw [zellicX86_toBytesLE_length]; exact hb
  have h := toBytesLE_readBytes (w := 128) (n := 16) (by decide) mem a b hlen
  rw [toBytesLE_getElem] at h
  have hl : lane 8 (rd128 mem a) b = ((rd128 mem a) >>> (8 * b)).setWidth 8 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [lane, BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, hi]
  exact hl.trans h

private theorem byteMask_hi (v : BitVec 128) {i : Nat} (h1 : 16 ≤ i) (h2 : i < 32) :
    (byteMask v).getLsbD i = false := by
  have h : ∀ (xs : List Nat) (acc : BitVec 32),
      (∀ x ∈ xs, x < 16) → acc.getLsbD i = false →
      (xs.foldl (fun m j => m ||| ((BitVec.ofBool (lane 8 v j).msb).setWidth 32 <<< j)) acc).getLsbD i = false := by
    intro xs
    induction xs with
    | nil => intro acc _ ha; exact ha
    | cons x xs ih =>
      intro acc hxs ha
      apply ih
      · intro y hy; exact hxs y (by simp [hy])
      · have hx : x < 16 := hxs x (by simp)
        rw [BitVec.getLsbD_or, ha, Bool.false_or, BitVec.getLsbD_shiftLeft]
        by_cases hix : i < x
        · simp [hix]
        · have hne : ¬ (i - x = 0) := by omega
          simp [hix, BitVec.getLsbD_setWidth, BitVec.getLsbD_ofBool, hne]
  exact h (List.range 16) 0 (fun x hx => List.mem_range.mp hx) (by simp)

theorem byteMask_eq_ffff (v : BitVec 128) :
    byteMask v = 0xFFFF#32 ↔ ∀ b, b < 16 → v.getLsbD (8 * b + 7) = true := by
  constructor
  · intro heq b hb
    rw [← byteMask_bit v hb, heq]
    have : ∀ k : Fin 16, (0xFFFF#32 : BitVec 32).getLsbD k.val = true := by decide
    exact this ⟨b, hb⟩
  · intro hall
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    by_cases h16 : i < 16
    · rw [byteMask_bit v h16, hall i h16]
      have : ∀ k : Fin 16, (0xFFFF#32 : BitVec 32).getLsbD k.val = true := by decide
      exact (this ⟨i, h16⟩).symm
    · rw [byteMask_hi v (by omega) hi]
      have : ∀ k : Fin 16, (0xFFFF#32 : BitVec 32).getLsbD (16 + k.val) = false := by decide
      have := this ⟨i - 16, by omega⟩
      rw [show 16 + (i - 16) = i by omega] at this
      exact this.symm

variable {prof : Profile} {env : HostEnv} {img : ByteArray} {off : UInt32 → Nat} {L : Nat → Nat}
  {s0 s : State} {J k kc hp n : Nat} {A B D_res : Addr} {g : Gprs} {res : Int32}

set_option maxHeartbeats 600000 in
/-- Mismatch handler `.lbl 71` + `storeCmp res`: finds first differing byte inside the differing
    8-byte word at `o`, writes the signed difference to `D_res`, and finishes via `doneCmp`. -/
theorem cmp_cold71
    (hload : CodeBuf.LoadedX64 prof.feat s0 env.code.base img) (hfit : img.size ≤ env.code.len)
    (henv : EnvOk prof.feat env s0) (hp0 : 96 ≤ hp) (hp1 : hp + 48 ≤ env.stack.len)
    {r10 : UInt64}
    (hret_ok : Addr.canonical prof.feat.la57 (rd64 s0.proc.mm.mem (Addr.add env.stack.base hp)) = true)
    (hr10 : rd64 s0.proc.mm.mem (Addr.add env.stack.base (hp + 40)) = r10.toBitVec)
    (hreadA : X86SpanPerm prof.feat s0 ⟨A, n⟩ .read)
    (hreadB : X86SpanPerm prof.feat s0 ⟨B, n⟩ .read)
    (hwriteR : X86SpanPerm prof.feat s0 ⟨D_res, 4⟩ .write)
    (hcanonR : HostSpan.canonicalLa48 ⟨D_res, 4⟩)
    (hdisj_code : ∀ o i, o + i < img.size → ¬ InBuf D_res 4 ((Addr.add env.code.base o).add i))
    (hdisj_stk : ∀ q, hp ≤ q → q < hp + 48 → ¬ InBuf D_res 4 (Addr.add env.stack.base q))
    {o : Nat} (hin : o + 8 ≤ n)
    (heq : ∀ j, j < o → s0.proc.mm.mem.readByte (A.add j) = s0.proc.mm.mem.readByte (B.add j))
    (hax : g.get rax = rd64 s0.proc.mm.mem (A.add o) ^^^ rd64 s0.proc.mm.mem (B.add o))
    (hne : g.get rax ≠ 0)
    (hdx : g.get rdx = A.add o) (hcx : g.get rcx = B.add o)
    (hbp : g.get rbp + res.toBitVec.signExtend 64 = D_res.add 0)
    (hsp : g.get rsp = Addr.add env.stack.base hp)
    (hc : AsmAt img off L J kc
      ([.lbl 71, .ins (bsf64rr rax rax), .ins (shift32imm .shr rax 3),
        .ins (alu64rr .add rdx rax), .ins (alu64rr .add rcx rax),
        .ins (movzx8rm rax rdx 0), .ins (movzx8rm rcx rcx 0), .ins (alu32rr .sub rax rcx)] ++
       storeCmp res))
    (h0 : At s0 env.code.base (fun mem _ => mem = s0.proc.mm.mem) (J + kc) g s) :
    ExecReach prof s (fun s' => ∃ (r : BitVec 32), ∃ g' mem1 mem2 vec' cf' zf',
      Diff (fun i => s0.proc.mm.mem.readByte (A.add i)) (fun i => s0.proc.mm.mem.readByte (B.add i)) n r ∧
      MemFrame (InBuf D_res 4) s0.proc.mm.mem mem1 ∧
      (∀ i, i < 4 → mem1.readByte (D_res.add i) = (r >>> (8 * i)).setWidth 8) ∧
      MemFrame (FastW env hp) mem1 mem2 ∧
      Is s0.cpu.pkru s0.cpu.rflags.df s'
        ⟨rd64 s0.proc.mm.mem (Addr.add env.stack.base hp), g', mem2, vec', cf', zf'⟩ ∧
      Keep [rax, rcx, rdx, rbx, r9, rsp, r15] g g' ∧
      g'.get rsp = Addr.add env.stack.base (hp + 8) ∧
      g'.get rbx = r.signExtend 64 ∧
      g'.get r9 = (r10 + 4092).toBitVec ∧
      g'.get r15 = g.get r15 - 18) := by
  have C : ImgCode prof s0 img env.code.base (fun mem _ => mem = s0.proc.mm.mem) := by
    intro t kt gt oo bs ht hs'
    obtain ⟨mem, vec, cf, zf, is, rfl⟩ := ht
    have hb := bytesAt_of_sliceAt_x64 hload hs'
    intro i hi; obtain ⟨hc', hk', hr'⟩ := hb i hi
    exact ⟨hc', by rw [is.mem, is.pkru]; exact hk', by rw [is.mem]; exact hr'⟩
  have perm_eq : ∀ {t : State} {kt : Nat} {gt : Gprs},
      At s0 env.code.base (fun mem _ => mem = s0.proc.mm.mem) kt gt t →
      ∀ {sp : HostSpan} {acc : Access}, X86SpanPerm prof.feat s0 sp acc → X86SpanPerm prof.feat t sp acc := by
    intro t kt gt ht sp acc hp' i hi
    obtain ⟨mem, vec, cf, zf, is, rfl⟩ := ht
    obtain ⟨hc', hk'⟩ := hp' i hi
    exact ⟨hc', by rw [is.mem, is.pkru]; exact hk'⟩
  rw [asmAt_append] at hc
  obtain ⟨h71, hst_asm⟩ := hc
  rw [asmAt_cons_lbl, asmAt_cons_ins, asmAt_cons_ins, asmAt_cons_ins, asmAt_cons_ins,
      asmAt_cons_ins, asmAt_cons_ins, asmAt_cons_ins] at h71
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, -⟩ := h71
  obtain ⟨l1, l2, l3⟩ := lowest_spec hne
  let q := lowestSetBit (g.get rax) / 8
  have hq : q < 8 := by show _ / 8 < 8; omega
  -- 1. bsf rax, rax
  refine ExecReach.trans (ExecReach.of_steps (h0.reg fun _ _ _ _ is _ => by
    have st := bsf_step is rax rax hne (C h0 c1)
    rw [Nat.add_assoc] at st; exact st)) fun s1 h1 => ?_
  -- 2. shr eax, 3
  refine ExecReach.trans (ExecReach.of_steps (h1.reg fun _ _ _ _ is _ => by
    have st := KY.shr32 is rax 3 (by decide) (by decide) (C h1 c2)
    rw [gprs_get_set_self, Nat.add_assoc] at st; exact st)) fun s2 h2 => ?_
  have eq3 : (((BitVec.ofNat 64 (lowestSetBit (g.get rax))).setWidth 32 >>> (3 : UInt8).toNat).setWidth 64) =
      BitVec.ofNat 64 q := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
        BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        show (3 : UInt8).toNat = 3 from rfl, show (2 : Nat) ^ 3 = 8 by decide]
    show (lowestSetBit (g.get rax) % 2 ^ 64 % 2 ^ 32) / 8 % 2 ^ 64 = q % 2 ^ 64
    omega
  rw [eq3] at h2
  -- 3. add rdx, rax; 4. add rcx, rax
  refine ExecReach.trans (ExecReach.of_steps (h2.reg fun _ _ _ _ is _ => by
    have st := K.add64rr is rdx rax _ (C h2 c3) rfl
    rw [gprs_get_set_self, gprs_get_set_ne _ (by decide), gprs_get_set_ne _ (by decide), hdx,
        addr_plus rfl, Nat.add_assoc] at st
    exact st.mono fun _ h => ⟨_, _, h⟩)) fun s3 h3 => ?_
  refine ExecReach.trans (ExecReach.of_steps (h3.reg fun _ _ _ _ is _ => by
    have st := K.add64rr is rcx rax _ (C h3 c4) rfl
    have hax3 : (((g.set rax (BitVec.ofNat 64 (lowestSetBit (g.get rax)))).set rax (BitVec.ofNat 64 q)).set rdx (A.add (o + q))).get rax = BitVec.ofNat 64 q := by
      rw [gprs_get_set_ne _ (by decide), gprs_get_set_self]
    have hcx3 : (((g.set rax (BitVec.ofNat 64 (lowestSetBit (g.get rax)))).set rax (BitVec.ofNat 64 q)).set rdx (A.add (o + q))).get rcx = B.add o := by
      rw [gprs_get_set_ne _ (by decide), gprs_get_set_ne _ (by decide), gprs_get_set_ne _ (by decide), hcx]
    rw [hcx3, hax3, addr_plus rfl, Nat.add_assoc] at st
    exact st.mono fun _ h => ⟨_, _, h⟩)) fun s4 h4 => ?_
  -- 5. movzx rax, byte [rdx]; 6. movzx rcx, byte [rcx]; 7. sub eax, ecx
  refine ExecReach.trans (ExecReach.of_steps (h4.reg fun mem _ cf zf is hM => by
    obtain rfl : mem = s0.proc.mm.mem := hM
    have st := KY.movzx8rm is rax rdx 0 ⟨A, n⟩ (o + q) (C h4 c5) (perm_eq h4 hreadA) (show o + q + 1 ≤ n by omega)
      (by rw [gprs_get_set_ne _ (by decide), gprs_get_set_self]; exact addr_up (c := 0) (by decide +kernel) rfl)
    have e1 : ofBytesLE 8 (readBytes s0.proc.mm.mem (A.add (o + q)) 1) = s0.proc.mm.mem.readByte (A.add (o + q)) := by
      simp [readBytes, byteAddrs, ofBytesLE, addr_add_zero]
    rw [show Addr.add (HostSpan.base ⟨A, n⟩) (o + q) = A.add (o + q) from rfl, e1, Nat.add_assoc] at st
    exact st.mono fun _ h => ⟨cf, zf, h⟩)) fun s5 h5 => ?_
  refine ExecReach.trans (ExecReach.of_steps (h5.reg fun mem _ cf zf is hM => by
    obtain rfl : mem = s0.proc.mm.mem := hM
    have st := KY.movzx8rm is rcx rcx 0 ⟨B, n⟩ (o + q) (C h5 c6) (perm_eq h5 hreadB) (show o + q + 1 ≤ n by omega)
      (by rw [gprs_get_set_ne _ (by decide), gprs_get_set_self]; exact addr_up (c := 0) (by decide +kernel) rfl)
    have e1 : ofBytesLE 8 (readBytes s0.proc.mm.mem (B.add (o + q)) 1) = s0.proc.mm.mem.readByte (B.add (o + q)) := by
      simp [readBytes, byteAddrs, ofBytesLE, addr_add_zero]
    rw [show Addr.add (HostSpan.base ⟨B, n⟩) (o + q) = B.add (o + q) from rfl, e1, Nat.add_assoc] at st
    exact st.mono fun _ h => ⟨cf, zf, h⟩)) fun s6 h6 => ?_
  refine ExecReach.trans (ExecReach.of_steps (h6.reg fun _ _ _ _ is _ => by
    have st := step_sub32rr is rax rcx (C h6 c7)
    rw [gprs_get_set_self, gprs_get_set_ne _ (by decide), gprs_get_set_self, Nat.add_assoc] at st
    exact st)) fun s7 h7 => ?_
  let r32 : BitVec 32 := (s0.proc.mm.mem.readByte (A.add (o + q))).setWidth 32 -
      (s0.proc.mm.mem.readByte (B.add (o + q))).setWidth 32
  have hr32_eq : ((s0.proc.mm.mem.readByte (A.add (o + q))).setWidth 64).setWidth 32 -
      ((s0.proc.mm.mem.readByte (B.add (o + q))).setWidth 64).setWidth 32 = r32 := by
    simp [r32]
  rw [hr32_eq] at h7
  have hdiff : Diff (fun i => s0.proc.mm.mem.readByte (A.add i)) (fun i => s0.proc.mm.mem.readByte (B.add i)) n r32 := by
    refine .inr ⟨o + q, by omega, fun j hj => ?_, fun heq' => ?_, rfl⟩
    · by_cases hj' : j < o
      · exact heq j hj'
      · have h8 : j - o < 8 := by omega
        have := (byte_eq_iff (x := rd64 s0.proc.mm.mem (A.add o)) (y := rd64 s0.proc.mm.mem (B.add o)) (k := j - o)).mpr fun i hi => by
          rw [← hax]; exact l3 _ (by show 8 * (j - o) + i < lowestSetBit (g.get rax); omega)
        rw [word_byte _ _ h8, word_byte _ _ h8, addr_add_add, addr_add_add, show o + (j - o) = j by omega] at this
        exact this
    · have heq'' : s0.proc.mm.mem.readByte ((A.add o).add q) = s0.proc.mm.mem.readByte ((B.add o).add q) := by
        rw [addr_add_add, addr_add_add]; exact heq'
      rw [← word_byte _ _ hq, ← word_byte _ _ hq] at heq''
      have := byte_eq_iff.mp heq'' (lowestSetBit (g.get rax) % 8) (by omega)
      rw [← hax, show 8 * q + lowestSetBit (g.get rax) % 8 = lowestSetBit (g.get rax) by show 8 * (_ / 8) + _ = _; omega, l2] at this
      cases this
  -- 8. storeCmp res = mov32mr rbp res rax :: doneCmp (movsxd rbx rax)
  unfold storeCmp at hst_asm
  rw [asmAt_cons_ins] at hst_asm
  obtain ⟨cst1, cdone⟩ := hst_asm
  have hpos7 : kc + 4 + (shift32imm .shr rax 3).length + 3 + 3 + (movzx8rm rax rdx 0).length +
      (movzx8rm rcx rcx 0).length + (alu32rr .sub rax rcx).length =
      kc + asmLen [.lbl 71, .ins (bsf64rr rax rax), .ins (shift32imm .shr rax 3),
        .ins (alu64rr .add rdx rax), .ins (alu64rr .add rcx rax),
        .ins (movzx8rm rax rdx 0), .ins (movzx8rm rcx rcx 0), .ins (alu32rr .sub rax rcx)] := by
    have hl1 : (bsf64rr rax rax).length = 4 := rfl
    have hl3 : (alu64rr .add rdx rax).length = 3 := rfl
    have hl4 : (alu64rr .add rcx rax).length = 3 := rfl
    simp only [asmLen, List.map, List.sum_cons, List.sum_nil, Asm.len, hl1, hl3, hl4]; omega
  rw [hpos7] at h7
  let g7 := ((((((g.set rax (BitVec.ofNat 64 (lowestSetBit (g.get rax)))).set rax (BitVec.ofNat 64 q)).set
      rdx (A.add (o + q))).set rcx (B.add (o + q))).set rax ((s0.proc.mm.mem.readByte (A.add (o + q))).setWidth 64)).set
      rcx ((s0.proc.mm.mem.readByte (B.add (o + q))).setWidth 64)).set rax (r32.setWidth 64)
  have k7 : Keep [rax, rcx, rdx] g g7 :=
    keep_set (keep_set (keep_set (keep_set (keep_set (keep_set (keep_set (Keep.refl _ _)
      (by simp)) (by simp)) (by simp)) (by simp)) (by simp)) (by simp)) (by simp)
  have hax7 : g7.get rax = r32.setWidth 64 := gprs_get_set_self _ _ _
  have hbp7 : g7.get rbp + res.toBitVec.signExtend 64 = D_res.add 0 := by
    rw [k7 rbp (by decide), hbp]
  have hsp7 : g7.get rsp = Addr.add env.stack.base hp := by
    rw [k7 rsp (by decide), hsp]
  have hcst1 := C h7 cst1
  have hwr7 := perm_eq h7 hwriteR
  obtain ⟨mem7, vec7, cf7, zf7, is7, rfl⟩ := h7
  have hst_w := K.mov32mr is7 rbp res rax _ ⟨D_res, 4⟩ 0 hcst1 hwr7 (show 0 + 4 ≤ 4 by decide) hbp7 rfl
  rw [hax7, show (r32.setWidth 64).setWidth 32 = r32 by simp, Nat.add_assoc] at hst_w
  refine ExecReach.trans (ExecReach.of_steps hst_w) fun s8 is8 => ?_
  let mem1 := writeBytes s0.proc.mm.mem (D_res.add 0) (toBytesLE r32 4)
  have hfw1 := filled_write (val := fun i => (r32 >>> (8 * i)).setWidth 8) (done := fun _ => False)
    hcanonR (MemFrame.refl henv.noalias) (fun _ _ h => nomatch h) (o := 0) (bs := toBytesLE r32 4)
    (by rw [zellicX86_toBytesLE_length]; decide) (fun j hj => by rw [toBytesLE_getElem]; simp)
    (fun j hj => by
      have hj' : j < 4 := by rwa [zellicX86_toBytesLE_length] at hj
      have hm := mapped_of_spanPerm hwr7 (o := 0) (n := 4) (show 0 + 4 ≤ 4 by decide) j hj'
      rwa [is7.mem] at hm)
  have hfr1 : MemFrame (InBuf D_res 4) s0.proc.mm.mem mem1 := hfw1.1
  have hv1 : ∀ i, i < 4 → mem1.readByte (D_res.add i) = (r32 >>> (8 * i)).setWidth 8 :=
    fun i hi => hfw1.2 i hi (Or.inr ⟨Nat.zero_le _, by rw [zellicX86_toBytesLE_length]; exact hi⟩)
  have hmem8 : s8.proc.mm.mem = mem1 := is8.mem
  have hload8 : CodeBuf.LoadedX64 prof.feat s8 env.code.base img := by
    intro oo ho
    obtain ⟨hc', hk', hr'⟩ := hload oo ho
    refine ⟨hc', by rw [hmem8, is8.pkru, hfr1.check]; exact hk',
      by rw [hmem8, hfr1.read _ (by simpa [addr_add_zero] using hdisj_code oo 0 (by omega))]; exact hr'⟩
  have henv8 : EnvOk prof.feat env s8 := envOk_of_frame henv is8.pkru (by rw [hmem8]; exact hfr1)
  have hret8 : rd64 s8.proc.mm.mem (Addr.add env.stack.base hp) = rd64 s0.proc.mm.mem (Addr.add env.stack.base hp) := by
    rw [hmem8]; exact hfr1.rd64 fun i hi => by rw [addr_add_add]; exact hdisj_stk (hp + i) (by omega) (by omega)
  have hr10_8 : rd64 s8.proc.mm.mem (Addr.add env.stack.base (hp + 40)) = r10.toBitVec := by
    rw [hmem8]; exact (hfr1.rd64 fun i hi => by rw [addr_add_add]; exact hdisj_stk (hp + 40 + i) (by omega) (by omega)).trans hr10
  have h8 : At s8 env.code.base (fun mem _ => mem = s8.proc.mm.mem) _ _ s8 :=
    ⟨s8.proc.mm.mem, vec7, cf7, zf7, ⟨is8.rip, is8.gpr, rfl, is8.vec, is8.cf, is8.zf, is8.tf, is8.ac, rfl, rfl, is8.shstk⟩, rfl⟩
  have hdone := doneCmp_run hload8 hfit (fun h => h) henv8 hp0 hp1 (by rw [hret8]; exact hret_ok) hr10_8
    (Or.inr ⟨rfl, by rw [hax7, show (r32.setWidth 64).setWidth 32 = r32 by simp]⟩) cdone hsp7 h8
  refine hdone.mono fun s' ⟨g', mem2, vec', cf', zf', is', hfr2, kg', hsp', hbx', hr9', hr15'⟩ => ?_
  rw [is8.pkru, is8.df, hret8] at is'
  rw [is8.mem] at hfr2
  have k7_ext : Keep [rax, rcx, rdx, rbx, r9, rsp, r15] g _ :=
    k7.mono (by intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; rcases hr with rfl | rfl | rfl <;> simp)
  have kg'_ext : Keep [rax, rcx, rdx, rbx, r9, rsp, r15] _ g' :=
    kg'.mono (by intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; rcases hr with rfl | rfl | rfl | rfl <;> simp)
  exact ⟨r32, g', mem1, mem2, vec', cf', zf', hdiff, hfr1, hv1, hfr2, is', k7_ext.trans kg'_ext, hsp', hbx', hr9',
    by rw [hr15', k7 r15 (by decide)]⟩

/-- Mismatch scan loop `.lbl 70`: given that some byte `< n` differs, walks 8 bytes at a time
    until finding the first differing 8-byte word and jumping to `.lbl 71`. -/
theorem cmp_cold70
    (hload : CodeBuf.LoadedX64 prof.feat s0 env.code.base img) (hfit : img.size ≤ env.code.len)
    (henv : EnvOk prof.feat env s0) (hp0 : 96 ≤ hp) (hp1 : hp + 48 ≤ env.stack.len)
    {r10 : UInt64}
    (hret_ok : Addr.canonical prof.feat.la57 (rd64 s0.proc.mm.mem (Addr.add env.stack.base hp)) = true)
    (hr10 : rd64 s0.proc.mm.mem (Addr.add env.stack.base (hp + 40)) = r10.toBitVec)
    (hreadA : X86SpanPerm prof.feat s0 ⟨A, n⟩ .read)
    (hreadB : X86SpanPerm prof.feat s0 ⟨B, n⟩ .read)
    (hwriteR : X86SpanPerm prof.feat s0 ⟨D_res, 4⟩ .write)
    (hcanonR : HostSpan.canonicalLa48 ⟨D_res, 4⟩)
    (hdisj_code : ∀ o i, o + i < img.size → ¬ InBuf D_res 4 ((Addr.add env.code.base o).add i))
    (hdisj_stk : ∀ q, hp ≤ q → q < hp + 48 → ¬ InBuf D_res 4 (Addr.add env.stack.base q))
    (hn8 : n % 8 = 0)
    (hdiff_ex : ∃ j, j < n ∧ s0.proc.mm.mem.readByte (A.add j) ≠ s0.proc.mm.mem.readByte (B.add j))
    (hc : AsmAt img off L J kc (cmpBody n res).2)
    (hkc : kc + asmLen (cmpBody n res).2 < 2 ^ 30)
    (hL70 : L 70 = kc)
    (hL71 : L 71 = kc + asmLen [.lbl 70, .ins (mov64rm rax rdx 0), .ins (xor64rm rax rcx 0), .jcc .ne 71,
      .ins (alu64ri32 .add rdx 8), .ins (alu64ri32 .add rcx 8), .jmp 70])
    (hcan70 : Addr.canonical prof.feat.la57 (Addr.add env.code.base (J + L 70)) = true)
    (hcan71 : Addr.canonical prof.feat.la57 (Addr.add env.code.base (J + L 71)) = true) :
    ∀ (rem o : Nat) (s : State) (g : Gprs),
      o + rem = n → o % 8 = 0 →
      (∀ j, j < o → s0.proc.mm.mem.readByte (A.add j) = s0.proc.mm.mem.readByte (B.add j)) →
      g.get rdx = A.add o → g.get rcx = B.add o →
      g.get rbp + res.toBitVec.signExtend 64 = D_res.add 0 →
      g.get rsp = Addr.add env.stack.base hp →
      At s0 env.code.base (fun mem _ => mem = s0.proc.mm.mem) (J + kc) g s →
      ExecReach prof s (fun s' => ∃ (r : BitVec 32), ∃ g' mem1 mem2 vec' cf' zf',
        Diff (fun i => s0.proc.mm.mem.readByte (A.add i)) (fun i => s0.proc.mm.mem.readByte (B.add i)) n r ∧
        MemFrame (InBuf D_res 4) s0.proc.mm.mem mem1 ∧
        (∀ i, i < 4 → mem1.readByte (D_res.add i) = (r >>> (8 * i)).setWidth 8) ∧
        MemFrame (FastW env hp) mem1 mem2 ∧
        Is s0.cpu.pkru s0.cpu.rflags.df s'
          ⟨rd64 s0.proc.mm.mem (Addr.add env.stack.base hp), g', mem2, vec', cf', zf'⟩ ∧
        Keep [rax, rcx, rdx, rbx, r9, rsp, r15] g g' ∧
        g'.get rsp = Addr.add env.stack.base (hp + 8) ∧
        g'.get rbx = r.signExtend 64 ∧
        g'.get r9 = (r10 + 4092).toBitVec ∧
        g'.get r15 = g.get r15 - 18) := by
  have C : ImgCode prof s0 img env.code.base (fun mem _ => mem = s0.proc.mm.mem) := by
    intro t kt gt oo bs ht hs'
    obtain ⟨mem, vec, cf, zf, is, rfl⟩ := ht
    have hb := bytesAt_of_sliceAt_x64 hload hs'
    intro i hi; obtain ⟨hc', hk', hr'⟩ := hb i hi
    exact ⟨hc', by rw [is.mem, is.pkru]; exact hk', by rw [is.mem]; exact hr'⟩
  have perm_eq : ∀ {t : State} {kt : Nat} {gt : Gprs},
      At s0 env.code.base (fun mem _ => mem = s0.proc.mm.mem) kt gt t →
      ∀ {sp : HostSpan} {acc : Access}, X86SpanPerm prof.feat s0 sp acc → X86SpanPerm prof.feat t sp acc := by
    intro t kt gt ht sp acc hp' i hi
    obtain ⟨mem, vec, cf, zf, is, rfl⟩ := ht
    obtain ⟨hc', hk'⟩ := hp' i hi
    exact ⟨hc', by rw [is.mem, is.pkru]; exact hk'⟩
  let loop70 : List Asm := [.lbl 70, .ins (mov64rm rax rdx 0), .ins (xor64rm rax rcx 0), .jcc .ne 71,
      .ins (alu64ri32 .add rdx 8), .ins (alu64ri32 .add rcx 8), .jmp 70]
  have hsplit : (cmpBody n res).2 = loop70 ++
      ([.lbl 71, .ins (bsf64rr rax rax), .ins (shift32imm .shr rax 3),
        .ins (alu64rr .add rdx rax), .ins (alu64rr .add rcx rax),
        .ins (movzx8rm rax rdx 0), .ins (movzx8rm rcx rcx 0), .ins (alu32rr .sub rax rcx)] ++
       storeCmp res) := by rfl
  rw [hsplit, asmAt_append] at hc
  obtain ⟨hc70, hc71⟩ := hc
  rw [hsplit, asmLen_append] at hkc
  have h70_split := hc70
  rw [asmAt_cons_lbl, asmAt_cons_ins, asmAt_cons_ins, asmAt_cons_jcc,
      asmAt_cons_ins, asmAt_cons_ins, asmAt_cons_jmp] at h70_split
  obtain ⟨c1, c2, c3, c4, c5, c6, -⟩ := h70_split
  intro rem
  induction rem using Nat.strongRecOn with
  | ind rem ih =>
  intro o s g hsum ho8 heq hdx hcx hbp hsp h0
  obtain ⟨j0, hj0_lt, hj0_ne⟩ := hdiff_ex
  have hrem_pos : 0 < rem := by
    by_cases h : o ≤ j0
    · omega
    · exact absurd (heq j0 (by omega)) hj0_ne
  have ho_in : o + 8 ≤ n := by omega
  refine ExecReach.trans (ExecReach.of_steps (h0.reg fun mem _ cf zf is hM => by
    obtain rfl : mem = s0.proc.mm.mem := hM
    have st := K.mov64rm is rax rdx 0 _ ⟨A, n⟩ o (C h0 c1) (perm_eq h0 hreadA) ho_in
      (by rw [hdx]; exact addr_up (c := 0) (by decide +kernel) rfl) rfl
    rw [Nat.add_assoc] at st; exact st.mono fun _ h => ⟨cf, zf, h⟩)) fun s1 h1 => ?_
  have hk_j1 : kc + (mov64rm rax rdx 0).length + (xor64rm rax rcx 0).length + 6 < 2 ^ 30 := by
    simp only [loop70, asmLen, List.map, List.sum_cons, List.sum_nil, Asm.len] at hkc; omega
  have t2 := at_jcc_step C h1 .ne 71
    (fun mem _ _ _ is hM => by
      obtain rfl : mem = s0.proc.mm.mem := hM
      have st := X64Adequacy.KX.xor64rm is rax rcx 0 _ ⟨B, n⟩ o (C h1 c2) (perm_eq h1 hreadB) ho_in
        (by rw [gprs_get_set_ne _ (by decide), hcx]; exact addr_up (c := 0) (by decide +kernel) rfl) rfl
      rw [gprs_get_set_self, Nat.add_assoc] at st; exact st)
    c3 hk_j1 (by change L 71 = kc + asmLen loop70 at hL71; rw [hL71]; omega) hcan71 rfl
  refine ExecReach.trans (ExecReach.of_steps t2) fun s2 h2 => ?_
  by_cases hne : rd64 s0.proc.mm.mem (A.add o) ^^^ rd64 s0.proc.mm.mem (B.add o) = 0
  case neg =>
    simp only [ccVal, beq_eq_false_iff_ne.mpr hne, Bool.not_false, ↓reduceIte, hL71] at h2
    have hrun71 := cmp_cold71 hload hfit henv hp0 hp1 hret_ok hr10 hreadA hreadB hwriteR hcanonR
      hdisj_code hdisj_stk ho_in heq (gprs_get_set_self _ _ _) hne
      (by rw [gprs_get_set_ne _ (by decide), gprs_get_set_ne _ (by decide), hdx])
      (by rw [gprs_get_set_ne _ (by decide), gprs_get_set_ne _ (by decide), hcx])
      (by rw [gprs_get_set_ne _ (by decide), gprs_get_set_ne _ (by decide), hbp])
      (by rw [gprs_get_set_ne _ (by decide), gprs_get_set_ne _ (by decide), hsp]) hc71 h2
    refine hrun71.mono fun s' ⟨r, g', m1, m2, vec', cf', zf', hd', hf1, hv1, hf2, is', kg', hsp', hbx', hr9', hr15'⟩ =>
      ⟨r, g', m1, m2, vec', cf', zf', hd', hf1, hv1, hf2, is',
       (keep_set (keep_set (Keep.refl _ _) (by simp)) (by simp)).trans kg',
       hsp', hbx', hr9', by rw [hr15', gprs_get_set_ne _ (by decide), gprs_get_set_ne _ (by decide)]⟩
  simp only [ccVal, beq_iff_eq.mpr hne, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h2
  have heq_next : ∀ j, j < o + 8 → s0.proc.mm.mem.readByte (A.add j) = s0.proc.mm.mem.readByte (B.add j) := by
    intro j hj
    by_cases hj' : j < o
    · exact heq j hj'
    · have := (byte_eq_iff (x := rd64 s0.proc.mm.mem (A.add o)) (y := rd64 s0.proc.mm.mem (B.add o)) (k := j - o)).mpr fun i hi => by
        rw [hne]; simp
      rwa [word_byte _ _ (by omega), word_byte _ _ (by omega), addr_add_add, addr_add_add, show o + (j - o) = j by omega] at this
  refine ExecReach.trans (ExecReach.of_steps (h2.reg fun _ _ _ _ is _ => by
    have st := K.add64ri is rdx 8 _ (C h2 c4) rfl
    rw [gprs_get_set_ne _ (by decide), gprs_get_set_ne _ (by decide), hdx,
        addr_up (c := 8) (by decide +kernel) rfl, Nat.add_assoc] at st
    exact st.mono fun _ h => ⟨_, _, h⟩)) fun s3 h3 => ?_
  refine ExecReach.trans (ExecReach.of_steps (h3.reg fun _ _ _ _ is _ => by
    have st := K.add64ri is rcx 8 _ (C h3 c5) rfl
    rw [gprs_get_set_ne _ (by decide), gprs_get_set_ne _ (by decide), gprs_get_set_ne _ (by decide), hcx,
        addr_up (c := 8) (by decide +kernel) rfl, Nat.add_assoc] at st
    exact st.mono fun _ h => ⟨_, _, h⟩)) fun s4 h4 => ?_
  have hk_jmp : kc + (mov64rm rax rdx 0).length + (xor64rm rax rcx 0).length + 6 +
      (alu64ri32 .add rdx 8).length + (alu64ri32 .add rcx 8).length + 5 < 2 ^ 30 := by
    simp only [loop70, asmLen, List.map, List.sum_cons, List.sum_nil, Asm.len] at hkc; omega
  refine ExecReach.trans (ExecReach.of_steps (at_jmp_step C h4 70 c6 hk_jmp (by rw [hL70]; omega) hcan70)) fun s5 h5 => ?_
  rw [hL70] at h5
  let g5 := (((g.set rax (rd64 s0.proc.mm.mem (A.add o))).set rax
      (rd64 s0.proc.mm.mem (A.add o) ^^^ rd64 s0.proc.mm.mem (B.add o))).set rdx
      (A.add (o + 8))).set rcx (B.add (o + 8))
  have kstep3 : Keep [rax, rcx, rdx] g g5 :=
    keep_set (keep_set (keep_set (keep_set (Keep.refl _ _) (by simp)) (by simp)) (by simp)) (by simp)
  have kstep : Keep [rax, rcx, rdx, rbx, r9, rsp, r15] g g5 :=
    kstep3.mono (by intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; rcases hr with rfl | rfl | rfl <;> simp)
  have hrec := ih (rem - 8) (by omega) (o + 8) s5 g5 (by omega) (by omega) heq_next
    (by dsimp only [g5]; rw [gprs_get_set_ne _ (by decide), gprs_get_set_self]) (gprs_get_set_self _ _ _)
    (by rw [kstep3 rbp (by decide), hbp]) (by rw [kstep3 rsp (by decide), hsp]) h5
  exact hrec.mono fun s' ⟨r, g', m1, m2, vec', cf', zf', hd', hf1, hv1, hf2, is', kg', hsp', hbx', hr9', hr15'⟩ =>
    ⟨r, g', m1, m2, vec', cf', zf', hd', hf1, hv1, hf2, is', kstep.trans kg', hsp', hbx', hr9',
      by rw [hr15', kstep3 r15 (by decide)]⟩

set_option maxHeartbeats 600000 in
private theorem sseChunk_run
    (hload : CodeBuf.LoadedX64 prof.feat s0 env.code.base img)
    (hreadA : X86SpanPerm prof.feat s0 ⟨A, n⟩ .read)
    (hreadB : X86SpanPerm prof.feat s0 ⟨B, n⟩ .read)
    (hdx : g.get rdx = A.add 0) (hcx : g.get rcx = B.add 0)
    (i d : Nat) (hi : i < 4) (hd : d + 16 ≤ n) (hd31 : d < 2 ^ 31)
    (mem : ZellicX86.Memory) (vec : VecRegs) (cf zf : Bool) (hm : mem = s0.proc.mm.mem)
    (is : Is s0.cpu.pkru s0.cpu.rflags.df s ⟨Addr.add env.code.base (J + k), g, mem, vec, cf, zf⟩)
    (hc : AsmAt img off L J k
      ([.ins (movupsRm (xmm (i + 1)) rdx (Int32.ofNat d)),
        .ins (movupsRm 7 rcx (Int32.ofNat d)),
        .ins (pcmpeqb (xmm (i + 1)) 7)] ++
       (if i == 0 then [] else [.ins (pand 1 (xmm (i + 1)))]))) :
    ExecReach prof s (fun s' => ∃ vec',
      Is s0.cpu.pkru s0.cpu.rflags.df s'
        ⟨Addr.add env.code.base (J + (k + asmLen
          ([.ins (movupsRm (xmm (i + 1)) rdx (Int32.ofNat d)),
            .ins (movupsRm 7 rcx (Int32.ofNat d)),
            .ins (pcmpeqb (xmm (i + 1)) 7)] ++
           (if i == 0 then [] else [.ins (pand 1 (xmm (i + 1)))])))), g, mem, vec', cf, zf⟩ ∧
      ∀ b, b < 16 → (getX vec' 1).getLsbD (8 * b + 7) =
        ((if i == 0 then true else (getX vec 1).getLsbD (8 * b + 7)) &&
        decide (s0.proc.mm.mem.readByte (A.add (d + b)) = s0.proc.mm.mem.readByte (B.add (d + b))))) := by
  subst hm
  have hcode : ∀ {t : State} {rip' : Addr} {vec' : VecRegs},
      Is s0.cpu.pkru s0.cpu.rflags.df t ⟨rip', g, s0.proc.mm.mem, vec', cf, zf⟩ →
      ∀ {oo bs}, CodeBuf.SliceAt img oo (bs.map byteToU8) → BytesAt prof.feat t (Addr.add env.code.base oo) bs := by
    intro t rip' vec' ist oo bs hs'
    have hb := bytesAt_of_sliceAt_x64 hload hs'
    intro j hj; obtain ⟨hc', hk', hr'⟩ := hb j hj
    exact ⟨hc', by rw [ist.mem, ist.pkru]; exact hk', by rw [ist.mem]; exact hr'⟩
  have hperm : ∀ {t : State} {rip' : Addr} {vec' : VecRegs},
      Is s0.cpu.pkru s0.cpu.rflags.df t ⟨rip', g, s0.proc.mm.mem, vec', cf, zf⟩ →
      ∀ {sp : HostSpan} {acc : Access}, X86SpanPerm prof.feat s0 sp acc → X86SpanPerm prof.feat t sp acc := by
    intro t rip' vec' ist sp acc hp' j hj
    obtain ⟨hc', hk'⟩ := hp' j hj
    exact ⟨hc', by rw [ist.mem, ist.pkru]; exact hk'⟩
  rw [asmAt_append] at hc
  obtain ⟨hc1, hc2⟩ := hc
  rw [asmAt_cons_ins, asmAt_cons_ins, asmAt_cons_ins] at hc1
  obtain ⟨c1, c2, c3, -⟩ := hc1
  have st1 := step_movups is (xmm (i + 1)) rdx (Int32.ofNat d) ⟨A, n⟩ d (by decide) (hcode is c1)
    (hperm is hreadA) hd (by rw [hdx]; exact (addr_add_ofNat A 0 d hd31).trans (by simp))
  rw [addr_add_add, Nat.add_assoc] at st1
  refine ExecReach.trans (ExecReach.of_steps st1) fun s1 is1 => ?_
  have st2 := step_movups is1 7 rcx (Int32.ofNat d) ⟨B, n⟩ d (by decide) (hcode is1 c2)
    (hperm is1 hreadB) hd (by rw [hcx]; exact (addr_add_ofNat B 0 d hd31).trans (by simp))
  rw [addr_add_add, Nat.add_assoc] at st2
  refine ExecReach.trans (ExecReach.of_steps st2) fun s2 is2 => ?_
  have st3 := step_pcmpeqb is2 (xmm (i + 1)) 7 (hcode is2 c3)
  rw [Nat.add_assoc] at st3
  refine ExecReach.trans (ExecReach.of_steps st3) fun s3 is3 => ?_
  have hne7 : xmmOf (i + 1) ≠ xmmOf 7 := by
    intro h; have := congrArg Fin.val h
    simp [xmmOf, Nat.mod_eq_of_lt (by omega : i + 1 < 32)] at this; omega
  have hbit_cmp : ∀ b, b < 16 →
      (getX (setX (setX (setX vec (xmm (i + 1)).val (rd128 s0.proc.mm.mem (A.add d))) 7 (rd128 s0.proc.mm.mem (B.add d)))
        (xmm (i + 1)).val (ofBytes fun j =>
          if lane 8 (getX (setX (setX vec (xmm (i + 1)).val (rd128 s0.proc.mm.mem (A.add d))) 7 (rd128 s0.proc.mm.mem (B.add d))) (xmm (i + 1)).val) j =
             lane 8 (getX (setX (setX vec (xmm (i + 1)).val (rd128 s0.proc.mm.mem (A.add d))) 7 (rd128 s0.proc.mm.mem (B.add d))) (7 : Fin 8).val) j
          then BitVec.allOnes 8 else 0)) (i + 1)).getLsbD (8 * b + 7) =
      decide (s0.proc.mm.mem.readByte (A.add (d + b)) = s0.proc.mm.mem.readByte (B.add (d + b))) := by
    intro b hb
    rw [xmm_val_lt (by omega : i + 1 < 8), getX_setX_self, ofBytes_bit _ hb,
        getX_setX_ne _ hne7, getX_setX_self, show (7 : Fin 8).val = 7 from rfl, getX_setX_self,
        rd128_lane _ _ hb, rd128_lane _ _ hb, addr_add_add, addr_add_add]
    by_cases h : s0.proc.mm.mem.readByte (A.add (d + b)) = s0.proc.mm.mem.readByte (B.add (d + b))
    · simp [h]
    · simp [h]
  by_cases hi0 : i = 0
  · subst hi0
    refine ExecReach.refl ⟨_, ⟨by rw [is3.rip]; exact congrArg (Addr.add env.code.base) (by
        simp only [beq_self_eq_true, ↓reduceIte, List.append_nil, asmLen, List.map,
          List.sum_cons, List.sum_nil, Asm.len, pcmpeqb, List.length_cons, List.length_nil]; omega),
      is3.gpr, is3.mem, is3.vec, is3.cf, is3.zf, is3.tf, is3.ac, is3.df, is3.pkru, is3.shstk⟩,
      fun b hb => by simp only [beq_self_eq_true, ↓reduceIte, Bool.true_and]; exact hbit_cmp b hb⟩
  · have hbe : (i == 0) = false := beq_eq_false_iff_ne.mpr hi0
    simp only [hbe, Bool.false_eq_true, ↓reduceIte] at hc2 ⊢
    rw [asmAt_cons_ins] at hc2
    obtain ⟨c4, -⟩ := hc2
    have hpos3 : k + asmLen [.ins (movupsRm (xmm (i + 1)) rdx (Int32.ofNat d)),
        .ins (movupsRm 7 rcx (Int32.ofNat d)), .ins (pcmpeqb (xmm (i + 1)) 7)] =
        k + (movupsRm (xmm (i + 1)) rdx (Int32.ofNat d)).length +
        (movupsRm 7 rcx (Int32.ofNat d)).length + 4 := by
      simp only [asmLen, List.map, List.sum_cons, List.sum_nil, Asm.len, pcmpeqb, List.length_cons, List.length_nil]; omega
    rw [hpos3] at c4
    have st4 := step_pand is3 1 (xmm (i + 1)) (hcode is3 c4)
    rw [Nat.add_assoc] at st4
    have hne1 : xmmOf 1 ≠ xmmOf (xmm (i + 1)).val := by
      rw [xmm_val_lt (by omega)]
      intro h; have := congrArg Fin.val h
      simp [xmmOf, Nat.mod_eq_of_lt (by omega : i + 1 < 32)] at this; omega
    have hne17 : xmmOf 1 ≠ xmmOf 7 := by decide
    refine ExecReach.of_steps (st4.mono fun s4 is4 => ⟨_,
      ⟨by rw [is4.rip]; exact congrArg (Addr.add env.code.base) (by
            rw [asmLen_append]
            simp only [asmLen, List.map, List.sum_cons, List.sum_nil, Asm.len, pcmpeqb, pand, List.length_cons, List.length_nil]; omega),
       is4.gpr, is4.mem, is4.vec, is4.cf, is4.zf, is4.tf, is4.ac, is4.df, is4.pkru, is4.shstk⟩,
      fun b hb => by
        rw [show (1 : Fin 8).val = 1 from rfl, getX_setX_self, BitVec.getLsbD_and, getX_setX_ne _ hne1,
            show (7 : Fin 8).val = 7 from rfl, getX_setX_ne _ hne17, getX_setX_ne _ hne1,
            xmm_val_lt (by omega : i + 1 < 8)]
        simp only [show (7 : Fin 8).val = 7 from rfl]
        have hbc := hbit_cmp b hb
        simp only [xmm_val_lt (by omega : i + 1 < 8), show (7 : Fin 8).val = 7 from rfl] at hbc
        rw [hbc]⟩)

set_option maxHeartbeats 1200000 in
/-- For a multiple of 16 from 16 through 64, compare the slices after clearing
    the result slot. The result in `mem2` and the return registers are specified,
    with an 18-unit debit. The frame from `mem2` to the return memory leaves the
    stack watermark unconstrained. -/
theorem cmpBody_run
    (hload : CodeBuf.LoadedX64 prof.feat s0 env.code.base img) (hfit : img.size ≤ env.code.len)
    (henv : EnvOk prof.feat env s0) (hp0 : 96 ≤ hp) (hp1 : hp + 48 ≤ env.stack.len)
    {r10 : UInt64}
    (hret_ok : Addr.canonical prof.feat.la57 (rd64 s0.proc.mm.mem (Addr.add env.stack.base hp)) = true)
    (hr10 : rd64 s0.proc.mm.mem (Addr.add env.stack.base (hp + 40)) = r10.toBitVec)
    (hreadA : X86SpanPerm prof.feat s0 ⟨A, n⟩ .read)
    (hreadB : X86SpanPerm prof.feat s0 ⟨B, n⟩ .read)
    (hwriteR : X86SpanPerm prof.feat s0 ⟨D_res, 4⟩ .write)
    (hcanonR : HostSpan.canonicalLa48 ⟨D_res, 4⟩)
    (hdisj_code : ∀ o i, o + i < img.size → ¬ InBuf D_res 4 ((Addr.add env.code.base o).add i))
    (hdisj_stk : ∀ q, hp ≤ q → q < hp + 48 → ¬ InBuf D_res 4 (Addr.add env.stack.base q))
    (hn1 : 16 ≤ n) (hn2 : n ≤ 64) (hn16 : n % 16 = 0)
    (hdx : g.get rdx = A.add 0) (hcx : g.get rcx = B.add 0)
    (hbp : g.get rbp + res.toBitVec.signExtend 64 = D_res.add 0)
    (hsp : g.get rsp = Addr.add env.stack.base hp)
    (hc1 : AsmAt img off L J k (cmpBody n res).1)
    (hc2 : AsmAt img off L J kc (cmpBody n res).2)
    (hk1 : k + asmLen (cmpBody n res).1 < 2 ^ 30)
    (hk2 : kc + asmLen (cmpBody n res).2 < 2 ^ 30)
    (hL70 : L 70 = kc)
    (hL71 : L 71 = kc + asmLen [.lbl 70, .ins (mov64rm rax rdx 0), .ins (xor64rm rax rcx 0), .jcc .ne 71,
      .ins (alu64ri32 .add rdx 8), .ins (alu64ri32 .add rcx 8), .jmp 70])
    (hcan70 : Addr.canonical prof.feat.la57 (Addr.add env.code.base (J + L 70)) = true)
    (hcan71 : Addr.canonical prof.feat.la57 (Addr.add env.code.base (J + L 71)) = true)
    (h0 : At s0 env.code.base (fun mem _ => mem = s0.proc.mm.mem) (J + k) g s) :
    ExecReach prof s (fun s' => ∃ (r : BitVec 32), ∃ g' mem1 mem2 mem3 vec' cf' zf',
      MemFrame (InBuf D_res 4) s0.proc.mm.mem mem1 ∧
      (∀ i, i < 4 → mem1.readByte (D_res.add i) = 0) ∧
      Diff (fun i => mem1.readByte (A.add i)) (fun i => mem1.readByte (B.add i)) n r ∧
      MemFrame (InBuf D_res 4) mem1 mem2 ∧
      (∀ i, i < 4 → mem2.readByte (D_res.add i) = (r >>> (8 * i)).setWidth 8) ∧
      MemFrame (FastW env hp) mem2 mem3 ∧
      Is s0.cpu.pkru s0.cpu.rflags.df s'
        ⟨rd64 s0.proc.mm.mem (Addr.add env.stack.base hp), g', mem3, vec', cf', zf'⟩ ∧
      Keep [rax, rcx, rdx, rbx, r9, rsp, r15] g g' ∧
      g'.get rsp = Addr.add env.stack.base (hp + 8) ∧
      g'.get rbx = r.signExtend 64 ∧
      g'.get r9 = (r10 + 4092).toBitVec ∧
      g'.get r15 = g.get r15 - 18) := by
  dsimp only [cmpBody] at hc1 hk1
  rw [asmAt_append, asmAt_append, asmAt_append] at hc1
  obtain ⟨⟨⟨hpre, hsse⟩, hmask⟩, hdone_asm⟩ := hc1
  unfold clearCmp at hpre
  rw [asmAt_cons_ins, asmAt_cons_ins, asmAt_cons_ins, asmAt_cons_jcc] at hpre
  obtain ⟨c0, c1, c2, c3, -⟩ := hpre
  -- Step 0: clearCmp res -> mem1 (zeros at D_res)
  obtain ⟨mem0, vec0, cf0, zf0, is0, rfl⟩ := h0
  have hcode0 : ∀ {oo bs}, CodeBuf.SliceAt img oo (bs.map byteToU8) → BytesAt prof.feat s (Addr.add env.code.base oo) bs := by
    intro oo bs hs'; have hb := bytesAt_of_sliceAt_x64 hload hs'
    intro i hi; obtain ⟨hc', hk', hr'⟩ := hb i hi
    exact ⟨hc', by rw [is0.mem, is0.pkru]; exact hk', by rw [is0.mem]; exact hr'⟩
  have hwr0 : X86SpanPerm prof.feat s ⟨D_res, 4⟩ .write := fun i hi => by
    obtain ⟨hc', hk'⟩ := hwriteR i hi; exact ⟨hc', by rw [is0.mem, is0.pkru]; exact hk'⟩
  have hst0 := step_mov32mi is0 rbp res 0 ⟨D_res, 4⟩ 0 (hcode0 c0) hwr0 (show 0 + 4 ≤ 4 by decide) hbp
  rw [addr_add_add, Nat.add_assoc] at hst0
  refine ExecReach.trans (ExecReach.of_steps hst0) fun s1 is1 => ?_
  let mem1 := writeBytes s0.proc.mm.mem (D_res.add 0) (toBytesLE (0 : UInt32).toBitVec 4)
  have hfw1 := filled_write (val := fun _ => (0 : Byte)) (done := fun _ => False)
    hcanonR (MemFrame.refl henv.noalias) (fun _ _ h => nomatch h) (o := 0) (bs := toBytesLE (0 : UInt32).toBitVec 4)
    (by decide) (fun j hj => by rw [toBytesLE_getElem]; simp)
    (fun j hj => by
      have hj' : j < 4 := by rwa [zellicX86_toBytesLE_length] at hj
      have hm := mapped_of_spanPerm hwr0 (o := 0) (n := 4) (show 0 + 4 ≤ 4 by decide) j hj'
      rwa [is0.mem] at hm)
  have hfr1 : MemFrame (InBuf D_res 4) s0.proc.mm.mem mem1 := hfw1.1
  have hv1 : ∀ i, i < 4 → mem1.readByte (D_res.add i) = 0 :=
    fun i hi => hfw1.2 i hi (Or.inr ⟨Nat.zero_le _, by rw [zellicX86_toBytesLE_length]; exact hi⟩)
  -- Establish s1's invariants (all permissions & loaded image survive InBuf D_res 4 write!)
  have hload1 : CodeBuf.LoadedX64 prof.feat s1 env.code.base img := by
    intro oo ho; obtain ⟨hc', hk', hr'⟩ := hload oo ho
    refine ⟨hc', by rw [is1.mem, is1.pkru, hfr1.check]; exact hk',
      by rw [is1.mem, hfr1.read _ (by simpa [addr_add_zero] using hdisj_code oo 0 (by omega))]; exact hr'⟩
  have henv1 : EnvOk prof.feat env s1 := envOk_of_frame henv is1.pkru (by rw [is1.mem]; exact hfr1)
  have hret1 : rd64 s1.proc.mm.mem (Addr.add env.stack.base hp) = rd64 s0.proc.mm.mem (Addr.add env.stack.base hp) := by
    rw [is1.mem]; exact hfr1.rd64 fun i hi => by rw [addr_add_add]; exact hdisj_stk (hp + i) (by omega) (by omega)
  have hr10_1 : rd64 s1.proc.mm.mem (Addr.add env.stack.base (hp + 40)) = r10.toBitVec := by
    rw [is1.mem]; exact (hfr1.rd64 fun i hi => by rw [addr_add_add]; exact hdisj_stk (hp + 40 + i) (by omega) (by omega)).trans hr10
  have hreadA1 : X86SpanPerm prof.feat s1 ⟨A, n⟩ .read := fun i hi => by
    obtain ⟨hc', hk'⟩ := hreadA i hi; exact ⟨hc', by rw [is1.mem, is1.pkru, hfr1.check]; exact hk'⟩
  have hreadB1 : X86SpanPerm prof.feat s1 ⟨B, n⟩ .read := fun i hi => by
    obtain ⟨hc', hk'⟩ := hreadB i hi; exact ⟨hc', by rw [is1.mem, is1.pkru, hfr1.check]; exact hk'⟩
  have hwriteR1 : X86SpanPerm prof.feat s1 ⟨D_res, 4⟩ .write := fun i hi => by
    obtain ⟨hc', hk'⟩ := hwriteR i hi; exact ⟨hc', by rw [is1.mem, is1.pkru, hfr1.check]; exact hk'⟩
  have C1 : ImgCode prof s1 img env.code.base (fun mem _ => mem = s1.proc.mm.mem) := by
    intro t kt gt oo bs ht hs'
    obtain ⟨mem, vec, cf, zf, ist, rfl⟩ := ht
    have hb := bytesAt_of_sliceAt_x64 hload1 hs'
    intro i hi; obtain ⟨hc', hk', hr'⟩ := hb i hi
    exact ⟨hc', by rw [ist.mem, ist.pkru]; exact hk', by rw [ist.mem]; exact hr'⟩
  have perm1 : ∀ {t : State} {kt : Nat} {gt : Gprs},
      At s1 env.code.base (fun mem _ => mem = s1.proc.mm.mem) kt gt t →
      ∀ {sp : HostSpan} {acc : Access}, X86SpanPerm prof.feat s1 sp acc → X86SpanPerm prof.feat t sp acc := by
    intro t kt gt ht sp acc hp' i hi
    obtain ⟨mem, vec, cf, zf, ist, rfl⟩ := ht
    obtain ⟨hc', hk'⟩ := hp' i hi
    exact ⟨hc', by rw [ist.mem, ist.pkru]; exact hk'⟩
  -- Step 1..3: fast 8-byte pre-check: mov rax, [rdx]; xor rax, [rcx]; jne 71
  have h1 : At s1 env.code.base (fun mem _ => mem = s1.proc.mm.mem) (J + (k + (mov32mi rbp res 0).length)) g s1 :=
    ⟨s1.proc.mm.mem, vec0, cf0, zf0, ⟨is1.rip, is1.gpr, rfl, is1.vec, is1.cf, is1.zf, is1.tf, is1.ac, rfl, rfl, is1.shstk⟩, rfl⟩
  refine ExecReach.trans (ExecReach.of_steps (h1.reg fun mem _ cf zf is hM => by
    obtain rfl : mem = s1.proc.mm.mem := hM
    have st := K.mov64rm is rax rdx 0 _ ⟨A, n⟩ 0 (C1 h1 c1) (perm1 h1 hreadA1) (show 0 + 8 ≤ n by omega)
      (by rw [hdx]; exact addr_up (c := 0) (by decide +kernel) rfl) rfl
    rw [Nat.add_assoc] at st; exact st.mono fun _ h => ⟨cf, zf, h⟩)) fun s2 h2 => ?_
  have hk_j71 : k + (mov32mi rbp res 0).length + (mov64rm rax rdx 0).length + (xor64rm rax rcx 0).length + 6 < 2 ^ 30 := by
    rw [asmLen_append, asmLen_append, asmLen_append] at hk1
    simp only [clearCmp, asmLen, List.map, List.sum_cons, List.sum_nil, Asm.len] at hk1; omega
  have hL71_lt : L 71 < 2 ^ 30 := by
    have hsplit2 : (cmpBody n res).2 =
        [.lbl 70, .ins (mov64rm rax rdx 0), .ins (xor64rm rax rcx 0), .jcc .ne 71,
         .ins (alu64ri32 .add rdx 8), .ins (alu64ri32 .add rcx 8), .jmp 70] ++
        ([.lbl 71, .ins (bsf64rr rax rax), .ins (shift32imm .shr rax 3),
          .ins (alu64rr .add rdx rax), .ins (alu64rr .add rcx rax),
          .ins (movzx8rm rax rdx 0), .ins (movzx8rm rcx rcx 0), .ins (alu32rr .sub rax rcx)] ++
         storeCmp res) := rfl
    rw [hsplit2, asmLen_append] at hk2
    rw [hL71]; omega
  have t2 := at_jcc_step C1 h2 .ne 71
    (fun mem _ _ _ is hM => by
      obtain rfl : mem = s1.proc.mm.mem := hM
      have st := X64Adequacy.KX.xor64rm is rax rcx 0 _ ⟨B, n⟩ 0 (C1 h2 c2) (perm1 h2 hreadB1) (show 0 + 8 ≤ n by omega)
        (by rw [gprs_get_set_ne _ (by decide), hcx]; exact addr_up (c := 0) (by decide +kernel) rfl) rfl
      rw [gprs_get_set_self, Nat.add_assoc] at st; exact st)
    c3 hk_j71 hL71_lt hcan71 rfl
  refine ExecReach.trans (ExecReach.of_steps t2) fun s3 h3 => ?_
  by_cases hne0 : rd64 s1.proc.mm.mem (A.add 0) ^^^ rd64 s1.proc.mm.mem (B.add 0) = 0
  case neg =>
    simp only [ccVal, beq_eq_false_iff_ne.mpr hne0, Bool.not_false, ↓reduceIte] at h3
    have hsplit2 : (cmpBody n res).2 =
        [.lbl 70, .ins (mov64rm rax rdx 0), .ins (xor64rm rax rcx 0), .jcc .ne 71,
         .ins (alu64ri32 .add rdx 8), .ins (alu64ri32 .add rcx 8), .jmp 70] ++
        ([.lbl 71, .ins (bsf64rr rax rax), .ins (shift32imm .shr rax 3),
          .ins (alu64rr .add rdx rax), .ins (alu64rr .add rcx rax),
          .ins (movzx8rm rax rdx 0), .ins (movzx8rm rcx rcx 0), .ins (alu32rr .sub rax rcx)] ++
         storeCmp res) := rfl
    rw [hsplit2, asmAt_append] at hc2
    rw [hL71] at h3
    have hrun71 := cmp_cold71 hload1 hfit henv1 hp0 hp1 (by rw [hret1]; exact hret_ok) hr10_1
      hreadA1 hreadB1 hwriteR1 hcanonR hdisj_code hdisj_stk (o := 0) (by omega) (fun _ h => by omega)
      (gprs_get_set_self _ _ _) hne0
      (by rw [gprs_get_set_ne _ (by decide), gprs_get_set_ne _ (by decide), hdx])
      (by rw [gprs_get_set_ne _ (by decide), gprs_get_set_ne _ (by decide), hcx])
      (by rw [gprs_get_set_ne _ (by decide), gprs_get_set_ne _ (by decide), hbp])
      (by rw [gprs_get_set_ne _ (by decide), gprs_get_set_ne _ (by decide), hsp]) hc2.2 h3
    refine hrun71.mono fun s' ⟨r, g', m2, m3, vec', cf', zf', hd', hf2, hv2, hf3, is', kg', hsp', hbx', hr9', hr15'⟩ => ?_
    rw [is1.pkru, is1.df, hret1] at is'
    rw [is1.mem] at hd' hf2
    exact ⟨r, g', mem1, m2, m3, vec', cf', zf', hfr1, hv1, hd', hf2, hv2, hf3, is',
      (keep_set (keep_set (Keep.refl _ _) (by simp)) (by simp)).trans kg',
      hsp', hbx', hr9', by rw [hr15', gprs_get_set_ne _ (by decide), gprs_get_set_ne _ (by decide)]⟩
  simp only [ccVal, beq_iff_eq.mpr hne0, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h3
  have hpre_len : k + (mov32mi rbp res 0).length + (mov64rm rax rdx 0).length + (xor64rm rax rcx 0).length + 6 =
      k + asmLen [clearCmp res, .ins (mov64rm rax rdx 0), .ins (xor64rm rax rcx 0), .jcc .ne 71] := by
    simp only [clearCmp, asmLen, List.map, List.sum_cons, List.sum_nil, Asm.len]; omega
  rw [hpre_len] at h3
  let g3 := (g.set rax (rd64 s1.proc.mm.mem (A.add 0))).set rax (rd64 s1.proc.mm.mem (A.add 0) ^^^ rd64 s1.proc.mm.mem (B.add 0))
  have hdx3 : g3.get rdx = A.add 0 := by dsimp only [g3]; rw [gprs_get_set_ne _ (by decide), gprs_get_set_ne _ (by decide), hdx]
  have hcx3 : g3.get rcx = B.add 0 := by dsimp only [g3]; rw [gprs_get_set_ne _ (by decide), gprs_get_set_ne _ (by decide), hcx]
  have hbp3 : g3.get rbp + res.toBitVec.signExtend 64 = D_res.add 0 := by dsimp only [g3]; rw [gprs_get_set_ne _ (by decide), gprs_get_set_ne _ (by decide), hbp]
  have hsp3 : g3.get rsp = Addr.add env.stack.base hp := by dsimp only [g3]; rw [gprs_get_set_ne _ (by decide), gprs_get_set_ne _ (by decide), hsp]
  have k3_3 : Keep [rax, rcx, rdx] g g3 :=
    keep_set (keep_set (Keep.refl _ _) (by simp)) (by simp)
  have k3 : Keep [rax, rcx, rdx, rbx, r9, rsp, r15] g g3 :=
    k3_3.mono (by intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; rcases hr with rfl | rfl | rfl <;> simp)
  -- Step 4: SSE2 chunk loop over n ∈ {16, 32, 48, 64}
  let sseAsm : List Asm := ((pieces 16 (min n 64)).zipIdx.map fun (d, i) =>
    [.ins (movupsRm (xmm (i + 1)) rdx (Int32.ofNat d)),
     .ins (movupsRm 7 rcx (Int32.ofNat d)),
     .ins (pcmpeqb (xmm (i + 1)) 7)] ++
    (if i == 0 then [] else [.ins (pand 1 (xmm (i + 1)))])).flatten
  have hsse_run : ExecReach prof s3 (fun s4 => ∃ vec4 cf4 zf4,
      Is s1.cpu.pkru s1.cpu.rflags.df s4
        ⟨Addr.add env.code.base (J + (k + asmLen [clearCmp res, .ins (mov64rm rax rdx 0), .ins (xor64rm rax rcx 0), .jcc .ne 71] + asmLen sseAsm)),
         g3, s1.proc.mm.mem, vec4, cf4, zf4⟩ ∧
      ((∀ b, b < 16 → (getX vec4 1).getLsbD (8 * b + 7) = true) ↔
       (∀ j, j < n → s1.proc.mm.mem.readByte (A.add j) = s1.proc.mm.mem.readByte (B.add j)))) := by
    obtain ⟨mem3, vec3, cf3, zf3, is3, rfl⟩ := h3
    have hcases : n = 16 ∨ n = 32 ∨ n = 48 ∨ n = 64 := by omega
    rcases hcases with rfl | rfl | rfl | rfl
    · have hp : (pieces 16 (min 16 64)).zipIdx = [(0, 0)] := by decide
      simp only [sseAsm, hp, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil] at hsse ⊢
      have h0_run := sseChunk_run hload1 hreadA1 hreadB1 hdx3 hcx3 0 0 (by decide) (by decide) (by decide)
        s1.proc.mm.mem vec3 cf3 zf3 rfl is3 (by simpa [List.append_nil] using hsse)
      refine h0_run.mono fun s4 ⟨vec4, is4, hbits⟩ => ⟨vec4, cf3, zf3, ?_, ?_⟩
      · simpa [List.append_nil] using is4
      · constructor
        · intro hall j hj; have := hall j hj; rw [hbits j hj] at this; simpa using this
        · intro hall b hb; rw [hbits b hb]; simpa using hall b hb
    · have hp : (pieces 16 (min 32 64)).zipIdx = [(0, 0), (16, 1)] := by decide
      simp only [sseAsm, hp, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil] at hsse ⊢
      rw [asmAt_append] at hsse
      obtain ⟨ha0, ha1⟩ := hsse
      have h0_run := sseChunk_run hload1 hreadA1 hreadB1 hdx3 hcx3 0 0 (by decide) (by decide) (by decide)
        s1.proc.mm.mem vec3 cf3 zf3 rfl is3 (by simpa [List.append_nil] using ha0)
      refine ExecReach.trans h0_run fun s4a ⟨vec4a, is4a, hb0⟩ => ?_
      have h1_run := sseChunk_run hload1 hreadA1 hreadB1 hdx3 hcx3 1 16 (by decide) (by decide) (by decide)
        s1.proc.mm.mem vec4a cf3 zf3 rfl (by simpa [List.append_nil] using is4a) (by simpa using ha1)
      refine h1_run.mono fun s4 ⟨vec4, is4, hb1⟩ => ⟨vec4, cf3, zf3, ?_, ?_⟩
      · refine ⟨by rw [is4.rip]; exact congrArg (Addr.add env.code.base) (by rw [asmLen_append]; simp [asmLen, Asm.len]; omega),
          is4.gpr, is4.mem, is4.vec, is4.cf, is4.zf, is4.tf, is4.ac, is4.df, is4.pkru, is4.shstk⟩
      · constructor
        · intro hall j hj
          by_cases h16 : j < 16
          · have := hall j h16; rw [hb1 j h16, hb0 j h16] at this; simp at this; exact this.1
          · have := hall (j - 16) (by omega); rw [hb1 (j - 16) (by omega)] at this; simp at this
            simpa [show 16 + (j - 16) = j by omega] using this.2
        · intro hall b hb; rw [hb1 b hb, hb0 b hb]; simp [hall b (by omega), hall (16 + b) (by omega)]
    · have hp : (pieces 16 (min 48 64)).zipIdx = [(0, 0), (16, 1), (32, 2)] := by decide
      simp only [sseAsm, hp, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil] at hsse ⊢
      rw [asmAt_append] at hsse; obtain ⟨ha0, ha12⟩ := hsse
      rw [asmAt_append] at ha12; obtain ⟨ha1, ha2⟩ := ha12
      have h0_run := sseChunk_run hload1 hreadA1 hreadB1 hdx3 hcx3 0 0 (by decide) (by decide) (by decide)
        s1.proc.mm.mem vec3 cf3 zf3 rfl is3 (by simpa [List.append_nil] using ha0)
      refine ExecReach.trans h0_run fun s4a ⟨vec4a, is4a, hb0⟩ => ?_
      have h1_run := sseChunk_run hload1 hreadA1 hreadB1 hdx3 hcx3 1 16 (by decide) (by decide) (by decide)
        s1.proc.mm.mem vec4a cf3 zf3 rfl (by simpa [List.append_nil] using is4a) (by simpa using ha1)
      refine ExecReach.trans h1_run fun s4b ⟨vec4b, is4b, hb1⟩ => ?_
      have h2_run := sseChunk_run hload1 hreadA1 hreadB1 hdx3 hcx3 2 32 (by decide) (by decide) (by decide)
        s1.proc.mm.mem vec4b cf3 zf3 rfl (by simpa [Nat.add_assoc] using is4b) (by simpa [Nat.add_assoc] using ha2)
      refine h2_run.mono fun s4 ⟨vec4, is4, hb2⟩ => ⟨vec4, cf3, zf3, ?_, ?_⟩
      · refine ⟨by rw [is4.rip]; exact congrArg (Addr.add env.code.base) (by rw [asmLen_append, asmLen_append]; simp [asmLen, Asm.len]; omega),
          is4.gpr, is4.mem, is4.vec, is4.cf, is4.zf, is4.tf, is4.ac, is4.df, is4.pkru, is4.shstk⟩
      · constructor
        · intro hall j hj
          by_cases h16 : j < 16
          · have := hall j h16; rw [hb2 j h16, hb1 j h16, hb0 j h16] at this; simp at this; exact this.1.1
          · by_cases h32 : j < 32
            · have := hall (j - 16) (by omega); rw [hb2 (j - 16) (by omega), hb1 (j - 16) (by omega)] at this; simp at this
              simpa [show 16 + (j - 16) = j by omega] using this.1.2
            · have := hall (j - 32) (by omega); rw [hb2 (j - 32) (by omega)] at this; simp at this
              simpa [show 32 + (j - 32) = j by omega] using this.2
        · intro hall b hb; rw [hb2 b hb, hb1 b hb, hb0 b hb]
          simp [hall b (by omega), hall (16 + b) (by omega), hall (32 + b) (by omega)]
    · have hp : (pieces 16 (min 64 64)).zipIdx = [(0, 0), (16, 1), (32, 2), (48, 3)] := by decide
      simp only [sseAsm, hp, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil] at hsse ⊢
      rw [asmAt_append] at hsse; obtain ⟨ha0, ha123⟩ := hsse
      rw [asmAt_append] at ha123; obtain ⟨ha1, ha23⟩ := ha123
      rw [asmAt_append] at ha23; obtain ⟨ha2, ha3⟩ := ha23
      have h0_run := sseChunk_run hload1 hreadA1 hreadB1 hdx3 hcx3 0 0 (by decide) (by decide) (by decide)
        s1.proc.mm.mem vec3 cf3 zf3 rfl is3 (by simpa [List.append_nil] using ha0)
      refine ExecReach.trans h0_run fun s4a ⟨vec4a, is4a, hb0⟩ => ?_
      have h1_run := sseChunk_run hload1 hreadA1 hreadB1 hdx3 hcx3 1 16 (by decide) (by decide) (by decide)
        s1.proc.mm.mem vec4a cf3 zf3 rfl (by simpa [List.append_nil] using is4a) (by simpa using ha1)
      refine ExecReach.trans h1_run fun s4b ⟨vec4b, is4b, hb1⟩ => ?_
      have h2_run := sseChunk_run hload1 hreadA1 hreadB1 hdx3 hcx3 2 32 (by decide) (by decide) (by decide)
        s1.proc.mm.mem vec4b cf3 zf3 rfl (by simpa [Nat.add_assoc] using is4b) (by simpa [Nat.add_assoc] using ha2)
      refine ExecReach.trans h2_run fun s4c ⟨vec4c, is4c, hb2⟩ => ?_
      have h3_run := sseChunk_run hload1 hreadA1 hreadB1 hdx3 hcx3 3 48 (by decide) (by decide) (by decide)
        s1.proc.mm.mem vec4c cf3 zf3 rfl (by simpa [Nat.add_assoc] using is4c) (by simpa [Nat.add_assoc] using ha3)
      refine h3_run.mono fun s4 ⟨vec4, is4, hb3⟩ => ⟨vec4, cf3, zf3, ?_, ?_⟩
      · refine ⟨by rw [is4.rip]; exact congrArg (Addr.add env.code.base) (by rw [asmLen_append, asmLen_append, asmLen_append]; simp [asmLen, Asm.len]; omega),
          is4.gpr, is4.mem, is4.vec, is4.cf, is4.zf, is4.tf, is4.ac, is4.df, is4.pkru, is4.shstk⟩
      · constructor
        · intro hall j hj
          by_cases h16 : j < 16
          · have := hall j h16; rw [hb3 j h16, hb2 j h16, hb1 j h16, hb0 j h16] at this; simp at this; exact this.1.1.1
          · by_cases h32 : j < 32
            · have := hall (j - 16) (by omega); rw [hb3 (j - 16) (by omega), hb2 (j - 16) (by omega), hb1 (j - 16) (by omega)] at this; simp at this
              simpa [show 16 + (j - 16) = j by omega] using this.1.1.2
            · by_cases h48 : j < 48
              · have := hall (j - 32) (by omega); rw [hb3 (j - 32) (by omega), hb2 (j - 32) (by omega)] at this; simp at this
                simpa [show 32 + (j - 32) = j by omega] using this.1.2
              · have := hall (j - 48) (by omega); rw [hb3 (j - 48) (by omega)] at this; simp at this
                simpa [show 48 + (j - 48) = j by omega] using this.2
        · intro hall b hb; rw [hb3 b hb, hb2 b hb, hb1 b hb, hb0 b hb]
          simp [hall b (by omega), hall (16 + b) (by omega), hall (32 + b) (by omega), hall (48 + b) (by omega)]
  -- Step 5: pmovmskb 1; sub eax, 0xFFFF; jne 70
  refine ExecReach.trans hsse_run fun s4 ⟨vec4, cf4, zf4, is4, hiff⟩ => ?_
  change AsmAt img off L J
    (k + asmLen ([clearCmp res, .ins (mov64rm rax rdx 0), .ins (xor64rm rax rcx 0), .jcc .ne 71] ++ sseAsm))
    [.ins (pmovmskb 1), .ins (alu32ri32 .sub rax 0xFFFF), .jcc .ne 70] at hmask
  rw [asmLen_append, ← Nat.add_assoc] at hmask
  rw [asmAt_cons_ins, asmAt_cons_ins, asmAt_cons_jcc] at hmask
  obtain ⟨cm1, cm2, cm3, -⟩ := hmask
  have hpm4 : (pmovmskb 1).length = 4 := rfl
  rw [hpm4] at cm2 cm3
  have h4 : At s1 env.code.base (fun mem _ => mem = s1.proc.mm.mem) _ g3 s4 := ⟨s1.proc.mm.mem, vec4, cf4, zf4, is4, rfl⟩
  have st_pm := step_pmovmskb is4 1 (C1 h4 cm1)
  rw [Nat.add_assoc] at st_pm
  refine ExecReach.trans (ExecReach.of_steps st_pm) fun s5 is5 => ?_
  have hk_j70 : k + asmLen [clearCmp res, .ins (mov64rm rax rdx 0), .ins (xor64rm rax rcx 0), .jcc .ne 71] +
      asmLen sseAsm + 4 + (alu32ri32 .sub rax 0xFFFF).length + 6 < 2 ^ 30 := by
    change k + asmLen ([clearCmp res, .ins (mov64rm rax rdx 0), .ins (xor64rm rax rcx 0), .jcc .ne 71] ++
      sseAsm ++ [.ins (pmovmskb 1), .ins (alu32ri32 .sub rax 0xFFFF), .jcc .ne 70] ++ doneCmp (mov64rr rbx rax)) < 2 ^ 30 at hk1
    rw [asmLen_append, asmLen_append, asmLen_append] at hk1
    have hmlen : asmLen [.ins (pmovmskb 1), .ins (alu32ri32 .sub rax 0xFFFF), .jcc .ne 70] =
        4 + (alu32ri32 .sub rax 0xFFFF).length + 6 := by
      simp only [asmLen, List.map, List.sum_cons, List.sum_nil, Asm.len, hpm4]; omega
    rw [hmlen] at hk1; omega
  have h5' : At s1 env.code.base (fun mem _ => mem = s1.proc.mm.mem) _ (g3.set rax ((byteMask (getX vec4 1)).setWidth 64)) s5 :=
    ⟨s1.proc.mm.mem, vec4, cf4, zf4, is5, rfl⟩
  have t5 := at_jcc_step C1 h5' .ne 70
    (fun _ _ _ _ is _ => by
      have st := step_sub32ri is rax 0xFFFF (C1 h5' cm2)
      rw [gprs_get_set_self, show ((byteMask (getX vec4 1)).setWidth 64).setWidth 32 = byteMask (getX vec4 1) by simp,
          show (0xFFFF : Int32).toBitVec = 0xFFFF#32 by decide +kernel, Nat.add_assoc] at st
      exact st)
    cm3 hk_j70 (by rw [hL70]; omega) hcan70 rfl
  refine ExecReach.trans (ExecReach.of_steps t5) fun s6 h6 => ?_
  let g6 := (g3.set rax ((byteMask (getX vec4 1)).setWidth 64)).set rax ((byteMask (getX vec4 1) - 0xFFFF#32).setWidth 64)
  have k6_3 : Keep [rax, rcx, rdx] g g6 :=
    k3_3.trans (keep_set (keep_set (Keep.refl _ _) (by simp)) (by simp))
  have k6 : Keep [rax, rcx, rdx, rbx, r9, rsp, r15] g g6 :=
    k6_3.mono (by intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; rcases hr with rfl | rfl | rfl <;> simp)
  by_cases heq_all : byteMask (getX vec4 1) = 0xFFFF#32
  · -- Equal path: rax = 0, falls through to doneCmp (mov64rr rbx rax)!
    have hall : ∀ j, j < n → s1.proc.mm.mem.readByte (A.add j) = s1.proc.mm.mem.readByte (B.add j) :=
      hiff.mp ((byteMask_eq_ffff _).mp heq_all)
    simp only [ccVal, beq_iff_eq.mpr heq_all, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h6
    have hpos_done : k + asmLen [clearCmp res, .ins (mov64rm rax rdx 0), .ins (xor64rm rax rcx 0), .jcc .ne 71] +
        asmLen sseAsm + 4 + (alu32ri32 .sub rax 0xFFFF).length + 6 =
        k + asmLen ([clearCmp res, .ins (mov64rm rax rdx 0), .ins (xor64rm rax rcx 0), .jcc .ne 71] ++
          sseAsm ++ [.ins (pmovmskb 1), .ins (alu32ri32 .sub rax 0xFFFF), .jcc .ne 70]) := by
      rw [asmLen_append, asmLen_append]
      have hmlen : asmLen [.ins (pmovmskb 1), .ins (alu32ri32 .sub rax 0xFFFF), .jcc .ne 70] =
          4 + (alu32ri32 .sub rax 0xFFFF).length + 6 := by
        simp only [asmLen, List.map, List.sum_cons, List.sum_nil, Asm.len, hpm4]; omega
      rw [hmlen]; omega
    rw [hpos_done] at h6
    have hax6 : g6.get rax = 0 := by
      dsimp only [g6]; rw [gprs_get_set_self, heq_all, BitVec.sub_self]; rfl
    have hdone := doneCmp_run hload1 hfit (fun h => h) henv1 hp0 hp1 (by rw [hret1]; exact hret_ok) hr10_1
      (Or.inl ⟨rfl, hax6.symm⟩) hdone_asm
      (by dsimp only [g6]; rw [gprs_get_set_ne _ (by decide), gprs_get_set_ne _ (by decide), hsp3]) h6
    refine hdone.mono fun s' ⟨g', m3, vec', cf', zf', is', hfr3, kg', hsp', hbx', hr9', hr15'⟩ => ?_
    rw [is1.pkru, is1.df, hret1] at is'
    rw [is1.mem] at hall hfr3
    have kg'_ext : Keep [rax, rcx, rdx, rbx, r9, rsp, r15] g6 g' :=
      kg'.mono (by intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; rcases hr with rfl | rfl | rfl | rfl <;> simp)
    have hmem1 : s1.proc.mm.mem = mem1 := is1.mem
    refine ⟨0#32, g', mem1, mem1, m3, vec', cf', zf', hfr1, hv1, Or.inl ⟨hall, rfl⟩,
      MemFrame.refl (by rw [← hmem1]; exact henv1.noalias),
      fun i hi => by rw [hv1 i hi]; simp, hfr3, is', k6.trans kg'_ext, hsp', hbx', hr9',
      by rw [hr15', k6_3 r15 (by decide)]⟩
  · -- Mismatch path: jumps to .lbl 70 with ∃ j < n, A[j] ≠ B[j]!
    have hdiff_ex : ∃ j, j < n ∧ s1.proc.mm.mem.readByte (A.add j) ≠ s1.proc.mm.mem.readByte (B.add j) := by
      refine Classical.byContradiction fun h => heq_all ((byteMask_eq_ffff _).mpr (hiff.mpr fun j hj => ?_))
      exact Classical.byContradiction fun hne => h ⟨j, hj, hne⟩
    simp only [ccVal, beq_eq_false_iff_ne.mpr heq_all, Bool.not_false, ↓reduceIte, hL70] at h6
    have hrun70 := cmp_cold70 hload1 hfit henv1 hp0 hp1 (by rw [hret1]; exact hret_ok) hr10_1
      hreadA1 hreadB1 hwriteR1 hcanonR hdisj_code hdisj_stk (by omega) hdiff_ex hc2 hk2 hL70 hL71
      hcan70 hcan71 n 0 s6 g6 (by omega) (by decide) (fun _ h => by omega)
      (by dsimp only [g6]; rw [gprs_get_set_ne _ (by decide), gprs_get_set_ne _ (by decide), hdx3])
      (by dsimp only [g6]; rw [gprs_get_set_ne _ (by decide), gprs_get_set_ne _ (by decide), hcx3])
      (by dsimp only [g6]; rw [gprs_get_set_ne _ (by decide), gprs_get_set_ne _ (by decide), hbp3])
      (by dsimp only [g6]; rw [gprs_get_set_ne _ (by decide), gprs_get_set_ne _ (by decide), hsp3]) h6
    refine hrun70.mono fun s' ⟨r, g', m2, m3, vec', cf', zf', hd', hf2, hv2, hf3, is', kg', hsp', hbx', hr9', hr15'⟩ => ?_
    rw [is1.pkru, is1.df, hret1] at is'
    rw [is1.mem] at hd' hf2
    exact ⟨r, g', mem1, m2, m3, vec', cf', zf', hfr1, hv1, hd', hf2, hv2, hf3, is',
      k6.trans kg', hsp', hbx', hr9', by rw [hr15', k6_3 r15 (by decide)]⟩

end CmpBody

#trjitt_verify_axioms movePieces_run
#trjitt_verify_axioms moveBody_run
#trjitt_verify_axioms setBody_run
#trjitt_verify_axioms doneDst_run
#trjitt_verify_axioms doneCmp_run
#trjitt_verify_axioms cmpBody_run

end Trjitt.Backend.X64MemCall

