import Trjitt.Backend.X64MemCopy

/-!
# The compare of `sol_memcmp_`

`cmpDiff_run`: from the host addresses of two buffers of the same length, eight bytes or more,
`cmpDiff` leaves in `eax` the difference of the first pair of bytes that differ, or 0.
-/

namespace Trjitt.Backend.X64MemRoutine
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

open BitVec ZellicX86 ZellicX86.Decode Trjitt.Sbpf
open Trjitt.Tactics Trjitt.Tactics.ZellicX86Sim Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Encoder Trjitt.Emit.X64Step Trjitt.Emit.X64Stepper
open Trjitt.Emit.MemAndCallSim
open Trjitt.Backend Trjitt.Backend.BitVecBridges Trjitt.Backend.X64IsaLemmas
open Trjitt.Backend.X64CodeBuf Trjitt.Backend.X64EmitOps
open Trjitt.Backend.X64HostOracle (rd64)
open Trjitt.Backend.X64StoreFault Trjitt.Backend.X64CallKit Trjitt.Backend.X64MemFill

/-! ## `bsf r64, r64` -/

attribute [local trjitt_x86_decode_simp] ZellicX86.Decode.bit

theorem decode_bsf64rr (feat : Features) (fetch : Nat → Option Byte) (dst src : X64Reg)
    (hf : FetchMatches fetch (bsf64rr dst src)) :
    Decode.decode feat fetch = .ok ⟨.bit .bsf, 64, [.reg ⟨64, dst.val, false⟩, .reg ⟨64, src.val, false⟩], 4, none, false, none, false, 0⟩ := by
  have hb0 := hf 0 (by simp [bsf64rr]); have hb1 := hf 1 (by simp [bsf64rr])
  have hb2 := hf 2 (by simp [bsf64rr]); have hb3 := hf 3 (by simp [bsf64rr])
  simp only [bsf64rr, List.getElem_cons_zero, List.getElem_cons_succ] at hb0 hb1 hb2 hb3
  have hp := prefixes_rex_opc fetch _ _ hb0 hb1 (rexByte_bounds _ _ _ _) (by decide)
  trjitt_x86_decode

theorem bsf_step {prof : Profile} {pk : BitVec 32} {df : Bool} {s : State} {e : Addr} {k : Nat} {g : Gprs}
    {mem : ZellicX86.Memory} {vec : VecRegs} {cf zf : Bool}
    (h : Is pk df s ⟨Addr.add e k, g, mem, vec, cf, zf⟩) (dst src : X64Reg) (hx : g.get src ≠ 0)
    (hc : BytesAt prof.feat s (Addr.add e k) (bsf64rr dst src)) :
    ExecSteps prof 1 s (fun s' => ∃ cf' zf', Is pk df s'
      ⟨Addr.add e (k + 4), g.set dst (BitVec.ofNat 64 (lowestSetBit (g.get src))), mem, vec, cf', zf'⟩) := by
  kit_open h
  rw [← hrip] at hc
  refine ExecSteps.one_of_bytesAt htf hc (fun f => decode_bsf64rr prof.feat f dst src) ?_
  dsimp only [exec, execBits, Sem.bsf, bitScan]
  trjitt_x86_req
  simp only [Prog.choice]
  trjitt_x86_req
  have hx' : ¬ (s.cpu.gpr.get src).setWidth 64 = 0 := by rwa [BitVec.setWidth_eq]
  simp only [hx', ↓reduceIte]
  trjitt_x86_req
  refine ⟨_, rfl, _, _, ⟨rip_step hrip rfl, ?_, rfl, rfl, rfl, rfl, htf, hac, rfl, rfl, hss⟩⟩
  simp [setWidth_64_self]

/-! ## The first byte that differs -/

theorem lowest_spec {w : Nat} {x : BitVec w} (h : x ≠ 0) :
    lowestSetBit x < w ∧ x.getLsbD (lowestSetBit x) = true ∧ ∀ j, j < lowestSetBit x → x.getLsbD j = false := by
  unfold lowestSetBit
  cases hf : (List.range w).find? (fun i => x.getLsbD i) with
  | none =>
    exfalso; apply h
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have := List.find?_eq_none.mp hf i (List.mem_range.mpr hi)
    simpa using this
  | some i =>
    rw [List.find?_range_eq_some] at hf
    obtain ⟨h1, h2, h3⟩ := hf
    exact ⟨List.mem_range.mp h2, h1, fun j hj => by simpa using h3 j hj⟩

theorem word_byte (mem : ZellicX86.Memory) (a : Addr) {k : Nat} (hk : k < 8) :
    (rd64 mem a >>> (8 * k)).setWidth 8 = mem.readByte (a.add k) := by
  have h : k < (toBytesLE (ofBytesLE 64 (readBytes mem a 8)) 8).length := by rw [zellicX86_toBytesLE_length]; exact hk
  have := toBytesLE_readBytes (w := 64) (n := 8) (by decide) mem a k h
  rwa [toBytesLE_getElem] at this

theorem byte_eq_iff {x y : BitVec 64} {k : Nat} :
    (x >>> (8 * k)).setWidth 8 = (y >>> (8 * k)).setWidth 8 ↔ ∀ i, i < 8 → (x ^^^ y).getLsbD (8 * k + i) = false := by
  constructor
  · intro h i hi
    have := congrArg (·.getLsbD i) h
    simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, hi, decide_true, Bool.true_and] at this
    rw [BitVec.getLsbD_xor, this, Bool.xor_self]
  · intro h
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have := h i hi
    rw [BitVec.getLsbD_xor] at this
    simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, hi, decide_true, Bool.true_and]
    simpa using this

/-- What a compare of `n` bytes gives. -/
def Diff (a b : Nat → Byte) (n : Nat) (r : BitVec 32) : Prop :=
  ((∀ i, i < n → a i = b i) ∧ r = 0) ∨
    ∃ i, i < n ∧ (∀ j, j < i → a j = b j) ∧ a i ≠ b i ∧ r = (a i).setWidth 32 - (b i).setWidth 32

section
variable {prof : Profile} {s0 s : State} {e A B : Addr} {M : ZellicX86.Memory → VecRegs → Prop} {n : Nat} {g : Gprs}

/-- What the compare needs of its operands: readable, and the run leaves memory as it is. -/
structure CmpOk (prof : Profile) (s0 : State) (e : Addr) (M : ZellicX86.Memory → VecRegs → Prop) (A B : Addr) (n : Nat) : Prop where
  code  : Code prof s0 e M
  mem   : ∀ {mem vec}, M mem vec → mem = s0.proc.mm.mem
  readA : X86SpanPerm prof.feat s0 ⟨A, n⟩ .read
  readB : X86SpanPerm prof.feat s0 ⟨B, n⟩ .read

theorem CmpOk.perm (z : CmpOk prof s0 e M A B n) {k : Nat} (h : At s0 e M k g s) {sp : HostSpan} {acc : Access}
    (hp : X86SpanPerm prof.feat s0 sp acc) : X86SpanPerm prof.feat s sp acc := by
  obtain ⟨mem, vec, cf, zf, is, hM⟩ := h
  intro i hi
  obtain ⟨hcan, hchk⟩ := hp i hi
  exact ⟨hcan, by rw [is.mem, is.pkru, z.mem hM]; exact hchk⟩

/-- `mov rax, [rdx + d]; xor rax, [rbx + d]; jcc`, at the eight bytes from `o` on. -/
theorem CmpOk.word (z : CmpOk prof s0 e M A B n) {k : Nat} (h : At s0 e M k g s) (d : Int32) (o : Nat) (cc : X64Cond) (kt : Nat)
    (hin : o + 8 ≤ n) (ea : g.rdx + d.toBitVec.signExtend 64 = A.add o) (eb : g.rbx + d.toBitVec.signExtend 64 = B.add o)
    (c1 : Ins k (mov64rm rax rdx d)) (c2 : Ins (k + (mov64rm rax rdx d).length) (xor64rm rax rbx d))
    (cj : Ins (k + (mov64rm rax rdx d).length + (xor64rm rax rbx d).length)
      (jccRel32 cc (toward (k + (mov64rm rax rdx d).length + (xor64rm rax rbx d).length + 6) kt)))
    (hd : BitVec.ofNat 64 (k + (mov64rm rax rdx d).length + (xor64rm rax rbx d).length + 6) +
      (toward (k + (mov64rm rax rdx d).length + (xor64rm rax rbx d).length + 6) kt).toBitVec.signExtend 64 = BitVec.ofNat 64 kt)
    (ct : Tgt kt) (hcc : ccTracked cc = true) :
    ExecReach prof s (At s0 e M (if ccVal cc false (rd64 s0.proc.mm.mem (A.add o) ^^^ rd64 s0.proc.mm.mem (B.add o) == 0) then kt
        else k + (mov64rm rax rdx d).length + (xor64rm rax rbx d).length + 6)
      { g with rax := rd64 s0.proc.mm.mem (A.add o) ^^^ rd64 s0.proc.mm.mem (B.add o) }) := by
  have pa := z.perm h z.readA
  refine ExecReach.trans (ExecReach.of_steps (h.reg (g' := { g with rax := rd64 s0.proc.mm.mem (A.add o) }) fun mem vec cf zf is hM =>
    (K.mov64rm is rax rdx d _ ⟨A, n⟩ o (z.code h c1) pa hin ea rfl).mono fun _ h' => ⟨cf, zf, by rw [z.mem hM] at h' ⊢; exact h'⟩))
    fun s1 h1 => ?_
  have pb := z.perm h1 z.readB
  refine ExecReach.of_steps (h1.br z.code cc kt (fun mem vec cf zf is hM => ?_) cj hd ct hcc)
  refine (X64Adequacy.KX.xor64rm is rax rbx d _ ⟨B, n⟩ o (z.code h1 c2) pb hin eb rfl).mono fun _ h' => ?_
  rw [z.mem hM] at h' ⊢; exact h'

theorem CmpOk.byte (z : CmpOk prof s0 e M A B n) {k : Nat} (h : At s0 e M k g s) (d r : X64Reg) {X : Addr} (o : Nat)
    (hin : o + 1 ≤ n) (hp : X86SpanPerm prof.feat s0 ⟨X, n⟩ .read) (ea : g.get r = X.add o) (c : Ins k (movzx8rm d r 0)) :
    ExecSteps prof 1 s (At s0 e M (k + (movzx8rm d r 0).length) (g.set d ((s0.proc.mm.mem.readByte (X.add o)).setWidth 64))) := by
  have p := z.perm h hp
  refine h.reg fun mem vec cf zf is hM => (KY.movzx8rm is d r 0 ⟨X, n⟩ o (z.code h c) p hin
    (by rw [ea]; exact addr_up (c := 0) (by decide +kernel) rfl)).mono fun _ h' => ⟨cf, zf, ?_⟩
  have e1 : ofBytesLE 8 (readBytes mem (X.add o) 1) = mem.readByte (X.add o) := by simp [readBytes, byteAddrs, ofBytesLE, addr_add_zero]
  rw [show (Addr.add (HostSpan.base ⟨X, n⟩) o) = X.add o from rfl, e1, z.mem hM] at h'
  rw [z.mem hM]; exact h'

/-- `cmp r, imm; ja kt` with the number `m` in `r`. -/
theorem At.ja (C : Code prof s0 e M) {k : Nat} (h : At s0 e M k g s) (r : X64Reg) (i : Int32) (m c kt : Nat)
    (hr : g.get r = BitVec.ofNat 64 m) (hm : m < 2 ^ 64) (hi : (i.toBitVec.signExtend 64).toNat = c)
    (cc : Ins k (alu64ri32 .cmp r i))
    (cj : Ins (k + (alu64ri32 .cmp r i).length) (jccRel32 .a (toward (k + (alu64ri32 .cmp r i).length + 6) kt)))
    (hd : BitVec.ofNat 64 (k + (alu64ri32 .cmp r i).length + 6) +
      (toward (k + (alu64ri32 .cmp r i).length + 6) kt).toBitVec.signExtend 64 = BitVec.ofNat 64 kt) (ct : Tgt kt) :
    ExecSteps prof 2 s (At s0 e M (if c < m then kt else k + (alu64ri32 .cmp r i).length + 6) g) := by
  have := At.cmpri C h r i .a kt cc cj hd ct rfl
  rw [hr, below i hi hm, same i hi hm, ccA] at this
  simpa only [decide_eq_true_eq] using this

/-- What the compare ends in: at `cmpStore`, with the result in `eax`. -/
def Compared (s0 : State) (e : Addr) (M : ZellicX86.Memory → VecRegs → Prop) (A B : Addr) (n : Nat) (g : Gprs) (s : State) : Prop :=
  ∃ g', At s0 e M 882 g' s ∧ Keep [rax, rcx, rdx, rbx] g g' ∧
    Diff (fun i => s0.proc.mm.mem.readByte (A.add i)) (fun i => s0.proc.mm.mem.readByte (B.add i)) n (g'.rax.setWidth 32)

theorem sub_bytes (x y : BitVec 8) : (x.setWidth 64 - y.setWidth 64).setWidth 32 = x.setWidth 32 - y.setWidth 32 := by
  apply BitVec.eq_of_toNat_eq
  have hx := x.isLt
  have hy := y.isLt
  simp only [BitVec.toNat_setWidth, BitVec.toNat_sub]
  omega

/-- From a word that differs to the bytes that differ. -/
theorem diff_found (z : CmpOk prof s0 e M A B n) (o : Nat) (hin : o + 8 ≤ n)
    (heq : ∀ j, j < o → s0.proc.mm.mem.readByte (A.add j) = s0.proc.mm.mem.readByte (B.add j))
    (h0 : At s0 e M 859 g s) (hx : g.rax = rd64 s0.proc.mm.mem (A.add o) ^^^ rd64 s0.proc.mm.mem (B.add o)) (hne : g.rax ≠ 0)
    (hd : g.rdx = A.add o) (hb : g.rbx = B.add o) : ExecReach prof s (Compared s0 e M A B n g) := by
  obtain ⟨l1, l2, l3⟩ := lowest_spec hne
  let q := lowestSetBit g.rax / 8
  have hq : q < 8 := by show _ / 8 < 8; omega
  mrun (h0.reg fun _ _ _ _ is _ => bsf_step is rcx rax hne (z.code h0 (by mc))) at 863 => s1 h1
  mrun (h1.shift z.code .shr rcx 3 (by mc)) at 867 => s2 h2
  have e3 : evalX64Shift .shr (BitVec.ofNat 64 (lowestSetBit g.rax)) ((3 : UInt8).toNat % 64) = BitVec.ofNat 64 q := by
    show BitVec.ofNat 64 (lowestSetBit g.rax) >>> 3 = _
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    show _ % _ / 2 ^ 3 = (_ / 8) % _
    omega
  mrun (h2.addrr z.code rdx rcx (by mc)) at 870 => s3 h3
  mrun (h3.addrr z.code rbx rcx (by mc)) at 873 => s4 h4
  have fa : g.rdx + evalX64Shift .shr (BitVec.ofNat 64 (lowestSetBit g.rax)) ((3 : UInt8).toNat % 64) = A.add (o + q) := by
    rw [e3, hd]; exact addr_plus rfl
  have fb : g.rbx + evalX64Shift .shr (BitVec.ofNat 64 (lowestSetBit g.rax)) ((3 : UInt8).toNat % 64) = B.add (o + q) := by
    rw [e3, hb]; exact addr_plus rfl
  mrun (z.byte h4 rax rdx (o + q) (by omega) z.readA fa (by mc)) at 876 => s5 h5
  mrun (z.byte h5 rcx rbx (o + q) (by omega) z.readB fb (by mc)) at 879 => s6 h6
  mrun (h6.subrr z.code rax rcx (by mc)) at 882 => s7 h7
  refine ExecReach.refl ⟨_, h7, keep4 rfl, .inr ⟨o + q, by omega, fun j hj => ?_, fun heq' => ?_, ?_⟩⟩
  · by_cases hj' : j < o
    · exact heq j hj'
    · have h8 : j - o < 8 := by omega
      have := (byte_eq_iff (x := rd64 s0.proc.mm.mem (A.add o)) (y := rd64 s0.proc.mm.mem (B.add o)) (k := j - o)).mpr fun i hi => by
        rw [← hx]; exact l3 _ (by have : q = lowestSetBit g.rax / 8 := rfl; omega)
      rw [word_byte _ _ h8, word_byte _ _ h8, addr_add_add, addr_add_add, show o + (j - o) = j by omega] at this
      exact this
  · have heq'' : s0.proc.mm.mem.readByte ((A.add o).add q) = s0.proc.mm.mem.readByte ((B.add o).add q) := by
      rw [addr_add_add, addr_add_add]; exact heq'
    rw [← word_byte _ _ hq, ← word_byte _ _ hq] at heq''
    have := byte_eq_iff.mp heq'' (lowestSetBit g.rax % 8) (by omega)
    rw [← hx, show 8 * q + lowestSetBit g.rax % 8 = lowestSetBit g.rax by show 8 * (_ / 8) + _ = _; omega, l2] at this
    cases this
  · exact sub_bytes _ _

/-- The loop over words, all bytes before `i` equal. -/
theorem cmp_loop (z : CmpOk prof s0 e M A B n) (hn : n < 2750) :
    ∀ m i s g, i + m = n → 8 ≤ m → (∀ j, j < i → s0.proc.mm.mem.readByte (A.add j) = s0.proc.mm.mem.readByte (B.add j)) →
      At s0 e M 797 g s → g.rdx = A.add i → g.rbx = B.add i → g.rcx = BitVec.ofNat 64 m →
      ExecReach prof s (Compared s0 e M A B n g) := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
  intro i s g hi hm heq h0 hd hb hc
  have up : ∀ {o : Nat}, o + 8 ≤ n → rd64 s0.proc.mm.mem (A.add o) ^^^ rd64 s0.proc.mm.mem (B.add o) = 0 → ∀ j, o ≤ j → j < o + 8 →
      s0.proc.mm.mem.readByte (A.add j) = s0.proc.mm.mem.readByte (B.add j) := by
    intro o _ hz j h1 h2
    have := (byte_eq_iff (x := rd64 s0.proc.mm.mem (A.add o)) (y := rd64 s0.proc.mm.mem (B.add o)) (k := j - o)).mpr fun i hi => by
      rw [hz]; simp
    rwa [word_byte _ _ (by omega), word_byte _ _ (by omega), addr_add_add, addr_add_add, show o + (j - o) = j by omega] at this
  have t1 := z.word h0 0 i .ne 859 (by omega) (by rw [hd]; exact addr_up (c := 0) (by decide +kernel) rfl)
    (by rw [hb]; exact addr_up (c := 0) (by decide +kernel) rfl) (by mc) (by mc) (by mc) (by mc) (by mc) rfl
  refine ExecReach.trans t1 fun s1 h1 => ?_
  by_cases hz : rd64 s0.proc.mm.mem (A.add i) ^^^ rd64 s0.proc.mm.mem (B.add i) = 0
  case neg =>
    rw [beq_eq_false_iff_ne.mpr hz] at h1
    replace h1 := h1.cast (k' := 859) (by decide +kernel) rfl
    refine (diff_found z i (by omega) heq h1 rfl hz hd hb).mono ?_
    rintro s' ⟨g', h', k', r'⟩
    exact ⟨g', h', (keep4 rfl).trans k', r'⟩
  have hz' := hz
  rw [beq_iff_eq.mpr hz] at h1
  replace h1 := h1.cast (k' := 809) (by decide +kernel) rfl
  have heq2 : ∀ j, j < i + 8 → s0.proc.mm.mem.readByte (A.add j) = s0.proc.mm.mem.readByte (B.add j) := fun j hj => by
    by_cases h : j < i
    · exact heq j h
    · exact up (by omega) hz j (by omega) hj
  mrun (h1.addri z.code rdx 8 (by mc)) at 813 => s2 h2
  mrun (h2.addri z.code rbx 8 (by mc)) at 817 => s3 h3
  mrun (h3.subri z.code rcx 8 (by mc)) at 821 => s4 h4
  have ed : g.rdx + (8 : Int32).toBitVec.signExtend 64 = A.add (i + 8) := by rw [hd]; exact addr_up (c := 8) (by decide +kernel) rfl
  have eb : g.rbx + (8 : Int32).toBitVec.signExtend 64 = B.add (i + 8) := by rw [hb]; exact addr_up (c := 8) (by decide +kernel) rfl
  have ec : g.rcx - (8 : Int32).toBitVec.signExtend 64 = BitVec.ofNat 64 (m - 8) := by
    rw [hc]; exact ofNat_minus (c := 8) (by decide +kernel) (by omega)
  have t2 := h4.ja z.code rcx 8 (m - 8) 8 797 ec (by omega) (by decide +kernel) (by mc) (by mc) (by mc) (by mc)
  by_cases hm' : 8 < m - 8
  · rw [ite_eq_left hm'] at t2
    mrun t2 at 797 => s5 h5
    refine (ih (m - 8) (by omega) (i + 8) s5 _ (by omega) (by omega) heq2 h5 ed eb ec).mono ?_
    rintro s' ⟨g', h', k', r'⟩
    exact ⟨g', h', (keep4 rfl).trans k', r'⟩
  rw [ite_eq_right hm'] at t2
  mrun t2 at 831 => s5 h5
  mrun (h5.addrr z.code rdx rcx (by mc)) at 834 => s6 h6
  mrun (h6.addrr z.code rbx rcx (by mc)) at 837 => s7 h7
  have fd : g.rdx + (8 : Int32).toBitVec.signExtend 64 + (g.rcx - (8 : Int32).toBitVec.signExtend 64) = A.add n := by
    rw [ed, ec]; exact addr_plus (by omega)
  have fb : g.rbx + (8 : Int32).toBitVec.signExtend 64 + (g.rcx - (8 : Int32).toBitVec.signExtend 64) = B.add n := by
    rw [eb, ec]; exact addr_plus (by omega)
  have t3 := z.word h7 (-8) (n - 8) .e 882 (by omega) (by kit_norm_goal; rw [fd]; exact addr_down (c := 8) (by decide +kernel) (by omega))
    (by kit_norm_goal; rw [fb]; exact addr_down (c := 8) (by decide +kernel) (by omega)) (by mc) (by mc) (by mc) (by mc) (by mc) rfl
  refine ExecReach.trans t3 fun s8 h8 => ?_
  by_cases hl : rd64 s0.proc.mm.mem (A.add (n - 8)) ^^^ rd64 s0.proc.mm.mem (B.add (n - 8)) = 0
  · rw [beq_iff_eq.mpr hl] at h8
    replace h8 := h8.cast (k' := 882) (by decide +kernel) rfl
    refine ExecReach.refl ⟨_, h8, keep4 rfl, .inl ⟨fun j hj => ?_, ?_⟩⟩
    · by_cases h : j < i + 8
      · exact heq2 j h
      · exact up (by omega) hl j (by omega) (by omega)
    · show BitVec.setWidth 32 (rd64 _ _ ^^^ rd64 _ _) = 0
      rw [hl]; rfl
  · rw [beq_eq_false_iff_ne.mpr hl] at h8
    replace h8 := h8.cast (k' := 851) (by decide +kernel) rfl
    mrun (h8.subri z.code rdx 8 (by mc)) at 855 => s9 h9
    mrun (h9.subri z.code rbx 8 (by mc)) at 859 => s10 h10
    have back : ∀ {X : Addr}, X.add n - (8 : Int32).toBitVec.signExtend 64 = X.add (n - 8) := fun {X} => by
      rw [show (8 : Int32).toBitVec.signExtend 64 = BitVec.ofNat 64 8 by decide +kernel, ← addr_plus (X := X) (show n - 8 + 8 = n by omega),
        BitVec.add_sub_cancel]
    refine (diff_found z (n - 8) (by omega) (fun j hj => heq2 j (by omega)) h10 rfl hl (by kit_norm_goal; rw [fd]; exact back)
      (by kit_norm_goal; rw [fb]; exact back)).mono ?_
    rintro s' ⟨g', h', k', r'⟩
    exact ⟨g', h', (keep4 rfl).trans k', r'⟩

/-- **The compare.** -/
private theorem cmpScalar_run (z : CmpOk prof s0 e M A B n) (h8 : 8 ≤ n) (hn : n < 2750) (h0 : At s0 e M 794 g s)
    (hd : g.rdx = A.add 0) (hb : g.rbx = B.add 0) (hc : g.r8 = BitVec.ofNat 64 n) :
    ExecReach prof s (Compared s0 e M A B n g) := by
  mrun (h0.movrr z.code rcx r8 (by mc)) at 797 => s1 h1
  refine (cmp_loop z hn n 0 s1 _ (by omega) h8 (fun j hj => by omega) h1 hd hb hc).mono ?_
  rintro s' ⟨g', h', k', r'⟩
  exact ⟨g', h', (keep4 rfl).trans k', r'⟩

/-- **The dynamic compare.** All four independent word probes are in bounds
    only on the exact-length arm. A restart sees the original operands. -/
theorem cmpDiff_run (z : CmpOk prof s0 e M A B n) (h8 : 8 ≤ n) (hn : n < 2750) (h0 : At s0 e M 730 g s)
    (hd : g.rdx = A.add 0) (hb : g.rbx = B.add 0) (hc : g.r8 = BitVec.ofNat 64 n) :
    ExecReach prof s (Compared s0 e M A B n g) := by
  have t := h0.cmpri z.code r8 32 .ne 794 (by mc) (by mc) (by mc) (by mc) rfl
  rw [show g.get r8 = BitVec.ofNat 64 n from hc, same (c := 32) 32 (by decide +kernel) (by omega)] at t
  by_cases hk : n = 32
  case neg =>
    simp only [ccVal, hk, decide_false, Bool.not_false, ↓reduceIte] at t
    mrun t at 794 => s0' h0'
    exact cmpScalar_run z h8 hn h0' hd hb hc
  simp only [ccVal, hk, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at t
  mrun t at 740 => s1 h1
  have restart : ∀ {s' : State} {v : BitVec 64}, At s0 e M 794 { g with rax := v } s' →
      ExecReach prof s' (Compared s0 e M A B n g) := by
    intro s' v h
    refine (cmpScalar_run z h8 hn h hd hb hc).mono ?_
    rintro t' ⟨g', h', k', r'⟩
    exact ⟨g', h', (keep4 rfl).trans k', r'⟩
  have t1 := z.word h1 0 0 .ne 859 (by omega)
    (by kit_norm_goal; rw [hd]; exact addr_up (c := 0) (by decide +kernel) rfl)
    (by kit_norm_goal; rw [hb]; exact addr_up (c := 0) (by decide +kernel) rfl)
    (by mc) (by mc) (by mc) (by mc) (by mc) rfl
  refine ExecReach.trans t1 fun s2 h2 => ?_
  by_cases hz1 : rd64 s0.proc.mm.mem (A.add 0) ^^^ rd64 s0.proc.mm.mem (B.add 0) = 0
  case neg =>
    rw [beq_eq_false_iff_ne.mpr hz1] at h2
    refine (diff_found z 0 (by omega) (fun _ h => by omega) (h2.cast (k' := 859) (by decide +kernel) rfl)
      rfl hz1 hd hb).mono ?_
    rintro t' ⟨g', h', k', r'⟩
    exact ⟨g', h', (keep4 rfl).trans k', r'⟩
  rw [beq_iff_eq.mpr hz1] at h2
  replace h2 := h2.cast (k' := 752) (by decide +kernel) rfl
  have t2 := z.word h2 8 8 .ne 794 (by omega)
    (by kit_norm_goal; rw [hd]; exact addr_up (c := 8) (by decide +kernel) rfl)
    (by kit_norm_goal; rw [hb]; exact addr_up (c := 8) (by decide +kernel) rfl)
    (by mc) (by mc) (by mc) (by mc) (by mc) rfl
  refine ExecReach.trans t2 fun s3 h3 => ?_
  by_cases hz2 : rd64 s0.proc.mm.mem (A.add 8) ^^^ rd64 s0.proc.mm.mem (B.add 8) = 0
  case neg =>
    rw [beq_eq_false_iff_ne.mpr hz2] at h3
    exact restart (h3.cast (by decide +kernel) rfl)
  rw [beq_iff_eq.mpr hz2] at h3
  replace h3 := h3.cast (k' := 766) (by decide +kernel) rfl
  have t3 := z.word h3 16 16 .ne 794 (by omega)
    (by kit_norm_goal; rw [hd]; exact addr_up (c := 16) (by decide +kernel) rfl)
    (by kit_norm_goal; rw [hb]; exact addr_up (c := 16) (by decide +kernel) rfl)
    (by mc) (by mc) (by mc) (by mc) (by mc) rfl
  refine ExecReach.trans t3 fun s4 h4 => ?_
  by_cases hz3 : rd64 s0.proc.mm.mem (A.add 16) ^^^ rd64 s0.proc.mm.mem (B.add 16) = 0
  case neg =>
    rw [beq_eq_false_iff_ne.mpr hz3] at h4
    exact restart (h4.cast (by decide +kernel) rfl)
  rw [beq_iff_eq.mpr hz3] at h4
  replace h4 := h4.cast (k' := 780) (by decide +kernel) rfl
  have t4 := z.word h4 24 24 .e 882 (by omega)
    (by kit_norm_goal; rw [hd]; exact addr_up (c := 24) (by decide +kernel) rfl)
    (by kit_norm_goal; rw [hb]; exact addr_up (c := 24) (by decide +kernel) rfl)
    (by mc) (by mc) (by mc) (by mc) (by mc) rfl
  refine ExecReach.trans t4 fun s5 h5 => ?_
  by_cases hz4 : rd64 s0.proc.mm.mem (A.add 24) ^^^ rd64 s0.proc.mm.mem (B.add 24) = 0
  case neg =>
    rw [beq_eq_false_iff_ne.mpr hz4] at h5
    exact restart (h5.cast (by decide +kernel) rfl)
  rw [beq_iff_eq.mpr hz4] at h5
  replace h5 := h5.cast (k' := 882) (by decide +kernel) rfl
  refine ExecReach.refl ⟨_, h5, keep4 rfl, .inl ⟨?_, ?_⟩⟩
  · intro j hj
    have one : ∀ o, rd64 s0.proc.mm.mem (A.add o) ^^^ rd64 s0.proc.mm.mem (B.add o) = 0 →
        o ≤ j → j < o + 8 → s0.proc.mm.mem.readByte (A.add j) = s0.proc.mm.mem.readByte (B.add j) := by
      intro o hz ho hlt
      have hx := (byte_eq_iff (x := rd64 s0.proc.mm.mem (A.add o))
        (y := rd64 s0.proc.mm.mem (B.add o)) (k := j - o)).mpr fun i hi => by rw [hz]; simp
      rwa [word_byte _ _ (by omega), word_byte _ _ (by omega), addr_add_add, addr_add_add,
        show o + (j - o) = j by omega] at hx
    by_cases h : j < 8
    · exact one _ hz1 (by omega) h
    by_cases h : j < 16
    · exact one _ hz2 (by omega) h
    by_cases h : j < 24
    · exact one _ hz3 (by omega) h
    exact one _ hz4 (by omega) (by omega)
  · show BitVec.setWidth 32 (rd64 _ _ ^^^ rd64 _ _) = 0
    rw [hz4]; rfl

end

#trjitt_verify_axioms cmpDiff_run
#trjitt_verify_axioms bsf_step
#trjitt_verify_axioms lowest_spec
#trjitt_verify_axioms byte_eq_iff

end Trjitt.Backend.X64MemRoutine
