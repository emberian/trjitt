import Trjitt.Backend.X64MemCopy
import Trjitt.Backend.X64WinProbe

/-!
# The lookup of a slice

`find_run`: from a guest address in `va` and a length in `r8`, the routine either has the host
pointer of the slice in `out`, or it is at `lMiss` with nothing lost. The window tables of the
entry frame answer first, then the resolver of further input regions.
-/

namespace Trjitt.Backend.X64MemRoutine

open BitVec ZellicX86 ZellicX86.Decode Trjitt.Sbpf Trjitt.Ir
open Trjitt.Tactics Trjitt.Tactics.ZellicX86Sim Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Encoder Trjitt.Emit.X64Step Trjitt.Emit.X64Stepper
open Trjitt.Emit.MemAndCallSim
open Trjitt.Backend Trjitt.Backend.BitVecBridges Trjitt.Backend.X64IsaLemmas
open Trjitt.Backend.X64CodeBuf Trjitt.Backend.X64EmitOps Trjitt.Backend.X64Emit
open Trjitt.Backend.X64HostOracle
open Trjitt.Backend.X64StoreFault Trjitt.Backend.X64CallKit
open Trjitt.Backend.X64OpSimMem (WinPtr)
open Trjitt.Backend.X64OpSimWinGuard (table_hit entryWord entryLen_le)
open Trjitt.Backend.X64Adequacy (tblWords)

/-! ## What the routine keeps while it looks -/

/-- Memory and vector registers while the routine looks: only the native stack below the return
    address and the remembered index were written, the hash is on the stack, and `xmm1`, `xmm2`
    hold what `rcx` and `rbx` did. -/
def Looking (env : HostEnv) (s0 : State) (hp : Nat) (x c b : BitVec 64) (mem : ZellicX86.Memory) (vec : VecRegs) : Prop :=
  MemFrame (FastW env hp) s0.proc.mm.mem mem ∧ rd64 mem (Addr.add env.stack.base (hp - 8)) = x ∧
    (vec.zmm (xmmOf 1)).setWidth 64 = c ∧ (vec.zmm (xmmOf 2)).setWidth 64 = b

/-- The routine and the two resolvers it calls, in the image at `J`. -/
structure Placed (prof : Profile) (ver : Version) (env : HostEnv) (img : ByteArray) (J : Nat) (res : Bool → Nat) (s0 : State) : Prop where
  fits   : img.size ≤ env.code.len
  reach  : env.code.len < 2 ^ 31
  loaded : CodeBuf.LoadedX64 prof.feat s0 env.code.base img
  code   : ∀ {o bs}, Ins o bs → CodeBuf.SliceAt img (J + o) (bs.map byteToU8)
  inside : ∀ w, res w < img.size
  after  : J + 1225 < img.size
  answers : ∀ w, ResolvesAt prof ver env img (res w) w
  /-- The five calls of a resolver. -/
  calls  : ∀ {o w}, (o, w) ∈ [(1055, true), (1088, false), (1121, false), (1154, false), (1187, true)] →
    CodeBuf.SliceAt img (J + o) ((callRel32 (rel32Disp (J + o + 5) (res w))).map byteToU8)

section
variable {prof : Profile} {ver : Version} {cfg : AgaveConfig} {env : HostEnv} {HL : HostLayout} {m : GuestMem}
  {s0 s : State} {hp top J n : Nat} {img : ByteArray} {res : Bool → Nat} {x c b : BitVec 64} {k : Nat} {g : Gprs}

theorem placed_code (P : Placed prof ver env img J res s0) (hE : ProbeEntry ver cfg prof.feat env HL m s0 hp top) :
    Code prof s0 (Addr.add env.code.base J) (Looking env s0 hp x c b) := by
  intro s k g o bs h hi
  have htop := hE.topIn
  have hb := hE.below
  obtain ⟨mem, vec, cf, zf, is, fr, -⟩ := h
  have := bytesAt_of_sliceAt_x64 (loaded_of_frame (hi := hp) hE.env_ok (by omega) P.fits is.pkru (by rw [is.mem]; exact fr) P.loaded) (P.code hi)
  rwa [← addr_add_add] at this

/-- The stack above the return address is as it was. -/
theorem Looking.above (hE : ProbeEntry ver cfg prof.feat env HL m s0 hp top) {mem : ZellicX86.Memory} {vec : VecRegs}
    (h : Looking env s0 hp x c b mem vec) {q : Nat} (h1 : hp ≤ q) (h2 : q + 8 ≤ env.stack.len) :
    rd64 mem (Addr.add env.stack.base q) = rd64 s0.proc.mm.mem (Addr.add env.stack.base q) :=
  h.1.rd64 (fastW_above hE.env_ok h1 h2)

theorem at_perm (h : At s0 (Addr.add env.code.base J) (Looking env s0 hp x c b) k g s) {sp : HostSpan} {acc : Access}
    (hp : X86SpanPerm prof.feat s0 sp acc) : X86SpanPerm prof.feat s sp acc := by
  obtain ⟨mem, vec, cf, zf, is, fr, -⟩ := h
  intro i hi
  obtain ⟨hcan, hchk⟩ := hp i hi
  exact ⟨hcan, by rw [is.mem, is.pkru, fr.check]; exact hchk⟩

/-- `mov d, [r + disp]` of a stack word at or above the return address. -/
theorem At.loadStk (P : Placed prof ver env img J res s0) (hE : ProbeEntry ver cfg prof.feat env HL m s0 hp top)
    (h : At s0 (Addr.add env.code.base J) (Looking env s0 hp x c b) k g s) (d r : X64Reg) (disp : Int32) (q : Nat) (v : BitVec 64)
    (h1 : hp ≤ q) (h2 : q + 8 ≤ env.stack.len) (ea : g.get r + disp.toBitVec.signExtend 64 = Addr.add env.stack.base q)
    (hv : rd64 s0.proc.mm.mem (Addr.add env.stack.base q) = v) (ci : Ins k (mov64rm d r disp)) :
    ExecSteps prof 1 s (At s0 (Addr.add env.code.base J) (Looking env s0 hp x c b) (k + (mov64rm d r disp).length) (g.set d v)) := by
  have p := at_perm h hE.env_ok.stack_read
  refine h.reg fun mem vec cf zf is hM => ?_
  refine (K.mov64rm is d r disp _ env.stack q (placed_code P hE h ci) p h2 ea rfl).mono fun _ h' => ⟨cf, zf, ?_⟩
  rw [hM.above hE h1 h2, hv] at h'
  exact h'

/-- `cmp r, [r' + disp]; ja kt` against a stack word. -/
theorem At.cmpStk (P : Placed prof ver env img J res s0) (hE : ProbeEntry ver cfg prof.feat env HL m s0 hp top)
    (h : At s0 (Addr.add env.code.base J) (Looking env s0 hp x c b) k g s) (r r' : X64Reg) (disp : Int32) (q kt : Nat) (v : BitVec 64)
    (h1 : hp ≤ q) (h2 : q + 8 ≤ env.stack.len) (ea : g.get r' + disp.toBitVec.signExtend 64 = Addr.add env.stack.base q)
    (hv : rd64 s0.proc.mm.mem (Addr.add env.stack.base q) = v) (ci : Ins k (cmp64rm r r' disp))
    (cj : Ins (k + (cmp64rm r r' disp).length) (jccRel32 .a (toward (k + (cmp64rm r r' disp).length + 6) kt)))
    (hd : BitVec.ofNat 64 (k + (cmp64rm r r' disp).length + 6) +
      (toward (k + (cmp64rm r r' disp).length + 6) kt).toBitVec.signExtend 64 = BitVec.ofNat 64 kt) (ct : Tgt kt) :
    ExecSteps prof 2 s (At s0 (Addr.add env.code.base J) (Looking env s0 hp x c b)
      (if v.toNat < (g.get r).toNat then kt else k + (cmp64rm r r' disp).length + 6) g) := by
  have p := at_perm h hE.env_ok.stack_read
  have t := h.br (placed_code P hE) .a kt (x := decide ((g.get r).toNat < v.toNat)) (y := g.get r == v)
    (fun mem vec cf zf is hM => by
      have t := K.cmp64rm is r r' disp _ env.stack q (placed_code P hE h ci) p h2 ea rfl
      rwa [hM.above hE h1 h2, hv] at t) cj hd ct rfl
  have e : (g.get r == v) = decide ((g.get r).toNat = v.toNat) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
    exact ⟨fun h => by rw [h], fun h => BitVec.eq_of_toNat_eq h⟩
  rw [e, ccA] at t
  simpa only [decide_eq_true_eq] using t

/-! ## By the window table -/

/-- The instructions of `look va out d ext back` from `k` on, `ext` at `x` and `back` at `kb`. -/
structure LookAt (k kx kb : Nat) (va out : X64Reg) (d : Int32) : Prop where
  i1 : Ins k (mov32rr rax va)
  i2 : Ins (k + 2) (alu64rr .add rax r8)
  i3 : Ins (k + 5) (mov64rr out va)
  i4 : Ins (k + 8) (shift64imm .shr out 32)
  i5 : Ins (k + 12) (alu64ri32 .cmp out 4)
  j5 : Ins (k + 16) (jccRel32 .a (toward (k + 22) kx))
  d5 : BitVec.ofNat 64 (k + 22) + (toward (k + 22) kx).toBitVec.signExtend 64 = BitVec.ofNat 64 kx
  i6 : Ins (k + 22) (shift64imm .shl out 4)
  i7 : Ins (k + 26) (alu64rr .add out rcx)
  i8 : Ins (k + 29) (cmp64rm rax out (d + 8))
  j8 : Ins (k + 29 + (cmp64rm rax out (d + 8)).length) (jccRel32 .a (toward (k + 29 + (cmp64rm rax out (d + 8)).length + 6) kx))
  d8 : BitVec.ofNat 64 (k + 29 + (cmp64rm rax out (d + 8)).length + 6) +
    (toward (k + 29 + (cmp64rm rax out (d + 8)).length + 6) kx).toBitVec.signExtend 64 = BitVec.ofNat 64 kx
  i9 : Ins (k + 29 + (cmp64rm rax out (d + 8)).length + 6) (mov64rm out out d)
  i10 : Ins (k + 29 + (cmp64rm rax out (d + 8)).length + 6 + (mov64rm out out d).length) (alu64rr .add out va)
  l1 : (mov32rr rax va).length = 2
  l5 : (alu64ri32 .cmp out 4).length = 4
  back : k + 29 + (cmp64rm rax out (d + 8)).length + 6 + (mov64rm out out d).length + 3 = kb
  ext : Tgt kx

/-- `va` and `out` are apart from each other and from what the routine uses. -/
structure Regs (va out : X64Reg) : Prop where
  va_ax : rax ≠ va
  va_cx : rcx ≠ va
  va_out : out ≠ va
  out_ax : rax ≠ out
  out_ax' : out ≠ rax
  out_cx : out ≠ rcx
  out_8 : out ≠ r8
  out_sp : out ≠ rsp
  va_sp : va ≠ rsp

theorem keep_set {rs : List X64Reg} {g g' : Gprs} {r : X64Reg} {v : BitVec 64} (h : Keep rs g g') (hr : r ∈ rs) : Keep rs g (g'.set r v) := by
  intro q hq
  rw [gprs_get_set_ne _ (fun e => hq (by rw [← e]; exact hr))]
  exact h q hq

theorem look_run {va out : X64Reg} {d : Int32} {kx kb : Nat} {wr : Bool} {v : UInt64} (R : Regs va out)
    (P : Placed prof ver env img J res s0) (hE : ProbeEntry ver cfg prof.feat env HL m s0 hp top)
    (hd : d = if wr then 136 else 56) (L : LookAt k kx kb va out d) (hn : 0 < n) (hn' : n < 2750)
    (h0 : At s0 (Addr.add env.code.base J) (Looking env s0 hp x c b) k g s)
    (hva : g.get va = v.toBitVec) (h8 : g.get r8 = BitVec.ofNat 64 n) (hT : g.get rcx = Addr.add env.stack.base top) :
    ExecReach prof s (fun s' => ∃ g', Keep [rax, out] g g' ∧
      ((At s0 (Addr.add env.code.base J) (Looking env s0 hp x c b) kb g' s' ∧ WinPtr HL m v.toNat n wr (g'.get out)) ∨
        At s0 (Addr.add env.code.base J) (Looking env s0 hp x c b) kx g' s')) := by
  have C : Code prof s0 (Addr.add env.code.base J) (Looking env s0 hp x c b) := placed_code P hE
  have hbel := hE.below
  have htop := hE.topIn
  have hv64 : v.toNat < 2 ^ 64 := v.toNat_lt
  have k0 : Keep [rax, out] g g := Keep.refl _ _
  have ma : rax ∈ [rax, out] := by simp
  have mo : out ∈ [rax, out] := by simp
  -- the end of the slice, 32 bits of its address plus the length
  refine ExecReach.trans (ExecReach.of_steps (h0.mov32 C rax va L.i1)) fun s1 h1 => ?_
  rw [L.l1, hva] at h1
  refine ExecReach.trans (ExecReach.of_steps (h1.addrr C rax r8 L.i2)) fun s2 h2 => ?_
  have e2 : (g.set rax ((v.toBitVec.setWidth 32).setWidth 64)).get rax + (g.set rax ((v.toBitVec.setWidth 32).setWidth 64)).get r8 =
      BitVec.ofNat 64 (v.toNat % 2 ^ 32 + n) := by
    rw [gprs_get_set_self, gprs_get_set_ne _ (by decide), h8]
    apply BitVec.eq_of_toNat_eq
    have : v.toBitVec.toNat = v.toNat := rfl
    simp only [BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ofNat, this]
    omega
  rw [e2] at h2
  have k2 := keep_set (keep_set k0 ma (v := (v.toBitVec.setWidth 32).setWidth 64)) ma (v := BitVec.ofNat 64 (v.toNat % 2 ^ 32 + n))
  have a2 := gprs_get_set_self (g.set rax ((v.toBitVec.setWidth 32).setWidth 64)) rax (BitVec.ofNat 64 (v.toNat % 2 ^ 32 + n))
  generalize (g.set rax ((v.toBitVec.setWidth 32).setWidth 64)).set rax (BitVec.ofNat 64 (v.toNat % 2 ^ 32 + n)) = g2 at h2 k2 a2
  have kv : ∀ {q : Gprs}, Keep [rax, out] g q → q.get va = v.toBitVec := fun hk =>
    (hk va (by simp [Ne.symm R.va_ax, Ne.symm R.va_out])).trans hva
  have kT : ∀ {q : Gprs}, Keep [rax, out] g q → q.get rcx = Addr.add env.stack.base top := fun hk =>
    (hk rcx (by simp only [List.mem_cons, List.not_mem_nil, or_false, _root_.not_or]; exact ⟨by decide, Ne.symm R.out_cx⟩)).trans hT
  -- the tag
  refine ExecReach.trans (ExecReach.of_steps (h2.movrr C out va L.i3)) fun s3 h3 => ?_
  rw [kv k2] at h3
  refine ExecReach.trans (ExecReach.of_steps (h3.shift C .shr out 32 L.i4)) fun s4 h4 => ?_
  have e4 : evalX64Shift .shr ((g2.set out v.toBitVec).get out) ((32 : UInt8).toNat % 64) = BitVec.ofNat 64 (v.toNat / 2 ^ 32) := by
    rw [gprs_get_set_self, evalShr32]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]
    show v.toNat / _ = _
    omega
  rw [e4] at h4
  have k4 := keep_set (keep_set k2 mo (v := v.toBitVec)) mo (v := BitVec.ofNat 64 (v.toNat / 2 ^ 32))
  have a4 : ((g2.set out v.toBitVec).set out (BitVec.ofNat 64 (v.toNat / 2 ^ 32))).get rax = BitVec.ofNat 64 (v.toNat % 2 ^ 32 + n) := by
    rw [gprs_get_set_ne _ R.out_ax', gprs_get_set_ne _ R.out_ax', a2]
  have o4 := gprs_get_set_self (g2.set out v.toBitVec) out (BitVec.ofNat 64 (v.toNat / 2 ^ 32))
  generalize (g2.set out v.toBitVec).set out (BitVec.ofNat 64 (v.toNat / 2 ^ 32)) = g4 at h4 k4 a4 o4
  have t5 := h4.cmpri C out 4 .a kx L.i5 (by rw [L.l5]; exact L.j5) (by rw [L.l5]; exact L.d5) L.ext rfl
  rw [o4, below (c := 4) 4 (by decide +kernel) (by omega), same (c := 4) 4 (by decide +kernel) (by omega), ccA, L.l5] at t5
  refine ExecReach.trans (ExecReach.of_steps t5) fun s5 h5 => ?_
  by_cases hbig : 4 < v.toNat / 2 ^ 32
  · simp only [hbig, decide_true, ↓reduceIte] at h5
    exact ExecReach.refl ⟨_, k4, .inr h5⟩
  simp only [hbig, decide_false, Bool.false_eq_true, ↓reduceIte] at h5
  have ht5 : v.toNat / 2 ^ 32 < 5 := by omega
  -- the entry
  refine ExecReach.trans (ExecReach.of_steps (h5.shift C .shl out 4 L.i6)) fun s6 h6 => ?_
  have e6 : evalX64Shift .shl (g4.get out) ((4 : UInt8).toNat % 64) = BitVec.ofNat 64 (16 * (v.toNat / 2 ^ 32)) := by
    rw [o4]
    show BitVec.ofNat 64 (v.toNat / 2 ^ 32) <<< 4 = _
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  rw [e6] at h6
  refine ExecReach.trans (ExecReach.of_steps (h6.addrr C out rcx L.i7)) fun s7 h7 => ?_
  have k6 := keep_set k4 mo (v := BitVec.ofNat 64 (16 * (v.toNat / 2 ^ 32)))
  have e7 : (g4.set out (BitVec.ofNat 64 (16 * (v.toNat / 2 ^ 32)))).get out + (g4.set out (BitVec.ofNat 64 (16 * (v.toNat / 2 ^ 32)))).get rcx =
      Addr.add env.stack.base (top + 16 * (v.toNat / 2 ^ 32)) := by
    rw [gprs_get_set_self, kT k6, BitVec.add_comm]; exact addr_plus rfl
  rw [e7] at h7
  have k7 := keep_set k6 mo (v := Addr.add env.stack.base (top + 16 * (v.toNat / 2 ^ 32)))
  have a7 : ((g4.set out (BitVec.ofNat 64 (16 * (v.toNat / 2 ^ 32)))).set out (Addr.add env.stack.base (top + 16 * (v.toNat / 2 ^ 32)))).get rax =
      BitVec.ofNat 64 (v.toNat % 2 ^ 32 + n) := by
    rw [gprs_get_set_ne _ R.out_ax', gprs_get_set_ne _ R.out_ax', a4]
  have o7 := gprs_get_set_self (g4.set out (BitVec.ofNat 64 (16 * (v.toNat / 2 ^ 32)))) out (Addr.add env.stack.base (top + 16 * (v.toNat / 2 ^ 32)))
  generalize (g4.set out (BitVec.ofNat 64 (16 * (v.toNat / 2 ^ 32)))).set out (Addr.add env.stack.base (top + 16 * (v.toNat / 2 ^ 32))) = g7 at h7 k7 a7 o7
  have hword : ∀ i, i < 2 → rd64 s0.proc.mm.mem (Addr.add env.stack.base (top + 16 * (v.toNat / 2 ^ 32) + ((if wr then 136 else 56) + 8 * i))) =
      tblWords ver cfg (fun k => env.field64 s0.proc.mm.mem (8 * k)) (entryWord wr (v.toNat / 2 ^ 32) i) := by
    intro i hi
    rw [← hE.tables _ (by unfold entryWord; split <;> omega)]
    unfold entryWord
    congr 2
    split <;> omega
  have hle136 : (if wr = true then 136 else 56) ≤ 136 := by split <;> omega
  have hd1 : (d + 8).toBitVec.signExtend 64 = BitVec.ofNat 64 ((if wr then 136 else 56) + 8 * 1) := by
    rw [hd]; cases wr <;> decide +kernel
  have hd0 : d.toBitVec.signExtend 64 = BitVec.ofNat 64 ((if wr then 136 else 56) + 8 * 0) := by
    rw [hd]; cases wr <;> decide +kernel
  have t8 := h7.cmpStk P hE rax out (d + 8) (top + 16 * (v.toNat / 2 ^ 32) + ((if wr then 136 else 56) + 8 * 1)) kx _
    (by omega) (by omega) (by rw [o7]; exact addr_up hd1 rfl) (hword 1 (by decide)) L.i8 L.j8 L.d8 L.ext
  refine ExecReach.trans (ExecReach.of_steps t8) fun s8 h8 => ?_
  rw [a7, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h8
  have hE1 : (tblWords ver cfg (fun k => env.field64 s0.proc.mm.mem (8 * k)) (entryWord wr (v.toNat / 2 ^ 32) 1)).toNat ≤ 2 ^ 32 := entryLen_le ht5
  by_cases hov : (tblWords ver cfg (fun k => env.field64 s0.proc.mm.mem (8 * k)) (entryWord wr (v.toNat / 2 ^ 32) 1)).toNat < v.toNat % 2 ^ 32 + n
  · rw [ite_eq_left hov] at h8
    exact ExecReach.refl ⟨_, k7, .inr h8⟩
  rw [ite_eq_right hov] at h8
  -- the hit
  refine ExecReach.trans (ExecReach.of_steps (h8.loadStk P hE out out d (top + 16 * (v.toNat / 2 ^ 32) + ((if wr then 136 else 56) + 8 * 0)) _
    (by omega) (by omega) (by rw [o7]; exact addr_up hd0 rfl) (hword 0 (by decide)) L.i9)) fun s9 h9 => ?_
  have k9 := keep_set k7 mo (v := tblWords ver cfg (fun k => env.field64 s0.proc.mm.mem (8 * k)) (entryWord wr (v.toNat / 2 ^ 32) 0))
  refine ExecReach.of_steps ((h9.addrr C out va L.i10).mono fun s10 h10 => ?_)
  rw [gprs_get_set_self, kv k9, L.back] at h10
  refine ⟨_, keep_set k9 mo, .inl ⟨h10, ?_⟩⟩
  rw [gprs_get_set_self]
  have hW := table_hit (st := { (default : PackedIrState) with vm := { (default : VmState) with mem := m } })
    (cfg := cfg) hE.mapped (tag := v.toNat / 2 ^ 32) (lo := v.toNat % 2 ^ 32) (span := n) (wr := wr) ht5 hn (by omega)
  rw [← X64OpSimWinGuard.split_va] at hW
  have e : BitVec.ofNat 64 v.toNat = v.toBitVec :=
    BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hv64)
  rw [e, BitVec.add_comm] at hW
  exact hW

/-! ## By the resolver -/

/-- The instructions of `viaExt va out tid x back` from `kx` on. -/
structure ExtAt (kx kb : Nat) (va out : X64Reg) : Prop where
  i1 : Ins kx (mov64rr rax va)
  i2 : Ins (kx + 3) (mov64rr rcx r8)
  i4 : Ins (kx + 11) (test64rr rax rax)
  j4 : Ins (kx + 14) (jccRel32 .e (toward (kx + 20) 1214))
  d4 : BitVec.ofNat 64 (kx + 20) + (toward (kx + 20) 1214).toBitVec.signExtend 64 = BitVec.ofNat 64 1214
  i5 : Ins (kx + 20) (mov64rr out rax)
  i6 : Ins (kx + 23) (mov64rm rcx rsp 64)
  j7 : Ins (kx + 28) (jmpRel32 (toward (kx + 33) kb))
  d7 : BitVec.ofNat 64 (kx + 33) + (toward (kx + 33) kb).toBitVec.signExtend 64 = BitVec.ofNat 64 kb
  back : Tgt kb

theorem ext_run {va out : X64Reg} {kx kb : Nat} {wr : Bool} {v : UInt64} (R : Regs va out)
    (P : Placed prof ver env img J res s0) (hE : ProbeEntry ver cfg prof.feat env HL m s0 hp top)
    (hc : (kx + 6, wr) ∈ [(1055, true), (1088, false), (1121, false), (1154, false), (1187, true)])
    (L : ExtAt kx kb va out) (hn : 0 < n) (hn' : n < 2750)
    (h0 : At s0 (Addr.add env.code.base J) (Looking env s0 hp x c b) kx g s)
    (hva : g.get va = v.toBitVec) (h8 : g.get r8 = BitVec.ofNat 64 n) (hsp : g.get rsp = Addr.add env.stack.base (hp - 8)) :
    ExecReach prof s (fun s' => ∃ g', Keep [rax, rcx, out] g g' ∧
      ((At s0 (Addr.add env.code.base J) (Looking env s0 hp x c b) kb g' s' ∧ WinPtr HL m v.toNat n wr (g'.get out) ∧
          g'.get rcx = Addr.add env.stack.base top) ∨
        At s0 (Addr.add env.code.base J) (Looking env s0 hp x c b) 1214 g' s')) := by
  have C : Code prof s0 (Addr.add env.code.base J) (Looking env s0 hp x c b) := placed_code P hE
  have hbel := hE.below
  have htop := hE.topIn
  have hroom := hE.room
  have henv := hE.env_ok
  have ma : rax ∈ [rax, rcx, out] := by simp
  have mc' : rcx ∈ [rax, rcx, out] := by simp
  have mo : out ∈ [rax, rcx, out] := by simp
  refine ExecReach.trans (ExecReach.of_steps (h0.movrr C rax va L.i1)) fun s1 h1 => ?_
  refine ExecReach.trans (ExecReach.of_steps (h1.movrr C rcx r8 L.i2)) fun s2 h2 => ?_
  rw [hva, gprs_get_set_ne _ (by decide), h8] at h2
  have k2 := keep_set (keep_set (Keep.refl [rax, rcx, out] g) ma (v := v.toBitVec)) mc' (v := BitVec.ofNat 64 n)
  have a2 : ((g.set rax v.toBitVec).set rcx (BitVec.ofNat 64 n)).get rax = v.toBitVec := by
    rw [gprs_get_set_ne _ (by decide), gprs_get_set_self]
  have c2 := gprs_get_set_self (g.set rax v.toBitVec) rcx (BitVec.ofNat 64 n)
  have p2 : ((g.set rax v.toBitVec).set rcx (BitVec.ofNat 64 n)).get rsp = Addr.add env.stack.base (hp - 8) := by
    rw [gprs_get_set_ne _ (by decide), gprs_get_set_ne _ (by decide), hsp]
  generalize (g.set rax v.toBitVec).set rcx (BitVec.ofNat 64 n) = g2 at h2 k2 a2 c2 p2
  -- the call
  have hcode := P.calls hc
  have hw := at_perm h2 henv.stack_write
  have hcanT : Addr.canonical prof.feat.la57 (Addr.add env.code.base (res wr)) = true :=
    HostSpan.canonicalLa48_implies_x86_canonical henv.code_canon prof.feat.la57 (Nat.lt_of_lt_of_le (P.inside wr) P.fits)
  have hret : Addr.canonical prof.feat.la57 (Addr.add env.code.base (J + (kx + 11))) = true := by
    have := canon_of_code C h2 (o := kx + 11) (by unfold Tgt; rw [show insAt (memItems 0 0) (kx + 11) = _ from L.i4]; decide)
    rwa [addr_add_add] at this
  obtain ⟨mem2, vec2, cf2, zf2, is2, fr2, hx2, hc2, hb2⟩ := h2
  have hin : J + (kx + 6) + 5 ≤ img.size := hcode.1
  have hload2 : CodeBuf.LoadedX64 prof.feat s2 env.code.base img :=
    loaded_of_frame (hi := hp) henv (by omega) P.fits is2.pkru (by rw [is2.mem]; exact fr2) P.loaded
  have bcall := bytesAt_of_sliceAt_x64 hload2 hcode
  have is2' : Is s0.cpu.pkru s0.cpu.rflags.df s2 ⟨Addr.add env.code.base (J + (kx + 6)), g2, mem2, vec2, cf2, zf2⟩ := by
    have := is2; rw [addr_add_add] at this; exact this
  have stc := K.callRel32 is2' _ (J + (kx + 6) + 5) (res wr) env.stack (hp - 16) bcall hw (by omega)
    (by rw [p2]; congr 1; omega)
    (rel32_target_exact _ _ _ (by have := P.fits; have := P.reach; omega) (by have := P.fits; have := P.reach; have := P.inside wr; omega)) hcanT rfl
  refine ExecReach.trans (ExecReach.of_steps stc) fun s3 is3 => ?_
  have below : ∀ q, q + 8 ≤ hp → ∀ i, i < 8 → FastW env hp (Addr.add (Addr.add env.stack.base q) i) :=
    fun q hq i hi => Or.inl (stackBelow_push henv (by omega) (by omega) i hi)
  have fr3 : MemFrame (FastW env hp) s0.proc.mm.mem s3.proc.mm.mem := by
    rw [is3.mem]; exact fr2.wr64 _ _ (below _ (by omega))
  have mapS : ∀ q, q + 8 ≤ env.stack.len → ∀ j, j < 8 → (mem2.map (pageOf (Addr.add (Addr.add env.stack.base q) j))).isSome = true := by
    intro q hq
    have := mapped_of_spanPerm hw hq
    rwa [is2.mem] at this
  have r3 : rd64 s3.proc.mm.mem (Addr.add env.stack.base (hp - 16)) = Addr.add env.code.base (J + (kx + 11)) := by
    rw [is3.mem]
    have hcan := henv.stack_canon
    have := span_add_toNat henv.stack_canon (i := hp - 16) (by omega)
    unfold HostSpan.canonicalLa48 la48UserLimit at hcan
    exact rd64_wr64_same fr2.noalias (by rw [this]; omega) (mapS _ (by omega))
  have x3 : rd64 s3.proc.mm.mem (Addr.add env.stack.base (hp - 8)) = x := by
    rw [is3.mem]
    exact (rd64_wr64_other fr2.noalias (sep_span henv.stack_canon (by omega) (by omega) (by omega))).trans hx2
  have up3 : ∀ q, hp ≤ q → q + 8 ≤ env.stack.len → rd64 s3.proc.mm.mem (Addr.add env.stack.base q) = rd64 s0.proc.mm.mem (Addr.add env.stack.base q) :=
    fun q h1 h2 => fr3.rd64 (fastW_above henv h1 h2)
  have hE3 : FastEntry prof.feat env s3 (hp - 16) n true :=
    { tf := is3.tf, ac := is3.ac, df := is3.df.trans hE.df, shstk := is3.shstk
      rsp := by rw [is3.gpr]; exact (gprs_get_set_self g2 rsp (Addr.add env.stack.base (hp - 16)) : _)
      room := by omega, top := by omega
      ctx := by
        rw [show hp - 16 + (if true = true then 32 else 24) = hp + 16 by simp; omega, up3 _ (by omega) (by omega)]
        exact hE.ctx
      rcx := by rw [is3.gpr]; exact (gprs_get_set_ne _ (by decide) _).trans c2
      wpos := hn, wlt := by omega
      ret := by rw [r3]; exact hret
      env := envOk_of_frame henv is3.pkru fr3 }
  refine ExecReach.trans (P.answers wr HL m s3 (hp - 16) n v hE3 is3.rip (by rw [is3.gpr]; exact (gprs_get_set_ne _ (by decide) _).trans a2)
    (loaded_of_frame (hi := hp) henv (by omega) P.fits is3.pkru fr3 P.loaded) (mapped_of_frame hE.mapped henv (by omega) is3.pkru fr3)) ?_
  rintro s4 ⟨p, ⟨g4, mem4, cf4, zf4, is4, a4, sp4, k4, fr4⟩, hwin⟩
  -- back
  rw [r3, is3.pkru, is3.df, is3.vec, ← addr_add_add] at is4
  rw [is3.gpr] at k4
  have fr4' : MemFrame (FastW env hp) s0.proc.mm.mem mem4 := fr3.trans (fr4.mono (fastW_mono (by omega)))
  have x4 : rd64 mem4 (Addr.add env.stack.base (hp - 8)) = x := by
    rw [fr4.rd64 (fastW_above (envOk_of_frame henv is3.pkru fr3) (by omega) (by omega))]; exact x3
  have h4 : At s0 (Addr.add env.code.base J) (Looking env s0 hp x c b) (kx + 11) g4 s4 := ⟨mem4, vec2, cf4, zf4, is4, fr4', x4, hc2, hb2⟩
  have kg4 : Keep [rax, rcx, out] g g4 := by
    intro q hq
    by_cases hqs : q = rsp
    · subst hqs; rw [sp4, hsp]; congr 1; omega
    · rw [k4 q (by simp only [List.mem_cons, List.not_mem_nil, or_false, _root_.not_or] at hq ⊢; exact ⟨hq.1, hqs⟩), gprs_get_set_ne _ (Ne.symm hqs)]
      exact k2 q hq
  have t5 := h4.br C .e 1214 (k1 := kx + 14) (g' := g4) (x := false) (y := g4.get rax &&& g4.get rax == 0)
    (fun mem vec cf zf is _ => K.test64rr is rax rax _ (C h4 L.i4) rfl) L.j4 L.d4 (by decide +kernel) rfl
  refine ExecReach.trans (ExecReach.of_steps t5) fun s5 h5 => ?_
  rw [BitVec.and_self, a4] at h5
  by_cases hp0 : p = 0
  · rw [beq_iff_eq.mpr hp0] at h5
    exact ExecReach.refl ⟨g4, kg4, .inr h5⟩
  rw [beq_eq_false_iff_ne.mpr hp0] at h5
  refine ExecReach.trans (ExecReach.of_steps (At.movrr C (k := kx + 20) h5 out rax L.i5)) fun s6 h6 => ?_
  rw [a4] at h6
  have hTq : ∀ {q : Gprs}, q.get rsp = Addr.add env.stack.base (hp - 8) →
      q.get rsp + (64 : Int32).toBitVec.signExtend 64 = Addr.add env.stack.base (hp + 56) := fun h => by
    rw [h]; exact addr_up (c := 64) (by decide +kernel) (by omega)
  refine ExecReach.trans (ExecReach.of_steps (h6.loadStk P hE rcx rsp 64 (hp + 56) _ (by omega) (by omega)
    (hTq (by rw [gprs_get_set_ne _ R.out_sp, sp4]; congr 1; omega)) hE.entry L.i6)) fun s7 h7 => ?_
  refine ExecReach.of_steps ((At.jmp C (k := kx + 28) h7 kb L.j7 L.d7 L.back).mono fun s8 h8 => ?_)
  refine ⟨_, keep_set (keep_set kg4 mo) mc', .inl ⟨h8, ?_, gprs_get_set_self _ _ _⟩⟩
  rw [gprs_get_set_ne _ (Ne.symm R.out_cx), gprs_get_set_self]
  exact hwin hp0

/-- **The lookup.** -/
theorem find_run {va out : X64Reg} {d : Int32} {kx kb : Nat} {wr : Bool} {v : UInt64} (R : Regs va out)
    (P : Placed prof ver env img J res s0) (hE : ProbeEntry ver cfg prof.feat env HL m s0 hp top)
    (hd : d = if wr then 136 else 56) (L : LookAt k kx kb va out d) (X : ExtAt kx kb va out)
    (hc : (kx + 6, wr) ∈ [(1055, true), (1088, false), (1121, false), (1154, false), (1187, true)])
    (hn : 0 < n) (hn' : n < 2750)
    (h0 : At s0 (Addr.add env.code.base J) (Looking env s0 hp x c b) k g s)
    (hva : g.get va = v.toBitVec) (h8 : g.get r8 = BitVec.ofNat 64 n) (hT : g.get rcx = Addr.add env.stack.base top)
    (hsp : g.get rsp = Addr.add env.stack.base (hp - 8)) :
    ExecReach prof s (fun s' => ∃ g', Keep [rax, rcx, out] g g' ∧
      ((At s0 (Addr.add env.code.base J) (Looking env s0 hp x c b) kb g' s' ∧ WinPtr HL m v.toNat n wr (g'.get out) ∧
          g'.get rcx = Addr.add env.stack.base top) ∨
        At s0 (Addr.add env.code.base J) (Looking env s0 hp x c b) 1214 g' s')) := by
  have sub : ∀ r, r ∈ [rax, out] → r ∈ [rax, rcx, out] := fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; exact hr.elim .inl fun h => .inr (.inr h)
  refine ExecReach.trans (look_run R P hE hd L hn hn' h0 hva h8 hT) ?_
  rintro s1 ⟨g1, k1, ⟨h1, w1⟩ | h1⟩
  · exact ExecReach.refl ⟨g1, k1.mono sub, .inl ⟨h1, w1,
      (k1 rcx (by simp only [List.mem_cons, List.not_mem_nil, or_false, _root_.not_or]; exact ⟨by decide, Ne.symm R.out_cx⟩)).trans hT⟩⟩
  have k1' := k1.mono sub
  refine (ext_run R P hE hc X hn hn' h1
    ((k1 va (by simp [Ne.symm R.va_ax, Ne.symm R.va_out])).trans hva)
    ((k1 r8 (by simp only [List.mem_cons, List.not_mem_nil, or_false, _root_.not_or]; exact ⟨by decide, Ne.symm R.out_8⟩)).trans h8)
    ((k1 rsp (by simp only [List.mem_cons, List.not_mem_nil, or_false, _root_.not_or]; exact ⟨by decide, Ne.symm R.out_sp⟩)).trans hsp)).mono ?_
  rintro s2 ⟨g2, k2, h2⟩
  exact ⟨g2, k1'.trans k2, h2⟩

end

#trjitt_verify_axioms ext_run
#trjitt_verify_axioms find_run

#trjitt_verify_axioms look_run

end Trjitt.Backend.X64MemRoutine
