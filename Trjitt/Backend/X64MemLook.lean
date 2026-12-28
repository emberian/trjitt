import Trjitt.Backend.X64MemCopy
import Trjitt.Backend.X64WinProbe
import Trjitt.Backend.X64OpSimSlow

/-!
# The lookup of a slice

`find_run`: from a guest address in `va` and a length in `r8`, the routine either has the host
pointer of the slice in `out`, or it is at `lMiss` with nothing lost. The window tables of the
entry frame answer first, then the resolver of further input regions.
-/

namespace Trjitt.Backend.X64MemRoutine
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

open BitVec ZellicX86 ZellicX86.Decode Trjitt.Sbpf Trjitt.Ir
open Trjitt.Tactics Trjitt.Tactics.ZellicX86Sim Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Encoder Trjitt.Emit.X64Step Trjitt.Emit.X64Stepper
open Trjitt.Emit.MemAndCallSim
open Trjitt.Backend Trjitt.Backend.BitVecBridges Trjitt.Backend.X64IsaLemmas
open Trjitt.Backend.X64CodeBuf Trjitt.Backend.X64EmitOps Trjitt.Backend.X64Emit
open Trjitt.Backend.X64HostOracle
open Trjitt.Backend.X64XmmProofs
open Trjitt.Backend.X64StoreFault Trjitt.Backend.X64CallKit
open Trjitt.Backend.X64OpSimMem (WinPtr envOk_of_sameMem)
open Trjitt.Backend.X64OpSimSlow (LoadsAt oreach_of_exec)
open Trjitt.Backend.X64OpSimWinGuard (table_hit entryWord entryLen_le)
open Trjitt.Backend.X64Adequacy (tblWords)

/-! ## What the routine keeps while it looks -/

theorem zmm_lo (vec : VecRegs) (i : Fin 16) (v : BitVec 64) :
    ((vecSetXmmLo vec i v).zmm (xmmOf i.val)).setWidth 64 = v := by
  unfold vecSetXmmLo
  simp only [withZmm, ↓reduceIte]
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_append]
  simp [hj, show j < 128 by omega]

theorem zmm_ne (vec : VecRegs) (i : Fin 16) (v : BitVec 64) {q : Fin 32} (h : q ≠ xmmOf i.val) :
    (vecSetXmmLo vec i v).zmm q = vec.zmm q := by
  unfold vecSetXmmLo
  simp [withZmm, h]

/-- Memory and vector registers while the routine looks: only the native stack below the return
    address and the remembered index were written, the hash is on the stack, and `xmm1`, `xmm2`
    hold what `rcx` and `rbx` did. -/
def Looking (env : HostEnv) (s0 : State) (hp : Nat) (x c b : BitVec 64) (mem : ZellicX86.Memory) (vec : VecRegs) : Prop :=
  MemFrame (FastW env hp) s0.proc.mm.mem mem ∧ rd64 mem (Addr.add env.stack.base (hp - 8)) = x ∧
    (vec.zmm (xmmOf 1)).setWidth 64 = c ∧ (vec.zmm (xmmOf 2)).setWidth 64 = b

/-- The routine and the two resolvers it calls, in the image at `J`. -/
structure Placed (prof : Profile) (ver : Version) (env : HostEnv) (img : ByteArray) (J : Nat) (res : Bool → Nat) (s0 : State)
    (policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop := by table_policy) : Prop where
  fits   : img.size ≤ env.code.len
  reach  : env.code.len < 2 ^ 31
  loaded : CodeBuf.LoadedX64 prof.feat s0 env.code.base img
  code   : ∀ {o bs}, Ins o bs → CodeBuf.SliceAt img (J + o) (bs.map byteToU8)
  inside : ∀ w, res w < img.size
  after  : J + 1643 < img.size
  answers : ∀ w, ResolvesAt prof ver env img (res w) w policy
  /-- The seven calls of a resolver. -/
  calls  : ∀ {o w},
    (o, w) ∈ [(1129, true), (1162, false), (1195, false), (1228, false), (1261, true),
      (1407, true), (1616, false)] →
    CodeBuf.SliceAt img (J + o) ((callRel32 (rel32Disp (J + o + 5) (res w))).map byteToU8)

theorem Placed.rebase {prof : Profile} {ver : Version} {env : HostEnv} {img : ByteArray}
    {J : Nat} {res : Bool → Nat} {s0 s0' : State}
    (P : Placed prof ver env img J res s0)
    (hl : CodeBuf.LoadedX64 prof.feat s0' env.code.base img) :
    Placed prof ver env img J res s0' :=
  { P with loaded := hl }

section
variable {prof : Profile} {ver : Version} {cfg : AgaveConfig} {env : HostEnv} {HL : HostLayout} {m : GuestMem}
  {s0 s : State} {hp top J n : Nat} {img : ByteArray} {res : Bool → Nat} {x c b : BitVec 64} {k : Nat} {g : Gprs}

theorem placed_code {policy : HostLayout → GuestMem → Prop} (P : Placed prof ver env img J res s0) (hE : ProbeEntry ver cfg prof.feat env HL m s0 hp top policy) :
    Code prof s0 (Addr.add env.code.base J) (Looking env s0 hp x c b) := by
  intro s k g o bs h hi
  have htop := hE.topIn
  have hb := hE.below
  obtain ⟨mem, vec, cf, zf, is, fr, -⟩ := h
  have := bytesAt_of_sliceAt_x64 (loaded_of_frame (hi := hp) hE.env_ok (by omega) P.fits is.pkru (by rw [is.mem]; exact fr) P.loaded) (P.code hi)
  rwa [← addr_add_add] at this

/-- The stack above the return address is as it was. -/
theorem Looking.above {policy : HostLayout → GuestMem → Prop} (hE : ProbeEntry ver cfg prof.feat env HL m s0 hp top policy) {mem : ZellicX86.Memory} {vec : VecRegs}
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
theorem At.loadStk {policy : HostLayout → GuestMem → Prop} (P : Placed prof ver env img J res s0) (hE : ProbeEntry ver cfg prof.feat env HL m s0 hp top policy)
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

/-- The instructions of `viaExtLoad` / `viaExt` from `kx` on, jumping to `kl` on miss and `kb` on hit. -/
structure ExtToAt (kx kl kb : Nat) (va out : X64Reg) : Prop where
  i1   : Ins kx (mov64rr rax va)
  i2   : Ins (kx + 3) (mov64rr rcx r8)
  i4   : Ins (kx + 11) (test64rr rax rax)
  j4   : Ins (kx + 14) (jccRel32 .e (toward (kx + 20) kl))
  d4   : BitVec.ofNat 64 (kx + 20) + (toward (kx + 20) kl).toBitVec.signExtend 64 = BitVec.ofNat 64 kl
  i5   : Ins (kx + 20) (mov64rr out rax)
  i6   : Ins (kx + 23) (mov64rm rcx rsp 64)
  j7   : Ins (kx + 28) (jmpRel32 (toward (kx + 33) kb))
  d7   : BitVec.ofNat 64 (kx + 33) + (toward (kx + 33) kb).toBitVec.signExtend 64 = BitVec.ofNat 64 kb
  lazy : Tgt kl
  back : Tgt kb

/-- `ExtToAt` when a miss goes straight to `lMiss` (`1288`). -/
abbrev ExtAt (kx kb : Nat) (va out : X64Reg) : Prop := ExtToAt kx 1288 kb va out

theorem extTo_run {va out : X64Reg} {kx kl kb : Nat} {wr : Bool} {v : UInt64} (R : Regs va out)
    (P : Placed prof ver env img J res s0) (hE : ProbeEntry ver cfg prof.feat env HL m s0 hp top)
    (hc : (kx + 6, wr) ∈ [(1129, true), (1162, false), (1195, false), (1228, false), (1261, true),
      (1407, true), (1616, false)])
    (L : ExtToAt kx kl kb va out) (hn : 0 < n) (hn' : n < 2750)
    (h0 : At s0 (Addr.add env.code.base J) (Looking env s0 hp x c b) kx g s)
    (hva : g.get va = v.toBitVec) (h8 : g.get r8 = BitVec.ofNat 64 n) (hsp : g.get rsp = Addr.add env.stack.base (hp - 8)) :
    ExecReach prof s (fun s' => ∃ g', Keep [rax, rcx, out] g g' ∧
      ((At s0 (Addr.add env.code.base J) (Looking env s0 hp x c b) kb g' s' ∧ WinPtr HL m v.toNat n wr (g'.get out) ∧
          g'.get rcx = Addr.add env.stack.base top) ∨
        At s0 (Addr.add env.code.base J) (Looking env s0 hp x c b) kl g' s')) := by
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
    have := canon_of_code C h2 (o := kx + 11) (by unfold Tgt; rw [show insAt (memItems 0 0 0) (kx + 11) = _ from L.i4]; decide)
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
  have t5 := h4.br C .e kl (k1 := kx + 14) (g' := g4) (x := false) (y := g4.get rax &&& g4.get rax == 0)
    (fun mem vec cf zf is _ => K.test64rr is rax rax _ (C h4 L.i4) rfl) L.j4 L.d4 L.lazy rfl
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

theorem ext_run {va out : X64Reg} {kx kb : Nat} {wr : Bool} {v : UInt64} (R : Regs va out)
    (P : Placed prof ver env img J res s0) (hE : ProbeEntry ver cfg prof.feat env HL m s0 hp top)
    (hc : (kx + 6, wr) ∈ [(1129, true), (1162, false), (1195, false), (1228, false), (1261, true),
      (1407, true), (1616, false)])
    (L : ExtAt kx kb va out) (hn : 0 < n) (hn' : n < 2750)
    (h0 : At s0 (Addr.add env.code.base J) (Looking env s0 hp x c b) kx g s)
    (hva : g.get va = v.toBitVec) (h8 : g.get r8 = BitVec.ofNat 64 n) (hsp : g.get rsp = Addr.add env.stack.base (hp - 8)) :
    ExecReach prof s (fun s' => ∃ g', Keep [rax, rcx, out] g g' ∧
      ((At s0 (Addr.add env.code.base J) (Looking env s0 hp x c b) kb g' s' ∧ WinPtr HL m v.toNat n wr (g'.get out) ∧
          g'.get rcx = Addr.add env.stack.base top) ∨
        At s0 (Addr.add env.code.base J) (Looking env s0 hp x c b) 1288 g' s')) :=
  extTo_run R P hE hc L hn hn' h0 hva h8 hsp

/-- **The lookup, branching to `kl` when the table and the resolver both miss.** -/
theorem findTo_run {va out : X64Reg} {d : Int32} {kx kl kb : Nat} {wr : Bool} {v : UInt64} (R : Regs va out)
    (P : Placed prof ver env img J res s0) (hE : ProbeEntry ver cfg prof.feat env HL m s0 hp top)
    (hd : d = if wr then 136 else 56) (L : LookAt k kx kb va out d) (X : ExtToAt kx kl kb va out)
    (hc : (kx + 6, wr) ∈ [(1129, true), (1162, false), (1195, false), (1228, false), (1261, true),
      (1407, true), (1616, false)])
    (hn : 0 < n) (hn' : n < 2750)
    (h0 : At s0 (Addr.add env.code.base J) (Looking env s0 hp x c b) k g s)
    (hva : g.get va = v.toBitVec) (h8 : g.get r8 = BitVec.ofNat 64 n) (hT : g.get rcx = Addr.add env.stack.base top)
    (hsp : g.get rsp = Addr.add env.stack.base (hp - 8)) :
    ExecReach prof s (fun s' => ∃ g', Keep [rax, rcx, out] g g' ∧
      ((At s0 (Addr.add env.code.base J) (Looking env s0 hp x c b) kb g' s' ∧ WinPtr HL m v.toNat n wr (g'.get out) ∧
          g'.get rcx = Addr.add env.stack.base top) ∨
        At s0 (Addr.add env.code.base J) (Looking env s0 hp x c b) kl g' s')) := by
  have sub : ∀ r, r ∈ [rax, out] → r ∈ [rax, rcx, out] := fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; exact hr.elim .inl fun h => .inr (.inr h)
  refine ExecReach.trans (look_run R P hE hd L hn hn' h0 hva h8 hT) ?_
  rintro s1 ⟨g1, k1, ⟨h1, w1⟩ | h1⟩
  · exact ExecReach.refl ⟨g1, k1.mono sub, .inl ⟨h1, w1,
      (k1 rcx (by simp only [List.mem_cons, List.not_mem_nil, or_false, _root_.not_or]; exact ⟨by decide, Ne.symm R.out_cx⟩)).trans hT⟩⟩
  have k1' := k1.mono sub
  refine (extTo_run R P hE hc X hn hn' h1
    ((k1 va (by simp [Ne.symm R.va_ax, Ne.symm R.va_out])).trans hva)
    ((k1 r8 (by simp only [List.mem_cons, List.not_mem_nil, or_false, _root_.not_or]; exact ⟨by decide, Ne.symm R.out_8⟩)).trans h8)
    ((k1 rsp (by simp only [List.mem_cons, List.not_mem_nil, or_false, _root_.not_or]; exact ⟨by decide, Ne.symm R.out_sp⟩)).trans hsp)).mono ?_
  rintro s2 ⟨g2, k2, h2⟩
  exact ⟨g2, k1'.trans k2, h2⟩

/-- **The lookup.** -/
theorem find_run {va out : X64Reg} {d : Int32} {kx kb : Nat} {wr : Bool} {v : UInt64} (R : Regs va out)
    (P : Placed prof ver env img J res s0) (hE : ProbeEntry ver cfg prof.feat env HL m s0 hp top)
    (hd : d = if wr then 136 else 56) (L : LookAt k kx kb va out d) (X : ExtAt kx kb va out)
    (hc : (kx + 6, wr) ∈ [(1129, true), (1162, false), (1195, false), (1228, false), (1261, true),
      (1407, true), (1616, false)])
    (hn : 0 < n) (hn' : n < 2750)
    (h0 : At s0 (Addr.add env.code.base J) (Looking env s0 hp x c b) k g s)
    (hva : g.get va = v.toBitVec) (h8 : g.get r8 = BitVec.ofNat 64 n) (hT : g.get rcx = Addr.add env.stack.base top)
    (hsp : g.get rsp = Addr.add env.stack.base (hp - 8)) :
    ExecReach prof s (fun s' => ∃ g', Keep [rax, rcx, out] g g' ∧
      ((At s0 (Addr.add env.code.base J) (Looking env s0 hp x c b) kb g' s' ∧ WinPtr HL m v.toNat n wr (g'.get out) ∧
          g'.get rcx = Addr.add env.stack.base top) ∨
        At s0 (Addr.add env.code.base J) (Looking env s0 hp x c b) 1288 g' s')) :=
  findTo_run R P hE hd L X hc hn hn' h0 hva h8 hT hsp

end

/-! ## Lazy-read upgrade via `translateLoad` -/

/-- `Placed`, together with the `translateLoad` helper that the three lazy-read fallbacks call. -/
structure LazyPlaced (arch : X64Arch) {ver : Version} {env : HostEnv} {sys : SyscallHandler} {policy : HostLayout → GuestMem → Prop}
    (H : HostCallContract ver arch.profile env sys policy) (cfg : AgaveConfig) (img : ByteArray)
    (J : Nat) (res : Bool → Nat) (tl : Nat) (s0 : State) : Prop
    extends Placed arch.profile ver env img J res s0 where
  tlIn      : tl < img.size
  loads     : LoadsAt arch H cfg img tl
  lazyCalls : ∀ {o}, o ∈ [1316, 1446, 1511] →
    CodeBuf.SliceAt img (J + o) ((callRel32 (rel32Disp (J + o + 5) tl)).map byteToU8)

theorem LazyPlaced.rebase {arch : X64Arch} {ver : Version} {env : HostEnv} {sys : SyscallHandler} {policy : HostLayout → GuestMem → Prop}
    {H : HostCallContract ver arch.profile env sys policy} {cfg : AgaveConfig} {img : ByteArray}
    {J : Nat} {res : Bool → Nat} {tl : Nat} {s0 s0' : State}
    (LP : LazyPlaced arch H cfg img J res tl s0)
    (hl : CodeBuf.LoadedX64 arch.profile.feat s0' env.code.base img) :
    LazyPlaced arch H cfg img J res tl s0' :=
  { LP with toPlaced := LP.toPlaced.rebase hl }

/-- Stack room, alignment, and host-callback invariants required to invoke `translateLoad`. -/
structure LazyReady (prof : Profile) (env : HostEnv) (HL : HostLayout) (m : GuestMem)
    (hp : Nat) (s0 : State) : Prop where
  room240 : 240 ≤ hp
  align   : (env.stack.base.toNat + (hp - 8)) % 16 = 0
  serv    : HL.Servable prof.feat env m s0
  tramp   : TrampOk prof.feat env s0.proc.mm.mem
  codeR   : X86SpanPerm prof.feat s0 env.code .read

/-- How the routine's reference state `s0` and layout `HL` rebase across zero or more
    `TRJITT_EXT_REGION_LAZY_READ` callbacks: `s0'.cpu = s0.cpu`, `s0'.thread = s0.thread`, flat
    region pointers stay fixed, the entry-frame window tables are refreshed, and every native-stack
    byte at or above `hp` outside `TableBytes` is preserved. -/
structure Rebased (prof : Profile) (ver : Version) (cfg : AgaveConfig) (env : HostEnv)
    (img : ByteArray) (HL : HostLayout) (m : GuestMem) (hp top : Nat) (s0 : State)
    (HL' : HostLayout) (s0' : State)
    (policy : HostLayout → GuestMem → Prop := by table_policy) : Prop where
  cpu    : s0'.cpu = s0.cpu
  thread : s0'.thread = s0.thread
  probe  : ProbeEntry ver cfg prof.feat env HL' m s0' hp top policy
  ready  : LazyReady prof env HL' m hp s0'
  loaded : CodeBuf.LoadedX64 prof.feat s0' env.code.base img
  flat   : HL'.flatPtr = HL.flatPtr
  frames : ∀ a : Addr, env.stack.base.toNat + hp ≤ a.toNat →
             a.toNat < env.stack.base.toNat + env.stack.len → ¬ TableBytes env top a →
             s0'.proc.mm.mem.readByte a = s0.proc.mm.mem.readByte a

theorem Rebased.refl {policy : HostLayout → GuestMem → Prop} {prof : Profile} {ver : Version} {cfg : AgaveConfig} {env : HostEnv}
    {img : ByteArray} {HL : HostLayout} {m : GuestMem} {hp top : Nat} {s0 : State}
    (hE : ProbeEntry ver cfg prof.feat env HL m s0 hp top policy)
    (hR : LazyReady prof env HL m hp s0)
    (hl : CodeBuf.LoadedX64 prof.feat s0 env.code.base img) :
    Rebased prof ver cfg env img HL m hp top s0 HL s0 policy :=
  ⟨rfl, rfl, hE, hR, hl, rfl, fun _ _ _ _ => rfl⟩

theorem Rebased.trans {policy : HostLayout → GuestMem → Prop} {prof : Profile} {ver : Version} {cfg : AgaveConfig} {env : HostEnv}
    {img : ByteArray} {HL HL₁ HL₂ : HostLayout} {m : GuestMem} {hp top : Nat}
    {s0 s1 s2 : State}
    (h1 : Rebased prof ver cfg env img HL m hp top s0 HL₁ s1 policy)
    (h2 : Rebased prof ver cfg env img HL₁ m hp top s1 HL₂ s2 policy) :
    Rebased prof ver cfg env img HL m hp top s0 HL₂ s2 policy :=
  ⟨h2.cpu.trans h1.cpu, h2.thread.trans h1.thread, h2.probe, h2.ready, h2.loaded,
    h2.flat.trans h1.flat,
    fun a q1 q2 q3 => (h2.frames a q1 q2 q3).trans (h1.frames a q1 q2 q3)⟩

/-- The instructions of `lazyHead va out tl lazy` from `kl` on (`40` bytes, `.call tl` at `kl + 12`). -/
structure LazyHeadAt (kl : Nat) (va out : X64Reg) : Prop where
  i1  : Ins kl (pop64 rax)
  i2  : Ins (kl + 1) (movqXmmFromGprBytes 0 rax)
  i3  : Ins (kl + 6) (mov64rr rax va)
  i4  : Ins (kl + 9) (mov64rr rcx r8)
  i6  : Ins (kl + 17) (movqGprFromXmmBytes rcx 0)
  i7  : Ins (kl + 22) (push64 rcx)
  i8  : Ins (kl + 23) (test64rr rax rax)
  j8  : Ins (kl + 26) (jccRel32 .e (toward (kl + 32) 1288))
  d8  : BitVec.ofNat 64 (kl + 32) + (toward (kl + 32) 1288).toBitVec.signExtend 64 = BitVec.ofNat 64 1288
  i9  : Ins (kl + 32) (mov64rr out rax)
  i10 : Ins (kl + 35) (mov64rm rcx rsp 64)
  l10 : (mov64rm rcx rsp 64).length = 5

section LazyRun
variable {arch : X64Arch} {ver : Version} {cfg : AgaveConfig} {env : HostEnv}
  {sys : SyscallHandler} {policy : HostLayout → GuestMem → Prop} {H : HostCallContract ver arch.profile env sys policy}
  {HL : HostLayout} {m : GuestMem} {s0 s : State} {hp top J tl n : Nat}
  {img : ByteArray} {res : Bool → Nat} {kl : Nat} {g : Gprs}

theorem lazyHead_run {va out : X64Reg} {v : UInt64} (R : Regs va out)
    (LP : LazyPlaced arch H cfg img J res tl s0)
    (hE : ProbeEntry ver cfg arch.profile.feat env HL m s0 hp top policy)
    (hR : LazyReady arch.profile env HL m hp s0)
    (hc : kl + 12 ∈ [1316, 1446, 1511])
    (L : LazyHeadAt kl va out) (hn : 0 < n) (hn' : n < 2750)
    (h0 : At s0 (Addr.add env.code.base J)
      (Looking env s0 hp (s0.cpu.gpr.get rax) (s0.cpu.gpr.get rcx) (s0.cpu.gpr.get rbx)) kl g s)
    (hva : g.get va = v.toBitVec) (h8 : g.get r8 = BitVec.ofNat 64 n)
    (hsp : g.get rsp = Addr.add env.stack.base (hp - 8)) :
    X64Arch.OReach arch H s (fun s' => ∃ HL' s0' g',
      Rebased arch.profile ver cfg env img HL m hp top s0 HL' s0' policy ∧
      Keep [rax, rcx, out] g g' ∧
      ((At s0' (Addr.add env.code.base J)
          (Looking env s0' hp (s0'.cpu.gpr.get rax) (s0'.cpu.gpr.get rcx) (s0'.cpu.gpr.get rbx))
          (kl + 40) g' s' ∧
        WinPtr HL' m v.toNat n false (g'.get out) ∧
        g'.get rcx = Addr.add env.stack.base top) ∨
        At s0' (Addr.add env.code.base J)
          (Looking env s0' hp (s0'.cpu.gpr.get rax) (s0'.cpu.gpr.get rcx) (s0'.cpu.gpr.get rbx))
          1288 g' s')) := by
  have P := LP.toPlaced
  have henv := hE.env_ok
  have hbel := hE.below
  have htop := hE.topIn
  have h240 := hR.room240
  have ma : rax ∈ [rax, rcx, out] := by simp
  have mc' : rcx ∈ [rax, rcx, out] := by simp
  have mo : out ∈ [rax, rcx, out] := by simp
  have bytes0 : ∀ {st : State} {o bs}, st.cpu.pkru = s0.cpu.pkru →
      MemFrame (FastW env hp) s0.proc.mm.mem st.proc.mm.mem → Ins o bs →
      BytesAt arch.profile.feat st (Addr.add (Addr.add env.code.base J) o) bs := fun hpk hf hi => by
    rw [addr_add_add]
    exact bytesAt_of_sliceAt_x64 (loaded_of_frame (hi := hp) henv (by omega) P.fits hpk hf P.loaded)
      (P.code hi)
  have p0 : X86SpanPerm arch.profile.feat s env.stack .read := at_perm h0 henv.stack_read
  obtain ⟨mem0, vec0, cf0, zf0, is0, fr0, hx0, hc0, hb0⟩ := h0
  -- 1..5: pop rax; movq xmm0, rax; mov rax, va; mov rcx, r8; call tl
  refine X64Arch.OReach.trans (oreach_of_exec (ExecReach.of_steps
    (K.pop64 is0 rax (kl + 1) env.stack (hp - 8)
      (bytes0 is0.pkru (by rw [is0.mem]; exact fr0) L.i1) p0 (by omega) hsp rfl))) fun s1 is1 => ?_
  rw [hx0, show hp - 8 + 8 = hp by omega] at is1
  refine X64Arch.OReach.trans (oreach_of_exec (ExecReach.of_steps
    (K.movqXmmFromGpr is1 0 rax (kl + 6)
      (bytes0 is1.pkru (by rw [is1.mem]; exact fr0) L.i2) rfl))) fun s2 is2 => ?_
  rw [gprs_get_set_self] at is2
  refine X64Arch.OReach.trans (oreach_of_exec (ExecReach.of_steps
    (K.mov64rr is2 rax va (kl + 9)
      (bytes0 is2.pkru (by rw [is2.mem]; exact fr0) L.i3) rfl))) fun s3 is3 => ?_
  have eva : ((g.set rsp (Addr.add env.stack.base hp)).set rax (s0.cpu.gpr.get rax)).get va =
      v.toBitVec := by
    rw [gprs_get_set_ne _ R.va_ax, gprs_get_set_ne _ (Ne.symm R.va_sp), hva]
  rw [eva] at is3
  refine X64Arch.OReach.trans (oreach_of_exec (ExecReach.of_steps
    (K.mov64rr is3 rcx r8 (kl + 12)
      (bytes0 is3.pkru (by rw [is3.mem]; exact fr0) L.i4) rfl))) fun s4 is4 => ?_
  have er8 : (((g.set rsp (Addr.add env.stack.base hp)).set rax (s0.cpu.gpr.get rax)).set rax
      v.toBitVec).get r8 = BitVec.ofNat 64 n := by
    rw [gprs_get_set_ne _ (by decide), gprs_get_set_ne _ (by decide),
      gprs_get_set_ne _ (by decide), h8]
  rw [er8] at is4
  have g4_ax : ((((g.set rsp (Addr.add env.stack.base hp)).set rax (s0.cpu.gpr.get rax)).set rax
      v.toBitVec).set rcx (BitVec.ofNat 64 n)).get rax = v.toBitVec := by
    rw [gprs_get_set_ne _ (by decide), gprs_get_set_self]
  have g4_cx : ((((g.set rsp (Addr.add env.stack.base hp)).set rax (s0.cpu.gpr.get rax)).set rax
      v.toBitVec).set rcx (BitVec.ofNat 64 n)).get rcx = BitVec.ofNat 64 n :=
    gprs_get_set_self _ _ _
  have g4_sp : ((((g.set rsp (Addr.add env.stack.base hp)).set rax (s0.cpu.gpr.get rax)).set rax
      v.toBitVec).set rcx (BitVec.ofNat 64 n)).get rsp = Addr.add env.stack.base hp := by
    rw [gprs_get_set_ne _ (by decide), gprs_get_set_ne _ (by decide),
      gprs_get_set_ne _ (by decide), gprs_get_set_self]
  have g4_keep : ∀ q, q ∉ [rax, rcx, rsp] →
      ((((g.set rsp (Addr.add env.stack.base hp)).set rax (s0.cpu.gpr.get rax)).set rax
        v.toBitVec).set rcx (BitVec.ofNat 64 n)).get q = g.get q := fun q hq => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, _root_.not_or] at hq
    rw [gprs_get_set_ne _ (Ne.symm hq.2.1), gprs_get_set_ne _ (Ne.symm hq.1),
      gprs_get_set_ne _ (Ne.symm hq.1), gprs_get_set_ne _ (Ne.symm hq.2.2)]
  generalize ((((g.set rsp (Addr.add env.stack.base hp)).set rax (s0.cpu.gpr.get rax)).set rax
      v.toBitVec).set rcx (BitVec.ofNat 64 n)) = g4 at is4 g4_ax g4_cx g4_sp g4_keep
  generalize hvec2 : vecSetXmmLo vec0 0 (s0.cpu.gpr.get rax) = vec2 at is2 is3 is4
  have hcode := LP.lazyCalls hc
  have hin : J + (kl + 12) + 5 ≤ img.size := hcode.1
  have hw4 : X86SpanPerm arch.profile.feat s4 env.stack .write := by
    intro i hi
    obtain ⟨c1, c2⟩ := henv.stack_write i hi
    exact ⟨c1, by rw [is4.mem, is4.pkru, fr0.check]; exact c2⟩
  have hload4 : CodeBuf.LoadedX64 arch.profile.feat s4 env.code.base img :=
    loaded_of_frame (hi := hp) henv (by omega) P.fits is4.pkru (by rw [is4.mem]; exact fr0) P.loaded
  have bcall := bytesAt_of_sliceAt_x64 hload4 hcode
  have hcanTl : Addr.canonical arch.profile.feat.la57 (Addr.add env.code.base tl) = true :=
    HostSpan.canonicalLa48_implies_x86_canonical henv.code_canon arch.profile.feat.la57
      (Nat.lt_of_lt_of_le LP.tlIn P.fits)
  have hret : Addr.canonical arch.profile.feat.la57
      (Addr.add env.code.base (J + (kl + 17))) = true := by
    have h6 := (P.code L.i6).1
    have hlen6 : 0 < ((movqGprFromXmmBytes rcx 0).map byteToU8).length := by decide
    exact HostSpan.canonicalLa48_implies_x86_canonical henv.code_canon arch.profile.feat.la57
      (by have := P.fits; omega)
  have is4' : Is s0.cpu.pkru s0.cpu.rflags.df s4
      ⟨Addr.add env.code.base (J + (kl + 12)), g4, mem0, vec2, cf0, zf0⟩ := by
    have := is4; rw [addr_add_add] at this; exact this
  have stc := K.callRel32 is4' _ (J + (kl + 12) + 5) tl env.stack (hp - 8) bcall hw4 (by omega)
    (by rw [g4_sp]; congr 1; omega)
    (rel32_target_exact _ _ _ (by have := P.fits; have := P.reach; omega)
      (by have := P.fits; have := P.reach; have := LP.tlIn; omega)) hcanTl rfl
  refine X64Arch.OReach.trans (oreach_of_exec (ExecReach.of_steps stc)) fun s5 is5 => ?_
  -- 6: invoke `translateLoad` (`LP.loads.run`)
  have fr5 : MemFrame (FastW env hp) s0.proc.mm.mem s5.proc.mm.mem := by
    rw [is5.mem]
    exact fr0.wr64 _ _ (fun i hi => Or.inl (stackBelow_push henv (by omega) (by omega) i hi))
  have mapS : ∀ q, q + 8 ≤ env.stack.len → ∀ j, j < 8 →
      (mem0.map (pageOf (Addr.add (Addr.add env.stack.base q) j))).isSome = true := by
    intro q hq
    have := mapped_of_spanPerm hw4 hq
    rwa [is4.mem] at this
  have r5 : rd64 s5.proc.mm.mem (Addr.add env.stack.base (hp - 8)) =
      Addr.add env.code.base (J + (kl + 17)) := by
    rw [is5.mem, show J + (kl + 17) = J + (kl + 12) + 5 by omega]
    have hcan := henv.stack_canon
    have := span_add_toNat henv.stack_canon (i := hp - 8) (by omega)
    unfold HostSpan.canonicalLa48 la48UserLimit at hcan
    exact rd64_wr64_same fr0.noalias (by rw [this]; omega) (mapS _ (by omega))
  have up5 : ∀ q, hp ≤ q → q + 8 ≤ env.stack.len →
      rd64 s5.proc.mm.mem (Addr.add env.stack.base q) =
        rd64 s0.proc.mm.mem (Addr.add env.stack.base q) :=
    fun q h1 h2 => fr5.rd64 (fastW_above henv h1 h2)
  have up5_byte : ∀ a : Addr, env.stack.base.toNat + hp ≤ a.toNat →
      a.toNat < env.stack.base.toNat + env.stack.len →
      s5.proc.mm.mem.readByte a = s0.proc.mm.mem.readByte a := fun a q1 q2 =>
    fr5.read a (by
      have hc := henv.ctx_stack
      unfold HostSpan.disjoint HostEnv.ctxSpan at hc
      dsimp only [HostEnv.ctxSpan] at hc
      unfold FastW StackBelow
      omega)
  have henv5 : EnvOk arch.profile.feat env s5 := envOk_of_frame henv is5.pkru fr5
  have hm5 : GuestMapped ver arch.profile.feat env HL m s5 policy :=
    mapped_of_frame hE.mapped henv (by omega) is5.pkru fr5
  have htr5 : TrampOk arch.profile.feat env s5.proc.mm.mem :=
    TrampOk.of_eq (fr5.rd64 fun i hi => by
      have e := span_add_toNat (sp := env.ctxSpan) henv.ctx_canon (i := 0xB0 + i)
        (by show 0xB0 + i ≤ 0x918; omega)
      have hc := henv.ctx_stack
      unfold HostSpan.disjoint HostEnv.ctxSpan at hc
      dsimp only [HostEnv.ctxSpan] at e hc
      rw [addr_add_add]
      unfold FastW StackBelow
      omega) hR.tramp
  have htab5 : TablesHold ver cfg env top s5.proc.mm.mem :=
    TablesHold.of_bytes henv htop hE.mapped hm5 rfl rfl
      (fun a ha => up5_byte a (by unfold TableBytes at ha; omega)
        (by unfold TableBytes at ha; omega)) hE.tables
  have hcodeR5 : X86SpanPerm arch.profile.feat s5 env.code .read :=
    spanPerm_frame is5.pkru fr5.check hR.codeR
  have hE5 : Entry arch.profile.feat env s5 (hp - 8) n :=
    { tf := is5.tf, ac := is5.ac, df := is5.df.trans hE.df, shstk := is5.shstk
      rsp := by rw [is5.gpr]; exact gprs_get_set_self g4 rsp _
      room := by omega
      top := by omega
      ctx := by rw [show hp - 8 + 24 = hp + 16 by omega, up5 _ (by omega) (by omega)]; exact hE.ctx
      rcx := by rw [is5.gpr, gprs_get_set_ne _ (by decide)]; exact g4_cx
      wpos := hn
      wlt := by omega
      ret := by rw [r5]; exact hret
      env := henv5 }
  have hC5 : CallbackReady arch.profile.feat env (hp - 8) top s5 :=
    { align := hR.align
      below := by omega
      room := htop
      entryRsp := by
        rw [show hp - 8 + 64 = hp + 56 by omega, up5 _ (by omega) (by omega)]
        exact hE.entry
      tramp := htr5 }
  have hload5 : CodeBuf.LoadedX64 arch.profile.feat s5 env.code.base img :=
    loaded_of_frame (hi := hp) henv (by omega) P.fits is5.pkru fr5 P.loaded
  have hserv5 : HL.Servable arch.profile.feat env m s5 :=
    hR.serv.frame is5.pkru fr5.check (fun _ => rfl) rfl
  refine X64Arch.OReach.trans (LP.loads.run HL m s5 (hp - 8) top n v (by omega) hE5 hC5 is5.rip
    (by rw [is5.gpr, gprs_get_set_ne _ (by decide)]; exact g4_ax) hload5 hm5 hserv5) ?_
  rintro s6 ⟨HL', ptr, Ret, hxmms, _, hflat, hserv6, hm6, htab6_imp, hout⟩
  have htab6 := htab6_imp htab5
  -- 7: rebase `s0' := { s6 with cpu := s0.cpu, thread := s0.thread }`
  let s0' : State := { s6 with cpu := s0.cpu, thread := s0.thread }
  have hpk6 : s6.cpu.pkru = s0.cpu.pkru := Ret.pkru.trans is5.pkru
  have hpk0' : s0'.cpu.pkru = s6.cpu.pkru := hpk6.symm
  have hframes : ∀ a : Addr, env.stack.base.toNat + hp ≤ a.toNat →
      a.toNat < env.stack.base.toNat + env.stack.len → ¬ TableBytes env top a →
      s0'.proc.mm.mem.readByte a = s0.proc.mm.mem.readByte a := fun a q1 q2 q3 =>
    (Ret.frames a (by omega) q2 q3).trans (up5_byte a q1 q2)
  have hrd_above : ∀ q, hp ≤ q → q + 8 ≤ top + 56 →
      rd64 s0'.proc.mm.mem (Addr.add env.stack.base q) =
        rd64 s0.proc.mm.mem (Addr.add env.stack.base q) := fun q q1 q2 => by
    refine rd64_congr fun i hi => hframes _ ?_ ?_ ?_
    · rw [addr_add_add, span_add_toNat henv.stack_canon (by omega)]; omega
    · rw [addr_add_add, span_add_toNat henv.stack_canon (by omega)]; omega
    · unfold TableBytes
      rw [addr_add_add, span_add_toNat henv.stack_canon (by omega)]; omega
  have henv0' : EnvOk arch.profile.feat env s0' := envOk_of_sameMem Ret.env_ok rfl hpk0'
  have hm0' : GuestMapped ver arch.profile.feat env HL' m s0' policy :=
    hm6.frame Ret.env_ok hpk0' (fun _ _ _ _ => rfl) (fun _ _ => rfl)
  have hserv0' : HL'.Servable arch.profile.feat env m s0' :=
    hserv6.frame hpk0' (fun _ _ _ _ => rfl) (fun _ => rfl) rfl
  have hload0' : CodeBuf.LoadedX64 arch.profile.feat s0' env.code.base img := by
    intro i hi
    obtain ⟨c1, c2, c3⟩ := hload5 i hi
    obtain ⟨k1, k2⟩ := Ret.code i (Nat.lt_of_lt_of_le hi P.fits)
    exact ⟨c1, by rw [show s0'.cpu.pkru = s5.cpu.pkru from is5.pkru.symm, k2]; exact c2,
      k1.trans c3⟩
  have hcodeR0' : X86SpanPerm arch.profile.feat s0' env.code .read := by
    intro i hi
    obtain ⟨c1, c2⟩ := hcodeR5 i hi
    exact ⟨c1, by rw [show s0'.cpu.pkru = s5.cpu.pkru from is5.pkru.symm, (Ret.code i hi).2]; exact c2⟩
  have hE0' : ProbeEntry ver cfg arch.profile.feat env HL' m s0' hp top policy :=
    { tf := hE.tf, ac := hE.ac, df := hE.df, shstk := hE.shstk, rsp := hE.rsp
      room := hE.room, below := hE.below, topIn := hE.topIn
      ctx := (hrd_above (hp + 16) (by omega) (by omega)).trans hE.ctx
      entry := (hrd_above (hp + 56) (by omega) (by omega)).trans hE.entry
      ret := by rw [hrd_above hp (by omega) (by omega)]; exact hE.ret
      env_ok := henv0'
      mapped := hm0'
      tables := htab6 }
  have hR0' : LazyReady arch.profile env HL' m hp s0' :=
    { room240 := hR.room240, align := hR.align, serv := hserv0', tramp := Ret.tramp htr5
      codeR := hcodeR0' }
  have hReb : Rebased arch.profile ver cfg env img HL m hp top s0 HL' s0' policy :=
    ⟨rfl, rfl, hE0', hR0', hload0', hflat, hframes⟩
  have P' : Placed arch.profile ver env img J res s0' := P.rebase hload0'
  have C' : Code arch.profile s0' (Addr.add env.code.base J)
      (Looking env s0' hp (s0'.cpu.gpr.get rax) (s0'.cpu.gpr.get rcx) (s0'.cpu.gpr.get rbx)) :=
    placed_code P' hE0'
  have bytes' : ∀ {st : State} {o bs}, st.cpu.pkru = s0'.cpu.pkru →
      MemFrame (FastW env hp) s0'.proc.mm.mem st.proc.mm.mem → Ins o bs →
      BytesAt arch.profile.feat st (Addr.add (Addr.add env.code.base J) o) bs := fun hpk hf hi => by
    rw [addr_add_add]
    exact bytesAt_of_sliceAt_x64 (loaded_of_frame (hi := hp) henv0' (by omega) P'.fits hpk hf
      P'.loaded) (P'.code hi)
  -- 8..10: movq rcx, xmm0; push rcx; test rax, rax; je 1288; mov out, rax; frame
  have hvec5 : s5.cpu.vec = vec2 := is5.vec
  have hxm0 : ((s6.cpu.vec.zmm (xmmOf (0 : Fin 16).val)).setWidth 64) = s0'.cpu.gpr.get rax := by
    change xmmLo s6 0 = s0.cpu.gpr.get rax
    rw [hxmms 0]
    unfold xmmLo
    rw [hvec5, ← hvec2]
    exact zmm_lo vec0 0 _
  have hxm1 : ((s6.cpu.vec.zmm (xmmOf 1)).setWidth 64) = s0'.cpu.gpr.get rcx := by
    change xmmLo s6 1 = s0.cpu.gpr.get rcx
    rw [hxmms 1]
    unfold xmmLo
    rw [hvec5, ← hvec2, zmm_ne vec0 0 _ (by decide)]
    exact hc0
  have hxm2 : ((s6.cpu.vec.zmm (xmmOf 2)).setWidth 64) = s0'.cpu.gpr.get rbx := by
    change xmmLo s6 2 = s0.cpu.gpr.get rbx
    rw [hxmms 2]
    unfold xmmLo
    rw [hvec5, ← hvec2, zmm_ne vec0 0 _ (by decide)]
    exact hb0
  have is6 : Is s0'.cpu.pkru s0'.cpu.rflags.df s6
      ⟨Addr.add (Addr.add env.code.base J) (kl + 17), s6.cpu.gpr, s0'.proc.mm.mem, s6.cpu.vec,
        s6.cpu.rflags.cf, s6.cpu.rflags.zf⟩ :=
    ⟨by rw [Ret.rip, r5, ← addr_add_add], rfl, rfl, rfl, rfl, rfl, Ret.tf, Ret.ac,
      Ret.df.trans hE.df.symm, hpk6, Ret.shstk⟩
  have fr6 : MemFrame (FastW env hp) s0'.proc.mm.mem s6.proc.mm.mem := MemFrame.refl henv0'.noalias
  refine X64Arch.OReach.trans (oreach_of_exec (ExecReach.of_steps
    (K.movqGprFromXmm is6 rcx 0 (kl + 22) (bytes' is6.pkru fr6 L.i6) rfl))) fun s7 is7 => ?_
  rw [hxm0] at is7
  have hw7 : X86SpanPerm arch.profile.feat s7 env.stack .write := by
    intro i hi
    obtain ⟨c1, c2⟩ := henv0'.stack_write i hi
    exact ⟨c1, by rw [is7.mem, is7.pkru]; exact c2⟩
  have hsp7 : (s6.cpu.gpr.set rcx (s0'.cpu.gpr.get rax)).get rsp = Addr.add env.stack.base hp := by
    rw [gprs_get_set_ne _ (by decide), Ret.rsp, show hp - 8 + 8 = hp by omega]
  refine X64Arch.OReach.trans (oreach_of_exec (ExecReach.of_steps
    (K.push64 is7 rcx (kl + 23) env.stack (hp - 8)
      (bytes' is7.pkru (by rw [is7.mem]; exact fr6) L.i7) hw7 (by omega)
      (by rw [show hp - 8 + 8 = hp by omega]; exact hsp7) rfl))) fun s8 is8 => ?_
  have fr8 : MemFrame (FastW env hp) s0'.proc.mm.mem s8.proc.mm.mem := by
    rw [is8.mem]
    exact (MemFrame.refl henv0'.noalias).wr64 _ _
      (fun i hi => Or.inl (stackBelow_push henv0' (by omega) (by omega) i hi))
  have hx8 : rd64 s8.proc.mm.mem (Addr.add env.stack.base (hp - 8)) = s0'.cpu.gpr.get rax := by
    rw [is8.mem, gprs_get_set_self]
    have hcan := henv0'.stack_canon
    have := span_add_toNat henv0'.stack_canon (i := hp - 8) (by omega)
    unfold HostSpan.canonicalLa48 la48UserLimit at hcan
    have hm7 := mapped_of_spanPerm hw7 (o := hp - 8) (n := 8) (by omega)
    rw [is7.mem] at hm7
    exact rd64_wr64_same henv0'.noalias (by rw [this]; omega) hm7
  let g8 := (s6.cpu.gpr.set rcx (s0'.cpu.gpr.get rax)).set rsp (Addr.add env.stack.base (hp - 8))
  have h8_at : At s0' (Addr.add env.code.base J)
      (Looking env s0' hp (s0'.cpu.gpr.get rax) (s0'.cpu.gpr.get rcx) (s0'.cpu.gpr.get rbx))
      (kl + 23) g8 s8 :=
    ⟨s8.proc.mm.mem, s6.cpu.vec, s6.cpu.rflags.cf, s6.cpu.rflags.zf,
      ⟨is8.rip, is8.gpr, rfl, is8.vec, is8.cf, is8.zf, is8.tf, is8.ac, is8.df, is8.pkru, is8.shstk⟩,
      fr8, hx8, hxm1, hxm2⟩
  have kg8 : Keep [rax, rcx, out] g g8 := by
    intro q hq
    by_cases hqs : q = rsp
    · subst hqs
      rw [show g8.get rsp = _ from gprs_get_set_self _ _ _, hsp]
    · have n1 : q ≠ rax := fun e => hq (by simp [e])
      have n2 : q ≠ rcx := fun e => hq (by simp [e])
      show ((s6.cpu.gpr.set rcx (s0'.cpu.gpr.get rax)).set rsp
        (Addr.add env.stack.base (hp - 8))).get q = g.get q
      rw [gprs_get_set_ne _ (Ne.symm hqs), gprs_get_set_ne _ (Ne.symm n2),
        Ret.keep q (by simp [n1, hqs]), is5.gpr, gprs_get_set_ne _ (Ne.symm hqs),
        g4_keep q (by simp [n1, n2, hqs])]
  have g8_ax : g8.get rax = ptr := by
    show ((s6.cpu.gpr.set rcx (s0'.cpu.gpr.get rax)).set rsp
      (Addr.add env.stack.base (hp - 8))).get rax = ptr
    rw [gprs_get_set_ne _ (by decide), gprs_get_set_ne _ (by decide), Ret.rax]
  have g8_sp : g8.get rsp = Addr.add env.stack.base (hp - 8) := gprs_get_set_self _ _ _
  have htail : ExecReach arch.profile s8 (fun s' => ∃ g',
      Keep [rax, rcx, out] g g' ∧
      ((At s0' (Addr.add env.code.base J)
          (Looking env s0' hp (s0'.cpu.gpr.get rax) (s0'.cpu.gpr.get rcx) (s0'.cpu.gpr.get rbx))
          (kl + 40) g' s' ∧
        WinPtr HL' m v.toNat n false (g'.get out) ∧
        g'.get rcx = Addr.add env.stack.base top) ∨
        At s0' (Addr.add env.code.base J)
          (Looking env s0' hp (s0'.cpu.gpr.get rax) (s0'.cpu.gpr.get rcx) (s0'.cpu.gpr.get rbx))
          1288 g' s')) := by
    have t9 := h8_at.br C' .e 1288 (k1 := kl + 26) (g' := g8) (x := false)
      (y := g8.get rax &&& g8.get rax == 0)
      (fun mem vec cf zf is _ => K.test64rr is rax rax _ (C' h8_at L.i8) rfl) L.j8 L.d8
      (by decide +kernel) rfl
    refine ExecReach.trans (ExecReach.of_steps t9) fun s9 h9 => ?_
    rw [BitVec.and_self, g8_ax] at h9
    by_cases hp0 : ptr = 0
    · rw [beq_iff_eq.mpr hp0] at h9
      exact ExecReach.refl ⟨g8, kg8, .inr h9⟩
    rw [beq_eq_false_iff_ne.mpr hp0] at h9
    refine ExecReach.trans (ExecReach.of_steps (At.movrr C' (k := kl + 32) h9 out rax L.i9))
      fun s10 h10 => ?_
    rw [g8_ax] at h10
    have hTq : (g8.set out ptr).get rsp + (64 : Int32).toBitVec.signExtend 64 =
        Addr.add env.stack.base (hp + 56) := by
      rw [gprs_get_set_ne _ R.out_sp, g8_sp]
      exact addr_up (c := 64) (by decide +kernel) (by omega)
    refine ExecReach.of_steps ((h10.loadStk P' hE0' rcx rsp 64 (hp + 56) _ (by omega) (by omega)
      hTq hE0'.entry L.i10).mono fun s11 h11 => ?_)
    rw [L.l10] at h11
    refine ⟨_, keep_set (keep_set kg8 mo) mc', .inl ⟨h11, ?_, gprs_get_set_self _ _ _⟩⟩
    rw [gprs_get_set_ne _ (Ne.symm R.out_cx), gprs_get_set_self]
    rcases hout with hout | ⟨h0, -⟩
    · exact winPtr_of_loadOut hout hp0
    · exact absurd h0 hp0
  exact (oreach_of_exec htail).mono fun s' ⟨g', kg', h'⟩ => ⟨HL', s0', g', hReb, kg', h'⟩

end LazyRun

#trjitt_verify_axioms ext_run
#trjitt_verify_axioms find_run
#trjitt_verify_axioms look_run
#trjitt_verify_axioms lazyHead_run

end Trjitt.Backend.X64MemRoutine
