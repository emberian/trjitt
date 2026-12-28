-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Backend.X64MemCallBodies
import Trjitt.Backend.X64MemEnds
import Trjitt.Backend.X64MemSpans

/-!
# Proved Variable-Length (`len = 0`) Memory Wrapper Routines (`Trjitt.Backend.X64MemCallWhole`)

Compositional x86-64 proofs for `X64MemCall.wholeCode` (`k.len = 0`, runtime length in `r3` = `r8`):
- `enter'_run` / `undo_run`: save/restore `rax`, `rcx`, `rbx`, `rsp` with `FastW` framing.
- `lookExt_asm_run`: `look` + `viaExt` (window table + external-region resolver) over `AsmAt`.
- `copyMove_asm_run`, `setFill_asm_run`, `cmpDiff_asm_run`: compositional variable-length bodies.
- `wholeCode_run`: unified theorem for `.copy`, `.move`, `.set`, and `.cmp` (refusal to `lOut` or
  answered return to `[rsp + 0]`).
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
open Trjitt.Backend.X64XmmProofs
open Trjitt.Backend.X64StoreFault Trjitt.Backend.X64CallKit
open Trjitt.Backend.X64SsePubkey (movupsRm)
open Trjitt.Backend.X64MemFill (movupsMr InBuf FillOk Fill SrcOk Splat toBytesLE_getElem filled_write)
open Trjitt.Backend.X64OpSimMem (WinPtr)
open Trjitt.Backend.X64OpSimWinGuard (table_hit entryWord entryLen_le)
open Trjitt.Backend.X64Adequacy (tblWords)
open Trjitt.Backend.X64OpSimMem (step_mov32mi)
open Trjitt.Backend.X64MemRoutine (Asm resolve labelAt toward At addr_up addr_down addr_plus
  ofNat_minus below same ccA keep_set Diff bsf_step lowest_spec word_byte byte_eq_iff sub_bytes
  bsf64rr Looking Looks Entered zmm_lo zmm_ne Regs splat_mul
  memLimit lMiss lDone frame look viaExt copy16 copy8 set8 toEnd copyMove cmpDiff setFill)

/-! ## 1. Common `AsmAt` Step Helpers -/

section Helpers

variable {prof : Profile} {ver : Version} {cfg : AgaveConfig} {env : HostEnv} {HL : HostLayout}
  {m : GuestMem} {img : ByteArray} {off : UInt32 → Nat} {L : Nat → Nat}
  {s0 s : State} {hp top J k : Nat} {g : Gprs} {x c b : BitVec 64}

/-- Local shorthand for `At` using `Looking env s0 hp x c b` at `env.code.base` + `J + k`. -/
abbrev LAt (env : HostEnv) (s0 : State) (hp : Nat) (x c b : BitVec 64) (J k : Nat) (g : Gprs) (s : State) : Prop :=
  At s0 env.code.base (Looking env s0 hp x c b) (J + k) g s

theorem imgCode_looking (hload : CodeBuf.LoadedX64 prof.feat s0 env.code.base img) (hfit : img.size ≤ env.code.len)
    (hE : ProbeEntry ver cfg prof.feat env HL m s0 hp top) :
    ImgCode prof s0 img env.code.base (Looking env s0 hp x c b) := by
  intro t kt gt oo bs ht hs'
  have htop := hE.topIn; have hb := hE.below
  obtain ⟨mem, vec, cf, zf, is, fr, -⟩ := ht
  exact bytesAt_of_sliceAt_x64
    (loaded_of_frame (hi := hp) hE.env_ok (by omega) hfit is.pkru (by rw [is.mem]; exact fr) hload) hs'

theorem perm_looking (h : LAt env s0 hp x c b J k g s) {sp : HostSpan} {acc : Access}
    (hp' : X86SpanPerm prof.feat s0 sp acc) : X86SpanPerm prof.feat s sp acc := by
  obtain ⟨mem, vec, cf, zf, is, fr, -⟩ := h
  intro i hi; obtain ⟨hc', hk'⟩ := hp' i hi
  exact ⟨hc', by rw [is.mem, is.pkru, fr.check]; exact hk'⟩

/-- `enter'` preamble of `wholeCode`: pushes `rax`, saves `rcx`/`rbx` into `xmm1`/`xmm2`,
    loads `entry_rsp`, and checks `r8 < 2750` (else jumps to `lMiss`). -/
theorem enter'_run
    (hload : CodeBuf.LoadedX64 prof.feat s0 env.code.base img) (hfit : img.size ≤ env.code.len)
    (hE : ProbeEntry ver cfg prof.feat env HL m s0 hp top)
    (hsp : g.get rsp = Addr.add env.stack.base hp)
    (hc : AsmAt img off L J k
      [.ins (push64 rax), .ins (movqXmmFromGprBytes 1 rcx), .ins (movqXmmFromGprBytes 2 rbx),
       frame, .ins (alu64ri32 .cmp r8 memLimit), .jcc .ae lMiss])
    (hk : k + asmLen [.ins (push64 rax), .ins (movqXmmFromGprBytes 1 rcx), .ins (movqXmmFromGprBytes 2 rbx),
       frame, .ins (alu64ri32 .cmp r8 memLimit), .jcc .ae lMiss] < 2 ^ 30)
    (hLm : L lMiss < 2 ^ 30)
    (hcanM : Addr.canonical prof.feat.la57 (Addr.add env.code.base (J + L lMiss)) = true)
    (h0 : At s0 env.code.base (fun mem _ => mem = s0.proc.mm.mem) (J + k) g s) :
    ExecReach prof s (fun s' => ∃ g',
      Keep [rax, rcx, rdx, rbx, rsp] g g' ∧ g'.get rsp = Addr.add env.stack.base (hp - 8) ∧
      ((LAt env s0 hp (g.get rax) (g.get rcx) (g.get rbx) J
          (k + asmLen [.ins (push64 rax), .ins (movqXmmFromGprBytes 1 rcx), .ins (movqXmmFromGprBytes 2 rbx),
            frame, .ins (alu64ri32 .cmp r8 memLimit), .jcc .ae lMiss]) g' s' ∧
        g'.get rcx = Addr.add env.stack.base top ∧ (g.get r8).toNat < 2750) ∨
       LAt env s0 hp (g.get rax) (g.get rcx) (g.get rbx) J (L lMiss) g' s')) := by
  unfold frame at hc hk
  rw [asmAt_cons_ins, asmAt_cons_ins, asmAt_cons_ins, asmAt_cons_ins, asmAt_cons_ins, asmAt_cons_jcc] at hc
  obtain ⟨c1, c2, c3, c4, c5, c6, -⟩ := hc
  obtain ⟨mem0, vec0, cf0, zf0, is0, rfl⟩ := h0
  have henv := hE.env_ok; have hbel := hE.below; have htop := hE.topIn; have hroom := hE.room
  have bytes : ∀ {t : State} {o bs}, t.cpu.pkru = s0.cpu.pkru → MemFrame (FastW env hp) s0.proc.mm.mem t.proc.mm.mem →
      CodeBuf.SliceAt img o (bs.map byteToU8) → BytesAt prof.feat t (Addr.add env.code.base o) bs :=
    fun hpk hf hs' => bytesAt_of_sliceAt_x64 (loaded_of_frame (hi := hp) henv (by omega) hfit hpk hf hload) hs'
  have fr0 : MemFrame (FastW env hp) s0.proc.mm.mem s.proc.mm.mem := by rw [is0.mem]; exact MemFrame.refl henv.noalias
  have hw : X86SpanPerm prof.feat s env.stack .write := fun i hi => by
    obtain ⟨h1, h2⟩ := henv.stack_write i hi; exact ⟨h1, by rw [is0.mem, is0.pkru]; exact h2⟩
  -- 1. push rax
  have l1 : (Trjitt.Emit.X64Encoder.push64 rax).length = 1 := rfl
  have st1 := K.push64 is0 rax (J + (k + 1)) env.stack (hp - 8) (bytes is0.pkru fr0 c1) hw (by omega)
    (by rw [show hp - 8 + 8 = hp by omega]; exact hsp) (by rw [l1]; omega)
  refine ExecReach.trans (ExecReach.of_steps st1) fun s1 is1 => ?_
  have fr1 : MemFrame (FastW env hp) s0.proc.mm.mem s1.proc.mm.mem := by
    rw [is1.mem]
    exact (MemFrame.refl henv.noalias).wr64 _ _ fun i hi => Or.inl (stackBelow_push henv (by omega) (by omega) i hi)
  have hx : rd64 s1.proc.mm.mem (Addr.add env.stack.base (hp - 8)) = g.get rax := by
    rw [is1.mem]
    have hcan := henv.stack_canon
    have := span_add_toNat henv.stack_canon (i := hp - 8) (by omega)
    unfold HostSpan.canonicalLa48 la48UserLimit at hcan
    have hm := mapped_of_spanPerm hw (o := hp - 8) (n := 8) (by omega)
    rw [is0.mem] at hm
    exact rd64_wr64_same henv.noalias (by rw [this]; omega) hm
  -- 2. movq xmm1, rcx; 3. movq xmm2, rbx
  have l2 : (movqXmmFromGprBytes 1 rcx).length = 5 := rfl
  have l3 : (movqXmmFromGprBytes 2 rbx).length = 5 := rfl
  have l4 : (mov64rm rcx rsp 64).length = 5 := rfl
  rw [l1] at c2 c3 c4 c5 c6
  rw [l2] at c3 c4 c5 c6
  rw [l3] at c4 c5 c6
  rw [l4] at c5 c6
  have st2 := K.movqXmmFromGpr is1 1 rcx (J + (k + 1 + 5)) (bytes is1.pkru fr1 c2) (by omega)
  refine ExecReach.trans (ExecReach.of_steps st2) fun s2 is2 => ?_
  have em2 : s2.proc.mm.mem = s1.proc.mm.mem := is2.mem.trans is1.mem.symm
  have st3 := K.movqXmmFromGpr is2 2 rbx (J + (k + 1 + 5 + 5)) (bytes is2.pkru (by rw [em2]; exact fr1) c3) (by omega)
  refine ExecReach.trans (ExecReach.of_steps st3) fun s3 is3 => ?_
  have h3 : LAt env s0 hp (g.get rax) (g.get rcx) (g.get rbx) J (k + 1 + 5 + 5)
      (g.set rsp (Addr.add env.stack.base (hp - 8))) s3 := by
    refine ⟨_, _, _, _, is3, by have := fr1; rw [is1.mem] at this; exact this, by have := hx; rw [is1.mem] at this; exact this, ?_, ?_⟩
    · rw [zmm_ne _ _ _ (by decide)]; exact (zmm_lo _ 1 _).trans (gprs_get_set_ne _ (by decide) _)
    · exact (zmm_lo _ 2 _).trans (gprs_get_set_ne _ (by decide) _)
  -- 4. mov rcx, [rsp + 64]
  have C : ImgCode prof s0 img env.code.base (Looking env s0 hp (g.get rax) (g.get rcx) (g.get rbx)) :=
    imgCode_looking hload hfit hE
  refine ExecReach.trans (ExecReach.of_steps (h3.reg fun mem vec cf zf is hM => by
    have p := perm_looking h3 henv.stack_read
    have st := K.mov64rm is rcx rsp 64 _ env.stack (hp + 56) (C h3 c4) p (by omega)
      (by rw [gprs_get_set_self]; exact addr_up (c := 64) (by decide +kernel) (by omega)) rfl
    rw [hM.1.rd64 (fastW_above henv (by omega) (by omega)), hE.entry, l4, Nat.add_assoc] at st
    exact st.mono fun _ h => ⟨cf, zf, h⟩)) fun s4 h4 => ?_
  -- 5. cmp r8, 2750; jae lMiss
  let g4 := (g.set rsp (Addr.add env.stack.base (hp - 8))).set rcx (Addr.add env.stack.base top)
  have kg4 : Keep [rax, rcx, rdx, rbx, rsp] g g4 :=
    keep_set (keep_set (Keep.refl _ _) (by simp)) (by simp)
  have hsp4 : g4.get rsp = Addr.add env.stack.base (hp - 8) := by
    dsimp only [g4]; rw [gprs_get_set_ne _ (by decide), gprs_get_set_self]
  have hcx4 : g4.get rcx = Addr.add env.stack.base top := gprs_get_set_self _ _ _
  have hkj : k + 1 + 5 + 5 + 5 + (alu64ri32 .cmp r8 memLimit).length + 6 < 2 ^ 30 := by
    simp only [asmLen, List.map, List.sum_cons, List.sum_nil, Asm.len, l1, l2, l3, l4] at hk; omega
  have t5 := at_jcc_step C h4 .ae lMiss
    (fun _ _ _ _ is _ => by
      have st := K.cmp64ri is r8 memLimit _ (C h4 c5) rfl
      rw [Nat.add_assoc] at st; exact st) c6 hkj hLm hcanM rfl
  refine ExecReach.of_steps (t5.mono fun s5 h5 => ?_)
  rw [kg4 r8 (by decide), show (memLimit.toBitVec.signExtend 64).toNat = 2750 by decide +kernel] at h5
  refine ⟨g4, kg4, hsp4, ?_⟩
  by_cases w : (g.get r8).toNat < 2750
  · simp only [ccVal, w, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h5
    left
    refine ⟨h5.cast ?_ rfl, hcx4, w⟩
    simp only [frame, asmLen, List.map, List.sum_cons, List.sum_nil, Asm.len, l1, l2, l3, l4]; omega
  · simp only [ccVal, w, decide_false, Bool.not_false, ↓reduceIte] at h5
    exact .inr h5

/-- `undo` epilogue of `wholeCode` (`.lbl lMiss`): restores `rcx`, `rbx`, `rax`, `rsp`, and jumps to `lOut`. -/
theorem undo_run {g0 : Gprs}
    (hload : CodeBuf.LoadedX64 prof.feat s0 env.code.base img) (hfit : img.size ≤ env.code.len)
    (hE : ProbeEntry ver cfg prof.feat env HL m s0 hp top)
    (hsp0 : g0.get rsp = Addr.add env.stack.base hp)
    (kg : Keep [rax, rcx, rdx, rbx, rsp] g0 g) (hsp : g.get rsp = Addr.add env.stack.base (hp - 8))
    (hc : AsmAt img off L J (L lMiss)
      [.lbl lMiss, .ins (movqGprFromXmmBytes rcx 1), .ins (movqGprFromXmmBytes rbx 2),
       .ins (pop64 rax), .jmp lOut])
    (hk : L lMiss + asmLen [.lbl lMiss, .ins (movqGprFromXmmBytes rcx 1), .ins (movqGprFromXmmBytes rbx 2),
       .ins (pop64 rax), .jmp lOut] < 2 ^ 30)
    (hLo : L lOut < 2 ^ 30)
    (hcanO : Addr.canonical prof.feat.la57 (Addr.add env.code.base (J + L lOut)) = true)
    (h0 : LAt env s0 hp (g0.get rax) (g0.get rcx) (g0.get rbx) J (L lMiss) g s) :
    ExecReach prof s (fun s' => ∃ g' mem' vec' cf' zf',
      Is s0.cpu.pkru s0.cpu.rflags.df s' ⟨Addr.add env.code.base (J + L lOut), g', mem', vec', cf', zf'⟩ ∧
      Keep [rdx] g0 g' ∧ MemFrame (FastW env hp) s0.proc.mm.mem mem') := by
  rw [asmAt_cons_lbl, asmAt_cons_ins, asmAt_cons_ins, asmAt_cons_ins, asmAt_cons_jmp] at hc
  obtain ⟨c1, c2, c3, c4, -⟩ := hc
  have l1 : (movqGprFromXmmBytes rcx 1).length = 5 := rfl
  have l2 : (movqGprFromXmmBytes rbx 2).length = 5 := rfl
  have l3 : (Trjitt.Emit.X64Encoder.pop64 rax).length = 1 := rfl
  rw [l1] at c2 c3 c4; rw [l2] at c3 c4; rw [l3] at c4
  have C : ImgCode prof s0 img env.code.base (Looking env s0 hp (g0.get rax) (g0.get rcx) (g0.get rbx)) :=
    imgCode_looking hload hfit hE
  have henv := hE.env_ok; have hbel := hE.below; have htop := hE.topIn; have hroom := hE.room
  -- 1. movq rcx, xmm1
  refine ExecReach.trans (ExecReach.of_steps (h0.reg (k' := J + (L lMiss + 5))
      (g' := g.set rcx (g0.get rcx)) fun mem vec cf zf is hM => by
    have st := K.movqGprFromXmm is rcx 1 (J + (L lMiss + 5)) (C h0 c1) (by omega)
    rw [show ((vec.zmm (xmmOf (1 : Fin 16).val)).setWidth 64) = g0.get rcx from hM.2.2.1] at st
    exact st.mono fun _ h => ⟨cf, zf, h⟩)) fun s1 h1 => ?_
  -- 2. movq rbx, xmm2
  refine ExecReach.trans (ExecReach.of_steps (h1.reg (k' := J + (L lMiss + 5 + 5))
      (g' := (g.set rcx (g0.get rcx)).set rbx (g0.get rbx)) fun mem vec cf zf is hM => by
    have st := K.movqGprFromXmm is rbx 2 (J + (L lMiss + 5 + 5)) (C h1 c2) (by omega)
    rw [show ((vec.zmm (xmmOf (2 : Fin 16).val)).setWidth 64) = g0.get rbx from hM.2.2.2] at st
    exact st.mono fun _ h => ⟨cf, zf, h⟩)) fun s2 h2 => ?_
  -- 3. pop rax
  have p2 := perm_looking h2 henv.stack_read
  have cd3 := C h2 c3
  obtain ⟨mem2, vec2, cf2, zf2, is2, fr2, hx2, hc2, hb2⟩ := h2
  have hsp2 : ((g.set rcx (g0.get rcx)).set rbx (g0.get rbx)).get rsp = Addr.add env.stack.base (hp - 8) := by
    rw [gprs_get_set_ne _ (by decide), gprs_get_set_ne _ (by decide)]; exact hsp
  have st3 := K.pop64 is2 rax (J + (L lMiss + 5 + 5 + 1)) env.stack (hp - 8) cd3 p2 (by omega) hsp2 (by omega)
  refine ExecReach.trans (ExecReach.of_steps st3) fun s3 is3 => ?_
  rw [hx2, show hp - 8 + 8 = hp by omega] at is3
  let g3 := (((g.set rcx (g0.get rcx)).set rbx (g0.get rbx)).set rax (g0.get rax)).set rsp (Addr.add env.stack.base hp)
  have h3 : LAt env s0 hp (g0.get rax) (g0.get rcx) (g0.get rbx) J (L lMiss + 5 + 5 + 1) g3 s3 :=
    ⟨mem2, vec2, cf2, zf2, is3, fr2, hx2, hc2, hb2⟩
  -- 4. jmp lOut
  have hkj : L lMiss + 5 + 5 + 1 + 5 < 2 ^ 30 := by
    simp only [asmLen, List.map, List.sum_cons, List.sum_nil, Asm.len, l1, l2, l3] at hk; omega
  refine ExecReach.of_steps ((at_jmp_step C h3 lOut c4 hkj hLo hcanO).mono fun s4 h4 => ?_)
  obtain ⟨mem4, vec4, cf4, zf4, is4, fr4, -⟩ := h4
  refine ⟨g3, mem4, vec4, cf4, zf4, is4, ?_, fr4⟩
  intro r hr
  have hrdx : r ≠ rdx := by simpa using hr
  dsimp only [g3]
  by_cases hsp' : r = rsp
  · subst hsp'; rw [gprs_get_set_self, hsp0]
  rw [gprs_get_set_ne _ (Ne.symm hsp')]
  by_cases hax' : r = rax
  · subst hax'; rw [gprs_get_set_self]
  rw [gprs_get_set_ne _ (Ne.symm hax')]
  by_cases hbx' : r = rbx
  · subst hbx'; rw [gprs_get_set_self]
  rw [gprs_get_set_ne _ (Ne.symm hbx')]
  by_cases hcx' : r = rcx
  · subst hcx'; rw [gprs_get_set_self]
  rw [gprs_get_set_ne _ (Ne.symm hcx')]
  exact kg r (by simp [hax', hcx', hrdx, hbx', hsp'])

end Helpers

/-! ## 2. Compositional `look` + `viaExt` Over `AsmAt` -/

section LookExt

variable {prof : Profile} {ver : Version} {cfg : AgaveConfig} {env : HostEnv} {HL : HostLayout}
  {m : GuestMem} {img : ByteArray} {off : UInt32 → Nat} {L : Nat → Nat}
  {s0 s : State} {hp top J k kx n : Nat} {g : Gprs} {x c b : BitVec 64}

/-- Run `look va out d ext back` on `AsmAt`. -/
theorem look_asm_run {va out : X64Reg} {d : Int32} {ext back : Nat} {wr : Bool} {v : UInt64}
    (R : Regs va out) (hva_lt : va.val < 8) (hout_lt : out.val < 8)
    (hload : CodeBuf.LoadedX64 prof.feat s0 env.code.base img) (hfit : img.size ≤ env.code.len)
    (hE : ProbeEntry ver cfg prof.feat env HL m s0 hp top)
    (hd : d = if wr then 136 else 56) (hn : 0 < n) (hn' : n < 2750)
    (hc : AsmAt img off L J k (look va out d ext back))
    (hk : k + asmLen (look va out d ext back) < 2 ^ 30)
    (hLext : L ext < 2 ^ 30) (hcanExt : Addr.canonical prof.feat.la57 (Addr.add env.code.base (J + L ext)) = true)
    (hva : g.get va = v.toBitVec) (h8 : g.get r8 = BitVec.ofNat 64 n) (hT : g.get rcx = Addr.add env.stack.base top)
    (h0 : LAt env s0 hp x c b J k g s) :
    ExecReach prof s (fun s' => ∃ g', Keep [rax, out] g g' ∧
      ((LAt env s0 hp x c b J (k + asmLen (look va out d ext back)) g' s' ∧ WinPtr HL m v.toNat n wr (g'.get out)) ∨
        LAt env s0 hp x c b J (L ext) g' s')) := by
  have C : ImgCode prof s0 img env.code.base (Looking env s0 hp x c b) := imgCode_looking hload hfit hE
  have henv := hE.env_ok; have hbel := hE.below; have htop := hE.topIn; have hv64 := v.toNat_lt
  unfold look at hc hk
  rw [asmAt_cons_ins, asmAt_cons_ins, asmAt_cons_ins, asmAt_cons_ins, asmAt_cons_ins,
      asmAt_cons_jcc, asmAt_cons_ins, asmAt_cons_ins, asmAt_cons_ins, asmAt_cons_jcc,
      asmAt_cons_ins, asmAt_cons_ins, asmAt_cons_lbl] at hc
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, -⟩ := hc
  have l2 : (alu64rr .add rax r8).length = 3 := rfl
  have l3 : (mov64rr out va).length = 3 := rfl
  have l4 : (shift64imm .shr out 32).length = 4 := rfl
  have l7 : (shift64imm .shl out 4).length = 4 := rfl
  have l8 : (alu64rr .add out rcx).length = 3 := rfl
  have l12 : (alu64rr .add out va).length = 3 := rfl
  rw [l2] at c3 c4 c5 c6 c7 c8 c9 c10 c11 c12
  rw [l3] at c4 c5 c6 c7 c8 c9 c10 c11 c12
  rw [l4] at c5 c6 c7 c8 c9 c10 c11 c12
  rw [l7] at c8 c9 c10 c11 c12
  rw [l8] at c9 c10 c11 c12
  have ma : rax ∈ [rax, out] := by simp
  have mo : out ∈ [rax, out] := by simp
  have k0 : Keep [rax, out] g g := Keep.refl _ _
  -- 1. mov32 rax, va
  refine ExecReach.trans (ExecReach.of_steps (h0.reg fun _ _ _ _ is _ => by
    have st := K.mov32rr is rax va _ (C h0 c1) rfl
    rw [hva, Nat.add_assoc] at st; exact st.mono fun _ h => ⟨_, _, h⟩)) fun s1 h1 => ?_
  -- 2. add rax, r8
  refine ExecReach.trans (ExecReach.of_steps (h1.reg fun _ _ _ _ is _ => by
    have st := K.add64rr is rax r8 _ (C h1 c2) rfl
    rw [Nat.add_assoc] at st; exact st.mono fun _ h => ⟨_, _, h⟩)) fun s2 h2 => ?_
  have e2 : (g.set rax ((v.toBitVec.setWidth 32).setWidth 64)).get rax +
      (g.set rax ((v.toBitVec.setWidth 32).setWidth 64)).get r8 = BitVec.ofNat 64 (v.toNat % 2 ^ 32 + n) := by
    rw [gprs_get_set_self, gprs_get_set_ne _ (by decide), h8]
    apply BitVec.eq_of_toNat_eq
    have : v.toBitVec.toNat = v.toNat := rfl
    simp only [BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ofNat, this]; omega
  rw [e2] at h2
  have k2 := keep_set (keep_set k0 ma (v := (v.toBitVec.setWidth 32).setWidth 64)) ma (v := BitVec.ofNat 64 (v.toNat % 2 ^ 32 + n))
  have a2 := gprs_get_set_self (g.set rax ((v.toBitVec.setWidth 32).setWidth 64)) rax (BitVec.ofNat 64 (v.toNat % 2 ^ 32 + n))
  generalize (g.set rax ((v.toBitVec.setWidth 32).setWidth 64)).set rax (BitVec.ofNat 64 (v.toNat % 2 ^ 32 + n)) = g2 at h2 k2 a2
  have kv : ∀ {q : Gprs}, Keep [rax, out] g q → q.get va = v.toBitVec := fun hk =>
    (hk va (by simp [Ne.symm R.va_ax, Ne.symm R.va_out])).trans hva
  have kT : ∀ {q : Gprs}, Keep [rax, out] g q → q.get rcx = Addr.add env.stack.base top := fun hk =>
    (hk rcx (by simp only [List.mem_cons, List.not_mem_nil, or_false, _root_.not_or]; exact ⟨by decide, Ne.symm R.out_cx⟩)).trans hT
  -- 3. mov out, va; 4. shr out, 32
  refine ExecReach.trans (ExecReach.of_steps (h2.reg fun _ _ _ _ is _ => by
    have st := K.mov64rr is out va _ (C h2 c3) rfl
    rw [kv k2, Nat.add_assoc] at st; exact st.mono fun _ h => ⟨_, _, h⟩)) fun s3 h3 => ?_
  refine ExecReach.trans (ExecReach.of_steps (h3.reg fun _ _ _ _ is _ => by
    have st := K.shift64imm is .shr out 32 _ (C h3 c4) rfl
    rw [Nat.add_assoc] at st; exact st)) fun s4 h4 => ?_
  have e4 : evalX64Shift .shr ((g2.set out v.toBitVec).get out) ((32 : UInt8).toNat % 64) =
      BitVec.ofNat 64 (v.toNat / 2 ^ 32) := by
    rw [gprs_get_set_self, evalShr32]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]
    show v.toNat / _ = _; omega
  rw [e4] at h4
  have k4 := keep_set (keep_set k2 mo (v := v.toBitVec)) mo (v := BitVec.ofNat 64 (v.toNat / 2 ^ 32))
  have a4 : ((g2.set out v.toBitVec).set out (BitVec.ofNat 64 (v.toNat / 2 ^ 32))).get rax =
      BitVec.ofNat 64 (v.toNat % 2 ^ 32 + n) := by
    rw [gprs_get_set_ne _ R.out_ax', gprs_get_set_ne _ R.out_ax', a2]
  have o4 := gprs_get_set_self (g2.set out v.toBitVec) out (BitVec.ofNat 64 (v.toNat / 2 ^ 32))
  generalize (g2.set out v.toBitVec).set out (BitVec.ofNat 64 (v.toNat / 2 ^ 32)) = g4 at h4 k4 a4 o4
  -- 5. cmp out, 4; ja ext
  have hkj5 : k + (mov32rr rax va).length + 3 + 3 + 4 + (alu64ri32 .cmp out 4).length + 6 < 2 ^ 30 := by
    simp only [asmLen, List.map, List.sum_cons, List.sum_nil, Asm.len, l2, l3, l4] at hk; omega
  have t5 := at_jcc_step C h4 .a ext
    (fun _ _ _ _ is _ => by
      have st := K.cmp64ri is out 4 _ (C h4 c5) rfl
      rw [Nat.add_assoc] at st; exact st) c6 hkj5 hLext hcanExt rfl
  rw [o4, below (c := 4) 4 (by decide +kernel) (by omega), same (c := 4) 4 (by decide +kernel) (by omega), ccA] at t5
  refine ExecReach.trans (ExecReach.of_steps t5) fun s5 h5 => ?_
  by_cases hbig : 4 < v.toNat / 2 ^ 32
  · simp only [hbig, decide_true, ↓reduceIte] at h5
    exact ExecReach.refl ⟨_, k4, .inr h5⟩
  simp only [hbig, decide_false, Bool.false_eq_true, ↓reduceIte] at h5
  have ht5 : v.toNat / 2 ^ 32 < 5 := by omega
  -- 6. shl out, 4; 7. add out, rcx
  refine ExecReach.trans (ExecReach.of_steps (h5.reg fun _ _ _ _ is _ => by
    have st := K.shift64imm is .shl out 4 _ (C h5 c7) rfl
    rw [Nat.add_assoc] at st; exact st)) fun s6 h6 => ?_
  have e6 : evalX64Shift .shl (g4.get out) ((4 : UInt8).toNat % 64) = BitVec.ofNat 64 (16 * (v.toNat / 2 ^ 32)) := by
    rw [o4]; show BitVec.ofNat 64 (v.toNat / 2 ^ 32) <<< 4 = _
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  rw [e6] at h6
  refine ExecReach.trans (ExecReach.of_steps (h6.reg fun _ _ _ _ is _ => by
    have st := K.add64rr is out rcx _ (C h6 c8) rfl
    rw [Nat.add_assoc] at st; exact st.mono fun _ h => ⟨_, _, h⟩)) fun s7 h7 => ?_
  have k6 := keep_set k4 mo (v := BitVec.ofNat 64 (16 * (v.toNat / 2 ^ 32)))
  have e7 : (g4.set out (BitVec.ofNat 64 (16 * (v.toNat / 2 ^ 32)))).get out +
      (g4.set out (BitVec.ofNat 64 (16 * (v.toNat / 2 ^ 32)))).get rcx =
      Addr.add env.stack.base (top + 16 * (v.toNat / 2 ^ 32)) := by
    rw [gprs_get_set_self, kT k6, BitVec.add_comm]; exact addr_plus rfl
  rw [e7] at h7
  have k7 := keep_set k6 mo (v := Addr.add env.stack.base (top + 16 * (v.toNat / 2 ^ 32)))
  have a7 : ((g4.set out (BitVec.ofNat 64 (16 * (v.toNat / 2 ^ 32)))).set out
      (Addr.add env.stack.base (top + 16 * (v.toNat / 2 ^ 32)))).get rax = BitVec.ofNat 64 (v.toNat % 2 ^ 32 + n) := by
    rw [gprs_get_set_ne _ R.out_ax', gprs_get_set_ne _ R.out_ax', a4]
  have o7 := gprs_get_set_self (g4.set out (BitVec.ofNat 64 (16 * (v.toNat / 2 ^ 32)))) out
    (Addr.add env.stack.base (top + 16 * (v.toNat / 2 ^ 32)))
  generalize (g4.set out (BitVec.ofNat 64 (16 * (v.toNat / 2 ^ 32)))).set out
    (Addr.add env.stack.base (top + 16 * (v.toNat / 2 ^ 32))) = g7 at h7 k7 a7 o7
  -- 8. cmp rax, [out + (d + 8)]; ja ext
  have hword : ∀ i, i < 2 → rd64 s0.proc.mm.mem (Addr.add env.stack.base (top + 16 * (v.toNat / 2 ^ 32) + ((if wr then 136 else 56) + 8 * i))) =
      tblWords ver cfg (fun k => env.field64 s0.proc.mm.mem (8 * k)) (entryWord wr (v.toNat / 2 ^ 32) i) := by
    intro i hi; rw [← hE.tables _ (by unfold entryWord; split <;> omega)]; unfold entryWord; congr 2; split <;> omega
  have hle136 : (if wr = true then 136 else 56) ≤ 136 := by split <;> omega
  have hd1 : (d + 8).toBitVec.signExtend 64 = BitVec.ofNat 64 ((if wr then 136 else 56) + 8 * 1) := by
    rw [hd]; cases wr <;> decide +kernel
  have hd0 : d.toBitVec.signExtend 64 = BitVec.ofNat 64 ((if wr then 136 else 56) + 8 * 0) := by
    rw [hd]; cases wr <;> decide +kernel
  have hkj8 : k + (mov32rr rax va).length + 3 + 3 + 4 + (alu64ri32 .cmp out 4).length + 6 + 4 + 3 +
      (cmp64rm rax out (d + 8)).length + 6 < 2 ^ 30 := by
    simp only [asmLen, List.map, List.sum_cons, List.sum_nil, Asm.len, l2, l3, l4, l7, l8] at hk; omega
  have t8 := at_jcc_step C h7 .a ext
    (fun mem vec cf zf is hM => by
      have p := perm_looking h7 henv.stack_read
      have st := K.cmp64rm is rax out (d + 8) _ env.stack (top + 16 * (v.toNat / 2 ^ 32) + ((if wr then 136 else 56) + 8 * 1))
        (C h7 c9) p (by omega) (by rw [o7]; exact addr_up hd1 rfl) rfl
      rw [hM.1.rd64 (fastW_above henv (by omega) (by omega)), hword 1 (by decide), Nat.add_assoc] at st
      exact st) c10 hkj8 hLext hcanExt rfl
  refine ExecReach.trans (ExecReach.of_steps t8) fun s8 h8 => ?_
  have heq_bv : (g7.get rax == tblWords ver cfg (fun k => env.field64 s0.proc.mm.mem (8 * k)) (entryWord wr (v.toNat / 2 ^ 32) 1)) =
      decide ((g7.get rax).toNat = (tblWords ver cfg (fun k => env.field64 s0.proc.mm.mem (8 * k)) (entryWord wr (v.toNat / 2 ^ 32) 1)).toNat) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
    exact ⟨fun h => by rw [h], fun h => BitVec.eq_of_toNat_eq h⟩
  rw [heq_bv, ccA, a7, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h8
  have hE1 : (tblWords ver cfg (fun k => env.field64 s0.proc.mm.mem (8 * k)) (entryWord wr (v.toNat / 2 ^ 32) 1)).toNat ≤ 2 ^ 32 := entryLen_le ht5
  by_cases hov : (tblWords ver cfg (fun k => env.field64 s0.proc.mm.mem (8 * k)) (entryWord wr (v.toNat / 2 ^ 32) 1)).toNat < v.toNat % 2 ^ 32 + n
  · simp only [hov, decide_true, ↓reduceIte] at h8
    exact ExecReach.refl ⟨_, k7, .inr h8⟩
  simp only [hov, decide_false, Bool.false_eq_true, ↓reduceIte] at h8
  -- 9. mov out, [out + d]; 10. add out, va
  refine ExecReach.trans (ExecReach.of_steps (h8.reg fun mem vec cf zf is hM => by
    have p := perm_looking h8 henv.stack_read
    have st := K.mov64rm is out out d _ env.stack (top + 16 * (v.toNat / 2 ^ 32) + ((if wr then 136 else 56) + 8 * 0))
      (C h8 c11) p (by omega) (by rw [o7]; exact addr_up hd0 rfl) rfl
    rw [hM.1.rd64 (fastW_above henv (by omega) (by omega)), hword 0 (by decide), Nat.add_assoc] at st
    exact st.mono fun _ h => ⟨cf, zf, h⟩)) fun s9 h9 => ?_
  have k9 := keep_set k7 mo (v := tblWords ver cfg (fun k => env.field64 s0.proc.mm.mem (8 * k)) (entryWord wr (v.toNat / 2 ^ 32) 0))
  refine ExecReach.of_steps ((h9.reg fun _ _ _ _ is _ => by
    have st := K.add64rr is out va _ (C h9 c12) rfl
    rw [gprs_get_set_self, kv k9, Nat.add_assoc] at st
    exact st.mono fun _ h => ⟨_, _, h⟩).mono fun s10 h10 => ?_)
  refine ⟨_, keep_set k9 mo, .inl ⟨h10.cast ?_ rfl, ?_⟩⟩
  · simp only [look, asmLen, List.map, List.sum_cons, List.sum_nil, Asm.len, l2, l3, l4, l7, l8, l12]; omega
  · rw [gprs_get_set_self]
    have hW := table_hit (st := { (default : PackedIrState) with vm := { (default : VmState) with mem := m } })
      (cfg := cfg) hE.mapped (tag := v.toNat / 2 ^ 32) (lo := v.toNat % 2 ^ 32) (span := n) (wr := wr) ht5 hn (by omega)
    rw [← X64OpSimWinGuard.split_va] at hW
    have e : BitVec.ofNat 64 v.toNat = v.toBitVec :=
      BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hv64)
    rw [e, BitVec.add_comm] at hW
    exact hW

private theorem asmAt_cons_call {img : ByteArray} {off : UInt32 → Nat} {L : Nat → Nat} {J k : Nat} {tid : UInt32} {cs : List Asm} :
    AsmAt img off L J k (.call tid :: cs) ↔
      CodeBuf.SliceAt img (J + k) ((callRel32 (rel32Disp (J + (k + 5)) (off tid))).map byteToU8) ∧
      AsmAt img off L J (k + 5) cs := by
  have he : J + k + [0xE8#8].length + 4 = J + (k + 5) := by simp; omega
  have hc : [0xE8#8] ++ le32i (rel32Disp (J + (k + 5)) (off tid)) =
      callRel32 (rel32Disp (J + (k + 5)) (off tid)) := rfl
  simp only [AsmAt, resolve, ItemsAt, he, hc]

/-- Run `viaExt va out tid ext back` on `AsmAt`. -/
theorem viaExt_asm_run {va out : X64Reg} {tid : UInt32} {ext back : Nat} {wr : Bool} {v : UInt64}
    (R : Regs va out)
    (hload : CodeBuf.LoadedX64 prof.feat s0 env.code.base img) (hfit : img.size ≤ env.code.len)
    (hreach : env.code.len < 2 ^ 31)
    (hE : ProbeEntry ver cfg prof.feat env HL m s0 hp top)
    (htid_in : off tid < img.size)
    (hres : ResolvesAt prof ver env img (off tid) wr)
    (hn : 0 < n) (hn' : n < 2750)
    (hc : AsmAt img off L J kx (viaExt va out tid ext back))
    (hkx : kx + asmLen (viaExt va out tid ext back) < 2 ^ 30)
    (hLm : L lMiss < 2 ^ 30) (hLb : L back < 2 ^ 30)
    (hcanM : Addr.canonical prof.feat.la57 (Addr.add env.code.base (J + L lMiss)) = true)
    (hcanB : Addr.canonical prof.feat.la57 (Addr.add env.code.base (J + L back)) = true)
    (hva : g.get va = v.toBitVec) (h8 : g.get r8 = BitVec.ofNat 64 n)
    (hsp : g.get rsp = Addr.add env.stack.base (hp - 8))
    (h0 : LAt env s0 hp x c b J kx g s) :
    ExecReach prof s (fun s' => ∃ g', Keep [rax, rcx, out] g g' ∧
      ((LAt env s0 hp x c b J (L back) g' s' ∧ WinPtr HL m v.toNat n wr (g'.get out) ∧
          g'.get rcx = Addr.add env.stack.base top) ∨
        LAt env s0 hp x c b J (L lMiss) g' s')) := by
  have C : ImgCode prof s0 img env.code.base (Looking env s0 hp x c b) := imgCode_looking hload hfit hE
  have henv := hE.env_ok; have hbel := hE.below; have htop := hE.topIn; have hroom := hE.room
  unfold viaExt frame at hc hkx
  rw [asmAt_cons_lbl, asmAt_cons_ins, asmAt_cons_ins, asmAt_cons_call, asmAt_cons_ins,
      asmAt_cons_jcc, asmAt_cons_ins, asmAt_cons_ins, asmAt_cons_jmp] at hc
  obtain ⟨c1, c2, ccall, c4, c5, c6, c7, c8, -⟩ := hc
  have l1 : (mov64rr rax va).length = 3 := rfl
  have l2 : (mov64rr rcx r8).length = 3 := rfl
  have l4 : (test64rr rax rax).length = 3 := rfl
  have l6 : (mov64rr out rax).length = 3 := rfl
  have l7 : (mov64rm rcx rsp 64).length = 5 := rfl
  rw [l1] at c2 ccall c4 c5 c6 c7 c8
  rw [l2] at ccall c4 c5 c6 c7 c8
  rw [l4] at c5 c6 c7 c8
  rw [l6] at c7 c8
  rw [l7] at c8
  have ma : rax ∈ [rax, rcx, out] := by simp
  have mc' : rcx ∈ [rax, rcx, out] := by simp
  have mo : out ∈ [rax, rcx, out] := by simp
  -- 1. mov rax, va; 2. mov rcx, r8
  refine ExecReach.trans (ExecReach.of_steps (h0.reg fun _ _ _ _ is _ => by
    have st := K.mov64rr is rax va _ (C h0 c1) rfl
    rw [hva, Nat.add_assoc] at st; exact st.mono fun _ h => ⟨_, _, h⟩)) fun s1 h1 => ?_
  refine ExecReach.trans (ExecReach.of_steps (h1.reg fun _ _ _ _ is _ => by
    have st := K.mov64rr is rcx r8 _ (C h1 c2) rfl
    rw [gprs_get_set_ne _ (by decide), h8, Nat.add_assoc] at st
    exact st.mono fun _ h => ⟨_, _, h⟩)) fun s2 h2 => ?_
  have k2 := keep_set (keep_set (Keep.refl [rax, rcx, out] g) ma (v := v.toBitVec)) mc' (v := BitVec.ofNat 64 n)
  have a2 : ((g.set rax v.toBitVec).set rcx (BitVec.ofNat 64 n)).get rax = v.toBitVec := by
    rw [gprs_get_set_ne _ (by decide), gprs_get_set_self]
  have c2g := gprs_get_set_self (g.set rax v.toBitVec) rcx (BitVec.ofNat 64 n)
  have p2 : ((g.set rax v.toBitVec).set rcx (BitVec.ofNat 64 n)).get rsp = Addr.add env.stack.base (hp - 8) := by
    rw [gprs_get_set_ne _ (by decide), gprs_get_set_ne _ (by decide), hsp]
  generalize (g.set rax v.toBitVec).set rcx (BitVec.ofNat 64 n) = g2 at h2 k2 a2 c2g p2
  -- 3. call tid
  have hw := perm_looking h2 henv.stack_write
  have hcanT : Addr.canonical prof.feat.la57 (Addr.add env.code.base (off tid)) = true :=
    HostSpan.canonicalLa48_implies_x86_canonical henv.code_canon prof.feat.la57 (Nat.lt_of_lt_of_le htid_in hfit)
  have hret : Addr.canonical prof.feat.la57 (Addr.add env.code.base (J + (kx + 3 + 3 + 5))) = true := by
    have hin4 := c4.1; rw [List.length_map] at hin4
    exact HostSpan.canonicalLa48_implies_x86_canonical henv.code_canon prof.feat.la57 (by omega)
  obtain ⟨mem2, vec2, cf2, zf2, is2, fr2, hx2, hc2, hb2⟩ := h2
  have hin : J + (kx + 3 + 3) + 5 ≤ img.size := by
    have := ccall.1; rw [List.length_map] at this; exact this
  have hload2 : CodeBuf.LoadedX64 prof.feat s2 env.code.base img :=
    loaded_of_frame (hi := hp) henv (by omega) hfit is2.pkru (by rw [is2.mem]; exact fr2) hload
  have bcall := bytesAt_of_sliceAt_x64 hload2 ccall
  have stc := K.callRel32 is2 _ (J + (kx + 3 + 3 + 5)) (off tid) env.stack (hp - 16) bcall hw (by omega)
    (by rw [p2]; congr 1; omega)
    (rel32_target_exact _ _ _ (by omega) (by omega)) hcanT (by omega)
  refine ExecReach.trans (ExecReach.of_steps stc) fun s3 is3 => ?_
  have below : ∀ q, q + 8 ≤ hp → ∀ i, i < 8 → FastW env hp (Addr.add (Addr.add env.stack.base q) i) :=
    fun q hq i hi => Or.inl (stackBelow_push henv (by omega) (by omega) i hi)
  have fr3 : MemFrame (FastW env hp) s0.proc.mm.mem s3.proc.mm.mem := by
    rw [is3.mem]; exact fr2.wr64 _ _ (below _ (by omega))
  have mapS : ∀ q, q + 8 ≤ env.stack.len → ∀ j, j < 8 →
      (mem2.map (pageOf (Addr.add (Addr.add env.stack.base q) j))).isSome = true := fun q hq => by
    have := mapped_of_spanPerm hw hq; rwa [is2.mem] at this
  have r3 : rd64 s3.proc.mm.mem (Addr.add env.stack.base (hp - 16)) = Addr.add env.code.base (J + (kx + 3 + 3 + 5)) := by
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
      rcx := by rw [is3.gpr]; exact (gprs_get_set_ne _ (by decide) _).trans c2g
      wpos := hn, wlt := by omega
      ret := by rw [r3]; exact hret
      env := envOk_of_frame henv is3.pkru fr3 }
  refine ExecReach.trans (hres HL m s3 (hp - 16) n v hE3 is3.rip
    (by rw [is3.gpr]; exact (gprs_get_set_ne _ (by decide) _).trans a2)
    (loaded_of_frame (hi := hp) henv (by omega) hfit is3.pkru fr3 hload)
    (mapped_of_frame hE.mapped henv (by omega) is3.pkru fr3)) ?_
  rintro s4 ⟨p, ⟨g4, mem4, cf4, zf4, is4, a4, sp4, k4, fr4⟩, hwin⟩
  rw [r3, is3.pkru, is3.df, is3.vec] at is4
  rw [is3.gpr] at k4
  have fr4' : MemFrame (FastW env hp) s0.proc.mm.mem mem4 := fr3.trans (fr4.mono (fastW_mono (by omega)))
  have x4 : rd64 mem4 (Addr.add env.stack.base (hp - 8)) = x := by
    rw [fr4.rd64 (fastW_above (envOk_of_frame henv is3.pkru fr3) (by omega) (by omega))]; exact x3
  have h4 : LAt env s0 hp x c b J (kx + 3 + 3 + 5) g4 s4 := ⟨mem4, vec2, cf4, zf4, is4, fr4', x4, hc2, hb2⟩
  have kg4 : Keep [rax, rcx, out] g g4 := by
    intro q hq
    by_cases hqs : q = rsp
    · subst hqs; rw [sp4, hsp]; congr 1; omega
    · rw [k4 q (by simp only [List.mem_cons, List.not_mem_nil, or_false, _root_.not_or] at hq ⊢; exact ⟨hq.1, hqs⟩),
          gprs_get_set_ne _ (Ne.symm hqs)]
      exact k2 q hq
  -- 4. test rax, rax; je lMiss
  have hkj5 : kx + 3 + 3 + 5 + 3 + 6 < 2 ^ 30 := by
    simp only [asmLen, List.map, List.sum_cons, List.sum_nil, Asm.len, l1, l2, l4] at hkx; omega
  have t5 := at_jcc_step C h4 .e lMiss
    (fun _ _ _ _ is _ => by
      have st := K.test64rr is rax rax _ (C h4 c4) rfl
      rw [Nat.add_assoc] at st; exact st) c5 hkj5 hLm hcanM rfl
  refine ExecReach.trans (ExecReach.of_steps t5) fun s5 h5 => ?_
  rw [BitVec.and_self, a4] at h5
  by_cases hp0 : p = 0
  · simp only [ccVal, beq_iff_eq.mpr hp0, ↓reduceIte] at h5
    exact ExecReach.refl ⟨g4, kg4, .inr h5⟩
  simp only [ccVal, beq_eq_false_iff_ne.mpr hp0, Bool.false_eq_true, ↓reduceIte] at h5
  -- 5. mov out, rax; 6. mov rcx, [rsp + 64]; 7. jmp back
  refine ExecReach.trans (ExecReach.of_steps (h5.reg fun _ _ _ _ is _ => by
    have st := K.mov64rr is out rax _ (C h5 c6) rfl
    rw [a4, Nat.add_assoc] at st; exact st.mono fun _ h => ⟨_, _, h⟩)) fun s6 h6 => ?_
  refine ExecReach.trans (ExecReach.of_steps (h6.reg fun mem vec cf zf is hM => by
    have p := perm_looking h6 henv.stack_read
    have st := K.mov64rm is rcx rsp 64 _ env.stack (hp + 56) (C h6 c7) p (by omega)
      (by rw [gprs_get_set_ne _ R.out_sp, sp4, show hp - 16 + 8 = hp - 8 by omega]; exact addr_up (c := 64) (by decide +kernel) (by omega)) rfl
    rw [hM.1.rd64 (fastW_above henv (by omega) (by omega)), hE.entry, l7, Nat.add_assoc] at st
    exact st.mono fun _ h => ⟨cf, zf, h⟩)) fun s7 h7 => ?_
  have hkj8 : kx + 3 + 3 + 5 + 3 + 6 + 3 + 5 + 5 < 2 ^ 30 := by
    simp only [asmLen, List.map, List.sum_cons, List.sum_nil, Asm.len, l1, l2, l4, l6, l7] at hkx; omega
  refine ExecReach.of_steps ((at_jmp_step C h7 back c8 hkj8 hLb hcanB).mono fun s8 h8 => ?_)
  refine ⟨_, keep_set (keep_set kg4 mo) mc', .inl ⟨h8, ?_, gprs_get_set_self _ _ _⟩⟩
  rw [gprs_get_set_ne _ (Ne.symm R.out_cx), gprs_get_set_self]
  exact hwin hp0

/-- Combined `look` + `viaExt` lookup over `AsmAt`. -/
theorem lookExt_asm_run {va out : X64Reg} {d : Int32} {tid : UInt32} {ext back : Nat} {wr : Bool} {v : UInt64}
    (R : Regs va out) (hva_lt : va.val < 8) (hout_lt : out.val < 8)
    (hload : CodeBuf.LoadedX64 prof.feat s0 env.code.base img) (hfit : img.size ≤ env.code.len)
    (hreach : env.code.len < 2 ^ 31)
    (hE : ProbeEntry ver cfg prof.feat env HL m s0 hp top)
    (hd : d = if wr then 136 else 56)
    (htid_in : off tid < img.size) (hres : ResolvesAt prof ver env img (off tid) wr)
    (hn : 0 < n) (hn' : n < 2750)
    (hc1 : AsmAt img off L J k (look va out d ext back))
    (hc2 : AsmAt img off L J (L ext) (viaExt va out tid ext back))
    (hk1 : k + asmLen (look va out d ext back) < 2 ^ 30)
    (hk2 : L ext + asmLen (viaExt va out tid ext back) < 2 ^ 30)
    (hLb : L back = k + asmLen (look va out d ext back))
    (hLm : L lMiss < 2 ^ 30)
    (hcanE : Addr.canonical prof.feat.la57 (Addr.add env.code.base (J + L ext)) = true)
    (hcanM : Addr.canonical prof.feat.la57 (Addr.add env.code.base (J + L lMiss)) = true)
    (hcanB : Addr.canonical prof.feat.la57 (Addr.add env.code.base (J + L back)) = true)
    (hva : g.get va = v.toBitVec) (h8 : g.get r8 = BitVec.ofNat 64 n)
    (hT : g.get rcx = Addr.add env.stack.base top)
    (hsp : g.get rsp = Addr.add env.stack.base (hp - 8))
    (h0 : LAt env s0 hp x c b J k g s) :
    ExecReach prof s (fun s' => ∃ g', Keep [rax, rcx, out] g g' ∧
      ((LAt env s0 hp x c b J (L back) g' s' ∧ WinPtr HL m v.toNat n wr (g'.get out) ∧
          g'.get rcx = Addr.add env.stack.base top) ∨
        LAt env s0 hp x c b J (L lMiss) g' s')) := by
  have sub : ∀ r, r ∈ [rax, out] → r ∈ [rax, rcx, out] := fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; exact hr.elim .inl fun h => .inr (.inr h)
  refine ExecReach.trans (look_asm_run R hva_lt hout_lt hload hfit hE hd hn hn' hc1 hk1 (by omega) hcanE hva h8 hT h0) ?_
  rintro s1 ⟨g1, k1, ⟨h1, w1⟩ | h1⟩
  · exact ExecReach.refl ⟨g1, k1.mono sub, .inl ⟨h1.cast (by rw [hLb]) rfl, w1,
      (k1 rcx (by simp only [List.mem_cons, List.not_mem_nil, or_false, _root_.not_or]; exact ⟨by decide, Ne.symm R.out_cx⟩)).trans hT⟩⟩
  have k1' := k1.mono sub
  refine (viaExt_asm_run R hload hfit hreach hE htid_in hres hn hn' hc2 hk2 hLm (by rw [hLb]; omega) hcanM hcanB
    ((k1 va (by simp [Ne.symm R.va_ax, Ne.symm R.va_out])).trans hva)
    ((k1 r8 (by simp only [List.mem_cons, List.not_mem_nil, or_false, _root_.not_or]; exact ⟨by decide, Ne.symm R.out_8⟩)).trans h8)
    ((k1 rsp (by simp only [List.mem_cons, List.not_mem_nil, or_false, _root_.not_or]; exact ⟨by decide, Ne.symm R.out_sp⟩)).trans hsp)
    h1).mono fun s2 ⟨g2, k2, h2⟩ => ⟨g2, k1'.trans k2, h2⟩

end LookExt

/-! ## 3. Compositional `setFill_asm_run` (`8 ≤ n < 2750`) -/

section SetFillAsm

variable {prof : Profile} {s0 s : State} {img : ByteArray} {off : UInt32 → Nat} {L : Nat → Nat}
  {e D : Addr} {n J k : Nat} {val : Nat → Byte} {g : Gprs} {b : Byte}

private theorem fill_jcc_step' {k1 l : Nat} {done : Nat → Prop} {g' : Gprs} {cc : X64Cond} {x y : Bool}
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

private theorem fill_jmp_step {l : Nat} {done : Nat → Prop}
    (z : FillOk prof s0 e (ImgSlice img) D n) (h : Fill s0 e D n val (J + k) g done s)
    (cj : CodeBuf.SliceAt img (J + k) ((jmpRel32 (toward (k + 5) (L l))).map byteToU8))
    (hk : k + 5 < 2 ^ 30) (hl : L l < 2 ^ 30)
    (hcan : Addr.canonical prof.feat.la57 (e.add (J + L l)) = true) :
    ExecSteps prof 1 s (Fill s0 e D n val (J + L l) g done) := by
  have hby := h.bytes z cj
  obtain ⟨mem, vec, cf, zf, is, fr, hv⟩ := h
  exact (K.jmp32 is _ _ (J + L l) hby (toward_exact e hk hl) hcan rfl).mono
    fun _ h' => ⟨mem, vec, cf, zf, h', fr, hv⟩

private theorem setFill_loop8 (z : FillOk prof s0 e (ImgSlice img) D n) (hv : ∀ i, i < n → val i = b)
    (h8 : 8 ≤ n) (hn : n < 2750) (k51 : Nat)
    (hL51 : L 51 = k51)
    (hL52 : L 52 = k51 + asmLen [.lbl 51, .ins (alu64ri32 .cmp rcx 8), .jcc .b 52,
      .ins (mov64mr rdx 0 rax), .ins (alu64ri32 .add rdx 8), .ins (alu64ri32 .sub rcx 8), .jmp 51])
    (hk51 : k51 + asmLen [.lbl 51, .ins (alu64ri32 .cmp rcx 8), .jcc .b 52,
      .ins (mov64mr rdx 0 rax), .ins (alu64ri32 .add rdx 8), .ins (alu64ri32 .sub rcx 8), .jmp 51,
      .lbl 52, .ins (alu64ri32 .cmp rcx 0), .jcc .e lDone, .ins (alu64rr .add rdx rcx), .ins (mov64mr rdx (-8) rax)] < 2 ^ 30)
    (hcan51 : Addr.canonical prof.feat.la57 (e.add (J + L 51)) = true)
    (hdone : L lDone = L 52 + 17)
    (hcanD : Addr.canonical prof.feat.la57 (e.add (J + L lDone)) = true)
    (hcan52 : Addr.canonical prof.feat.la57 (e.add (J + L 52)) = true)
    (hc : AsmAt img off L J k51 [.lbl 51, .ins (alu64ri32 .cmp rcx 8), .jcc .b 52,
      .ins (mov64mr rdx 0 rax), .ins (alu64ri32 .add rdx 8), .ins (alu64ri32 .sub rcx 8), .jmp 51,
      .lbl 52, .ins (alu64ri32 .cmp rcx 0), .jcc .e lDone, .ins (alu64rr .add rdx rcx), .ins (mov64mr rdx (-8) rax)]) :
    ∀ (m i : Nat) (s : State) (g : Gprs),
      i + m = n → Fill s0 e D n val (J + k51) g (fun j => j < i) s →
      g.get rdx = D.add i → g.get rcx = BitVec.ofNat 64 m → Splat b (g.get rax) →
      ExecReach prof s (fun s' => ∃ g', Keep [rax, rcx, rdx, rbx] g g' ∧
        Fill s0 e D n val (J + (k51 + asmLen [.lbl 51, .ins (alu64ri32 .cmp rcx 8), .jcc .b 52,
          .ins (mov64mr rdx 0 rax), .ins (alu64ri32 .add rdx 8), .ins (alu64ri32 .sub rcx 8), .jmp 51,
          .lbl 52, .ins (alu64ri32 .cmp rcx 0), .jcc .e lDone, .ins (alu64rr .add rdx rcx), .ins (mov64mr rdx (-8) rax)])) g' (fun _ => True) s') := by
  rw [asmAt_cons_lbl, asmAt_cons_ins, asmAt_cons_jcc, asmAt_cons_ins, asmAt_cons_ins,
      asmAt_cons_ins, asmAt_cons_jmp, asmAt_cons_lbl, asmAt_cons_ins, asmAt_cons_jcc, asmAt_cons_ins, asmAt_cons_ins] at hc
  obtain ⟨c1, c2, c3, c4, c5, c6, ct, cj, c7, c8, -⟩ := hc
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
  intro i s g hi h0 hd hc_r hb
  have hkj : k51 + (alu64ri32 .cmp rcx 8).length + 6 < 2 ^ 30 := by
    simp only [asmLen, List.map, List.sum_cons, List.sum_nil, Asm.len] at hk51; omega
  have hL52_lt : L 52 < 2 ^ 30 := by
    rw [hL52]; simp only [asmLen, List.map, List.sum_cons, List.sum_nil, Asm.len] at hk51 ⊢; omega
  have t1 := fill_jcc_step' z h0 (cc := .b) (l := 52)
    (fun _ _ _ _ is => by
      have st := K.cmp64ri is rcx 8 _ (h0.bytes z c1) rfl
      rw [Nat.add_assoc] at st; exact st) c2 hkj hL52_lt hcan52 rfl
  rw [hc_r, below (c := 8) 8 (by decide +kernel) (by omega)] at t1
  refine ExecReach.trans (ExecReach.of_steps t1) fun s1 h1 => ?_
  by_cases hm : m < 8
  · simp only [ccVal, hm, decide_true, ↓reduceIte, hL52] at h1
    have hpos52 : k51 + asmLen [.lbl 51, .ins (alu64ri32 .cmp rcx 8), .jcc .b 52,
        .ins (mov64mr rdx 0 rax), .ins (alu64ri32 .add rdx 8), .ins (alu64ri32 .sub rcx 8), .jmp 51] =
        k51 + (alu64ri32 .cmp rcx 8).length + 6 + (mov64mr rdx 0 rax).length +
        (alu64ri32 .add rdx 8).length + (alu64ri32 .sub rcx 8).length + 5 := by
      simp only [asmLen, List.map, List.sum_cons, List.sum_nil, Asm.len]; omega
    rw [hpos52] at h1
    have hLen : (alu64ri32 .cmp rcx 0).length + 6 + (alu64rr .add rdx rcx).length +
        (mov64mr rdx (-8) rax).length = 17 := by decide +kernel
    have ht := fill_jcc_step' z h1 (cc := .e) (l := lDone)
      (fun _ _ _ _ is => by
        have st := K.cmp64ri is rcx 0 _ (h1.bytes z ct) rfl
        rw [Nat.add_assoc] at st; exact st) cj
      (by simp only [asmLen, List.map, List.sum_cons, List.sum_nil, Asm.len] at hk51; omega)
      (by rw [hdone, hL52, hpos52]; simp only [asmLen, List.map, List.sum_cons, List.sum_nil, Asm.len] at hk51; omega)
      hcanD rfl
    rw [hc_r, same (c := 0) 0 (by decide +kernel) (by omega)] at ht
    refine ExecReach.trans (ExecReach.of_steps ht) fun sT hT => ?_
    by_cases hz : m = 0
    · simp only [ccVal, hz, decide_true, ↓reduceIte] at hT
      refine ExecReach.refl ⟨_, Keep.refl _ _, hT.mono ?_ rfl fun j hj _ => by omega⟩
      rw [hdone, hL52, hpos52]
      simp only [asmLen, List.map, List.sum_cons, List.sum_nil, Asm.len]; omega
    simp only [ccVal, hz, decide_false, Bool.false_eq_true, ↓reduceIte] at hT
    refine ExecReach.trans (ExecReach.of_steps (hT.reg fun _ _ _ _ is => by
      have st := K.add64rr is rdx rcx _ (hT.bytes z c7) rfl
      rw [hd, hc_r, addr_plus hi, show (3 : Nat) = (alu64rr .add rdx rcx).length from rfl, Nat.add_assoc] at st
      exact st.mono fun _ h => ⟨_, _, _, h⟩)) fun s2 h2 => ?_
    have hset := h2.set8 z rdx (-8) (n - 8) (b := b)
      (by rw [gprs_get_set_ne _ (by decide)]; exact hb) hv (by omega)
      (by rw [gprs_get_set_self]; exact addr_down (c := 8) (by decide +kernel) (by omega)) c8
    refine ExecReach.of_steps (hset.mono fun s3 h3 => ⟨_, keep_set (Keep.refl _ _) (by simp), h3.mono ?_ rfl fun j hj _ => by omega⟩)
    simp only [asmLen, List.map, List.sum_cons, List.sum_nil, Asm.len]; omega
  · simp only [ccVal, hm, decide_false, Bool.false_eq_true, ↓reduceIte] at h1
    have hset := h1.set8 z rdx 0 i (b := b) hb hv (by omega)
      (by rw [hd]; exact addr_up (c := 0) (by decide +kernel) rfl) c3
    refine ExecReach.trans (ExecReach.of_steps hset) fun s2 h2 => ?_
    have h2' := h2.mono (k' := J + (k51 + (alu64ri32 .cmp rcx 8).length + 6 + (mov64mr rdx 0 rax).length)) (by omega) rfl (fun _ _ h => h)
    refine ExecReach.trans (ExecReach.of_steps (h2'.reg fun _ _ _ _ is => by
      have st := K.add64ri is rdx 8 _ (h2'.bytes z c4) rfl
      rw [hd, addr_up (c := 8) (by decide +kernel) rfl, Nat.add_assoc] at st
      exact st.mono fun _ h => ⟨_, _, _, h⟩)) fun s3 h3 => ?_
    refine ExecReach.trans (ExecReach.of_steps (h3.reg fun _ _ _ _ is => by
      have st := K.sub64ri is rcx 8 _ (h3.bytes z c5) rfl
      rw [gprs_get_set_ne _ (by decide), hc_r, ofNat_minus (c := 8) (b := m - 8) (by decide +kernel) (by omega), Nat.add_assoc] at st
      exact st.mono fun _ h => ⟨_, _, _, h⟩)) fun s4 h4 => ?_
    have hkj2 : k51 + (alu64ri32 .cmp rcx 8).length + 6 + (mov64mr rdx 0 rax).length +
        (alu64ri32 .add rdx 8).length + (alu64ri32 .sub rcx 8).length + 5 < 2 ^ 30 := by
      simp only [asmLen, List.map, List.sum_cons, List.sum_nil, Asm.len] at hk51; omega
    refine ExecReach.trans (ExecReach.of_steps (fill_jmp_step z h4 c6 hkj2 (by rw [hL51]; omega) hcan51)) fun s5 h5 => ?_
    rw [hL51] at h5
    have kstep : Keep [rax, rcx, rdx, rbx] g ((g.set rdx (D.add (i + 8))).set rcx (BitVec.ofNat 64 (m - 8))) :=
      keep_set (keep_set (Keep.refl _ _) (by simp)) (by simp)
    refine (ih (m - 8) (by omega) (i + 8) s5 _ (by omega) (h5.mono rfl rfl fun j _ hj => by omega)
      (by rw [gprs_get_set_ne _ (by decide), gprs_get_set_self]) (gprs_get_set_self _ _ _)
      (by rw [gprs_get_set_ne _ (by decide), gprs_get_set_ne _ (by decide)]; exact hb)).mono fun s' ⟨g', kg', hf'⟩ =>
      ⟨g', kstep.trans kg', hf'⟩

private theorem setFill_loop32 (z : FillOk prof s0 e (ImgSlice img) D n) (hv : ∀ i, i < n → val i = b)
    (h8 : 8 ≤ n) (hn : n < 2750) (k50 : Nat)
    (hL50 : L 50 = k50)
    (hL51 : L 51 = k50 + asmLen ([.lbl 50, .ins (alu64ri32 .cmp rcx 32), .jcc .b 51] ++
      set8 0 ++ set8 8 ++ set8 16 ++ set8 24 ++ [.ins (alu64ri32 .add rdx 32), .ins (alu64ri32 .sub rcx 32), .jmp 50]))
    (hL52 : L 52 = L 51 + asmLen [.lbl 51, .ins (alu64ri32 .cmp rcx 8), .jcc .b 52,
      .ins (mov64mr rdx 0 rax), .ins (alu64ri32 .add rdx 8), .ins (alu64ri32 .sub rcx 8), .jmp 51])
    (hk50 : k50 + asmLen (([.lbl 50, .ins (alu64ri32 .cmp rcx 32), .jcc .b 51] ++
      set8 0 ++ set8 8 ++ set8 16 ++ set8 24 ++ [.ins (alu64ri32 .add rdx 32), .ins (alu64ri32 .sub rcx 32), .jmp 50]) ++
      [.lbl 51, .ins (alu64ri32 .cmp rcx 8), .jcc .b 52,
       .ins (mov64mr rdx 0 rax), .ins (alu64ri32 .add rdx 8), .ins (alu64ri32 .sub rcx 8), .jmp 51,
       .lbl 52, .ins (alu64ri32 .cmp rcx 0), .jcc .e lDone, .ins (alu64rr .add rdx rcx), .ins (mov64mr rdx (-8) rax)]) < 2 ^ 30)
    (hcan50 : Addr.canonical prof.feat.la57 (e.add (J + L 50)) = true)
    (hcan51 : Addr.canonical prof.feat.la57 (e.add (J + L 51)) = true)
    (hdone : L lDone = L 52 + 17)
    (hcanD : Addr.canonical prof.feat.la57 (e.add (J + L lDone)) = true)
    (hcan52 : Addr.canonical prof.feat.la57 (e.add (J + L 52)) = true)
    (hc : AsmAt img off L J k50 (([.lbl 50, .ins (alu64ri32 .cmp rcx 32), .jcc .b 51] ++
      set8 0 ++ set8 8 ++ set8 16 ++ set8 24 ++ [.ins (alu64ri32 .add rdx 32), .ins (alu64ri32 .sub rcx 32), .jmp 50]) ++
      [.lbl 51, .ins (alu64ri32 .cmp rcx 8), .jcc .b 52,
       .ins (mov64mr rdx 0 rax), .ins (alu64ri32 .add rdx 8), .ins (alu64ri32 .sub rcx 8), .jmp 51,
       .lbl 52, .ins (alu64ri32 .cmp rcx 0), .jcc .e lDone, .ins (alu64rr .add rdx rcx), .ins (mov64mr rdx (-8) rax)])) :
    ∀ (m i : Nat) (s : State) (g : Gprs),
      i + m = n → Fill s0 e D n val (J + k50) g (fun j => j < i) s →
      g.get rdx = D.add i → g.get rcx = BitVec.ofNat 64 m → Splat b (g.get rax) →
      ExecReach prof s (fun s' => ∃ g', Keep [rax, rcx, rdx, rbx] g g' ∧
        Fill s0 e D n val (J + (k50 + asmLen (([.lbl 50, .ins (alu64ri32 .cmp rcx 32), .jcc .b 51] ++
          set8 0 ++ set8 8 ++ set8 16 ++ set8 24 ++ [.ins (alu64ri32 .add rdx 32), .ins (alu64ri32 .sub rcx 32), .jmp 50]) ++
          [.lbl 51, .ins (alu64ri32 .cmp rcx 8), .jcc .b 52,
           .ins (mov64mr rdx 0 rax), .ins (alu64ri32 .add rdx 8), .ins (alu64ri32 .sub rcx 8), .jmp 51,
           .lbl 52, .ins (alu64ri32 .cmp rcx 0), .jcc .e lDone, .ins (alu64rr .add rdx rcx), .ins (mov64mr rdx (-8) rax)]))) g' (fun _ => True) s') := by
  rw [asmAt_append] at hc
  obtain ⟨hc50, hc51⟩ := hc
  rw [asmLen_append] at hk50
  unfold set8 at hc50
  simp only [List.append_assoc, List.cons_append, List.nil_append] at hc50
  rw [asmAt_cons_lbl, asmAt_cons_ins, asmAt_cons_jcc, asmAt_cons_ins, asmAt_cons_ins,
      asmAt_cons_ins, asmAt_cons_ins, asmAt_cons_ins, asmAt_cons_ins, asmAt_cons_jmp] at hc50
  obtain ⟨c1, c2, cs0, cs1, cs2, cs3, ca1, ca2, cjmp, -⟩ := hc50
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
  intro i s g hi h0 hd hc_r hb
  have hkj : k50 + (alu64ri32 .cmp rcx 32).length + 6 < 2 ^ 30 := by
    unfold set8 at hk50; simp only [List.append_assoc, List.cons_append, List.nil_append,
      asmLen, List.map, List.sum_cons, List.sum_nil, Asm.len] at hk50; omega
  have hL51_lt : L 51 < 2 ^ 30 := by rw [hL51]; omega
  have t1 := fill_jcc_step' z h0 (cc := .b) (l := 51)
    (fun _ _ _ _ is => by
      have st := K.cmp64ri is rcx 32 _ (h0.bytes z c1) rfl
      rw [Nat.add_assoc] at st; exact st) c2 hkj hL51_lt hcan51 rfl
  rw [hc_r, below (c := 32) 32 (by decide +kernel) (by omega)] at t1
  refine ExecReach.trans (ExecReach.of_steps t1) fun s1 h1 => ?_
  by_cases hm : m < 32
  · simp only [ccVal, hm, decide_true, ↓reduceIte, hL51] at h1
    rw [← hL51] at hc51
    have h8_run := setFill_loop8 z hv h8 hn (L 51) rfl hL52 (by rw [hL51]; omega) hcan51 hdone hcanD hcan52 hc51
      m i s1 g hi (by rw [← hL51] at h1; exact h1) hd hc_r hb
    have hlen_app := asmLen_append ([.lbl 50, .ins (alu64ri32 .cmp rcx 32), .jcc .b 51] ++
      set8 0 ++ set8 8 ++ set8 16 ++ set8 24 ++ [.ins (alu64ri32 .add rdx 32), .ins (alu64ri32 .sub rcx 32), .jmp 50])
      [.lbl 51, .ins (alu64ri32 .cmp rcx 8), .jcc .b 52,
       .ins (mov64mr rdx 0 rax), .ins (alu64ri32 .add rdx 8), .ins (alu64ri32 .sub rcx 8), .jmp 51,
       .lbl 52, .ins (alu64ri32 .cmp rcx 0), .jcc .e lDone, .ins (alu64rr .add rdx rcx), .ins (mov64mr rdx (-8) rax)]
    exact h8_run.mono fun s' ⟨g', kg', hf'⟩ => ⟨g', kg', hf'.mono (by rw [hlen_app, hL51]; omega) rfl (fun _ _ h => h)⟩
  · simp only [ccVal, hm, decide_false, Bool.false_eq_true, ↓reduceIte] at h1
    refine ExecReach.trans (ExecReach.of_steps (h1.set8 z rdx 0 i (b := b) hb hv (by omega)
      (by rw [hd]; exact addr_up (c := 0) (by decide +kernel) rfl) cs0)) fun s2 h2 => ?_
    have h2' := h2.mono (k' := J + (k50 + (alu64ri32 .cmp rcx 32).length + 6 + (mov64mr rdx 0 rax).length)) (by omega) rfl (fun _ _ h => h)
    refine ExecReach.trans (ExecReach.of_steps (h2'.set8 z rdx 8 (i + 8) (b := b) hb hv (by omega)
      (by rw [hd]; exact addr_up (c := 8) (by decide +kernel) rfl) cs1)) fun s3 h3 => ?_
    have h3' := h3.mono (k' := J + (k50 + (alu64ri32 .cmp rcx 32).length + 6 + (mov64mr rdx 0 rax).length + (mov64mr rdx 8 rax).length)) (by omega) rfl (fun _ _ h => h)
    refine ExecReach.trans (ExecReach.of_steps (h3'.set8 z rdx 16 (i + 16) (b := b) hb hv (by omega)
      (by rw [hd]; exact addr_up (c := 16) (by decide +kernel) rfl) cs2)) fun s4 h4 => ?_
    have h4' := h4.mono (k' := J + (k50 + (alu64ri32 .cmp rcx 32).length + 6 + (mov64mr rdx 0 rax).length + (mov64mr rdx 8 rax).length + (mov64mr rdx 16 rax).length)) (by omega) rfl (fun _ _ h => h)
    refine ExecReach.trans (ExecReach.of_steps (h4'.set8 z rdx 24 (i + 24) (b := b) hb hv (by omega)
      (by rw [hd]; exact addr_up (c := 24) (by decide +kernel) rfl) cs3)) fun s5 h5 => ?_
    have h5' := h5.mono (k' := J + (k50 + (alu64ri32 .cmp rcx 32).length + 6 + (mov64mr rdx 0 rax).length + (mov64mr rdx 8 rax).length + (mov64mr rdx 16 rax).length + (mov64mr rdx 24 rax).length)) (by omega) rfl (fun j _ hj => by omega)
    refine ExecReach.trans (ExecReach.of_steps (h5'.reg fun _ _ _ _ is => by
      have st := K.add64ri is rdx 32 _ (h5'.bytes z ca1) rfl
      rw [hd, addr_up (c := 32) (by decide +kernel) rfl, Nat.add_assoc] at st
      exact st.mono fun _ h => ⟨_, _, _, h⟩)) fun s6 h6 => ?_
    refine ExecReach.trans (ExecReach.of_steps (h6.reg fun _ _ _ _ is => by
      have st := K.sub64ri is rcx 32 _ (h6.bytes z ca2) rfl
      rw [gprs_get_set_ne _ (by decide), hc_r, ofNat_minus (c := 32) (b := m - 32) (by decide +kernel) (by omega), Nat.add_assoc] at st
      exact st.mono fun _ h => ⟨_, _, _, h⟩)) fun s7 h7 => ?_
    have hkj2 : k50 + (alu64ri32 .cmp rcx 32).length + 6 + (mov64mr rdx 0 rax).length + (mov64mr rdx 8 rax).length +
        (mov64mr rdx 16 rax).length + (mov64mr rdx 24 rax).length + (alu64ri32 .add rdx 32).length +
        (alu64ri32 .sub rcx 32).length + 5 < 2 ^ 30 := by
      unfold set8 at hk50; simp only [List.append_assoc, List.cons_append, List.nil_append,
        asmLen, List.map, List.sum_cons, List.sum_nil, Asm.len] at hk50; omega
    refine ExecReach.trans (ExecReach.of_steps (fill_jmp_step z h7 cjmp hkj2 (by rw [hL50]; omega) hcan50)) fun s8 h8_s => ?_
    rw [hL50] at h8_s
    have kstep : Keep [rax, rcx, rdx, rbx] g ((g.set rdx (D.add (i + 32))).set rcx (BitVec.ofNat 64 (m - 32))) :=
      keep_set (keep_set (Keep.refl _ _) (by simp)) (by simp)
    refine (ih (m - 32) (by omega) (i + 32) s8 _ (by omega) (h8_s.mono rfl rfl fun j _ hj => by omega)
      (by rw [gprs_get_set_ne _ (by decide), gprs_get_set_self]) (gprs_get_set_self _ _ _)
      (by rw [gprs_get_set_ne _ (by decide), gprs_get_set_ne _ (by decide)]; exact hb)).mono fun s' ⟨g', kg', hf'⟩ =>
      ⟨g', kstep.trans kg', hf'⟩

/-- **Compositional `setFill_asm_run`** (`8 ≤ n < 2750`). -/
theorem setFill_asm_run (z : FillOk prof s0 e (ImgSlice img) D n)
    (hv : ∀ i, i < n → val i = (g.get rsi).setWidth 8) (h8 : 8 ≤ n) (hn : n < 2750)
    (hc : AsmAt img off L J k setFill) (hk : k + asmLen setFill < 2 ^ 30)
    (hL50 : L 50 = k + asmLen [.ins (mov64rr rax rsi), .ins (alu32ri32 .and rax 255),
      .ins (mov64ri rcx 0x0101010101010101), .ins (imul64rr rax rcx), .ins (mov64rr rcx r8)])
    (hL51 : L 51 = L 50 + asmLen ([.lbl 50, .ins (alu64ri32 .cmp rcx 32), .jcc .b 51] ++
      set8 0 ++ set8 8 ++ set8 16 ++ set8 24 ++ [.ins (alu64ri32 .add rdx 32), .ins (alu64ri32 .sub rcx 32), .jmp 50]))
    (hL52 : L 52 = L 51 + asmLen [.lbl 51, .ins (alu64ri32 .cmp rcx 8), .jcc .b 52,
      .ins (mov64mr rdx 0 rax), .ins (alu64ri32 .add rdx 8), .ins (alu64ri32 .sub rcx 8), .jmp 51])
    (hcan50 : Addr.canonical prof.feat.la57 (e.add (J + L 50)) = true)
    (hcan51 : Addr.canonical prof.feat.la57 (e.add (J + L 51)) = true)
    (hdone : L lDone = L 52 + 17)
    (hcanD : Addr.canonical prof.feat.la57 (e.add (J + L lDone)) = true)
    (hcan52 : Addr.canonical prof.feat.la57 (e.add (J + L 52)) = true)
    (hd : g.get rdx = D.add 0) (hr8 : g.get r8 = BitVec.ofNat 64 n)
    (h0 : Fill s0 e D n val (J + k) g (fun _ => False) s) :
    ExecReach prof s (fun s' => ∃ g', Keep [rax, rcx, rdx, rbx] g g' ∧
      Fill s0 e D n val (J + (k + asmLen setFill)) g' (fun _ => True) s') := by
  let preAsm : List Asm := [.ins (mov64rr rax rsi), .ins (alu32ri32 .and rax 255),
    .ins (mov64ri rcx 0x0101010101010101), .ins (imul64rr rax rcx), .ins (mov64rr rcx r8)]
  let loopAsm : List Asm := ([.lbl 50, .ins (alu64ri32 .cmp rcx 32), .jcc .b 51] ++
    set8 0 ++ set8 8 ++ set8 16 ++ set8 24 ++ [.ins (alu64ri32 .add rdx 32), .ins (alu64ri32 .sub rcx 32), .jmp 50]) ++
    [.lbl 51, .ins (alu64ri32 .cmp rcx 8), .jcc .b 52,
     .ins (mov64mr rdx 0 rax), .ins (alu64ri32 .add rdx 8), .ins (alu64ri32 .sub rcx 8), .jmp 51,
     .lbl 52, .ins (alu64ri32 .cmp rcx 0), .jcc .e lDone, .ins (alu64rr .add rdx rcx), .ins (mov64mr rdx (-8) rax)]
  have hsf : setFill = preAsm ++ loopAsm := by unfold setFill set8; rfl
  rw [hsf, asmAt_append] at hc
  obtain ⟨hpre, hloop⟩ := hc
  rw [hsf, asmLen_append] at hk ⊢
  dsimp only [preAsm] at hpre
  rw [asmAt_cons_ins, asmAt_cons_ins, asmAt_cons_ins, asmAt_cons_ins, asmAt_cons_ins] at hpre
  obtain ⟨c1, c2, c3, c4, c5, -⟩ := hpre
  have l1 : (mov64rr rax rsi).length = 3 := rfl
  have l4 : (imul64rr rax rcx).length = 4 := rfl
  have l5 : (mov64rr rcx r8).length = 3 := rfl
  refine ExecReach.trans (ExecReach.of_steps (h0.reg fun _ _ _ _ is => by
    have st := K.mov64rr is rax rsi _ (h0.bytes z c1) rfl
    rw [← l1, Nat.add_assoc] at st; exact st.mono fun _ h => ⟨_, _, _, h⟩)) fun s1 h1 => ?_
  refine ExecReach.trans (ExecReach.of_steps (h1.reg fun _ _ _ _ is => by
    have st := K.and32ri is rax 255 _ (h1.bytes z c2) rfl
    rw [gprs_get_set_self, Nat.add_assoc] at st; exact st.mono fun _ h => ⟨_, _, _, h⟩)) fun s2 h2 => ?_
  refine ExecReach.trans (ExecReach.of_steps (h2.reg fun _ _ _ _ is => by
    have st := X64Adequacy.KX.mov64ri is rcx 0x0101010101010101 _ (h2.bytes z c3) rfl
    rw [Nat.add_assoc] at st; exact st.mono fun _ h => ⟨_, _, _, h⟩)) fun s3 h3 => ?_
  refine ExecReach.trans (ExecReach.of_steps (h3.reg fun mem vec cf zf is => by
    have hc4 := h3.bytes z c4
    rw [← show s3.cpu.rip = e.add _ from is.rip] at hc4
    refine (step_imul64rr prof s3 rax rcx is.tf hc4).mono fun s' h' => ⟨vec, s'.cpu.rflags.cf, s'.cpu.rflags.zf, ?_⟩
    have had := h'.acdf_eq; simp only [Prod.mk.injEq] at had
    refine ⟨by rw [h'.rip_eq, is.rip, addr_add_add, ← l4, Nat.add_assoc], by rw [h'.gprs_eq, is.gpr]; dsimp only,
      by rw [h'.proc_eq]; exact is.mem, h'.vec_eq.trans is.vec, rfl, rfl, h'.tf_false,
      had.1.trans is.ac, had.2.trans is.df, h'.pkru_eq.trans is.pkru, by rw [h'.thread_eq]; exact is.shstk⟩)) fun s4 h4 => ?_
  refine ExecReach.trans (ExecReach.of_steps (h4.reg fun _ _ _ _ is => by
    have st := K.mov64rr is rcx r8 _ (h4.bytes z c5) rfl
    rw [← l5, Nat.add_assoc] at st; exact st.mono fun _ h => ⟨_, _, _, h⟩)) fun s5 h5 => ?_
  have hpos5 : k + (mov64rr rax rsi).length + (alu32ri32 .and rax 255).length +
      (mov64ri rcx 0x0101010101010101).length + (imul64rr rax rcx).length + (mov64rr rcx r8).length =
      k + asmLen preAsm := by
    simp only [preAsm, asmLen, List.map, List.sum_cons, List.sum_nil, Asm.len]; omega
  have h5' := h5.mono (k' := J + (k + asmLen preAsm)) (done' := fun j => j < 0) (by omega) rfl (fun _ _ h => (Nat.not_lt_zero _ h).elim)
  let g5 := (((((g.set rax (g.get rsi)).set rax (setWidth 64 (setWidth 32 (g.get rsi) &&& Int32.toBitVec 255))).set rcx
        (UInt64.toBitVec 0x0101010101010101)).set rax
          ((((g.set rax (g.get rsi)).set rax (setWidth 64 (setWidth 32 (g.get rsi) &&& Int32.toBitVec 255))).set rcx
            (UInt64.toBitVec 0x0101010101010101)).get rax *
           (((g.set rax (g.get rsi)).set rax (setWidth 64 (setWidth 32 (g.get rsi) &&& Int32.toBitVec 255))).set rcx
            (UInt64.toBitVec 0x0101010101010101)).get rcx)).set rcx
        (((((g.set rax (g.get rsi)).set rax (setWidth 64 (setWidth 32 (g.get rsi) &&& Int32.toBitVec 255))).set rcx
          (UInt64.toBitVec 0x0101010101010101)).set rax
            ((((g.set rax (g.get rsi)).set rax (setWidth 64 (setWidth 32 (g.get rsi) &&& Int32.toBitVec 255))).set rcx
              (UInt64.toBitVec 0x0101010101010101)).get rax *
             (((g.set rax (g.get rsi)).set rax (setWidth 64 (setWidth 32 (g.get rsi) &&& Int32.toBitVec 255))).set rcx
              (UInt64.toBitVec 0x0101010101010101)).get rcx)).get r8))
  have k5 : Keep [rax, rcx, rdx, rbx] g g5 :=
    keep_set (keep_set (keep_set (keep_set (keep_set (Keep.refl _ _) (by simp)) (by simp)) (by simp)) (by simp)) (by simp)
  have hsp5 : Splat ((g.get rsi).setWidth 8) (g5.get rax) := by
    dsimp only [g5]
    rw [gprs_get_set_ne _ (by decide), gprs_get_set_self, gprs_get_set_ne _ (by decide),
        gprs_get_set_self, gprs_get_set_self]
    exact splat_mul (g.get rsi)
  have hdx5 : g5.get rdx = D.add 0 := by
    dsimp only [g5]
    rw [gprs_get_set_ne _ (by decide), gprs_get_set_ne _ (by decide), gprs_get_set_ne _ (by decide),
        gprs_get_set_ne _ (by decide), gprs_get_set_ne _ (by decide), hd]
  have hcx5 : g5.get rcx = BitVec.ofNat 64 n := by
    dsimp only [g5]
    rw [gprs_get_set_self, gprs_get_set_ne _ (by decide), gprs_get_set_ne _ (by decide),
        gprs_get_set_ne _ (by decide), gprs_get_set_ne _ (by decide), hr8]
  change L 50 = k + asmLen preAsm at hL50
  have hrun := setFill_loop32 z hv h8 hn (k + asmLen preAsm) hL50
    (by rw [hL51, hL50]) hL52 (by dsimp only [loopAsm] at hk; omega) hcan50 hcan51 hdone hcanD hcan52 hloop n 0 s5 g5 (by omega) h5' hdx5 hcx5 hsp5
  exact hrun.mono fun s' ⟨g', kg', hf'⟩ => ⟨g', k5.trans kg', hf'.mono (by dsimp only [loopAsm]; omega) rfl (fun _ _ h => h)⟩

end SetFillAsm

/-! ## 4. Compositional `cmpDiff_asm_run` (`8 ≤ n < 2750`) -/

section CmpDiffAsm

variable {prof : Profile} {s0 s : State} {img : ByteArray} {off : UInt32 → Nat} {L : Nat → Nat}
  {e A B : Addr} {M : ZellicX86.Memory → VecRegs → Prop} {n J k : Nat} {g : Gprs}

private theorem cmpDiff_found (C : ImgCode prof s0 img e M) (hM_mem : ∀ {mem vec}, M mem vec → mem = s0.proc.mm.mem)
    (hreadA : X86SpanPerm prof.feat s0 ⟨A, n⟩ .read) (hreadB : X86SpanPerm prof.feat s0 ⟨B, n⟩ .read)
    {k41 o : Nat} (hin : o + 8 ≤ n)
    (heq : ∀ j, j < o → s0.proc.mm.mem.readByte (A.add j) = s0.proc.mm.mem.readByte (B.add j))
    (hc : AsmAt img off L J k41 [.lbl 41, .ins (bsf64rr rcx rax), .ins (shift64imm .shr rcx 3),
      .ins (alu64rr .add rdx rcx), .ins (alu64rr .add rbx rcx),
      .ins (movzx8rm rax rdx 0), .ins (movzx8rm rcx rbx 0), .ins (alu64rr .sub rax rcx), .lbl 42])
    (h0 : At s0 e M (J + k41) g s)
    (hx : g.get rax = rd64 s0.proc.mm.mem (A.add o) ^^^ rd64 s0.proc.mm.mem (B.add o)) (hne : g.get rax ≠ 0)
    (hd : g.get rdx = A.add o) (hb : g.get rbx = B.add o) :
    ExecReach prof s (fun s' => ∃ g',
      At s0 e M (J + (k41 + asmLen [.lbl 41, .ins (bsf64rr rcx rax), .ins (shift64imm .shr rcx 3),
        .ins (alu64rr .add rdx rcx), .ins (alu64rr .add rbx rcx),
        .ins (movzx8rm rax rdx 0), .ins (movzx8rm rcx rbx 0), .ins (alu64rr .sub rax rcx), .lbl 42])) g' s' ∧
      Keep [rax, rcx, rdx, rbx] g g' ∧
      Diff (fun i => s0.proc.mm.mem.readByte (A.add i)) (fun i => s0.proc.mm.mem.readByte (B.add i)) n ((g'.get rax).setWidth 32)) := by
  have perm_eq : ∀ {t : State} {kt : Nat} {gt : Gprs}, At s0 e M kt gt t →
      ∀ {sp : HostSpan} {acc : Access}, X86SpanPerm prof.feat s0 sp acc → X86SpanPerm prof.feat t sp acc := by
    intro t kt gt ht sp acc hp' i hi
    obtain ⟨mem, vec, cf, zf, is, hM⟩ := ht; obtain ⟨hc', hk'⟩ := hp' i hi
    exact ⟨hc', by rw [is.mem, is.pkru, hM_mem hM]; exact hk'⟩
  rw [asmAt_cons_lbl, asmAt_cons_ins, asmAt_cons_ins, asmAt_cons_ins, asmAt_cons_ins,
      asmAt_cons_ins, asmAt_cons_ins, asmAt_cons_ins, asmAt_cons_lbl] at hc
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, -⟩ := hc
  have l1 : (bsf64rr rcx rax).length = 4 := rfl
  have l2 : (shift64imm .shr rcx 3).length = 4 := rfl
  have l3 : (alu64rr .add rdx rcx).length = 3 := rfl
  have l4 : (alu64rr .add rbx rcx).length = 3 := rfl
  have l7 : (alu64rr .sub rax rcx).length = 3 := rfl
  obtain ⟨hlow1, hlow2, hlow3⟩ := lowest_spec hne
  let q := lowestSetBit (g.get rax) / 8
  have hq : q < 8 := by show _ / 8 < 8; omega
  refine ExecReach.trans (ExecReach.of_steps (h0.reg fun _ _ _ _ is _ => by
    have st := bsf_step is rcx rax hne (C h0 c1)
    rw [← l1, Nat.add_assoc] at st; exact st)) fun s1 h1 => ?_
  refine ExecReach.trans (ExecReach.of_steps (h1.reg fun _ _ _ _ is _ => by
    have st := K.shift64imm is .shr rcx 3 _ (C h1 c2) rfl
    rw [gprs_get_set_self, ← l2, Nat.add_assoc] at st; exact st)) fun s2 h2 => ?_
  have e3 : evalX64Shift .shr (BitVec.ofNat 64 (lowestSetBit (g.get rax))) ((3 : UInt8).toNat % 64) = BitVec.ofNat 64 q := by
    show BitVec.ofNat 64 (lowestSetBit (g.get rax)) >>> 3 = _
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    show _ % _ / 2 ^ 3 = (_ / 8) % _; omega
  rw [e3] at h2
  refine ExecReach.trans (ExecReach.of_steps (h2.reg fun _ _ _ _ is _ => by
    have st := K.add64rr is rdx rcx _ (C h2 c3) rfl
    rw [gprs_get_set_self, gprs_get_set_ne _ (by decide), gprs_get_set_ne _ (by decide), hd, addr_plus rfl, ← l3, Nat.add_assoc] at st
    exact st.mono fun _ h => ⟨_, _, h⟩)) fun s3 h3 => ?_
  refine ExecReach.trans (ExecReach.of_steps (h3.reg fun _ _ _ _ is _ => by
    have st := K.add64rr is rbx rcx _ (C h3 c4) rfl
    have hcx3 : (((g.set rcx (BitVec.ofNat 64 (lowestSetBit (g.get rax)))).set rcx (BitVec.ofNat 64 q)).set rdx (A.add (o + q))).get rcx = BitVec.ofNat 64 q := by
      rw [gprs_get_set_ne _ (by decide), gprs_get_set_self]
    have hbx3 : (((g.set rcx (BitVec.ofNat 64 (lowestSetBit (g.get rax)))).set rcx (BitVec.ofNat 64 q)).set rdx (A.add (o + q))).get rbx = B.add o := by
      rw [gprs_get_set_ne _ (by decide), gprs_get_set_ne _ (by decide), gprs_get_set_ne _ (by decide), hb]
    rw [hbx3, hcx3, addr_plus rfl, ← l4, Nat.add_assoc] at st
    exact st.mono fun _ h => ⟨_, _, h⟩)) fun s4 h4 => ?_
  refine ExecReach.trans (ExecReach.of_steps (h4.reg fun mem _ cf zf is hM => by
    have hm := hM_mem hM
    have st := KY.movzx8rm is rax rdx 0 ⟨A, n⟩ (o + q) (C h4 c5) (perm_eq h4 hreadA) (show o + q + 1 ≤ n by omega)
      (by rw [gprs_get_set_ne _ (by decide), gprs_get_set_self]; exact addr_up (c := 0) (by decide +kernel) rfl)
    have e1 : ofBytesLE 8 (readBytes mem (A.add (o + q)) 1) = s0.proc.mm.mem.readByte (A.add (o + q)) := by
      rw [hm]; simp [readBytes, byteAddrs, ofBytesLE, addr_add_zero]
    rw [show Addr.add (HostSpan.base ⟨A, n⟩) (o + q) = A.add (o + q) from rfl, e1, Nat.add_assoc] at st
    exact st.mono fun _ h => ⟨cf, zf, h⟩)) fun s5 h5 => ?_
  refine ExecReach.trans (ExecReach.of_steps (h5.reg fun mem _ cf zf is hM => by
    have hm := hM_mem hM
    have st := KY.movzx8rm is rcx rbx 0 ⟨B, n⟩ (o + q) (C h5 c6) (perm_eq h5 hreadB) (show o + q + 1 ≤ n by omega)
      (by rw [gprs_get_set_ne _ (by decide), gprs_get_set_self]; exact addr_up (c := 0) (by decide +kernel) rfl)
    have e1 : ofBytesLE 8 (readBytes mem (B.add (o + q)) 1) = s0.proc.mm.mem.readByte (B.add (o + q)) := by
      rw [hm]; simp [readBytes, byteAddrs, ofBytesLE, addr_add_zero]
    rw [show Addr.add (HostSpan.base ⟨B, n⟩) (o + q) = B.add (o + q) from rfl, e1, Nat.add_assoc] at st
    exact st.mono fun _ h => ⟨cf, zf, h⟩)) fun s6 h6 => ?_
  refine ExecReach.of_steps ((h6.reg fun _ _ _ _ is _ => by
    have st := K.sub64rr is rax rcx _ (C h6 c7) rfl
    rw [gprs_get_set_self, gprs_get_set_ne _ (by decide), gprs_get_set_self, ← l7, Nat.add_assoc] at st
    exact st.mono fun _ h => ⟨_, _, h⟩).mono fun s7 h7 => ?_)
  refine ⟨_, h7.cast ?_ rfl,
    keep_set (keep_set (keep_set (keep_set (keep_set (keep_set (keep_set (Keep.refl _ _) (by simp)) (by simp)) (by simp)) (by simp)) (by simp)) (by simp)) (by simp),
    .inr ⟨o + q, by omega, fun j hj => ?_, fun heq' => ?_, ?_⟩⟩
  · simp only [asmLen, List.map, List.sum_cons, List.sum_nil, Asm.len, l1, l2, l3, l4, l7]; omega
  · by_cases hj' : j < o
    · exact heq j hj'
    · have h8 : j - o < 8 := by omega
      have := (byte_eq_iff (x := rd64 s0.proc.mm.mem (A.add o)) (y := rd64 s0.proc.mm.mem (B.add o)) (k := j - o)).mpr fun i hi => by
        rw [← hx]; exact hlow3 _ (by show 8 * (j - o) + i < lowestSetBit (g.get rax); omega)
      rw [word_byte _ _ h8, word_byte _ _ h8, addr_add_add, addr_add_add, show o + (j - o) = j by omega] at this
      exact this
  · have heq'' : s0.proc.mm.mem.readByte ((A.add o).add q) = s0.proc.mm.mem.readByte ((B.add o).add q) := by
      rw [addr_add_add, addr_add_add]; exact heq'
    rw [← word_byte _ _ hq, ← word_byte _ _ hq] at heq''
    have := byte_eq_iff.mp heq'' (lowestSetBit (g.get rax) % 8) (by omega)
    rw [← hx, show 8 * q + lowestSetBit (g.get rax) % 8 = lowestSetBit (g.get rax) by show 8 * (_ / 8) + _ = _; omega, hlow2] at this
    cases this
  · rw [gprs_get_set_self]; exact sub_bytes _ _

/-- **Compositional `cmpDiff_asm_run`** (`8 ≤ n < 2750`). -/
theorem cmpDiff_asm_run (C : ImgCode prof s0 img e M) (hM_mem : ∀ {mem vec}, M mem vec → mem = s0.proc.mm.mem)
    (hreadA : X86SpanPerm prof.feat s0 ⟨A, n⟩ .read) (hreadB : X86SpanPerm prof.feat s0 ⟨B, n⟩ .read)
    (h8 : 8 ≤ n) (hn : n < 2750)
    (hc : AsmAt img off L J k cmpDiff) (hk : k + asmLen cmpDiff < 2 ^ 30)
    (hL40 : L 40 = k + (mov64rr rcx r8).length)
    (hL41 : L 41 = L 40 + asmLen [.lbl 40, .ins (mov64rm rax rdx 0), .ins (xor64rm rax rbx 0), .jcc .ne 41,
      .ins (alu64ri32 .add rdx 8), .ins (alu64ri32 .add rbx 8), .ins (alu64ri32 .sub rcx 8),
      .ins (alu64ri32 .cmp rcx 8), .jcc .a 40,
      .ins (alu64rr .add rdx rcx), .ins (alu64rr .add rbx rcx),
      .ins (mov64rm rax rdx (-8)), .ins (xor64rm rax rbx (-8)), .jcc .e 42,
      .ins (alu64ri32 .sub rdx 8), .ins (alu64ri32 .sub rbx 8)])
    (hL42 : L 42 = k + asmLen cmpDiff)
    (hcan40 : Addr.canonical prof.feat.la57 (e.add (J + L 40)) = true)
    (hcan41 : Addr.canonical prof.feat.la57 (e.add (J + L 41)) = true)
    (hcan42 : Addr.canonical prof.feat.la57 (e.add (J + L 42)) = true)
    (hd : g.get rdx = A.add 0) (hb : g.get rbx = B.add 0) (hr8 : g.get r8 = BitVec.ofNat 64 n)
    (h0 : At s0 e M (J + k) g s) :
    ExecReach prof s (fun s' => ∃ g',
      At s0 e M (J + (k + asmLen cmpDiff)) g' s' ∧ Keep [rax, rcx, rdx, rbx] g g' ∧
      Diff (fun i => s0.proc.mm.mem.readByte (A.add i)) (fun i => s0.proc.mm.mem.readByte (B.add i)) n ((g'.get rax).setWidth 32)) := by
  have perm_eq : ∀ {t : State} {kt : Nat} {gt : Gprs}, At s0 e M kt gt t →
      ∀ {sp : HostSpan} {acc : Access}, X86SpanPerm prof.feat s0 sp acc → X86SpanPerm prof.feat t sp acc := by
    intro t kt gt ht sp acc hp' i hi
    obtain ⟨mem, vec, cf, zf, is, hM⟩ := ht; obtain ⟨hc', hk'⟩ := hp' i hi
    exact ⟨hc', by rw [is.mem, is.pkru, hM_mem hM]; exact hk'⟩
  let loop40 : List Asm := [.lbl 40, .ins (mov64rm rax rdx 0), .ins (xor64rm rax rbx 0), .jcc .ne 41,
      .ins (alu64ri32 .add rdx 8), .ins (alu64ri32 .add rbx 8), .ins (alu64ri32 .sub rcx 8),
      .ins (alu64ri32 .cmp rcx 8), .jcc .a 40,
      .ins (alu64rr .add rdx rcx), .ins (alu64rr .add rbx rcx),
      .ins (mov64rm rax rdx (-8)), .ins (xor64rm rax rbx (-8)), .jcc .e 42,
      .ins (alu64ri32 .sub rdx 8), .ins (alu64ri32 .sub rbx 8)]
  let tail41 : List Asm := [.lbl 41, .ins (bsf64rr rcx rax), .ins (shift64imm .shr rcx 3),
      .ins (alu64rr .add rdx rcx), .ins (alu64rr .add rbx rcx),
      .ins (movzx8rm rax rdx 0), .ins (movzx8rm rcx rbx 0), .ins (alu64rr .sub rax rcx), .lbl 42]
  have hcd : cmpDiff = [.ins (mov64rr rcx r8)] ++ loop40 ++ tail41 := rfl
  have hcd_len : asmLen cmpDiff = (mov64rr rcx r8).length + asmLen loop40 + asmLen tail41 := by
    rw [hcd, asmLen_append, asmLen_append]; simp only [asmLen, List.map, List.sum_cons, List.sum_nil, Asm.len]; omega
  rw [hcd, asmAt_append, asmAt_append] at hc
  obtain ⟨⟨hpre, hc40⟩, hc41⟩ := hc
  rw [asmAt_cons_ins] at hpre; obtain ⟨c0, -⟩ := hpre
  have hpreLen : asmLen [.ins (mov64rr rcx r8)] = (mov64rr rcx r8).length := by simp [asmLen, Asm.len]
  rw [hpreLen] at hc40
  change L 41 = L 40 + asmLen loop40 at hL41
  have h41_pos : k + asmLen ([.ins (mov64rr rcx r8)] ++ loop40) = L 41 := by
    rw [hL41, hL40, asmLen_append, hpreLen]; omega
  rw [h41_pos] at hc41
  have l0 : (mov64rr rcx r8).length = 3 := rfl
  refine ExecReach.trans (ExecReach.of_steps (h0.reg fun _ _ _ _ is _ => by
    have st := K.mov64rr is rcx r8 _ (C h0 c0) rfl
    rw [hr8, ← l0, Nat.add_assoc] at st; exact st.mono fun _ h => ⟨_, _, h⟩)) fun s1 h1 => ?_
  -- Loop invariant from L 40
  have hc40' := hc40
  dsimp only [loop40] at hc40'
  rw [asmAt_cons_lbl, asmAt_cons_ins, asmAt_cons_ins, asmAt_cons_jcc,
      asmAt_cons_ins, asmAt_cons_ins, asmAt_cons_ins, asmAt_cons_ins, asmAt_cons_jcc,
      asmAt_cons_ins, asmAt_cons_ins, asmAt_cons_ins, asmAt_cons_ins, asmAt_cons_jcc,
      asmAt_cons_ins, asmAt_cons_ins] at hc40'
  obtain ⟨cm1, cm2, cm3, ca1, ca2, ca3, cc1, cc2, ce1, ce2, ce3, ce4, ce5, cs1, cs2, -⟩ := hc40'
  have hloop : ∀ (m i : Nat) (t : State) (gt : Gprs),
      i + m = n → 8 ≤ m → (∀ j, j < i → s0.proc.mm.mem.readByte (A.add j) = s0.proc.mm.mem.readByte (B.add j)) →
      At s0 e M (J + L 40) gt t → gt.get rdx = A.add i → gt.get rbx = B.add i → gt.get rcx = BitVec.ofNat 64 m →
      ExecReach prof t (fun s' => ∃ g',
        At s0 e M (J + (k + asmLen cmpDiff)) g' s' ∧ Keep [rax, rcx, rdx, rbx] gt g' ∧
        Diff (fun j => s0.proc.mm.mem.readByte (A.add j)) (fun j => s0.proc.mm.mem.readByte (B.add j)) n ((g'.get rax).setWidth 32)) := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
    intro i t gt hi hm heq ht hdt hbt hct
    have up : ∀ {o : Nat}, o + 8 ≤ n → rd64 s0.proc.mm.mem (A.add o) ^^^ rd64 s0.proc.mm.mem (B.add o) = 0 →
        ∀ j, o ≤ j → j < o + 8 → s0.proc.mm.mem.readByte (A.add j) = s0.proc.mm.mem.readByte (B.add j) := by
      intro o _ hz j h1 h2
      have := (byte_eq_iff (x := rd64 s0.proc.mm.mem (A.add o)) (y := rd64 s0.proc.mm.mem (B.add o)) (k := j - o)).mpr fun q hq => by rw [hz]; simp
      rwa [word_byte _ _ (by omega), word_byte _ _ (by omega), addr_add_add, addr_add_add, show o + (j - o) = j by omega] at this
    rw [hL40] at ht
    refine ExecReach.trans (ExecReach.of_steps (ht.reg fun mem _ cf zf is hM => by
      have hm := hM_mem hM; subst hm
      have st := K.mov64rm is rax rdx 0 _ ⟨A, n⟩ i (C ht cm1) (perm_eq ht hreadA) (show i + 8 ≤ n by omega)
        (by rw [hdt]; exact addr_up (c := 0) (by decide +kernel) rfl) rfl
      rw [Nat.add_assoc] at st; exact st.mono fun _ h => ⟨cf, zf, h⟩)) fun t1 h1 => ?_
    have hkj1 : k + (mov64rr rcx r8).length + (mov64rm rax rdx 0).length + (xor64rm rax rbx 0).length + 6 < 2 ^ 30 := by
      rw [hcd_len] at hk; dsimp only [loop40] at hk
      simp only [asmLen, List.map, List.sum_cons, List.sum_nil, Asm.len] at hk; omega
    have hL41_lt : L 41 < 2 ^ 30 := by rw [hL41, hL40]; rw [hcd_len] at hk; omega
    have t1_step := at_jcc_step C h1 .ne 41
      (fun mem _ _ _ is hM => by
        have hm := hM_mem hM; subst hm
        have st := X64Adequacy.KX.xor64rm is rax rbx 0 _ ⟨B, n⟩ i (C h1 cm2) (perm_eq h1 hreadB) (show i + 8 ≤ n by omega)
          (by rw [gprs_get_set_ne _ (by decide), hbt]; exact addr_up (c := 0) (by decide +kernel) rfl) rfl
        rw [gprs_get_set_self, Nat.add_assoc] at st; exact st) cm3 hkj1 hL41_lt hcan41 rfl
    refine ExecReach.trans (ExecReach.of_steps t1_step) fun t2 h2 => ?_
    by_cases hz : rd64 s0.proc.mm.mem (A.add i) ^^^ rd64 s0.proc.mm.mem (B.add i) = 0
    case neg =>
      simp only [ccVal, beq_eq_false_iff_ne.mpr hz, Bool.not_false, ↓reduceIte] at h2
      have hfd := cmpDiff_found C hM_mem hreadA hreadB (o := i) (by omega) heq hc41 h2
        (gprs_get_set_self _ _ _) hz
        (by rw [gprs_get_set_ne _ (by decide), gprs_get_set_ne _ (by decide), hdt])
        (by rw [gprs_get_set_ne _ (by decide), gprs_get_set_ne _ (by decide), hbt])
      refine hfd.mono fun s' ⟨g', h', k', d'⟩ => ⟨g', h'.cast (by rw [hL41, hL40, hcd_len]; dsimp only [tail41]; omega) rfl,
        (keep_set (keep_set (Keep.refl _ _) (by simp)) (by simp)).trans k', d'⟩
    simp only [ccVal, beq_iff_eq.mpr hz, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h2
    have heq2 : ∀ j, j < i + 8 → s0.proc.mm.mem.readByte (A.add j) = s0.proc.mm.mem.readByte (B.add j) := fun j hj => by
      by_cases h : j < i
      · exact heq j h
      · exact up (by omega) hz j (by omega) hj
    refine ExecReach.trans (ExecReach.of_steps (h2.reg fun _ _ _ _ is _ => by
      have st := K.add64ri is rdx 8 _ (C h2 ca1) rfl
      rw [gprs_get_set_ne _ (by decide), gprs_get_set_ne _ (by decide), hdt, addr_up (c := 8) (by decide +kernel) rfl, Nat.add_assoc] at st
      exact st.mono fun _ h => ⟨_, _, h⟩)) fun t3 h3 => ?_
    refine ExecReach.trans (ExecReach.of_steps (h3.reg fun _ _ _ _ is _ => by
      have st := K.add64ri is rbx 8 _ (C h3 ca2) rfl
      rw [gprs_get_set_ne _ (by decide), gprs_get_set_ne _ (by decide), gprs_get_set_ne _ (by decide), hbt, addr_up (c := 8) (by decide +kernel) rfl, Nat.add_assoc] at st
      exact st.mono fun _ h => ⟨_, _, h⟩)) fun t4 h4 => ?_
    refine ExecReach.trans (ExecReach.of_steps (h4.reg fun _ _ _ _ is _ => by
      have st := K.sub64ri is rcx 8 _ (C h4 ca3) rfl
      rw [gprs_get_set_ne _ (by decide), gprs_get_set_ne _ (by decide), gprs_get_set_ne _ (by decide), gprs_get_set_ne _ (by decide),
          hct, ofNat_minus (c := 8) (b := m - 8) (by decide +kernel) (by omega), Nat.add_assoc] at st
      exact st.mono fun _ h => ⟨_, _, h⟩)) fun t5 h5 => ?_
    have hkj2 : k + (mov64rr rcx r8).length + (mov64rm rax rdx 0).length + (xor64rm rax rbx 0).length + 6 +
        (alu64ri32 .add rdx 8).length + (alu64ri32 .add rbx 8).length + (alu64ri32 .sub rcx 8).length +
        (alu64ri32 .cmp rcx 8).length + 6 < 2 ^ 30 := by
      rw [hcd_len] at hk; dsimp only [loop40] at hk
      simp only [asmLen, List.map, List.sum_cons, List.sum_nil, Asm.len] at hk; omega
    have t2_step := at_jcc_step C h5 .a 40
      (fun _ _ _ _ is _ => by
        have st := K.cmp64ri is rcx 8 _ (C h5 cc1) rfl
        rw [Nat.add_assoc] at st; exact st) cc2 hkj2 (by rw [hL40]; omega) hcan40 rfl
    rw [gprs_get_set_self, below (c := 8) 8 (by decide +kernel) (by omega),
        same (c := 8) 8 (by decide +kernel) (by omega), ccA] at t2_step
    refine ExecReach.trans (ExecReach.of_steps t2_step) fun t6 h6 => ?_
    have kstep : Keep [rax, rcx, rdx, rbx] gt
        (((((gt.set rax (rd64 s0.proc.mm.mem (A.add i))).set rax
          (rd64 s0.proc.mm.mem (A.add i) ^^^ rd64 s0.proc.mm.mem (B.add i))).set
          rdx (A.add (i + 8))).set rbx (B.add (i + 8))).set rcx (BitVec.ofNat 64 (m - 8))) :=
      keep_set (keep_set (keep_set (keep_set (keep_set (Keep.refl _ _) (by simp)) (by simp)) (by simp)) (by simp)) (by simp)
    by_cases hm' : 8 < m - 8
    · simp only [hm', decide_true, ↓reduceIte] at h6
      refine (ih (m - 8) (by omega) (i + 8) t6 _ (by omega) (by omega) heq2 h6
        (by rw [gprs_get_set_ne _ (by decide), gprs_get_set_ne _ (by decide), gprs_get_set_self])
        (by rw [gprs_get_set_ne _ (by decide), gprs_get_set_self]) (gprs_get_set_self _ _ _)).mono fun s' ⟨g', h', k', d'⟩ =>
        ⟨g', h', kstep.trans k', d'⟩
    · simp only [hm', decide_false, Bool.false_eq_true, ↓reduceIte] at h6
      refine ExecReach.trans (ExecReach.of_steps (h6.reg fun _ _ _ _ is _ => by
        have st := K.add64rr is rdx rcx _ (C h6 ce1) rfl
        rw [gprs_get_set_self, gprs_get_set_ne _ (by decide), gprs_get_set_ne _ (by decide), gprs_get_set_self,
            show A.add (i + 8) + BitVec.ofNat 64 (m - 8) = A.add n from addr_plus (by omega),
            show (3 : Nat) = (alu64rr .add rdx rcx).length from rfl, Nat.add_assoc] at st
        exact st.mono fun _ h => ⟨_, _, h⟩)) fun t7 h7 => ?_
      refine ExecReach.trans (ExecReach.of_steps (h7.reg fun _ _ _ _ is _ => by
        have st := K.add64rr is rbx rcx _ (C h7 ce2) rfl
        rw [gprs_get_set_ne _ (by decide), gprs_get_set_ne _ (by decide), gprs_get_set_self, gprs_get_set_ne _ (by decide),
            gprs_get_set_self, show B.add (i + 8) + BitVec.ofNat 64 (m - 8) = B.add n from addr_plus (by omega),
            show (3 : Nat) = (alu64rr .add rbx rcx).length from rfl, Nat.add_assoc] at st
        exact st.mono fun _ h => ⟨_, _, h⟩)) fun t8 h8_t => ?_
      refine ExecReach.trans (ExecReach.of_steps (h8_t.reg fun mem _ cf zf is hM => by
        have hm := hM_mem hM; subst hm
        have st := K.mov64rm is rax rdx (-8) _ ⟨A, n⟩ (n - 8) (C h8_t ce3) (perm_eq h8_t hreadA) (show n - 8 + 8 ≤ n by omega)
          (by rw [gprs_get_set_ne _ (by decide), gprs_get_set_self]; exact addr_down (c := 8) (by decide +kernel) (by omega)) rfl
        rw [Nat.add_assoc] at st; exact st.mono fun _ h => ⟨cf, zf, h⟩)) fun t9 h9 => ?_
      have hkj3 : k + (mov64rr rcx r8).length + (mov64rm rax rdx 0).length + (xor64rm rax rbx 0).length + 6 +
          (alu64ri32 .add rdx 8).length + (alu64ri32 .add rbx 8).length + (alu64ri32 .sub rcx 8).length +
          (alu64ri32 .cmp rcx 8).length + 6 + (alu64rr .add rdx rcx).length + (alu64rr .add rbx rcx).length +
          (mov64rm rax rdx (-8)).length + (xor64rm rax rbx (-8)).length + 6 < 2 ^ 30 := by
        rw [hcd_len] at hk; dsimp only [loop40] at hk
        simp only [asmLen, List.map, List.sum_cons, List.sum_nil, Asm.len] at hk; omega
      have t3_step := at_jcc_step C h9 .e 42
        (fun mem _ _ _ is hM => by
          have hm := hM_mem hM; subst hm
          have st := X64Adequacy.KX.xor64rm is rax rbx (-8) _ ⟨B, n⟩ (n - 8) (C h9 ce4) (perm_eq h9 hreadB) (show n - 8 + 8 ≤ n by omega)
            (by rw [gprs_get_set_ne _ (by decide), gprs_get_set_self]; exact addr_down (c := 8) (by decide +kernel) (by omega)) rfl
          rw [gprs_get_set_self, Nat.add_assoc] at st; exact st) ce5 hkj3 (by rw [hL42]; omega) hcan42 rfl
      refine ExecReach.trans (ExecReach.of_steps t3_step) fun t10 h10 => ?_
      have k10 : Keep [rax, rcx, rdx, rbx] gt
          (((((((((gt.set rax (rd64 s0.proc.mm.mem (A.add i))).set rax
            (rd64 s0.proc.mm.mem (A.add i) ^^^ rd64 s0.proc.mm.mem (B.add i))).set
            rdx (A.add (i + 8))).set rbx (B.add (i + 8))).set rcx (BitVec.ofNat 64 (m - 8))).set
            rdx (A.add n)).set rbx (B.add n)).set
            rax (rd64 s0.proc.mm.mem (A.add (n - 8)))).set
            rax (rd64 s0.proc.mm.mem (A.add (n - 8)) ^^^
                 rd64 s0.proc.mm.mem (B.add (n - 8)))) :=
        keep_set (keep_set (keep_set (keep_set kstep (by simp)) (by simp)) (by simp)) (by simp)
      by_cases hl : rd64 s0.proc.mm.mem (A.add (n - 8)) ^^^ rd64 s0.proc.mm.mem (B.add (n - 8)) = 0
      · simp only [ccVal, beq_iff_eq.mpr hl, ↓reduceIte, hL42] at h10
        refine ExecReach.refl ⟨_, h10, k10, .inl ⟨fun j hj => ?_, ?_⟩⟩
        · by_cases h : j < i + 8
          · exact heq2 j h
          · exact up (by omega) hl j (by omega) (by omega)
        · rw [gprs_get_set_self, hl]; rfl
      · simp only [ccVal, beq_eq_false_iff_ne.mpr hl, Bool.false_eq_true, ↓reduceIte] at h10
        have back : ∀ {X : Addr}, X.add n - (8 : Int32).toBitVec.signExtend 64 = X.add (n - 8) := fun {X} => by
          rw [show (8 : Int32).toBitVec.signExtend 64 = BitVec.ofNat 64 8 by decide +kernel,
              ← addr_plus (X := X) (show n - 8 + 8 = n by omega), BitVec.add_sub_cancel]
        refine ExecReach.trans (ExecReach.of_steps (h10.reg fun _ _ _ _ is _ => by
          have st := K.sub64ri is rdx 8 _ (C h10 cs1) rfl
          rw [gprs_get_set_ne _ (by decide), gprs_get_set_ne _ (by decide), gprs_get_set_ne _ (by decide),
              gprs_get_set_self, back, Nat.add_assoc] at st
          exact st.mono fun _ h => ⟨_, _, h⟩)) fun t11 h11 => ?_
        refine ExecReach.trans (ExecReach.of_steps (h11.reg fun _ _ _ _ is _ => by
          have st := K.sub64ri is rbx 8 _ (C h11 cs2) rfl
          rw [gprs_get_set_ne _ (by decide), gprs_get_set_ne _ (by decide), gprs_get_set_ne _ (by decide),
              gprs_get_set_self, back, Nat.add_assoc] at st
          exact st.mono fun _ h => ⟨_, _, h⟩)) fun t12 h12 => ?_
        have hpos41 : k + (mov64rr rcx r8).length + (mov64rm rax rdx 0).length + (xor64rm rax rbx 0).length + 6 +
            (alu64ri32 .add rdx 8).length + (alu64ri32 .add rbx 8).length + (alu64ri32 .sub rcx 8).length +
            (alu64ri32 .cmp rcx 8).length + 6 + (alu64rr .add rdx rcx).length + (alu64rr .add rbx rcx).length +
            (mov64rm rax rdx (-8)).length + (xor64rm rax rbx (-8)).length + 6 +
            (alu64ri32 .sub rdx 8).length + (alu64ri32 .sub rbx 8).length = L 41 := by
          rw [hL41, hL40]; dsimp only [loop40]; simp only [asmLen, List.map, List.sum_cons, List.sum_nil, Asm.len]; omega
        rw [hpos41] at h12
        have hfd := cmpDiff_found C hM_mem hreadA hreadB (o := n - 8) (by omega)
          (fun j hj => heq2 j (by omega)) hc41 h12
          (by rw [gprs_get_set_ne _ (by decide), gprs_get_set_ne _ (by decide), gprs_get_set_self]) hl
          (by rw [gprs_get_set_ne _ (by decide), gprs_get_set_self]) (gprs_get_set_self _ _ _)
        refine hfd.mono fun s' ⟨g', h', k', d'⟩ => ⟨g', h'.cast (by rw [hL41, hL40, hcd_len]; dsimp only [tail41]; omega) rfl,
          (keep_set (keep_set k10 (by simp)) (by simp)).trans k', d'⟩
  have h1' : At s0 e M (J + L 40) (g.set rcx (BitVec.ofNat 64 n)) s1 := h1.cast (by rw [hL40, l0]) rfl
  refine (hloop n 0 s1 _ (by omega) h8 (fun _ h => by omega) h1'
    (by rw [gprs_get_set_ne _ (by decide), hd]) (by rw [gprs_get_set_ne _ (by decide), hb])
    (gprs_get_set_self _ _ _)).mono fun s' ⟨g', h', k', d'⟩ =>
    ⟨g', h', (keep_set (Keep.refl _ _) (by simp)).trans k', d'⟩

end CmpDiffAsm

/-! ## 5. Compositional `copyMove_asm_run` (`0 < n < 2750`) -/

section CopyMoveAsm

variable {prof : Profile} {s0 s : State} {img : ByteArray} {off : UInt32 → Nat} {L : Nat → Nat}
  {e D S : Addr} {n J k : Nat} {val : Nat → Byte} {g : Gprs}

set_option maxHeartbeats 1200000 in
/-- Copy `n` bytes (`n < 2750`) via `X64MemRoutine.copyMove` on `AsmAt`, landing at `L lDone`. -/
theorem copyMove_asm_run (z : FillOk prof s0 e (ImgSlice img) D n) (hs : SrcOk prof s0 D S n val)
    (hn : n < 2750)
    (hc : AsmAt img off L J k copyMove) (hk : k + asmLen copyMove < 2 ^ 30)
    (hLd : L lDone = k + asmLen copyMove)
    (hL30 : L 30 = labelAt 30 k copyMove) (hL31 : L 31 = labelAt 31 k copyMove)
    (hL32 : L 32 = labelAt 32 k copyMove) (hL33 : L 33 = labelAt 33 k copyMove)
    (hL34 : L 34 = labelAt 34 k copyMove) (hL35 : L 35 = labelAt 35 k copyMove)
    (hL36 : L 36 = labelAt 36 k copyMove)
    (hcan : ∀ l ∈ [30, 31, 32, 33, 34, 35, 36, lDone], Addr.canonical prof.feat.la57 (e.add (J + L l)) = true)
    (hb : g.get rbx = S.add 0) (hd : g.get rdx = D.add 0) (hr8 : g.get r8 = BitVec.ofNat 64 n)
    (h0 : Fill s0 e D n val (J + k) g (fun _ => False) s) :
    ExecReach prof s (fun s' => ∃ g', Keep [rax, rcx, rdx, rbx] g g' ∧
      Fill s0 e D n val (J + L lDone) g' (fun _ => True) s') := by
  -- Split copyMove into its 7 blocks by label:
  let bHead : List Asm :=
    [.ins (alu64ri32 .cmp r8 128), .jcc .a 30, .ins (alu64ri32 .cmp r8 64), .jcc .a 31,
     .ins (alu64ri32 .cmp r8 32), .jcc .a 32, .ins (alu64ri32 .cmp r8 16), .jcc .a 33,
     .ins (alu64ri32 .cmp r8 8), .jcc .ae 34, .ins (mov64rr rcx r8)]
  let b35 : List Asm :=
    [.lbl 35, .ins (alu64ri32 .sub rcx 1), .jcc .b lDone,
     .ins (movzx8rm rax rbx 0), .ins (mov8mr rdx 0 rax),
     .ins (alu64ri32 .add rbx 1), .ins (alu64ri32 .add rdx 1), .jmp 35]
  let b34 : List Asm := .lbl 34 :: copy8 0 ++ toEnd r8 ++ copy8 (-8) ++ [.jmp lDone]
  let b33 : List Asm := .lbl 33 :: copy16 0 ++ toEnd r8 ++ copy16 (-16) ++ [.jmp lDone]
  let b32 : List Asm := .lbl 32 :: copy16 0 ++ copy16 16 ++ toEnd r8 ++ copy16 (-32) ++ copy16 (-16) ++ [.jmp lDone]
  let b31 : List Asm := .lbl 31 :: copy16 0 ++ copy16 16 ++ copy16 32 ++ copy16 48 ++ toEnd r8 ++
    copy16 (-64) ++ copy16 (-48) ++ copy16 (-32) ++ copy16 (-16) ++ [.jmp lDone]
  let b30a : List Asm := [.lbl 30, .ins (mov64rr rcx r8)]
  let b36 : List Asm := .lbl 36 :: copy16 0 ++ copy16 16 ++
    [.ins (alu64ri32 .add rbx 32), .ins (alu64ri32 .add rdx 32), .ins (alu64ri32 .sub rcx 32),
     .ins (alu64ri32 .cmp rcx 32), .jcc .a 36] ++ toEnd rcx ++ copy16 (-32) ++ copy16 (-16) ++ [.jmp lDone]
  have hcm : copyMove = bHead ++ b35 ++ b34 ++ b33 ++ b32 ++ b31 ++ b30a ++ b36 := by
    unfold copyMove copy16 copy8 toEnd; rfl
  -- Exact lengths of every block (all concrete constants!)
  have lHead : asmLen bHead = 56 := by decide +kernel
  have l35 : asmLen b35 = 29 := by decide +kernel
  have l34 : asmLen b34 = 25 := by decide +kernel
  have l33 : asmLen b33 = 25 := by decide +kernel
  have l32 : asmLen b32 = 41 := by decide +kernel
  have l31 : asmLen b31 = 73 := by decide +kernel
  have l30a : asmLen b30a = 3 := by decide +kernel
  have l36 : asmLen b36 = 63 := by decide +kernel
  have lAll : asmLen copyMove = 315 := by decide +kernel
  have hl35 : L 35 = k + 56 := by rw [hL35, ← Nat.zero_add k, labelAt_shift 35 0 k copyMove (by decide +kernel)]; have : labelAt 35 0 copyMove = 56 := (by decide +kernel); omega
  have hl34 : L 34 = k + 85 := by rw [hL34, ← Nat.zero_add k, labelAt_shift 34 0 k copyMove (by decide +kernel)]; have : labelAt 34 0 copyMove = 85 := (by decide +kernel); omega
  have hl33 : L 33 = k + 110 := by rw [hL33, ← Nat.zero_add k, labelAt_shift 33 0 k copyMove (by decide +kernel)]; have : labelAt 33 0 copyMove = 110 := (by decide +kernel); omega
  have hl32 : L 32 = k + 135 := by rw [hL32, ← Nat.zero_add k, labelAt_shift 32 0 k copyMove (by decide +kernel)]; have : labelAt 32 0 copyMove = 135 := (by decide +kernel); omega
  have hl31 : L 31 = k + 176 := by rw [hL31, ← Nat.zero_add k, labelAt_shift 31 0 k copyMove (by decide +kernel)]; have : labelAt 31 0 copyMove = 176 := (by decide +kernel); omega
  have hl30 : L 30 = k + 249 := by rw [hL30, ← Nat.zero_add k, labelAt_shift 30 0 k copyMove (by decide +kernel)]; have : labelAt 30 0 copyMove = 249 := (by decide +kernel); omega
  have hl36 : L 36 = k + 252 := by rw [hL36, ← Nat.zero_add k, labelAt_shift 36 0 k copyMove (by decide +kernel)]; have : labelAt 36 0 copyMove = 252 := (by decide +kernel); omega
  have hlD : L lDone = k + 315 := by rw [hLd, lAll]
  rw [lAll] at hk
  rw [hcm, asmAt_append, asmAt_append, asmAt_append, asmAt_append, asmAt_append, asmAt_append, asmAt_append] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨hcH, hc35⟩, hc34⟩, hc33⟩, hc32⟩, hc31⟩, hc30a⟩, hc36⟩ := hc
  rw [lHead] at hc35
  rw [asmLen_append, lHead, l35] at hc34
  rw [asmLen_append, asmLen_append, lHead, l35, l34] at hc33
  rw [asmLen_append, asmLen_append, asmLen_append, lHead, l35, l34, l33] at hc32
  rw [asmLen_append, asmLen_append, asmLen_append, asmLen_append, lHead, l35, l34, l33, l32] at hc31
  rw [asmLen_append, asmLen_append, asmLen_append, asmLen_append, asmLen_append, lHead, l35, l34, l33, l32, l31] at hc30a
  rw [asmLen_append, asmLen_append, asmLen_append, asmLen_append, asmLen_append, asmLen_append, lHead, l35, l34, l33, l32, l31, l30a] at hc36
  have hcanD := hcan lDone (by simp)
  -- Helper: copy16 at offset `o`
  have run_copy16 : ∀ {ko o : Nat} {disp : Int32} {gt : Gprs} {done : Nat → Prop} {t : State}
      (ha : o + 16 ≤ n) (hb' : gt.get rbx + disp.toBitVec.signExtend 64 = S.add o)
      (hd' : gt.get rdx + disp.toBitVec.signExtend 64 = D.add o)
      (hcc : AsmAt img off L J ko (copy16 disp))
      (hf : Fill s0 e D n val (J + ko) gt done t),
      ExecSteps prof 2 t (Fill s0 e D n val (J + (ko + asmLen (copy16 disp))) gt
        (fun j => done j ∨ (o ≤ j ∧ j < o + 16))) := by
    intro ko o disp gt done t ha hb' hd' hcc hf
    unfold copy16 at hcc; rw [asmAt_cons_ins, asmAt_cons_ins] at hcc
    obtain ⟨ca, cb, -⟩ := hcc
    have hst := hf.copy16 z hs rbx rdx disp o (by decide) (by decide) ha hb' hd' ca (by rwa [Nat.add_assoc])
    exact hst.mono fun _ h => h.mono (by unfold copy16; simp only [asmLen, List.map, List.sum_cons, List.sum_nil, Asm.len]; omega) rfl (fun _ _ h' => h')
  -- Dispatch header (5 comparisons):
  dsimp only [bHead] at hcH
  rw [asmAt_cons_ins, asmAt_cons_jcc, asmAt_cons_ins, asmAt_cons_jcc, asmAt_cons_ins, asmAt_cons_jcc,
      asmAt_cons_ins, asmAt_cons_jcc, asmAt_cons_ins, asmAt_cons_jcc, asmAt_cons_ins] at hcH
  obtain ⟨h1a, h1b, h2a, h2b, h3a, h3b, h4a, h4b, h5a, h5b, hmov, -⟩ := hcH
  have t1 := fill_jcc_step' z h0 (cc := .a) (l := 30)
    (fun _ _ _ _ is => by have st := K.cmp64ri is r8 128 _ (h0.bytes z h1a) rfl; rw [Nat.add_assoc] at st; exact st)
    h1b (by have : (alu64ri32 .cmp r8 128).length = 7 := rfl; omega) (by omega) (hcan 30 (by simp)) rfl
  rw [hr8, below (c := 128) 128 (by decide +kernel) (by omega), same (c := 128) 128 (by decide +kernel) (by omega), ccA] at t1
  refine ExecReach.trans (ExecReach.of_steps t1) fun s1 h1 => ?_
  by_cases n1 : 128 < n
  · -- Case n > 128: label 30 + big loop 36
    simp only [n1, decide_true, ↓reduceIte, hl30] at h1
    dsimp only [b30a] at hc30a; rw [asmAt_cons_lbl, asmAt_cons_ins] at hc30a; obtain ⟨cm30, -⟩ := hc30a
    refine ExecReach.trans (ExecReach.of_steps (h1.reg fun _ _ _ _ is => by
      have st := K.mov64rr is rcx r8 _ (h1.bytes z (by simpa [show k + (56 + 29 + 25 + 25 + 41 + 73) = k + 249 by omega] using cm30)) rfl
      rw [hr8, show (3 : Nat) = (mov64rr rcx r8).length from rfl, Nat.add_assoc] at st
      exact st.mono fun _ h => ⟨_, _, _, h⟩)) fun s2 h2 => ?_
    have h2' := h2.mono (k' := J + (k + 252)) (done' := fun j => j < 0) (by rw [show (mov64rr rcx r8).length = 3 from rfl]) rfl (fun _ _ h => (Nat.not_lt_zero _ h).elim)
    -- Loop 36: 32 bytes per iteration
    have hc36' : AsmAt img off L J (k + 252) b36 := by simpa [show k + (56 + 29 + 25 + 25 + 41 + 73 + 3) = k + 252 by omega] using hc36
    have hb36 : b36 = [.lbl 36] ++ copy16 0 ++ copy16 16 ++
        [.ins (alu64ri32 .add rbx 32), .ins (alu64ri32 .add rdx 32), .ins (alu64ri32 .sub rcx 32),
         .ins (alu64ri32 .cmp rcx 32), .jcc .a 36,
         .ins (alu64rr .add rbx rcx), .ins (alu64rr .add rdx rcx)] ++ copy16 (-32) ++ copy16 (-16) ++ [.jmp lDone] := by
      dsimp only [b36]; unfold toEnd; simp [List.append_assoc]
    rw [hb36, asmAt_append, asmAt_append, asmAt_append, asmAt_append, asmAt_append, asmAt_append] at hc36'
    obtain ⟨⟨⟨⟨⟨⟨-, hcp0⟩, hcp16⟩, hmid⟩, hcpM32⟩, hcpM16⟩, hjD⟩ := hc36'
    rw [asmAt_cons_ins, asmAt_cons_ins, asmAt_cons_ins, asmAt_cons_ins, asmAt_cons_jcc,
        asmAt_cons_ins, asmAt_cons_ins] at hmid
    obtain ⟨ca1, ca2, ca3, cc1, cc2, ce1, ce2, -⟩ := hmid
    rw [asmAt_cons_jmp] at hjD; obtain ⟨cjd, -⟩ := hjD
    have lcp0 : asmLen (copy16 0) = 6 := by decide +kernel
    have lcp16 : asmLen (copy16 16) = 8 := by decide +kernel
    have lcpM32 : asmLen (copy16 (-32)) = 8 := by decide +kernel
    have lcpM16 : asmLen (copy16 (-16)) = 8 := by decide +kernel
    have hloop36 : ∀ (m i : Nat) (t : State) (gt : Gprs),
        i + m = n → 32 < m → Fill s0 e D n val (J + (k + 252)) gt (fun j => j < i) t →
        gt.get rbx = S.add i → gt.get rdx = D.add i → gt.get rcx = BitVec.ofNat 64 m →
        ExecReach prof t (fun s' => ∃ g', Keep [rax, rcx, rdx, rbx] gt g' ∧ Fill s0 e D n val (J + L lDone) g' (fun _ => True) s') := by
      intro m
      induction m using Nat.strongRecOn with
      | ind m ih =>
      intro i t gt hi hm ht hbt hdt hct
      refine ExecReach.trans (ExecReach.of_steps (run_copy16 (o := i) (disp := 0) (by omega)
        (by rw [hbt]; exact addr_up (c := 0) (by decide +kernel) rfl)
        (by rw [hdt]; exact addr_up (c := 0) (by decide +kernel) rfl)
        (by simpa [asmLen, Asm.len] using hcp0) ht)) fun t1 h1 => ?_
      refine ExecReach.trans (ExecReach.of_steps (run_copy16 (o := i + 16) (disp := 16) (by omega)
        (by rw [hbt]; exact addr_up (c := 16) (by decide +kernel) rfl)
        (by rw [hdt]; exact addr_up (c := 16) (by decide +kernel) rfl)
        (by simpa [asmLen_append, lcp0, show asmLen [.lbl 36] = 0 from rfl] using hcp16)
        (h1.mono (by rw [lcp0, show (Asm.lbl 36).len = 0 from rfl]) rfl (fun _ _ h => h)))) fun t2 h2 => ?_
      have h2' := h2.mono (k' := J + (k + 252 + asmLen ([.lbl 36] ++ copy16 0 ++ copy16 16)))
        (by rw [asmLen_append, asmLen_append, lcp0, lcp16, show asmLen [.lbl 36] = 0 from rfl, show (Asm.lbl 36).len = 0 from rfl]) rfl (fun j _ hj => by omega)
      refine ExecReach.trans (ExecReach.of_steps (h2'.reg fun _ _ _ _ is => by
        have st := K.add64ri is rbx 32 _ (h2'.bytes z ca1) rfl
        rw [hbt, addr_up (c := 32) (by decide +kernel) rfl, Nat.add_assoc] at st; exact st.mono fun _ h => ⟨_, _, _, h⟩)) fun t3 h3 => ?_
      refine ExecReach.trans (ExecReach.of_steps (h3.reg fun _ _ _ _ is => by
        have st := K.add64ri is rdx 32 _ (h3.bytes z ca2) rfl
        rw [gprs_get_set_ne _ (by decide), hdt, addr_up (c := 32) (by decide +kernel) rfl, Nat.add_assoc] at st; exact st.mono fun _ h => ⟨_, _, _, h⟩)) fun t4 h4 => ?_
      refine ExecReach.trans (ExecReach.of_steps (h4.reg fun _ _ _ _ is => by
        have st := K.sub64ri is rcx 32 _ (h4.bytes z ca3) rfl
        rw [gprs_get_set_ne _ (by decide), gprs_get_set_ne _ (by decide), hct, ofNat_minus (c := 32) (b := m - 32) (by decide +kernel) (by omega), Nat.add_assoc] at st; exact st.mono fun _ h => ⟨_, _, _, h⟩)) fun t5 h5 => ?_
      have hkj36 : k + 252 + asmLen ([.lbl 36] ++ copy16 0 ++ copy16 16) +
          (alu64ri32 .add rbx 32).length + (alu64ri32 .add rdx 32).length + (alu64ri32 .sub rcx 32).length +
          (alu64ri32 .cmp rcx 32).length + 6 < 2 ^ 30 := by
        rw [asmLen_append, asmLen_append, lcp0, lcp16]
        have : (alu64ri32 .add rbx 32).length = 4 := rfl
        have : (alu64ri32 .add rdx 32).length = 4 := rfl
        have : (alu64ri32 .sub rcx 32).length = 4 := rfl
        have : (alu64ri32 .cmp rcx 32).length = 4 := rfl
        simp only [asmLen, List.map, List.sum_cons, List.sum_nil, Asm.len] at *; omega
      have t_j := fill_jcc_step' z h5 (cc := .a) (l := 36)
        (fun _ _ _ _ is => by have st := K.cmp64ri is rcx 32 _ (h5.bytes z cc1) rfl; rw [Nat.add_assoc] at st; exact st)
        cc2 hkj36 (by omega) (hcan 36 (by simp)) rfl
      rw [gprs_get_set_self, below (c := 32) 32 (by decide +kernel) (by omega),
          same (c := 32) 32 (by decide +kernel) (by omega), ccA] at t_j
      refine ExecReach.trans (ExecReach.of_steps t_j) fun t6 h6 => ?_
      have kstep : Keep [rax, rcx, rdx, rbx] gt
          (((gt.set rbx (S.add (i + 32))).set rdx (D.add (i + 32))).set rcx (BitVec.ofNat 64 (m - 32))) :=
        keep_set (keep_set (keep_set (Keep.refl _ _) (by simp)) (by simp)) (by simp)
      by_cases hm' : 32 < m - 32
      · simp only [hm', decide_true, ↓reduceIte, hl36] at h6
        refine (ih (m - 32) (by omega) (i + 32) t6 _ (by omega) hm' (h6.mono rfl rfl fun j _ hj => by omega)
          (by rw [gprs_get_set_ne _ (by decide), gprs_get_set_ne _ (by decide), gprs_get_set_self])
          (by rw [gprs_get_set_ne _ (by decide), gprs_get_set_self]) (gprs_get_set_self _ _ _)).mono fun s' ⟨g', kg', hf'⟩ =>
          ⟨g', kstep.trans kg', hf'⟩
      · simp only [hm', decide_false, Bool.false_eq_true, ↓reduceIte] at h6
        refine ExecReach.trans (ExecReach.of_steps (h6.reg fun _ _ _ _ is => by
          have st := K.add64rr is rbx rcx _ (h6.bytes z ce1) rfl
          rw [gprs_get_set_self, gprs_get_set_ne _ (by decide), gprs_get_set_ne _ (by decide), gprs_get_set_self,
              show S.add (i + 32) + BitVec.ofNat 64 (m - 32) = S.add n from addr_plus (by omega),
              show (3 : Nat) = (alu64rr .add rbx rcx).length from rfl, Nat.add_assoc] at st
          exact st.mono fun _ h => ⟨_, _, _, h⟩)) fun t7 h7 => ?_
        refine ExecReach.trans (ExecReach.of_steps (h7.reg fun _ _ _ _ is => by
          have st := K.add64rr is rdx rcx _ (h7.bytes z ce2) rfl
          rw [gprs_get_set_ne _ (by decide), gprs_get_set_ne _ (by decide), gprs_get_set_self, gprs_get_set_ne _ (by decide),
              gprs_get_set_self, show D.add (i + 32) + BitVec.ofNat 64 (m - 32) = D.add n from addr_plus (by omega),
              show (3 : Nat) = (alu64rr .add rdx rcx).length from rfl, Nat.add_assoc] at st
          exact st.mono fun _ h => ⟨_, _, _, h⟩)) fun t8 h8_t => ?_
        have hpos_m32 : k + 252 + asmLen ([.lbl 36] ++ copy16 0 ++ copy16 16) +
            (alu64ri32 .add rbx 32).length + (alu64ri32 .add rdx 32).length + (alu64ri32 .sub rcx 32).length +
            (alu64ri32 .cmp rcx 32).length + 6 + (alu64rr .add rbx rcx).length + (alu64rr .add rdx rcx).length =
            k + 252 + asmLen ([.lbl 36] ++ copy16 0 ++ copy16 16 ++
              [.ins (alu64ri32 .add rbx 32), .ins (alu64ri32 .add rdx 32), .ins (alu64ri32 .sub rcx 32),
               .ins (alu64ri32 .cmp rcx 32), .jcc .a 36, .ins (alu64rr .add rbx rcx), .ins (alu64rr .add rdx rcx)]) := by
          simp only [asmLen_append]; simp only [asmLen, List.map, List.sum_cons, List.sum_nil, Asm.len]; omega
        rw [hpos_m32] at h8_t
        refine ExecReach.trans (ExecReach.of_steps (run_copy16 (o := n - 32) (disp := -32) (by omega)
          (by rw [gprs_get_set_ne _ (by decide), gprs_get_set_self]; exact addr_down (c := 32) (by decide +kernel) (by omega))
          (by rw [gprs_get_set_self]; exact addr_down (c := 32) (by decide +kernel) (by omega)) hcpM32 h8_t)) fun t9 h9 => ?_
        refine ExecReach.trans (ExecReach.of_steps (run_copy16 (o := n - 16) (disp := -16) (by omega)
          (by rw [gprs_get_set_ne _ (by decide), gprs_get_set_self]; exact addr_down (c := 16) (by decide +kernel) (by omega))
          (by rw [gprs_get_set_self]; exact addr_down (c := 16) (by decide +kernel) (by omega))
          (by simpa [asmLen_append, Nat.add_assoc] using hcpM16) h9)) fun t10 h10 => ?_
        have hpos_jD : k + 252 + asmLen ([.lbl 36] ++ copy16 0 ++ copy16 16 ++
            [.ins (alu64ri32 .add rbx 32), .ins (alu64ri32 .add rdx 32), .ins (alu64ri32 .sub rcx 32),
             .ins (alu64ri32 .cmp rcx 32), .jcc .a 36, .ins (alu64rr .add rbx rcx), .ins (alu64rr .add rdx rcx)]) +
            asmLen (copy16 (-32)) + asmLen (copy16 (-16)) =
            k + 252 + asmLen ([.lbl 36] ++ copy16 0 ++ copy16 16 ++
              [.ins (alu64ri32 .add rbx 32), .ins (alu64ri32 .add rdx 32), .ins (alu64ri32 .sub rcx 32),
               .ins (alu64ri32 .cmp rcx 32), .jcc .a 36, .ins (alu64rr .add rbx rcx), .ins (alu64rr .add rdx rcx)] ++
              copy16 (-32) ++ copy16 (-16)) := by
          simp only [asmLen_append]; omega
        rw [hpos_jD] at h10
        have hkjD : k + 252 + asmLen ([.lbl 36] ++ copy16 0 ++ copy16 16 ++
            [.ins (alu64ri32 .add rbx 32), .ins (alu64ri32 .add rdx 32), .ins (alu64ri32 .sub rcx 32),
             .ins (alu64ri32 .cmp rcx 32), .jcc .a 36, .ins (alu64rr .add rbx rcx), .ins (alu64rr .add rdx rcx)] ++
            copy16 (-32) ++ copy16 (-16)) + 5 < 2 ^ 30 := by
          have : asmLen ([.lbl 36] ++ copy16 0 ++ copy16 16 ++
            [.ins (alu64ri32 .add rbx 32), .ins (alu64ri32 .add rdx 32), .ins (alu64ri32 .sub rcx 32),
             .ins (alu64ri32 .cmp rcx 32), .jcc .a 36, .ins (alu64rr .add rbx rcx), .ins (alu64rr .add rdx rcx)] ++
            copy16 (-32) ++ copy16 (-16)) = 58 := by decide +kernel
          omega
        refine ExecReach.of_steps ((fill_jmp_step z h10 cjd hkjD (by omega) hcanD).mono fun sE hE =>
          ⟨_, keep_set (keep_set kstep (by simp)) (by simp), hE.mono rfl rfl fun j hj _ => by omega⟩)
    exact (hloop36 n 0 s2 _ (by omega) (by omega) h2'
      (by rw [gprs_get_set_ne _ (by decide), hb]) (by rw [gprs_get_set_ne _ (by decide), hd])
      (gprs_get_set_self _ _ _)).mono fun s' ⟨g', kg', hf'⟩ =>
      ⟨g', (keep_set (Keep.refl _ _) (by simp)).trans kg', hf'⟩
  -- Fall through: n ≤ 128
  simp only [n1, decide_false, Bool.false_eq_true, ↓reduceIte] at h1
  have t2 := fill_jcc_step' z h1 (cc := .a) (l := 31)
    (fun _ _ _ _ is => by have st := K.cmp64ri is r8 64 _ (h1.bytes z h2a) rfl; rw [Nat.add_assoc] at st; exact st)
    h2b (by have : (alu64ri32 .cmp r8 128).length = 7 := rfl; have : (alu64ri32 .cmp r8 64).length = 4 := rfl; omega)
    (by omega) (hcan 31 (by simp)) rfl
  rw [hr8, below (c := 64) 64 (by decide +kernel) (by omega), same (c := 64) 64 (by decide +kernel) (by omega), ccA] at t2
  refine ExecReach.trans (ExecReach.of_steps t2) fun s2 h2 => ?_
  by_cases n2 : 64 < n
  · -- Case 64 < n ≤ 128: label 31
    simp only [n2, decide_true, ↓reduceIte, hl31] at h2
    have hc31' : AsmAt img off L J (k + 176) b31 := by simpa [show k + (56 + 29 + 25 + 25 + 41) = k + 176 by omega] using hc31
    have hb31 : b31 = [.lbl 31] ++ copy16 0 ++ copy16 16 ++ copy16 32 ++ copy16 48 ++
        [.ins (alu64rr .add rbx r8), .ins (alu64rr .add rdx r8)] ++
        copy16 (-64) ++ copy16 (-48) ++ copy16 (-32) ++ copy16 (-16) ++ [.jmp lDone] := by
      dsimp only [b31]; unfold toEnd; simp [List.append_assoc]
    rw [hb31, asmAt_append, asmAt_append, asmAt_append, asmAt_append, asmAt_append,
        asmAt_append, asmAt_append, asmAt_append, asmAt_append, asmAt_append] at hc31'
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, hc0⟩, hc16⟩, hc32'⟩, hc48⟩, hend⟩, hcm64⟩, hcm48⟩, hcm32⟩, hcm16⟩, hjD⟩ := hc31'
    rw [asmAt_cons_ins, asmAt_cons_ins] at hend; obtain ⟨ce1, ce2, -⟩ := hend
    rw [asmAt_cons_jmp] at hjD; obtain ⟨cjd, -⟩ := hjD
    refine ExecReach.trans (ExecReach.of_steps (run_copy16 (o := 0) (disp := 0) (by omega) (by rw [hb]; exact addr_up (c := 0) (by decide +kernel) rfl)
      (by rw [hd]; exact addr_up (c := 0) (by decide +kernel) rfl) (by simpa [asmLen, Asm.len] using hc0) h2)) fun u1 hu1 => ?_
    refine ExecReach.trans (ExecReach.of_steps (run_copy16 (o := 16) (disp := 16) (by omega) (by rw [hb]; exact addr_up (c := 16) (by decide +kernel) rfl)
      (by rw [hd]; exact addr_up (c := 16) (by decide +kernel) rfl) (by simpa [asmLen_append, asmLen, Asm.len] using hc16) hu1)) fun u2 hu2 => ?_
    refine ExecReach.trans (ExecReach.of_steps (run_copy16 (o := 32) (disp := 32) (by omega) (by rw [hb]; exact addr_up (c := 32) (by decide +kernel) rfl)
      (by rw [hd]; exact addr_up (c := 32) (by decide +kernel) rfl) (by simpa [asmLen_append, asmLen, Asm.len, Nat.add_assoc] using hc32') hu2)) fun u3 hu3 => ?_
    refine ExecReach.trans (ExecReach.of_steps (run_copy16 (o := 48) (disp := 48) (by omega) (by rw [hb]; exact addr_up (c := 48) (by decide +kernel) rfl)
      (by rw [hd]; exact addr_up (c := 48) (by decide +kernel) rfl) (by simpa [asmLen_append, asmLen, Asm.len, Nat.add_assoc] using hc48) hu3)) fun u4 hu4 => ?_
    have hu4' := hu4.mono (k' := J + (k + 176 + asmLen ([.lbl 31] ++ copy16 0 ++ copy16 16 ++ copy16 32 ++ copy16 48)))
      (by simp only [asmLen_append]; simp only [asmLen, List.map, List.sum_cons, List.sum_nil, Asm.len]; omega) rfl (fun _ _ h => h)
    refine ExecReach.trans (ExecReach.of_steps (hu4'.reg fun _ _ _ _ is => by
      have st := K.add64rr is rbx r8 _ (hu4'.bytes z ce1) rfl
      rw [hb, hr8, addr_plus (Nat.zero_add n), show (3 : Nat) = (alu64rr .add rbx r8).length from rfl, Nat.add_assoc] at st
      exact st.mono fun _ h => ⟨_, _, _, h⟩)) fun u5 hu5 => ?_
    refine ExecReach.trans (ExecReach.of_steps (hu5.reg fun _ _ _ _ is => by
      have st := K.add64rr is rdx r8 _ (hu5.bytes z ce2) rfl
      rw [gprs_get_set_ne _ (by decide), gprs_get_set_ne _ (by decide), hd, hr8, addr_plus (Nat.zero_add n),
          show (3 : Nat) = (alu64rr .add rdx r8).length from rfl, Nat.add_assoc] at st
      exact st.mono fun _ h => ⟨_, _, _, h⟩)) fun u6 hu6 => ?_
    have hu6' := hu6.mono (k' := J + (k + 176 + asmLen ([.lbl 31] ++ copy16 0 ++ copy16 16 ++ copy16 32 ++ copy16 48 ++
        [.ins (alu64rr .add rbx r8), .ins (alu64rr .add rdx r8)])))
      (by simp only [asmLen_append]; simp only [asmLen, List.map, List.sum_cons, List.sum_nil, Asm.len]; omega) rfl (fun _ _ h => h)
    refine ExecReach.trans (ExecReach.of_steps (run_copy16 (o := n - 64) (disp := -64) (by omega)
      (by rw [gprs_get_set_ne _ (by decide), gprs_get_set_self]; exact addr_down (c := 64) (by decide +kernel) (by omega))
      (by rw [gprs_get_set_self]; exact addr_down (c := 64) (by decide +kernel) (by omega)) hcm64 hu6')) fun u7 hu7 => ?_
    refine ExecReach.trans (ExecReach.of_steps (run_copy16 (o := n - 48) (disp := -48) (by omega)
      (by rw [gprs_get_set_ne _ (by decide), gprs_get_set_self]; exact addr_down (c := 48) (by decide +kernel) (by omega))
      (by rw [gprs_get_set_self]; exact addr_down (c := 48) (by decide +kernel) (by omega)) (by simpa [asmLen_append, Nat.add_assoc] using hcm48) hu7)) fun u8 hu8 => ?_
    refine ExecReach.trans (ExecReach.of_steps (run_copy16 (o := n - 32) (disp := -32) (by omega)
      (by rw [gprs_get_set_ne _ (by decide), gprs_get_set_self]; exact addr_down (c := 32) (by decide +kernel) (by omega))
      (by rw [gprs_get_set_self]; exact addr_down (c := 32) (by decide +kernel) (by omega)) (by simpa [asmLen_append, Nat.add_assoc] using hcm32) hu8)) fun u9 hu9 => ?_
    refine ExecReach.trans (ExecReach.of_steps (run_copy16 (o := n - 16) (disp := -16) (by omega)
      (by rw [gprs_get_set_ne _ (by decide), gprs_get_set_self]; exact addr_down (c := 16) (by decide +kernel) (by omega))
      (by rw [gprs_get_set_self]; exact addr_down (c := 16) (by decide +kernel) (by omega)) (by simpa [asmLen_append, Nat.add_assoc] using hcm16) hu9)) fun u10 hu10 => ?_
    have hu10' := hu10.mono (k' := J + (k + 176 + asmLen ([.lbl 31] ++ copy16 0 ++ copy16 16 ++ copy16 32 ++ copy16 48 ++
        [.ins (alu64rr .add rbx r8), .ins (alu64rr .add rdx r8)] ++ copy16 (-64) ++ copy16 (-48) ++ copy16 (-32) ++ copy16 (-16))))
      (by simp only [asmLen_append]; omega) rfl (fun _ _ h => h)
    have hkjD : k + 176 + asmLen ([.lbl 31] ++ copy16 0 ++ copy16 16 ++ copy16 32 ++ copy16 48 ++
        [.ins (alu64rr .add rbx r8), .ins (alu64rr .add rdx r8)] ++ copy16 (-64) ++ copy16 (-48) ++ copy16 (-32) ++ copy16 (-16)) + 5 < 2 ^ 30 := by
      have : asmLen ([.lbl 31] ++ copy16 0 ++ copy16 16 ++ copy16 32 ++ copy16 48 ++
        [.ins (alu64rr .add rbx r8), .ins (alu64rr .add rdx r8)] ++ copy16 (-64) ++ copy16 (-48) ++ copy16 (-32) ++ copy16 (-16)) = 68 := by decide +kernel
      omega
    exact ExecReach.of_steps ((fill_jmp_step z hu10' cjd hkjD (by omega) hcanD).mono fun sE hE =>
      ⟨_, keep_set (keep_set (Keep.refl _ _) (by simp)) (by simp), hE.mono rfl rfl fun j hj _ => by omega⟩)
  -- Fall through: n ≤ 64
  simp only [n2, decide_false, Bool.false_eq_true, ↓reduceIte] at h2
  have t3 := fill_jcc_step' z h2 (cc := .a) (l := 32)
    (fun _ _ _ _ is => by have st := K.cmp64ri is r8 32 _ (h2.bytes z h3a) rfl; rw [Nat.add_assoc] at st; exact st)
    h3b (by have : (alu64ri32 .cmp r8 128).length = 7 := rfl; have : (alu64ri32 .cmp r8 64).length = 4 := rfl; have : (alu64ri32 .cmp r8 32).length = 4 := rfl; omega)
    (by omega) (hcan 32 (by simp)) rfl
  rw [hr8, below (c := 32) 32 (by decide +kernel) (by omega), same (c := 32) 32 (by decide +kernel) (by omega), ccA] at t3
  refine ExecReach.trans (ExecReach.of_steps t3) fun s3 h3 => ?_
  by_cases n3 : 32 < n
  · -- Case 32 < n ≤ 64: label 32
    simp only [n3, decide_true, ↓reduceIte, hl32] at h3
    have hc32' : AsmAt img off L J (k + 135) b32 := by simpa [show k + (56 + 29 + 25 + 25) = k + 135 by omega] using hc32
    have hb32 : b32 = [.lbl 32] ++ copy16 0 ++ copy16 16 ++ [.ins (alu64rr .add rbx r8), .ins (alu64rr .add rdx r8)] ++
        copy16 (-32) ++ copy16 (-16) ++ [.jmp lDone] := by dsimp only [b32]; unfold toEnd; simp [List.append_assoc]
    rw [hb32, asmAt_append, asmAt_append, asmAt_append, asmAt_append, asmAt_append, asmAt_append] at hc32'
    obtain ⟨⟨⟨⟨⟨⟨-, hc0⟩, hc16⟩, hend⟩, hcm32⟩, hcm16⟩, hjD⟩ := hc32'
    rw [asmAt_cons_ins, asmAt_cons_ins] at hend; obtain ⟨ce1, ce2, -⟩ := hend
    rw [asmAt_cons_jmp] at hjD; obtain ⟨cjd, -⟩ := hjD
    refine ExecReach.trans (ExecReach.of_steps (run_copy16 (o := 0) (disp := 0) (by omega) (by rw [hb]; exact addr_up (c := 0) (by decide +kernel) rfl)
      (by rw [hd]; exact addr_up (c := 0) (by decide +kernel) rfl) (by simpa [asmLen, Asm.len] using hc0) h3)) fun u1 hu1 => ?_
    refine ExecReach.trans (ExecReach.of_steps (run_copy16 (o := 16) (disp := 16) (by omega) (by rw [hb]; exact addr_up (c := 16) (by decide +kernel) rfl)
      (by rw [hd]; exact addr_up (c := 16) (by decide +kernel) rfl) (by simpa [asmLen_append, asmLen, Asm.len] using hc16) hu1)) fun u2 hu2 => ?_
    have hu2' := hu2.mono (k' := J + (k + 135 + asmLen ([.lbl 32] ++ copy16 0 ++ copy16 16)))
      (by simp only [asmLen_append]; simp only [asmLen, List.map, List.sum_cons, List.sum_nil, Asm.len]; omega) rfl (fun _ _ h => h)
    refine ExecReach.trans (ExecReach.of_steps (hu2'.reg fun _ _ _ _ is => by
      have st := K.add64rr is rbx r8 _ (hu2'.bytes z ce1) rfl
      rw [hb, hr8, addr_plus (Nat.zero_add n), show (3 : Nat) = (alu64rr .add rbx r8).length from rfl, Nat.add_assoc] at st
      exact st.mono fun _ h => ⟨_, _, _, h⟩)) fun u3 hu3 => ?_
    refine ExecReach.trans (ExecReach.of_steps (hu3.reg fun _ _ _ _ is => by
      have st := K.add64rr is rdx r8 _ (hu3.bytes z ce2) rfl
      rw [gprs_get_set_ne _ (by decide), gprs_get_set_ne _ (by decide), hd, hr8, addr_plus (Nat.zero_add n),
          show (3 : Nat) = (alu64rr .add rdx r8).length from rfl, Nat.add_assoc] at st
      exact st.mono fun _ h => ⟨_, _, _, h⟩)) fun u4 hu4 => ?_
    have hu4' := hu4.mono (k' := J + (k + 135 + asmLen ([.lbl 32] ++ copy16 0 ++ copy16 16 ++ [.ins (alu64rr .add rbx r8), .ins (alu64rr .add rdx r8)])))
      (by simp only [asmLen_append]; simp only [asmLen, List.map, List.sum_cons, List.sum_nil, Asm.len]; omega) rfl (fun _ _ h => h)
    refine ExecReach.trans (ExecReach.of_steps (run_copy16 (o := n - 32) (disp := -32) (by omega)
      (by rw [gprs_get_set_ne _ (by decide), gprs_get_set_self]; exact addr_down (c := 32) (by decide +kernel) (by omega))
      (by rw [gprs_get_set_self]; exact addr_down (c := 32) (by decide +kernel) (by omega)) hcm32 hu4')) fun u5 hu5 => ?_
    refine ExecReach.trans (ExecReach.of_steps (run_copy16 (o := n - 16) (disp := -16) (by omega)
      (by rw [gprs_get_set_ne _ (by decide), gprs_get_set_self]; exact addr_down (c := 16) (by decide +kernel) (by omega))
      (by rw [gprs_get_set_self]; exact addr_down (c := 16) (by decide +kernel) (by omega)) (by simpa [asmLen_append, Nat.add_assoc] using hcm16) hu5)) fun u6 hu6 => ?_
    have hu6' := hu6.mono (k' := J + (k + 135 + asmLen ([.lbl 32] ++ copy16 0 ++ copy16 16 ++ [.ins (alu64rr .add rbx r8), .ins (alu64rr .add rdx r8)] ++ copy16 (-32) ++ copy16 (-16))))
      (by simp only [asmLen_append]; omega) rfl (fun _ _ h => h)
    have hkjD : k + 135 + asmLen ([.lbl 32] ++ copy16 0 ++ copy16 16 ++ [.ins (alu64rr .add rbx r8), .ins (alu64rr .add rdx r8)] ++ copy16 (-32) ++ copy16 (-16)) + 5 < 2 ^ 30 := by
      have : asmLen ([.lbl 32] ++ copy16 0 ++ copy16 16 ++ [.ins (alu64rr .add rbx r8), .ins (alu64rr .add rdx r8)] ++ copy16 (-32) ++ copy16 (-16)) = 36 := by decide +kernel
      omega
    exact ExecReach.of_steps ((fill_jmp_step z hu6' cjd hkjD (by omega) hcanD).mono fun sE hE =>
      ⟨_, keep_set (keep_set (Keep.refl _ _) (by simp)) (by simp), hE.mono rfl rfl fun j hj _ => by omega⟩)
  -- Fall through: n ≤ 32
  simp only [n3, decide_false, Bool.false_eq_true, ↓reduceIte] at h3
  have t4 := fill_jcc_step' z h3 (cc := .a) (l := 33)
    (fun _ _ _ _ is => by have st := K.cmp64ri is r8 16 _ (h3.bytes z h4a) rfl; rw [Nat.add_assoc] at st; exact st)
    h4b (by have : (alu64ri32 .cmp r8 128).length = 7 := rfl; have : (alu64ri32 .cmp r8 64).length = 4 := rfl; have : (alu64ri32 .cmp r8 32).length = 4 := rfl; have : (alu64ri32 .cmp r8 16).length = 4 := rfl; omega)
    (by omega) (hcan 33 (by simp)) rfl
  rw [hr8, below (c := 16) 16 (by decide +kernel) (by omega), same (c := 16) 16 (by decide +kernel) (by omega), ccA] at t4
  refine ExecReach.trans (ExecReach.of_steps t4) fun s4 h4 => ?_
  by_cases n4 : 16 < n
  · -- Case 16 < n ≤ 32: label 33
    simp only [n4, decide_true, ↓reduceIte, hl33] at h4
    have hc33' : AsmAt img off L J (k + 110) b33 := by simpa [show k + (56 + 29 + 25) = k + 110 by omega] using hc33
    have hb33 : b33 = [.lbl 33] ++ copy16 0 ++ [.ins (alu64rr .add rbx r8), .ins (alu64rr .add rdx r8)] ++ copy16 (-16) ++ [.jmp lDone] := by
      dsimp only [b33]; unfold toEnd; simp [List.append_assoc]
    rw [hb33, asmAt_append, asmAt_append, asmAt_append, asmAt_append] at hc33'
    obtain ⟨⟨⟨⟨-, hc0⟩, hend⟩, hcm16⟩, hjD⟩ := hc33'
    rw [asmAt_cons_ins, asmAt_cons_ins] at hend; obtain ⟨ce1, ce2, -⟩ := hend
    rw [asmAt_cons_jmp] at hjD; obtain ⟨cjd, -⟩ := hjD
    refine ExecReach.trans (ExecReach.of_steps (run_copy16 (o := 0) (disp := 0) (by omega) (by rw [hb]; exact addr_up (c := 0) (by decide +kernel) rfl)
      (by rw [hd]; exact addr_up (c := 0) (by decide +kernel) rfl) (by simpa [asmLen, Asm.len] using hc0) h4)) fun u1 hu1 => ?_
    have hu1' := hu1.mono (k' := J + (k + 110 + asmLen ([.lbl 33] ++ copy16 0)))
      (by simp only [asmLen_append]; simp only [asmLen, List.map, List.sum_cons, List.sum_nil, Asm.len]; omega) rfl (fun _ _ h => h)
    refine ExecReach.trans (ExecReach.of_steps (hu1'.reg fun _ _ _ _ is => by
      have st := K.add64rr is rbx r8 _ (hu1'.bytes z ce1) rfl
      rw [hb, hr8, addr_plus (Nat.zero_add n), show (3 : Nat) = (alu64rr .add rbx r8).length from rfl, Nat.add_assoc] at st
      exact st.mono fun _ h => ⟨_, _, _, h⟩)) fun u2 hu2 => ?_
    refine ExecReach.trans (ExecReach.of_steps (hu2.reg fun _ _ _ _ is => by
      have st := K.add64rr is rdx r8 _ (hu2.bytes z ce2) rfl
      rw [gprs_get_set_ne _ (by decide), gprs_get_set_ne _ (by decide), hd, hr8, addr_plus (Nat.zero_add n),
          show (3 : Nat) = (alu64rr .add rdx r8).length from rfl, Nat.add_assoc] at st
      exact st.mono fun _ h => ⟨_, _, _, h⟩)) fun u3 hu3 => ?_
    have hu3' := hu3.mono (k' := J + (k + 110 + asmLen ([.lbl 33] ++ copy16 0 ++ [.ins (alu64rr .add rbx r8), .ins (alu64rr .add rdx r8)])))
      (by simp only [asmLen_append]; simp only [asmLen, List.map, List.sum_cons, List.sum_nil, Asm.len]; omega) rfl (fun _ _ h => h)
    refine ExecReach.trans (ExecReach.of_steps (run_copy16 (o := n - 16) (disp := -16) (by omega)
      (by rw [gprs_get_set_ne _ (by decide), gprs_get_set_self]; exact addr_down (c := 16) (by decide +kernel) (by omega))
      (by rw [gprs_get_set_self]; exact addr_down (c := 16) (by decide +kernel) (by omega)) hcm16 hu3')) fun u4 hu4 => ?_
    have hu4' := hu4.mono (k' := J + (k + 110 + asmLen ([.lbl 33] ++ copy16 0 ++ [.ins (alu64rr .add rbx r8), .ins (alu64rr .add rdx r8)] ++ copy16 (-16))))
      (by simp only [asmLen_append]; omega) rfl (fun _ _ h => h)
    have hkjD : k + 110 + asmLen ([.lbl 33] ++ copy16 0 ++ [.ins (alu64rr .add rbx r8), .ins (alu64rr .add rdx r8)] ++ copy16 (-16)) + 5 < 2 ^ 30 := by
      have : asmLen ([.lbl 33] ++ copy16 0 ++ [.ins (alu64rr .add rbx r8), .ins (alu64rr .add rdx r8)] ++ copy16 (-16)) = 20 := by decide +kernel
      omega
    exact ExecReach.of_steps ((fill_jmp_step z hu4' cjd hkjD (by omega) hcanD).mono fun sE hE =>
      ⟨_, keep_set (keep_set (Keep.refl _ _) (by simp)) (by simp), hE.mono rfl rfl fun j hj _ => by omega⟩)
  -- Fall through: n ≤ 16
  simp only [n4, decide_false, Bool.false_eq_true, ↓reduceIte] at h4
  have t5 := fill_jcc_step' z h4 (cc := .ae) (l := 34)
    (fun _ _ _ _ is => by have st := K.cmp64ri is r8 8 _ (h4.bytes z h5a) rfl; rw [Nat.add_assoc] at st; exact st)
    h5b (by have : (alu64ri32 .cmp r8 128).length = 7 := rfl; have : (alu64ri32 .cmp r8 64).length = 4 := rfl; have : (alu64ri32 .cmp r8 32).length = 4 := rfl; have : (alu64ri32 .cmp r8 16).length = 4 := rfl; have : (alu64ri32 .cmp r8 8).length = 4 := rfl; omega)
    (by omega) (hcan 34 (by simp)) rfl
  rw [hr8, below (c := 8) 8 (by decide +kernel) (by omega)] at t5
  refine ExecReach.trans (ExecReach.of_steps t5) fun s5 h5 => ?_
  by_cases n5 : n < 8
  · -- Case n < 8: mov rcx, r8 + byte loop 35
    simp only [ccVal, n5, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h5
    refine ExecReach.trans (ExecReach.of_steps (h5.reg fun _ _ _ _ is => by
      have st := K.mov64rr is rcx r8 _ (h5.bytes z hmov) rfl
      rw [hr8, show (3 : Nat) = (mov64rr rcx r8).length from rfl, Nat.add_assoc] at st
      exact st.mono fun _ h => ⟨_, _, _, h⟩)) fun s6 h6 => ?_
    have h6' := h6.mono (k' := J + (k + 56)) (done' := fun j => j < 0)
      (by have : (alu64ri32 .cmp r8 128).length = 7 := rfl; have : (alu64ri32 .cmp r8 64).length = 4 := rfl
          have : (alu64ri32 .cmp r8 32).length = 4 := rfl; have : (alu64ri32 .cmp r8 16).length = 4 := rfl
          have : (alu64ri32 .cmp r8 8).length = 4 := rfl; have : (mov64rr rcx r8).length = 3 := rfl; omega)
      rfl (fun _ _ h => (Nat.not_lt_zero _ h).elim)
    dsimp only [b35] at hc35
    rw [asmAt_cons_lbl, asmAt_cons_ins, asmAt_cons_jcc, asmAt_cons_ins, asmAt_cons_ins,
        asmAt_cons_ins, asmAt_cons_ins, asmAt_cons_jmp] at hc35
    obtain ⟨cs1, cs2, cs3, cs4, cs5, cs6, cs7, -⟩ := hc35
    have hloop35 : ∀ (m i : Nat) (t : State) (gt : Gprs),
        i + m = n → Fill s0 e D n val (J + (k + 56)) gt (fun j => j < i) t →
        gt.get rbx = S.add i → gt.get rdx = D.add i → gt.get rcx = BitVec.ofNat 64 m →
        ExecReach prof t (fun s' => ∃ g', Keep [rax, rcx, rdx, rbx] gt g' ∧ Fill s0 e D n val (J + L lDone) g' (fun _ => True) s') := by
      intro m
      induction m with
      | zero =>
        intro i t gt hi ht _ _ hct
        have tj := fill_jcc_step' z ht (cc := .b) (l := lDone)
          (fun _ _ _ _ is => by have st := K.sub64ri is rcx 1 _ (ht.bytes z cs1) rfl; rw [Nat.add_assoc] at st; exact st)
          cs2 (by have : (alu64ri32 .sub rcx 1).length = 4 := rfl; omega) (by omega) hcanD rfl
        rw [hct, below (c := 1) 1 (by decide +kernel) (by omega)] at tj
        exact ExecReach.of_steps (tj.mono fun sE hE => ⟨_, keep_set (Keep.refl _ _) (by simp), hE.mono rfl rfl fun j hj _ => by omega⟩)
      | succ m ih =>
        intro i t gt hi ht hbt hdt hct
        have tj := fill_jcc_step' z ht (cc := .b) (l := lDone)
          (fun _ _ _ _ is => by have st := K.sub64ri is rcx 1 _ (ht.bytes z cs1) rfl; rw [Nat.add_assoc] at st; exact st)
          cs2 (by have : (alu64ri32 .sub rcx 1).length = 4 := rfl; omega) (by omega) hcanD rfl
        rw [hct, below (c := 1) 1 (by decide +kernel) (by omega),
            ofNat_minus (c := 1) (b := m) (by decide +kernel) rfl] at tj
        simp only [ccVal, show ¬ (m + 1 < 1) by omega, decide_false, Bool.false_eq_true, ↓reduceIte] at tj
        refine ExecReach.trans (ExecReach.of_steps tj) fun t1 h1 => ?_
        have hcp1 := h1.copy1 z hs rbx rdx 0 i (by decide) (by omega)
          (by rw [gprs_get_set_ne _ (by decide), hbt]; exact addr_up (c := 0) (by decide +kernel) rfl)
          (by rw [gprs_get_set_ne _ (by decide), hdt]; exact addr_up (c := 0) (by decide +kernel) rfl)
          cs3 (by rwa [Nat.add_assoc])
        refine ExecReach.trans (ExecReach.of_steps hcp1) fun t2 ⟨v2, h2⟩ => ?_
        have h2' := h2.mono (k' := J + (k + 56 + (alu64ri32 .sub rcx 1).length + 6 + (movzx8rm rax rbx 0).length + (mov8mr rdx 0 rax).length))
          (by omega) rfl (fun _ _ h => h)
        refine ExecReach.trans (ExecReach.of_steps (h2'.reg fun _ _ _ _ is => by
          have st := K.add64ri is rbx 1 _ (h2'.bytes z cs5) rfl
          rw [gprs_get_set_ne _ (by decide), gprs_get_set_ne _ (by decide), hbt, addr_up (c := 1) (by decide +kernel) rfl, Nat.add_assoc] at st
          exact st.mono fun _ h => ⟨_, _, _, h⟩)) fun t3 h3 => ?_
        refine ExecReach.trans (ExecReach.of_steps (h3.reg fun _ _ _ _ is => by
          have st := K.add64ri is rdx 1 _ (h3.bytes z cs6) rfl
          rw [gprs_get_set_ne _ (by decide), gprs_get_set_ne _ (by decide), gprs_get_set_ne _ (by decide), hdt,
              addr_up (c := 1) (by decide +kernel) rfl, Nat.add_assoc] at st
          exact st.mono fun _ h => ⟨_, _, _, h⟩)) fun t4 h4 => ?_
        have hkj35 : k + 56 + (alu64ri32 .sub rcx 1).length + 6 + (movzx8rm rax rbx 0).length +
            (mov8mr rdx 0 rax).length + (alu64ri32 .add rbx 1).length + (alu64ri32 .add rdx 1).length + 5 < 2 ^ 30 := by
          have : (alu64ri32 .sub rcx 1).length = 4 := rfl; have : (movzx8rm rax rbx 0).length = 3 := rfl
          have : (mov8mr rdx 0 rax).length ≤ 8 := (by decide +kernel); have : (alu64ri32 .add rbx 1).length = 4 := rfl
          have : (alu64ri32 .add rdx 1).length = 4 := rfl; omega
        refine ExecReach.trans (ExecReach.of_steps (fill_jmp_step z h4 cs7 hkj35 (by omega) (hcan 35 (by simp)))) fun t5 h5 => ?_
        rw [hl35] at h5
        have kstep : Keep [rax, rcx, rdx, rbx] gt
            ((((gt.set rcx (BitVec.ofNat 64 m)).set rax v2).set rbx (S.add (i + 1))).set rdx (D.add (i + 1))) :=
          keep_set (keep_set (keep_set (keep_set (Keep.refl _ _) (by simp)) (by simp)) (by simp)) (by simp)
        refine (ih (i + 1) t5 _ (by omega) (h5.mono rfl rfl fun j _ hj => by omega)
          (by rw [gprs_get_set_ne _ (by decide), gprs_get_set_self]) (gprs_get_set_self _ _ _)
          (by rw [gprs_get_set_ne _ (by decide), gprs_get_set_ne _ (by decide), gprs_get_set_ne _ (by decide), gprs_get_set_self])).mono
          fun s' ⟨g', kg', hf'⟩ => ⟨g', kstep.trans kg', hf'⟩
    exact (hloop35 n 0 s6 _ (by omega) h6'
      (by rw [gprs_get_set_ne _ (by decide), hb]) (by rw [gprs_get_set_ne _ (by decide), hd])
      (gprs_get_set_self _ _ _)).mono fun s' ⟨g', kg', hf'⟩ =>
      ⟨g', (keep_set (Keep.refl _ _) (by simp)).trans kg', hf'⟩
  · -- Case 8 ≤ n ≤ 16: label 34
    simp only [ccVal, n5, decide_false, Bool.not_false, ↓reduceIte, hl34] at h5
    have hc34' : AsmAt img off L J (k + 85) b34 := by simpa [show k + (56 + 29) = k + 85 by omega] using hc34
    dsimp only [b34] at hc34'; unfold copy8 toEnd at hc34'
    simp only [List.append_assoc, List.cons_append, List.nil_append] at hc34'
    rw [asmAt_cons_lbl, asmAt_cons_ins, asmAt_cons_ins, asmAt_cons_ins, asmAt_cons_ins,
        asmAt_cons_ins, asmAt_cons_ins, asmAt_cons_jmp] at hc34'
    obtain ⟨ca1, ca2, ce1, ce2, cb1, cb2, cjd, -⟩ := hc34'
    refine ExecReach.trans (ExecReach.of_steps (h5.copy8 z hs rbx rdx 0 0 (by decide) (by omega)
      (by rw [hb]; exact addr_up (c := 0) (by decide +kernel) rfl)
      (by rw [hd]; exact addr_up (c := 0) (by decide +kernel) rfl) ca1 (by rwa [Nat.add_assoc]))) fun u1 ⟨v1, hu1⟩ => ?_
    have hu1' := hu1.mono (k' := J + (k + 85 + (mov64rm rax rbx 0).length + (mov64mr rdx 0 rax).length)) (by omega) rfl (fun _ _ h => h)
    refine ExecReach.trans (ExecReach.of_steps (hu1'.reg fun _ _ _ _ is => by
      have st := K.add64rr is rbx r8 _ (hu1'.bytes z ce1) rfl
      rw [gprs_get_set_ne _ (by decide), gprs_get_set_ne _ (by decide), hb, hr8, addr_plus (Nat.zero_add n),
          show (3 : Nat) = (alu64rr .add rbx r8).length from rfl, Nat.add_assoc] at st
      exact st.mono fun _ h => ⟨_, _, _, h⟩)) fun u2 hu2 => ?_
    refine ExecReach.trans (ExecReach.of_steps (hu2.reg fun _ _ _ _ is => by
      have st := K.add64rr is rdx r8 _ (hu2.bytes z ce2) rfl
      rw [gprs_get_set_ne _ (by decide), gprs_get_set_ne _ (by decide), gprs_get_set_ne _ (by decide), gprs_get_set_ne _ (by decide), hd, hr8,
          addr_plus (Nat.zero_add n), show (3 : Nat) = (alu64rr .add rdx r8).length from rfl, Nat.add_assoc] at st
      exact st.mono fun _ h => ⟨_, _, _, h⟩)) fun u3 hu3 => ?_
    refine ExecReach.trans (ExecReach.of_steps (hu3.copy8 z hs rbx rdx (-8) (n - 8) (by decide) (by omega)
      (by rw [gprs_get_set_ne _ (by decide), gprs_get_set_self]; exact addr_down (c := 8) (by decide +kernel) (by omega))
      (by rw [gprs_get_set_self]; exact addr_down (c := 8) (by decide +kernel) (by omega)) cb1 (by rwa [Nat.add_assoc]))) fun u4 ⟨v4, hu4⟩ => ?_
    have hu4' := hu4.mono (k' := J + (k + 85 + (mov64rm rax rbx 0).length + (mov64mr rdx 0 rax).length +
        (alu64rr .add rbx r8).length + (alu64rr .add rdx r8).length +
        (mov64rm rax rbx (-8)).length + (mov64mr rdx (-8) rax).length)) (by omega) rfl (fun _ _ h => h)
    have hkjD : k + 85 + (mov64rm rax rbx 0).length + (mov64mr rdx 0 rax).length +
        (alu64rr .add rbx r8).length + (alu64rr .add rdx r8).length +
        (mov64rm rax rbx (-8)).length + (mov64mr rdx (-8) rax).length + 5 < 2 ^ 30 := by
      have : (mov64rm rax rbx 0).length = 3 := rfl; have : (mov64mr rdx 0 rax).length = 3 := rfl
      have : (alu64rr .add rbx r8).length = 3 := rfl; have : (alu64rr .add rdx r8).length = 3 := rfl
      have : (mov64rm rax rbx (-8)).length = 4 := rfl; have : (mov64mr rdx (-8) rax).length = 4 := rfl; omega
    exact ExecReach.of_steps ((fill_jmp_step z hu4' cjd hkjD (by omega) hcanD).mono fun sE hE =>
      ⟨_, keep_set (keep_set (keep_set (keep_set (Keep.refl _ _) (by simp)) (by simp)) (by simp)) (by simp),
       hE.mono rfl rfl fun j hj _ => by omega⟩)

end CopyMoveAsm

#trjitt_verify_axioms enter'_run
#trjitt_verify_axioms undo_run
#trjitt_verify_axioms lookExt_asm_run
#trjitt_verify_axioms setFill_asm_run
#trjitt_verify_axioms cmpDiff_asm_run
#trjitt_verify_axioms copyMove_asm_run

end Trjitt.Backend.X64MemCall
