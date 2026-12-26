-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Backend.X64MemCallAsm
import Trjitt.Backend.X64MemCallVals
import Trjitt.Backend.X64GuessTry

/-!
# Proved Operand Address Resolution (`Trjitt.Backend.X64MemCallFind`)

Proves `find_run` for all three specialization modes of `X64MemCall.find`:
- `.frame`: unchecked lookup through `roWinTbl[2].base` (`[entry_rsp + 88]`) using `FramePos` + `SideValid`;
- `.region i` (`1 ≤ i ≤ 3`): direct single-entry window-table lookup via `table_hit`;
- `.any`: tag dispatch + window table (`tag < 4`) + inline external-region guess-table probe (`tag = 4`).
-/

namespace Trjitt.Backend.X64MemCall

open BitVec ZellicX86 ZellicX86.Decode Trjitt.Sbpf Trjitt.Ir
open Trjitt.Tactics Trjitt.Tactics.ZellicX86Sim Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Encoder Trjitt.Emit.X64Step Trjitt.Emit.X64Stepper
open Trjitt.Emit.MemAndCallSim
open Trjitt.Backend Trjitt.Backend.BitVecBridges Trjitt.Backend.X64IsaLemmas
open Trjitt.Backend.X64CodeBuf Trjitt.Backend.X64EmitOps Trjitt.Backend.X64Emit
open Trjitt.Backend.X64HostOracle
open Trjitt.Backend.X64StoreFault Trjitt.Backend.X64CallKit
open Trjitt.Backend.X64MemRoutine (Asm resolve labelAt toward At addr_up addr_plus below same ccA keep_set)
open Trjitt.Backend.X64OpSimMem (WinPtr FramePos)
open Trjitt.Backend.X64OpSimWinGuard (table_hit entryWord entryLen_le adj_add)
open Trjitt.Backend.X64Adequacy (tblWords tblOver upd slotAdj effLenWord)
open Trjitt.Backend.FrameGuest (stackBase)

/-! ## 1. Static Operand Precondition (`SideValid`) -/

/-- What static intra-block analysis guarantees about an operand's `Side`. -/
def SideValid (m : GuestMem) (va : UInt64) (n : Nat) : Side → Prop
  | .any => True
  | .frame => m.stack.writable = true ∧
      stackBase.toNat ≤ va.toNat ∧ va.toNat + n ≤ stackBase.toNat + m.stack.data.size
  | .region i => 1 ≤ i.toNat ∧ i.toNat ≤ 3 ∧ va.toNat / 2 ^ 32 = i.toNat

/-- `sideOf` on a value validated by `ValsAgree` yields a `SideValid` side. -/
theorem sideValid_of_valsHold {st : PackedIrState} {vs : Array Val} {r : Nat} {n : Nat}
    (hv : ValsAgree vs st.vm) (hr : r < 10) (hF : FramePos 4096 st) (hn : 1 ≤ n) :
    SideValid st.vm.mem (st.vm.getReg r.toUInt8) n (sideOf 4096 n vs[r]!) := by
  have hval := hv.2 ⟨r, by omega⟩
  cases h : vs[r]! with
  | none => trivial
  | frame o =>
    rw [h] at hval
    unfold sideOf; dsimp only
    split
    · rename_i hcond
      have hbounds := sideOf_frame_bounds (n := n) hF rfl hval (by unfold sideOf; dsimp only; rw [hcond]; rfl)
      exact ⟨hF.writable, hbounds.2.1, hbounds.2.2.2⟩
    · trivial
  | const c =>
    rw [h] at hval
    have hc : st.vm.getReg r.toUInt8 = c := hval
    unfold sideOf
    dsimp only
    split
    · rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      have hdiv : (c >>> 32).toNat = c.toNat / 2 ^ 32 := by
        show (c.toBitVec >>> 32).toNat = _
        rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; rfl
      have hlo : 1 ≤ c.toNat / 2 ^ 32 := by
        have := UInt64.le_iff_toNat_le.mp hcond.1; rw [hdiv] at this; exact this
      have hhi : c.toNat / 2 ^ 32 ≤ 3 := by
        have := UInt64.le_iff_toNat_le.mp hcond.2; rw [hdiv] at this; exact this
      have hu8 : (c >>> 32).toUInt8.toNat = c.toNat / 2 ^ 32 := by
        rw [UInt64.toNat_toUInt8, hdiv]; exact Nat.mod_eq_of_lt (by omega)
      dsimp only [SideValid]
      rw [hc, hu8]
      exact ⟨hlo, hhi, rfl⟩
    · trivial

/-! ## 2. Arithmetic & Table Helpers -/

/-- Register separation needed by `find`. -/
structure FindRegs (va out : X64Reg) : Prop where
  va_ne_out : va ≠ out
  va_ne_ax  : va ≠ rax
  va_ne_sp  : va ≠ rsp
  out_ne_ax : out ≠ rax
  out_ne_sp : out ≠ rsp

theorem findRegs_rdi_rdx : FindRegs rdi rdx := by constructor <;> decide
theorem findRegs_rsi_rcx : FindRegs rsi rcx := by constructor <;> decide

private theorem FindRegs.rsp_not_mem {va out : X64Reg} (R : FindRegs va out) : rsp ∉ [rax, out] := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, _root_.not_or]
  exact ⟨by decide, Ne.symm R.out_ne_sp⟩

private theorem FindRegs.va_not_mem {va out : X64Reg} (R : FindRegs va out) : va ∉ [rax, out] := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, _root_.not_or]
  exact ⟨R.va_ne_ax, R.va_ne_out⟩

private theorem sext_ofNat_small {n : Nat} (hn : n < 2 ^ 31) :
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

private theorem tblWord_ro_stack {ver : Version} {cfg : AgaveConfig} {feat : Features}
    {env : HostEnv} {HL : HostLayout} {m : GuestMem} {s0 : State}
    (hm : GuestMapped ver feat env HL m s0) (hg : cfg.enableStackFrameGaps = false) :
    tblWords ver cfg (fun k => env.field64 s0.proc.mm.mem (8 * k)) 4 =
      slotAdj 2 (HL.flatPtr .stack) := by
  have ps := hm.flat_ptr .stack
  simp only [flatPtrOff] at ps
  cases hl : ver.lowerRodataVaddr <;>
    simp [tblWords, tblOver, upd, rodataTagOf, hl, hg, ps]

private theorem tblDisp_sext (store : Bool) (i : UInt8) (h1 : 1 ≤ i.toNat) (h3 : i.toNat ≤ 3) :
    ((tblOf store + 16 * Int32.ofNat i.toNat).toBitVec.signExtend 64 =
      BitVec.ofNat 64 (56 + 8 * entryWord store i.toNat 0)) ∧
    ((tblOf store + 16 * Int32.ofNat i.toNat + 8).toBitVec.signExtend 64 =
      BitVec.ofNat 64 (56 + 8 * entryWord store i.toNat 1)) := by
  have hi : i = 1 ∨ i = 2 ∨ i = 3 := by
    rcases i with ⟨⟨v, hv⟩⟩
    have : v = 1 ∨ v = 2 ∨ v = 3 := by simp [UInt8.toNat] at h1 h3; omega
    rcases this with rfl | rfl | rfl <;> simp
  cases store <;> rcases hi with rfl | rfl | rfl <;> exact ⟨by decide +kernel, by decide +kernel⟩

private theorem tblOf_sext (store : Bool) :
    ((tblOf store).toBitVec.signExtend 64 = BitVec.ofNat 64 (if store then 136 else 56)) ∧
    ((tblOf store + 8).toBitVec.signExtend 64 = BitVec.ofNat 64 ((if store then 136 else 56) + 8)) := by
  cases store <;> exact ⟨by decide +kernel, by decide +kernel⟩

private theorem perm_of_at {prof : Profile} {s0 s : State} {e : Addr}
    {M : ZellicX86.Memory → VecRegs → Prop} {k : Nat} {g : Gprs}
    (hM_mem : ∀ {mem vec}, M mem vec → mem = s0.proc.mm.mem)
    (h : At s0 e M k g s) {sp : HostSpan} {acc : Access}
    (hp : X86SpanPerm prof.feat s0 sp acc) : X86SpanPerm prof.feat s sp acc := by
  obtain ⟨mem, vec, cf, zf, is, hM⟩ := h
  intro i hi
  obtain ⟨hc, hk⟩ := hp i hi
  exact ⟨hc, by rw [is.mem, is.pkru, hM_mem hM]; exact hk⟩

private theorem table_hit_mem {ver : Version} {cfg : AgaveConfig} {feat : Features}
    {env : HostEnv} {HL : HostLayout} {m : GuestMem} {s0 : State}
    (hm : GuestMapped ver feat env HL m s0) {tag lo span : Nat} {wr : Bool}
    (ht : tag < 5) (h0 : 0 < span)
    (hle : lo + span ≤ (tblWords ver cfg (fun k => env.field64 s0.proc.mm.mem (8 * k))
      (entryWord wr tag 1)).toNat) :
    WinPtr HL m (tag * 2 ^ 32 + lo) span wr (BitVec.ofNat 64 (tag * 2 ^ 32 + lo) +
      tblWords ver cfg (fun k => env.field64 s0.proc.mm.mem (8 * k)) (entryWord wr tag 0)) :=
  table_hit (st := PackedIrState.clearWins { (default : VmState) with mem := m }) (cfg := cfg) hm ht h0 hle

private theorem keep_mem_ax {out : X64Reg} : rax ∈ [rax, out] := by simp
private theorem keep_mem_out {out : X64Reg} : out ∈ [rax, out] := by simp

/-! ## 3. Cold Inline Guess-Table Probe (`tag == 4`) -/

section FindRun

variable {prof : Profile} {ver : Version} {cfg : AgaveConfig} {env : HostEnv} {HL : HostLayout}
  {m : GuestMem} {img : ByteArray} {off : UInt32 → Nat} {L : Nat → Nat} {s0 s : State}
  {J k kc hp top n l : Nat} {g : Gprs} {M : ZellicX86.Memory → VecRegs → Prop}

set_option maxHeartbeats 800000 in
/-- Single 16-bit guess-way probe of `find .any` for `va >>> 32 == 4`. -/
theorem find_any_way {va out : X64Reg} {store : Bool} {v : UInt64} {disp : Int32} {dOff lHere lMissWay : Nat}
    (R : FindRegs va out)
    (C : ImgCode prof s0 img env.code.base M)
    (hM_mem : ∀ {mem vec}, M mem vec → mem = s0.proc.mm.mem)
    (henv : EnvOk prof.feat env s0) (hm : GuestMapped ver prof.feat env HL m s0)
    (hp1 : hp + 24 ≤ env.stack.len)
    (hctx : rd64 s0.proc.mm.mem (Addr.add env.stack.base (hp + 16)) = env.ctx)
    (hn1 : 1 ≤ n) (hn2 : n < 2750) (htag : v.toNat / 2 ^ 32 = 4)
    (hd_sext : disp.toBitVec.signExtend 64 = BitVec.ofNat 64 dOff)
    (hd_in : dOff = 0x118 ∨ dOff = 0x11A)
    (hc : AsmAt img off L J kc (findExtWay va out store (Int32.ofNat n) disp lHere lMissWay (l + 1)))
    (hkc : kc + asmLen (findExtWay va out store (Int32.ofNat n) disp lHere lMissWay (l + 1)) < 2 ^ 30)
    (hlMiss : L lMissWay < 2 ^ 30) (hlBack : L (l + 1) < 2 ^ 30)
    (hcanMiss : Addr.canonical prof.feat.la57 (Addr.add env.code.base (J + L lMissWay)) = true)
    (hcanBack : Addr.canonical prof.feat.la57 (Addr.add env.code.base (J + L (l + 1))) = true)
    (h0 : At s0 env.code.base M (J + kc) g s)
    (hva : g.get va = v.toBitVec) (hsp : g.get rsp = Addr.add env.stack.base hp) :
    ExecReach prof s (fun s' => ∃ g', Keep [rax, out] g g' ∧
      ((At s0 env.code.base M (J + L (l + 1)) g' s' ∧ WinPtr HL m v.toNat n store (g'.get out)) ∨
       At s0 env.code.base M (J + L lMissWay) g' s')) := by
  have hlt_v : v.toNat < 5 * 2 ^ 32 := by omega
  have hsn : (Int32.ofNat n).toBitVec.signExtend 64 = BitVec.ofNat 64 n := sext_ofNat_small (by omega)
  have htb := table_bound (hm.owned_canon _ .table)
  have htabR : X86SpanPerm prof.feat s0 ⟨HL.extPtr, 32 * HL.count⟩ .read := hm.owned_read _ .table
  -- Unpack cold assembly sequence
  dsimp only [findExtWay] at hc hkc
  rw [asmAt_append, asmAt_append] at hc
  obtain ⟨⟨hpre, hmid⟩, htail⟩ := hc
  have hlen_pre : kc + (asmLen ([.lbl lHere, .ins (mov64rr out va), .ins (shift64imm .shr out guessShift),
      .ins (alu32ri32 .and out guessMask), .ins (add64rm out rsp 16),
      .ins (movzx16rm rax out disp), .ins (mov64rm out rsp 16),
      .ins (cmp64rm rax out ctxOffExtRegionsCount), .jcc .ae lMissWay,
      .ins (shift64imm .shl rax 5), .ins (add64rm rax out ctxOffExtRegionsPtr),
      .ins (mov64rr out va), .ins (sub64rm out rax 0), .jcc .b lMissWay,
      .ins (alu64ri32 .add out (Int32.ofNat n)), .ins (cmp64rm out rax 8), .jcc .a lMissWay]) +
      asmLen (if store then [.ins (mov32rm out rax 24), .ins (alu32ri32 .and out 3),
        .ins (alu32ri32 .cmp out 1), .jcc .ne lMissWay, .ins (mov64rr out va), .ins (sub64rm out rax 0)]
      else [.ins (alu64ri32 .sub out (Int32.ofNat n))]) +
      asmLen [.ins (add64rm out rax 16), .jmp (l + 1)]) < 2 ^ 30 := by
    simpa only [asmLen_append] using hkc
  rw [asmAt_cons_lbl, asmAt_cons_ins, asmAt_cons_ins, asmAt_cons_ins, asmAt_cons_ins,
      asmAt_cons_ins, asmAt_cons_ins, asmAt_cons_ins, asmAt_cons_jcc,
      asmAt_cons_ins, asmAt_cons_ins, asmAt_cons_ins, asmAt_cons_ins, asmAt_cons_jcc,
      asmAt_cons_ins, asmAt_cons_ins, asmAt_cons_jcc] at hpre
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, -⟩ := hpre
  -- Step 1..4: out := env.ctx + 4 * j
  have k0 : Keep [rax, out] g g := Keep.refl _ _
  refine ExecReach.trans (ExecReach.of_steps (h0.reg fun _ _ _ _ is _ => by
    have st := K.mov64rr is out va _ (C h0 c1) rfl
    rw [hva, Nat.add_assoc] at st; exact st.mono fun _ h => ⟨_, _, h⟩)) fun s1 h1 => ?_
  have k1 := keep_set k0 keep_mem_out (v := v.toBitVec)
  refine ExecReach.trans (ExecReach.of_steps (h1.reg fun _ _ _ _ is _ => by
    have st := K.shift64imm is .shr out guessShift _ (C h1 c2) rfl
    rw [gprs_get_set_self, evalShr11, Nat.add_assoc] at st; exact st)) fun s2 h2 => ?_
  have k2 := keep_set k1 keep_mem_out (v := v.toBitVec >>> 11)
  refine ExecReach.trans (ExecReach.of_steps (h2.reg fun _ _ _ _ is _ => by
    have st := step_and32ri is out guessMask (C h2 c3)
    rw [gprs_get_set_self, Nat.add_assoc] at st; exact st)) fun s3 h3 => ?_
  obtain ⟨j, hj, hslot⟩ := guess_slot v.toBitVec
  rw [show guessMask = (0x7FC : Int32) from rfl, hslot] at h3
  have k3 := keep_set k2 keep_mem_out (v := BitVec.ofNat 64 (4 * j))
  refine ExecReach.trans (ExecReach.of_steps (h3.reg fun mem _ _ _ is hM => by
    obtain rfl : mem = s0.proc.mm.mem := hM_mem hM
    have st := K.add64rm_at is out rsp 16 _ env.stack (hp + 16) (C h3 c4)
      (perm_of_at hM_mem h3 henv.stack_read) (by omega)
      (by rw [k3 rsp R.rsp_not_mem, hsp]; exact addr_up (c := 16) (by decide +kernel) rfl) rfl
    rw [gprs_get_set_self, hctx, BitVec.add_comm, Nat.add_assoc] at st; exact st)) fun s4 h4 => ?_
  have k4 := keep_set k3 keep_mem_out (v := env.ctx + BitVec.ofNat 64 (4 * j))
  -- Step 5: movzx16rm rax out disp -> idx < 2^16 < 2^32
  let idxBv := ofBytesLE 16 (readBytes s0.proc.mm.mem (Addr.add env.ctxSpan.base (4 * j + dOff)) 2)
  let idx := idxBv.toNat
  have hidx32 : idx < 2 ^ 32 := Nat.lt_trans idxBv.isLt (by decide)
  have hzext16 : idxBv.setWidth 64 = BitVec.ofNat 64 idx := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  refine ExecReach.trans (ExecReach.of_steps (h4.reg fun mem _ cf zf is hM => by
    obtain rfl : mem = s0.proc.mm.mem := hM_mem hM
    have st := K.movzx16rm is rax out disp _ env.ctxSpan (4 * j + dOff) (C h4 c5)
      (perm_of_at hM_mem h4 henv.ctx_read) (show 4 * j + dOff + 2 ≤ 0x918 by rcases hd_in with rfl | rfl <;> omega)
      (by rw [gprs_get_set_self]; exact addr_up hd_sext rfl) rfl
    rw [hzext16, Nat.add_assoc] at st
    exact st.mono fun _ h => ⟨cf, zf, h⟩)) fun s5 h5 => ?_
  have k5 := keep_set k4 keep_mem_ax (v := BitVec.ofNat 64 idx)
  -- Step 6: mov64rm out rsp 16 -> env.ctx
  refine ExecReach.trans (ExecReach.of_steps (h5.reg fun mem _ cf zf is hM => by
    obtain rfl : mem = s0.proc.mm.mem := hM_mem hM
    have st := K.mov64rm is out rsp 16 _ env.stack (hp + 16) (C h5 c6)
      (perm_of_at hM_mem h5 henv.stack_read) (by omega)
      (by rw [k5 rsp R.rsp_not_mem, hsp]; exact addr_up (c := 16) (by decide +kernel) rfl) rfl
    rw [hctx, Nat.add_assoc] at st
    exact st.mono fun _ h => ⟨cf, zf, h⟩)) fun s6 h6 => ?_
  have k6 := keep_set k5 keep_mem_out (v := env.ctx)
  have hax6 : ((((g.set out v.toBitVec).set out (v.toBitVec >>> 11)).set out (BitVec.ofNat 64 (4 * j))).set out
      (env.ctx + BitVec.ofNat 64 (4 * j)) |>.set rax (BitVec.ofNat 64 idx) |>.set out env.ctx).get rax = BitVec.ofNat 64 idx := by
    rw [gprs_get_set_ne _ R.out_ne_ax, gprs_get_set_self]
  have hout6 : ((((g.set out v.toBitVec).set out (v.toBitVec >>> 11)).set out (BitVec.ofNat 64 (4 * j))).set out
      (env.ctx + BitVec.ofNat 64 (4 * j)) |>.set rax (BitVec.ofNat 64 idx) |>.set out env.ctx).get out = env.ctx :=
    gprs_get_set_self _ _ _
  have h6' : At s0 env.code.base M (J + (kc + 3 + 4 + (alu32ri32 .and out 2044).length + (add64rm out rsp 16).length +
      (movzx16rm rax out disp).length + (mov64rm out rsp 16).length))
      ((((g.set out v.toBitVec).set out (v.toBitVec >>> 11)).set out (BitVec.ofNat 64 (4 * j))).set out
        (env.ctx + BitVec.ofNat 64 (4 * j)) |>.set rax (BitVec.ofNat 64 idx) |>.set out env.ctx) s6 := h6
  generalize ((((g.set out v.toBitVec).set out (v.toBitVec >>> 11)).set out (BitVec.ofNat 64 (4 * j))).set out
      (env.ctx + BitVec.ofNat 64 (4 * j)) |>.set rax (BitVec.ofNat 64 idx) |>.set out env.ctx) = g6 at h6' k6 hax6 hout6
  clear h6; rename_i _
  have h6 := h6'; clear h6'
  -- Step 7..8: cmp rax, [out + 0x110]; jae lMissWay
  have hk7_lt : kc + (mov64rr out va).length + (shift64imm .shr out guessShift).length +
      (alu32ri32 .and out guessMask).length + (add64rm out rsp 16).length +
      (movzx16rm rax out disp).length + (mov64rm out rsp 16).length +
      (cmp64rm rax out ctxOffExtRegionsCount).length + 6 < 2 ^ 30 := by
    simp only [asmLen, List.map, List.sum_cons, List.sum_nil, Asm.len] at hlen_pre; omega
  have t7 := at_jcc_step C h6 .ae lMissWay
    (fun mem _ _ _ is hM => by
      obtain rfl : mem = s0.proc.mm.mem := hM_mem hM
      have st := K.cmp64rm is rax out ctxOffExtRegionsCount _ env.ctxSpan 0x110 (C h6 c7)
        (perm_of_at hM_mem h6 henv.ctx_read) (show 0x110 + 8 ≤ 0x918 by decide)
        (by rw [hout6]; exact congrArg (env.ctx + ·) (by decide +kernel)) rfl
      rw [show rd64 s0.proc.mm.mem (Addr.add env.ctxSpan.base 0x110) = BitVec.ofNat 64 HL.count from hm.ext_count,
          hax6, Nat.add_assoc] at st
      exact st) c8 hk7_lt hlMiss hcanMiss rfl
  refine ExecReach.trans (ExecReach.of_steps t7) fun s7 h7 => ?_
  by_cases hlt : idx < HL.count
  case neg =>
    have hcf : decide ((BitVec.ofNat 64 idx).toNat < (BitVec.ofNat 64 HL.count).toNat) = false := by
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      exact decide_eq_false hlt
    simp only [cc_ae_t hcf, ↓reduceIte] at h7
    exact ExecReach.refl ⟨_, k6, .inr h7⟩
  have hcf7 : decide ((BitVec.ofNat 64 idx).toNat < (BitVec.ofNat 64 HL.count).toNat) = true := by
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    exact decide_eq_true hlt
  simp only [cc_ae_f hcf7, Bool.false_eq_true, ↓reduceIte] at h7
  -- Step 9..10: shl rax, 5; add rax, [out + 0x108] -> Addr.add HL.extPtr (32 * idx)
  refine ExecReach.trans (ExecReach.of_steps (h7.reg fun _ _ _ _ is _ => by
    have st := K.shift64imm is .shl rax 5 _ (C h7 c9) rfl
    rw [hax6, evalShl5, ofNat_shl5, Nat.add_assoc] at st; exact st)) fun s8 h8 => ?_
  have k8 := keep_set k6 keep_mem_ax (v := BitVec.ofNat 64 (32 * idx))
  refine ExecReach.trans (ExecReach.of_steps (h8.reg fun mem _ _ _ is hM => by
    obtain rfl : mem = s0.proc.mm.mem := hM_mem hM
    have st := K.add64rm_at is rax out ctxOffExtRegionsPtr _ env.ctxSpan 0x108 (C h8 c10)
      (perm_of_at hM_mem h8 henv.ctx_read) (show 0x108 + 8 ≤ 0x918 by decide)
      (by rw [gprs_get_set_ne _ (Ne.symm R.out_ne_ax), hout6]; exact congrArg (env.ctx + ·) (by decide +kernel)) rfl
    rw [gprs_get_set_self, show rd64 s0.proc.mm.mem (Addr.add env.ctxSpan.base 0x108) = HL.extPtr from hm.ext_ptr,
        BitVec.add_comm, Nat.add_assoc] at st
    exact st)) fun s9 h9 => ?_
  have k9 := keep_set k8 keep_mem_ax (v := HL.extPtr + BitVec.ofNat 64 (32 * idx))
  -- Step 11..13: mov out, va; sub out, [rax + 0]; jb lMissWay
  refine ExecReach.trans (ExecReach.of_steps (h9.reg fun _ _ _ _ is _ => by
    have st := K.mov64rr is out va _ (C h9 c11) rfl
    rw [k9 va R.va_not_mem, hva, Nat.add_assoc] at st
    exact st.mono fun _ h => ⟨_, _, h⟩)) fun s10 h10 => ?_
  have k10 := keep_set k9 keep_mem_out (v := v.toBitVec)
  have hax10 : ((g6.set rax (BitVec.ofNat 64 (32 * idx))).set rax (HL.extPtr + BitVec.ofNat 64 (32 * idx)) |>.set out v.toBitVec).get rax =
      Addr.add HL.extPtr (32 * idx) := by
    rw [gprs_get_set_ne _ R.out_ne_ax, gprs_get_set_self]; rfl
  have hout10 : ((g6.set rax (BitVec.ofNat 64 (32 * idx))).set rax (HL.extPtr + BitVec.ofNat 64 (32 * idx)) |>.set out v.toBitVec).get out =
      v.toBitVec := gprs_get_set_self _ _ _
  generalize ((g6.set rax (BitVec.ofNat 64 (32 * idx))).set rax (HL.extPtr + BitVec.ofNat 64 (32 * idx)) |>.set out v.toBitVec) = g10
    at h10 k10 hax10 hout10
  have hext := hm.ext_at idx hlt
  have hk12_lt : kc + (mov64rr out va).length + (shift64imm .shr out guessShift).length +
      (alu32ri32 .and out guessMask).length + (add64rm out rsp 16).length +
      (movzx16rm rax out disp).length + (mov64rm out rsp 16).length +
      (cmp64rm rax out ctxOffExtRegionsCount).length + 6 +
      (shift64imm .shl rax 5).length + (add64rm rax out ctxOffExtRegionsPtr).length +
      (mov64rr out va).length + (sub64rm out rax 0).length + 6 < 2 ^ 30 := by
    simp only [asmLen, List.map, List.sum_cons, List.sum_nil, Asm.len] at hlen_pre; omega
  have t12 := at_jcc_step C h10 .b lMissWay
    (fun mem _ _ _ is hM => by
      obtain rfl : mem = s0.proc.mm.mem := hM_mem hM
      have st := K.sub64rm is out rax 0 _ ⟨HL.extPtr, 32 * HL.count⟩ (32 * idx) (C h10 c12)
        (perm_of_at hM_mem h10 htabR) (show 32 * idx + 8 ≤ 32 * HL.count by omega)
        (by rw [hax10]; exact addr_up (c := 0) (by decide +kernel) (Nat.add_zero _)) rfl
      rw [show rd64 s0.proc.mm.mem (Addr.add HL.extPtr (32 * idx)) = (HL.ext idx).vmAddr from hext.1,
          hout10, Nat.add_assoc] at st
      exact st) c13 hk12_lt hlMiss hcanMiss rfl
  refine ExecReach.trans (ExecReach.of_steps t12) fun s11 h11 => ?_
  have k11 := keep_set k10 keep_mem_out (v := v.toBitVec - (HL.ext idx).vmAddr)
  by_cases hlo : v.toNat < (HL.ext idx).vmAddr.toNat
  · have hcf11 : decide (v.toBitVec.toNat < (HL.ext idx).vmAddr.toNat) = true := decide_eq_true hlo
    simp only [cc_b_t hcf11, ↓reduceIte] at h11
    exact ExecReach.refl ⟨_, k11, .inr h11⟩
  have hle : (HL.ext idx).vmAddr.toNat ≤ v.toNat := by omega
  have hcf11 : decide (v.toBitVec.toNat < (HL.ext idx).vmAddr.toNat) = false := decide_eq_false hlo
  simp only [cc_b_f hcf11, Bool.false_eq_true, ↓reduceIte] at h11
  -- Step 14..16: add out, n; cmp out, [rax + 8]; ja lMissWay
  refine ExecReach.trans (ExecReach.of_steps (h11.reg fun _ _ _ _ is _ => by
    have st := K.add64ri is out (Int32.ofNat n) _ (C h11 c14) rfl
    rw [gprs_get_set_self, hsn, Nat.add_assoc] at st; exact st.mono fun _ h => ⟨_, _, h⟩)) fun s12 h12 => ?_
  have k12 := keep_set k11 keep_mem_out (v := v.toBitVec - (HL.ext idx).vmAddr + BitVec.ofNat 64 n)
  have hax12 : ((g10.set out (v.toBitVec - (HL.ext idx).vmAddr)).set out
      (v.toBitVec - (HL.ext idx).vmAddr + BitVec.ofNat 64 n)).get rax = Addr.add HL.extPtr (32 * idx) := by
    rw [gprs_get_set_ne _ R.out_ne_ax, gprs_get_set_ne _ R.out_ne_ax, hax10]
  have hout12 : ((g10.set out (v.toBitVec - (HL.ext idx).vmAddr)).set out
      (v.toBitVec - (HL.ext idx).vmAddr + BitVec.ofNat 64 n)).get out =
      v.toBitVec - (HL.ext idx).vmAddr + BitVec.ofNat 64 n := gprs_get_set_self _ _ _
  generalize ((g10.set out (v.toBitVec - (HL.ext idx).vmAddr)).set out
      (v.toBitVec - (HL.ext idx).vmAddr + BitVec.ofNat 64 n)) = g12 at h12 k12 hax12 hout12
  have hk15_lt : kc + (mov64rr out va).length + (shift64imm .shr out guessShift).length +
      (alu32ri32 .and out guessMask).length + (add64rm out rsp 16).length +
      (movzx16rm rax out disp).length + (mov64rm out rsp 16).length +
      (cmp64rm rax out ctxOffExtRegionsCount).length + 6 +
      (shift64imm .shl rax 5).length + (add64rm rax out ctxOffExtRegionsPtr).length +
      (mov64rr out va).length + (sub64rm out rax 0).length + 6 +
      (alu64ri32 .add out (Int32.ofNat n)).length + (cmp64rm out rax 8).length + 6 < 2 ^ 30 := by
    simp only [asmLen, List.map, List.sum_cons, List.sum_nil, Asm.len] at hlen_pre; omega
  have hdiff_nat : (v.toBitVec - (HL.ext idx).vmAddr + BitVec.ofNat 64 n).toNat =
      v.toNat - (HL.ext idx).vmAddr.toNat + n := by
    have hsub : (v.toBitVec - (HL.ext idx).vmAddr).toNat = v.toNat - (HL.ext idx).vmAddr.toNat := by
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr hle)]; rfl
    rw [BitVec.toNat_add, hsub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have t15 := at_jcc_step C h12 .a lMissWay
    (fun mem _ _ _ is hM => by
      obtain rfl : mem = s0.proc.mm.mem := hM_mem hM
      have st := K.cmp64rm is out rax 8 _ ⟨HL.extPtr, 32 * HL.count⟩ (32 * idx + 8) (C h12 c15)
        (perm_of_at hM_mem h12 htabR) (show 32 * idx + 8 + 8 ≤ 32 * HL.count by omega)
        (by rw [hax12]; exact addr_up (c := 8) (by decide +kernel) rfl) rfl
      have hlen_at : rd64 s0.proc.mm.mem (Addr.add HL.extPtr (32 * idx + 8)) = (HL.ext idx).len := by
        rw [← addr_add_add]; exact hext.2.1
      rw [hlen_at, hout12, Nat.add_assoc] at st
      exact st) c16 hk15_lt hlMiss hcanMiss rfl
  refine ExecReach.trans (ExecReach.of_steps t15) fun s13 h13 => ?_
  by_cases hov : (HL.ext idx).len.toNat < v.toNat - (HL.ext idx).vmAddr.toNat + n
  · have hcf13 : decide ((v.toBitVec - (HL.ext idx).vmAddr + BitVec.ofNat 64 n).toNat < (HL.ext idx).len.toNat) = false := by
      rw [hdiff_nat]; exact decide_eq_false (by omega)
    have hzf13 : (v.toBitVec - (HL.ext idx).vmAddr + BitVec.ofNat 64 n == (HL.ext idx).len) = false :=
      beq_eq_false_iff_ne.mpr fun e => by have := congrArg BitVec.toNat e; rw [hdiff_nat] at this; omega
    simp only [cc_a_t hcf13 hzf13, ↓reduceIte] at h13
    exact ExecReach.refl ⟨_, k12, .inr h13⟩
  have hbe : decide ((v.toBitVec - (HL.ext idx).vmAddr + BitVec.ofNat 64 n).toNat < (HL.ext idx).len.toNat) = true ∨
      (v.toBitVec - (HL.ext idx).vmAddr + BitVec.ofNat 64 n == (HL.ext idx).len) = true := by
    by_cases hl' : v.toNat - (HL.ext idx).vmAddr.toNat + n < (HL.ext idx).len.toNat
    · exact Or.inl (by rw [hdiff_nat]; exact decide_eq_true hl')
    · exact Or.inr (beq_iff_eq.mpr (BitVec.eq_of_toNat_eq (by rw [hdiff_nat]; omega)))
  simp only [cc_a_f hbe, Bool.false_eq_true, ↓reduceIte] at h13
  have hfit : v.toNat - (HL.ext idx).vmAddr.toNat + n ≤ (HL.ext idx).len.toNat := by omega
  -- Helper for final 2 instructions: add out, [rax + 16]; jmp (l + 1)
  let preAsm : List Asm := [.lbl lHere, .ins (mov64rr out va), .ins (shift64imm .shr out guessShift),
      .ins (alu32ri32 .and out guessMask), .ins (add64rm out rsp 16),
      .ins (movzx16rm rax out disp), .ins (mov64rm out rsp 16),
      .ins (cmp64rm rax out ctxOffExtRegionsCount), .jcc .ae lMissWay,
      .ins (shift64imm .shl rax 5), .ins (add64rm rax out ctxOffExtRegionsPtr),
      .ins (mov64rr out va), .ins (sub64rm out rax 0), .jcc .b lMissWay,
      .ins (alu64ri32 .add out (Int32.ofNat n)), .ins (cmp64rm out rax 8), .jcc .a lMissWay]
  let midAsm : List Asm := if store then [.ins (mov32rm out rax 24), .ins (alu32ri32 .and out 3),
      .ins (alu32ri32 .cmp out 1), .jcc .ne lMissWay, .ins (mov64rr out va), .ins (sub64rm out rax 0)]
      else [.ins (alu64ri32 .sub out (Int32.ofNat n))]
  change kc + (asmLen preAsm + asmLen midAsm + asmLen [.ins (add64rm out rax 16), .jmp (l + 1)]) < 2 ^ 30 at hlen_pre
  change AsmAt img off L J (kc + asmLen preAsm) midAsm at hmid
  change AsmAt img off L J (kc + asmLen (preAsm ++ midAsm)) [.ins (add64rm out rax 16), .jmp (l + 1)] at htail
  have hfin : ∀ {s14 : State} {g14 : Gprs},
      Keep [rax, out] g g14 →
      g14.get rax = Addr.add HL.extPtr (32 * idx) →
      g14.get out = v.toBitVec - (HL.ext idx).vmAddr →
      (store = true → (HL.ext idx).flags &&& 3 = 1) →
      At s0 env.code.base M (J + (kc + asmLen preAsm + asmLen midAsm)) g14 s14 →
      ExecReach prof s14 (fun s' => ∃ g', Keep [rax, out] g g' ∧
        ((At s0 env.code.base M (J + L (l + 1)) g' s' ∧ WinPtr HL m v.toNat n store (g'.get out)) ∨
         At s0 env.code.base M (J + L lMissWay) g' s')) := by
    intro s14 g14 k14 hax14 hout14 hfl h14
    rw [asmAt_cons_ins, asmAt_cons_jmp] at htail
    obtain ⟨ct1, ct2, -⟩ := htail
    have hadd_pos : kc + asmLen (preAsm ++ midAsm) = kc + asmLen preAsm + asmLen midAsm := by
      rw [asmLen_append, Nat.add_assoc]
    rw [hadd_pos] at ct1 ct2
    refine ExecReach.trans (ExecReach.of_steps (h14.reg fun mem _ _ _ is hM => by
      obtain rfl : mem = s0.proc.mm.mem := hM_mem hM
      have st := K.add64rm_at is out rax 16 _ ⟨HL.extPtr, 32 * HL.count⟩ (32 * idx + 16) (C h14 ct1)
        (perm_of_at hM_mem h14 htabR) (show 32 * idx + 16 + 8 ≤ 32 * HL.count by omega)
        (by rw [hax14]; exact addr_up (c := 16) (by decide +kernel) rfl) rfl
      have hptr_at : rd64 s0.proc.mm.mem (Addr.add HL.extPtr (32 * idx + 16)) = (HL.ext idx).hostPtr := by
        rw [← addr_add_add]; exact hext.2.2.1
      rw [hptr_at, hout14, BitVec.add_comm, Nat.add_assoc] at st
      exact st)) fun s15 h15 => ?_
    have k15 := keep_set k14 keep_mem_out (v := (HL.ext idx).hostPtr + (v.toBitVec - (HL.ext idx).vmAddr))
    have hkt_lt : kc + asmLen preAsm + asmLen midAsm + (add64rm out rax 16).length + 5 < 2 ^ 30 := by
      simp only [asmLen, List.map, List.sum_cons, List.sum_nil, Asm.len] at hlen_pre ⊢; omega
    refine ExecReach.of_steps ((at_jmp_step C h15 (l + 1) ct2 hkt_lt hlBack hcanBack).mono fun s16 h16 => ?_)
    exact ⟨_, k15, .inl ⟨h16, by rw [gprs_get_set_self]; exact winPtr_ext hlt hle hfit hfl⟩⟩
  have hpre_eq : kc + (mov64rr out va).length + (shift64imm .shr out guessShift).length +
      (alu32ri32 .and out guessMask).length + (add64rm out rsp 16).length +
      (movzx16rm rax out disp).length + (mov64rm out rsp 16).length +
      (cmp64rm rax out ctxOffExtRegionsCount).length + 6 +
      (shift64imm .shl rax 5).length + (add64rm rax out ctxOffExtRegionsPtr).length +
      (mov64rr out va).length + (sub64rm out rax 0).length + 6 +
      (alu64ri32 .add out (Int32.ofNat n)).length + (cmp64rm out rax 8).length + 6 =
      kc + asmLen preAsm := by
    simp only [preAsm, asmLen, List.map, List.sum_cons, List.sum_nil, Asm.len]; omega
  rw [hpre_eq] at h13
  cases store with
  | false =>
    have hmid' : AsmAt img off L J (kc + asmLen preAsm) [.ins (alu64ri32 .sub out (Int32.ofNat n))] := hmid
    rw [asmAt_cons_ins] at hmid'
    obtain ⟨cm1, -⟩ := hmid'
    refine ExecReach.trans (ExecReach.of_steps (h13.reg fun _ _ _ _ is _ => by
      have st := K.sub64ri is out (Int32.ofNat n) _ (C h13 cm1) rfl
      rw [hout12, hsn, BitVec.add_sub_cancel, Nat.add_assoc] at st
      exact st.mono fun _ h => ⟨_, _, h⟩)) fun s14 h14 => ?_
    have k14 := keep_set k12 keep_mem_out (v := v.toBitVec - (HL.ext idx).vmAddr)
    refine hfin k14 (by rw [gprs_get_set_ne _ R.out_ne_ax, hax12]) (gprs_get_set_self _ _ _) (fun h => by cases h) ?_
    exact h14.cast (by simp only [midAsm, Bool.false_eq_true, ↓reduceIte, asmLen, List.map, List.sum_cons, List.sum_nil, Asm.len]; omega) rfl
  | true =>
    have hmid' : AsmAt img off L J (kc + asmLen preAsm)
        [.ins (mov32rm out rax 24), .ins (alu32ri32 .and out 3), .ins (alu32ri32 .cmp out 1),
         .jcc .ne lMissWay, .ins (mov64rr out va), .ins (sub64rm out rax 0)] := hmid
    rw [asmAt_cons_ins, asmAt_cons_ins, asmAt_cons_ins, asmAt_cons_jcc, asmAt_cons_ins, asmAt_cons_ins] at hmid'
    obtain ⟨cm1, cm2, cm3, cm4, cm5, cm6, -⟩ := hmid'
    refine ExecReach.trans (ExecReach.of_steps (h13.reg fun mem _ cf zf is hM => by
      obtain rfl : mem = s0.proc.mm.mem := hM_mem hM
      have st := K.mov32rm is out rax 24 _ ⟨HL.extPtr, 32 * HL.count⟩ (32 * idx + 24) (C h13 cm1)
        (perm_of_at hM_mem h13 htabR) (show 32 * idx + 24 + 4 ≤ 32 * HL.count by omega)
        (by rw [hax12]; exact addr_up (c := 24) (by decide +kernel) rfl) rfl
      have hfl_at : rd32 s0.proc.mm.mem (Addr.add HL.extPtr (32 * idx + 24)) = (HL.ext idx).flags := by
        rw [← addr_add_add]; exact hext.2.2.2
      rw [hfl_at, Nat.add_assoc] at st
      exact st.mono fun _ h => ⟨cf, zf, h⟩)) fun s14 h14 => ?_
    have k14 := keep_set k12 keep_mem_out (v := (HL.ext idx).flags.setWidth 64)
    refine ExecReach.trans (ExecReach.of_steps (h14.reg fun _ _ _ _ is _ => by
      have st := step_and32ri is out 3 (C h14 cm2)
      rw [gprs_get_set_self, zext_trunc32, i32_bv_3, Nat.add_assoc] at st; exact st)) fun s15 h15 => ?_
    have k15 := keep_set k14 keep_mem_out (v := ((HL.ext idx).flags &&& 3).setWidth 64)
    have hkm_lt : kc + asmLen preAsm + (mov32rm out rax 24).length + (alu32ri32 .and out 3).length +
        (alu32ri32 .cmp out 1).length + 6 < 2 ^ 30 := by
      simp only [midAsm, ↓reduceIte, asmLen, List.map, List.sum_cons, List.sum_nil, Asm.len] at hlen_pre ⊢; omega
    have t15 := at_jcc_step C h15 .ne lMissWay
      (fun _ _ _ _ is _ => by
        have st := step_cmp32ri is out 1 (C h15 cm3)
        rw [gprs_get_set_self, zext_trunc32, i32_bv_1, Nat.add_assoc] at st; exact st)
      cm4 hkm_lt hlMiss hcanMiss rfl
    refine ExecReach.trans (ExecReach.of_steps t15) fun s16 h16 => ?_
    by_cases hfl : (HL.ext idx).flags &&& 3 = 1
    case neg =>
      simp only [cc_ne_t (beq_eq_false_iff_ne.mpr hfl), ↓reduceIte] at h16
      exact ExecReach.refl ⟨_, k15, .inr h16⟩
    simp only [cc_ne_f (beq_iff_eq.mpr hfl), Bool.false_eq_true, ↓reduceIte] at h16
    refine ExecReach.trans (ExecReach.of_steps (h16.reg fun _ _ _ _ is _ => by
      have st := K.mov64rr is out va _ (C h16 cm5) rfl
      rw [k15 va R.va_not_mem, hva, Nat.add_assoc] at st
      exact st.mono fun _ h => ⟨_, _, h⟩)) fun s17 h17 => ?_
    have k17 := keep_set k15 keep_mem_out (v := v.toBitVec)
    have hax17 : (((g12.set out ((HL.ext idx).flags.setWidth 64)).set out
        (((HL.ext idx).flags &&& 3).setWidth 64)).set out v.toBitVec).get rax =
        Addr.add HL.extPtr (32 * idx) := by
      rw [gprs_get_set_ne _ R.out_ne_ax, gprs_get_set_ne _ R.out_ne_ax, gprs_get_set_ne _ R.out_ne_ax, hax12]
    refine ExecReach.trans (ExecReach.of_steps (h17.reg fun mem _ _ _ is hM => by
      obtain rfl : mem = s0.proc.mm.mem := hM_mem hM
      have st := K.sub64rm is out rax 0 _ ⟨HL.extPtr, 32 * HL.count⟩ (32 * idx) (C h17 cm6)
        (perm_of_at hM_mem h17 htabR) (show 32 * idx + 8 ≤ 32 * HL.count by omega)
        (by rw [hax17]; exact addr_up (c := 0) (by decide +kernel) (Nat.add_zero _)) rfl
      rw [gprs_get_set_self, show rd64 s0.proc.mm.mem (Addr.add HL.extPtr (32 * idx)) = (HL.ext idx).vmAddr from hext.1,
          Nat.add_assoc] at st
      exact st.mono fun _ h => ⟨_, _, h⟩)) fun s18 h18 => ?_
    have k18 := keep_set k17 keep_mem_out (v := v.toBitVec - (HL.ext idx).vmAddr)
    refine hfin k18 (by rw [gprs_get_set_ne _ R.out_ne_ax, hax17]) (gprs_get_set_self _ _ _) (fun _ => hfl) ?_
    refine h18.cast ?_ rfl
    have hl5 : (mov64rr out va).length = 3 := rfl
    simp only [midAsm, ↓reduceIte, asmLen, List.map, List.sum_cons, List.sum_nil, Asm.len, hl5]; omega

/-- Cold 2-way path of `find .any` for `va >>> 32 == 4`: tries `row0` (`+0x118`) then `row1` (`+0x11A`). -/
theorem find_any_cold {va out : X64Reg} {store : Bool} {v : UInt64}
    (R : FindRegs va out)
    (C : ImgCode prof s0 img env.code.base M)
    (hM_mem : ∀ {mem vec}, M mem vec → mem = s0.proc.mm.mem)
    (henv : EnvOk prof.feat env s0) (hm : GuestMapped ver prof.feat env HL m s0)
    (hp1 : hp + 24 ≤ env.stack.len)
    (hctx : rd64 s0.proc.mm.mem (Addr.add env.stack.base (hp + 16)) = env.ctx)
    (hn1 : 1 ≤ n) (hn2 : n < 2750) (htag : v.toNat / 2 ^ 32 = 4)
    (hc : AsmAt img off L J kc (find va out .any store (Int32.ofNat n) l).2)
    (hkc : kc + asmLen (find va out .any store (Int32.ofNat n) l).2 < 2 ^ 30)
    (hlWay1 : L (l + 20) = kc + asmLen (findExtWay va out store (Int32.ofNat n) ctxOffRegionGuess l (l + 20) (l + 1)))
    (hlOut : L lOut < 2 ^ 30) (hlBack : L (l + 1) < 2 ^ 30)
    (hcanWay1 : Addr.canonical prof.feat.la57 (Addr.add env.code.base (J + L (l + 20))) = true)
    (hcanOut : Addr.canonical prof.feat.la57 (Addr.add env.code.base (J + L lOut)) = true)
    (hcanBack : Addr.canonical prof.feat.la57 (Addr.add env.code.base (J + L (l + 1))) = true)
    (h0 : At s0 env.code.base M (J + kc) g s)
    (hva : g.get va = v.toBitVec) (hsp : g.get rsp = Addr.add env.stack.base hp) :
    ExecReach prof s (fun s' => ∃ g', Keep [rax, out] g g' ∧
      ((At s0 env.code.base M (J + L (l + 1)) g' s' ∧ WinPtr HL m v.toNat n store (g'.get out)) ∨
       At s0 env.code.base M (J + L lOut) g' s')) := by
  dsimp only [find] at hc hkc
  rw [asmLen_append] at hkc
  rw [asmAt_append] at hc
  obtain ⟨hw0, hw1⟩ := hc
  refine ExecReach.trans (find_any_way R C hM_mem henv hm hp1 hctx hn1 hn2 htag
    (dOff := 0x118) (by decide +kernel) (.inl rfl) hw0 (by omega)
    (by rw [hlWay1]; omega) hlBack hcanWay1 hcanBack h0 hva hsp) fun s1 ⟨g1, k1, h1⟩ => ?_
  rcases h1 with hhit | hmiss0
  · exact ExecReach.refl ⟨g1, k1, .inl hhit⟩
  rw [hlWay1] at hmiss0
  refine (find_any_way R C hM_mem henv hm hp1 hctx hn1 hn2 htag
    (dOff := 0x11A) (by decide +kernel) (.inr rfl) hw1 (by omega)
    hlOut hlBack hcanOut hcanBack hmiss0
    (by rw [k1 va R.va_not_mem, hva]) (by rw [k1 rsp R.rsp_not_mem, hsp])).mono fun s2 ⟨g2, k2, h2⟩ => ?_
  exact ⟨g2, k1.trans k2, h2⟩

/-! ## 4. Unified `find_run` for `.frame`, `.region i`, and `.any` -/

set_option maxHeartbeats 800000 in
/-- **Operand resolution (`find`)**: resolves `[v, v + n)` into host pointer `out` (`WinPtr`),
    or branches to `lOut`. Clobbers only `rax` and `out`, and never writes memory. -/
theorem find_run {va out : X64Reg} {sd : Side} {store : Bool} {v : UInt64}
    (R : FindRegs va out)
    (C : ImgCode prof s0 img env.code.base M)
    (hM_mem : ∀ {mem vec}, M mem vec → mem = s0.proc.mm.mem)
    (henv : EnvOk prof.feat env s0) (hm : GuestMapped ver prof.feat env HL m s0)
    (htab : TablesHold ver cfg env top s0.proc.mm.mem)
    (hg : cfg.enableStackFrameGaps = false)
    (hp1 : hp + 64 ≤ env.stack.len) (htop : top + 272 ≤ env.stack.len)
    (hctx : rd64 s0.proc.mm.mem (Addr.add env.stack.base (hp + 16)) = env.ctx)
    (hent : rd64 s0.proc.mm.mem (Addr.add env.stack.base (hp + 56)) = Addr.add env.stack.base top)
    (hn1 : 1 ≤ n) (hn2 : n < 2750) (hsv : SideValid m v n sd)
    (hc1 : AsmAt img off L J k (find va out sd store (Int32.ofNat n) l).1)
    (hc2 : sd = .any → AsmAt img off L J kc (find va out sd store (Int32.ofNat n) l).2)
    (hk1 : k + asmLen (find va out sd store (Int32.ofNat n) l).1 < 2 ^ 30)
    (hk2 : sd = .any → kc + asmLen (find va out sd store (Int32.ofNat n) l).2 < 2 ^ 30)
    (hlCold : sd = .any → L l = kc)
    (hlWay1 : sd = .any → L (l + 20) = kc + asmLen (findExtWay va out store (Int32.ofNat n) ctxOffRegionGuess l (l + 20) (l + 1)))
    (hlBack : sd = .any → L (l + 1) = k + asmLen (find va out sd store (Int32.ofNat n) l).1)
    (hlOut : L lOut < 2 ^ 30)
    (hcanOut : Addr.canonical prof.feat.la57 (Addr.add env.code.base (J + L lOut)) = true)
    (hcanCold : sd = .any → Addr.canonical prof.feat.la57 (Addr.add env.code.base (J + kc)) = true)
    (hcanWay1 : sd = .any → Addr.canonical prof.feat.la57 (Addr.add env.code.base (J + L (l + 20))) = true)
    (hcanBack : sd = .any → Addr.canonical prof.feat.la57
      (Addr.add env.code.base (J + (k + asmLen (find va out sd store (Int32.ofNat n) l).1))) = true)
    (h0 : At s0 env.code.base M (J + k) g s)
    (hva : g.get va = v.toBitVec) (hsp : g.get rsp = Addr.add env.stack.base hp) :
    ExecReach prof s (fun s' => ∃ g', Keep [rax, out] g g' ∧
      ((At s0 env.code.base M (J + (k + asmLen (find va out sd store (Int32.ofNat n) l).1)) g' s' ∧
        WinPtr HL m v.toNat n store (g'.get out) ∧
        (∀ i, sd = .region i → v.toNat % 2 ^ 32 + n ≤ 2 ^ 32)) ∨
       At s0 env.code.base M (J + L lOut) g' s')) := by
  have hsn : (Int32.ofNat n).toBitVec.signExtend 64 = BitVec.ofNat 64 n := sext_ofNat_small (by omega)
  have k0 : Keep [rax, out] g g := Keep.refl _ _
  cases sd with
  | frame =>
    dsimp only [find] at hc1 hk1 ⊢
    rw [asmAt_cons_ins, asmAt_cons_ins, asmAt_cons_ins] at hc1
    obtain ⟨c1, c2, c3, -⟩ := hc1
    refine ExecReach.trans (ExecReach.of_steps (h0.reg fun mem _ cf zf is hM => by
      obtain rfl : mem = s0.proc.mm.mem := hM_mem hM
      have st := K.mov64rm is out rsp 56 _ env.stack (hp + 56) (C h0 c1)
        (perm_of_at hM_mem h0 henv.stack_read) (by omega)
        (by rw [hsp]; exact addr_up (c := 56) (by decide +kernel) rfl) rfl
      rw [hent, Nat.add_assoc] at st
      exact st.mono fun _ h => ⟨cf, zf, h⟩)) fun s1 h1 => ?_
    have k1 := keep_set k0 keep_mem_out (v := Addr.add env.stack.base top)
    have hword4 : rd64 s0.proc.mm.mem (Addr.add env.stack.base (top + 88)) = slotAdj 2 (HL.flatPtr .stack) := by
      have h4 := htab 4 (by decide)
      rw [show top + 56 + 8 * 4 = top + 88 by omega] at h4
      exact h4.trans (tblWord_ro_stack hm hg)
    refine ExecReach.trans (ExecReach.of_steps (h1.reg fun mem _ cf zf is hM => by
      obtain rfl : mem = s0.proc.mm.mem := hM_mem hM
      have st := K.mov64rm is out out 88 _ env.stack (top + 88) (C h1 c2)
        (perm_of_at hM_mem h1 henv.stack_read) (by omega)
        (by rw [gprs_get_set_self]; exact addr_up (c := 88) (by decide +kernel) rfl) rfl
      rw [hword4, Nat.add_assoc] at st
      exact st.mono fun _ h => ⟨cf, zf, h⟩)) fun s2 h2 => ?_
    have k2 := keep_set k1 keep_mem_out (v := slotAdj 2 (HL.flatPtr .stack))
    refine ExecReach.of_steps ((h2.reg fun _ _ _ _ is _ => by
      have st := K.add64rr is out va _ (C h2 c3) rfl
      rw [gprs_get_set_self, k2 va R.va_not_mem, hva, BitVec.add_comm, Nat.add_assoc] at st
      exact st.mono fun _ h => ⟨_, _, h⟩).mono fun s3 h3 => ?_)
    have k3 := keep_set k2 keep_mem_out (v := v.toBitVec + slotAdj 2 (HL.flatPtr .stack))
    have hl3 : (alu64rr .add out va).length = 3 := rfl
    refine ⟨_, k3, .inl ⟨h3.cast (by simp only [asmLen, List.map, List.sum_cons, List.sum_nil, Asm.len, hl3]; omega) rfl, ?_, fun _ h => by cases h⟩⟩
    rw [gprs_get_set_self]
    obtain ⟨hwr, hlo, hhi⟩ := hsv
    have hvs : m.stack.vaddr.toNat = 2 * 2 ^ 32 := by
      show (getRegion m .stack).vaddr.toNat = 2 * 2 ^ 32
      rw [hm.flat_vaddr .stack (by decide)]; rfl
    have hsb : stackBase.toNat = 2 * 2 ^ 32 := by decide
    have hsz : m.stack.data.size ≤ 2 ^ 32 := hm.flat_size .stack (by decide)
    have hva_eq : v.toBitVec = BitVec.ofNat 64 (2 * 2 ^ 32 + (v.toNat - 2 * 2 ^ 32)) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      show v.toNat = _; omega
    rw [hva_eq, adj_add (tag := 2) (by decide)]
    exact .flat .stack (by show m.stack.vaddr.toNat ≤ v.toNat; omega)
      (by show v.toNat - m.stack.vaddr.toNat + n ≤ m.stack.data.size; omega)
      (fun _ => hwr) (by show _ = Addr.add (HL.flatPtr .stack) (v.toNat - m.stack.vaddr.toNat); rw [hvs])
  | region i =>
    obtain ⟨hi1, hi3, hdiv⟩ := hsv
    have ht5 : i.toNat < 5 := by omega
    dsimp only [find] at hc1 hk1 ⊢
    rw [asmAt_cons_ins, asmAt_cons_ins, asmAt_cons_ins, asmAt_cons_ins, asmAt_cons_jcc,
        asmAt_cons_ins, asmAt_cons_ins] at hc1
    obtain ⟨c1, c2, c3, c4, c5, c6, c7, -⟩ := hc1
    let e := tblOf store + 16 * Int32.ofNat i.toNat
    have he_sext := tblDisp_sext store i hi1 hi3
    refine ExecReach.trans (ExecReach.of_steps (h0.reg fun mem _ cf zf is hM => by
      obtain rfl : mem = s0.proc.mm.mem := hM_mem hM
      have st := K.mov64rm is out rsp 56 _ env.stack (hp + 56) (C h0 c1)
        (perm_of_at hM_mem h0 henv.stack_read) (by omega)
        (by rw [hsp]; exact addr_up (c := 56) (by decide +kernel) rfl) rfl
      rw [hent, Nat.add_assoc] at st
      exact st.mono fun _ h => ⟨cf, zf, h⟩)) fun s1 h1 => ?_
    have k1 := keep_set k0 keep_mem_out (v := Addr.add env.stack.base top)
    refine ExecReach.trans (ExecReach.of_steps (h1.reg fun _ _ cf zf is _ => by
      have st := K.mov32rr is rax va _ (C h1 c2) rfl
      rw [k1 va R.va_not_mem, hva, Nat.add_assoc] at st
      exact st.mono fun _ h => ⟨cf, zf, h⟩)) fun s2 h2 => ?_
    have k2 := keep_set k1 keep_mem_ax (v := (v.toBitVec.setWidth 32).setWidth 64)
    refine ExecReach.trans (ExecReach.of_steps (h2.reg fun _ _ _ _ is _ => by
      have st := K.add64ri is rax (Int32.ofNat n) _ (C h2 c3) rfl
      rw [gprs_get_set_self, hsn, Nat.add_assoc] at st
      exact st.mono fun _ h => ⟨_, _, h⟩)) fun s3 h3 => ?_
    have he_lo : (v.toBitVec.setWidth 32).setWidth 64 + BitVec.ofNat 64 n =
        BitVec.ofNat 64 (v.toNat % 2 ^ 32 + n) := by
      apply BitVec.eq_of_toNat_eq
      have hv' : v.toBitVec.toNat = v.toNat := rfl
      simp only [BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ofNat, hv']; omega
    rw [he_lo] at h3
    have k3 := keep_set k2 keep_mem_ax (v := BitVec.ofNat 64 (v.toNat % 2 ^ 32 + n))
    have hax3 : ((g.set out (Addr.add env.stack.base top)).set rax ((v.toBitVec.setWidth 32).setWidth 64) |>.set rax
        (BitVec.ofNat 64 (v.toNat % 2 ^ 32 + n))).get rax = BitVec.ofNat 64 (v.toNat % 2 ^ 32 + n) :=
      gprs_get_set_self _ _ _
    have hout3 : ((g.set out (Addr.add env.stack.base top)).set rax ((v.toBitVec.setWidth 32).setWidth 64) |>.set rax
        (BitVec.ofNat 64 (v.toNat % 2 ^ 32 + n))).get out = Addr.add env.stack.base top := by
      rw [gprs_get_set_ne _ (Ne.symm R.out_ne_ax), gprs_get_set_ne _ (Ne.symm R.out_ne_ax), gprs_get_set_self]
    generalize ((g.set out (Addr.add env.stack.base top)).set rax ((v.toBitVec.setWidth 32).setWidth 64) |>.set rax
        (BitVec.ofNat 64 (v.toNat % 2 ^ 32 + n))) = g3 at h3 k3 hax3 hout3
    have hword : ∀ j, j < 2 → rd64 s0.proc.mm.mem (Addr.add env.stack.base (top + (56 + 8 * entryWord store i.toNat j))) =
        tblWords ver cfg (fun q => env.field64 s0.proc.mm.mem (8 * q)) (entryWord store i.toNat j) := by
      intro j hj
      exact htab (entryWord store i.toNat j) (by cases store <;> simp [entryWord] <;> omega)
    have hlen_bound : top + (56 + 8 * entryWord store i.toNat 1) + 8 ≤ env.stack.len := by
      cases store <;> simp [entryWord] <;> omega
    have hk4_lt : k + (mov64rm out rsp 56).length + (mov32rr rax va).length +
        (alu64ri32 .add rax (Int32.ofNat n)).length + (cmp64rm rax out (e + 8)).length + 6 < 2 ^ 30 := by
      dsimp only [e]; simp only [asmLen, List.map, List.sum_cons, List.sum_nil, Asm.len] at hk1; omega
    have t4 := at_jcc_step C h3 .a lOut
      (fun mem _ _ _ is hM => by
        obtain rfl : mem = s0.proc.mm.mem := hM_mem hM
        have st := K.cmp64rm is rax out (e + 8) _ env.stack (top + (56 + 8 * entryWord store i.toNat 1))
          (C h3 c4) (perm_of_at hM_mem h3 henv.stack_read) hlen_bound
          (by rw [hout3]; exact addr_up he_sext.2 rfl) rfl
        rw [hword 1 (by decide), hax3, Nat.add_assoc] at st
        exact st) c5 hk4_lt hlOut hcanOut rfl
    refine ExecReach.trans (ExecReach.of_steps t4) fun s4 h4 => ?_
    let w1 := tblWords ver cfg (fun q => env.field64 s0.proc.mm.mem (8 * q)) (entryWord store i.toNat 1)
    let w0 := tblWords ver cfg (fun q => env.field64 s0.proc.mm.mem (8 * q)) (entryWord store i.toNat 0)
    have hlo_lt : (BitVec.ofNat 64 (v.toNat % 2 ^ 32 + n)).toNat = v.toNat % 2 ^ 32 + n := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    by_cases hov : w1.toNat < v.toNat % 2 ^ 32 + n
    · have hcf4 : decide ((BitVec.ofNat 64 (v.toNat % 2 ^ 32 + n)).toNat < w1.toNat) = false := by
        rw [hlo_lt]; exact decide_eq_false (by omega)
      have hzf4 : (BitVec.ofNat 64 (v.toNat % 2 ^ 32 + n) == w1) = false :=
        beq_eq_false_iff_ne.mpr fun heq => by have := congrArg BitVec.toNat heq; rw [hlo_lt] at this; omega
      dsimp only [w1] at hcf4 hzf4
      simp only [cc_a_t hcf4 hzf4, ↓reduceIte] at h4
      exact ExecReach.refl ⟨_, k3, .inr h4⟩
    have hbe : decide ((BitVec.ofNat 64 (v.toNat % 2 ^ 32 + n)).toNat < w1.toNat) = true ∨
        (BitVec.ofNat 64 (v.toNat % 2 ^ 32 + n) == w1) = true := by
      by_cases hl' : v.toNat % 2 ^ 32 + n < w1.toNat
      · exact Or.inl (by rw [hlo_lt]; exact decide_eq_true hl')
      · exact Or.inr (beq_iff_eq.mpr (BitVec.eq_of_toNat_eq (by rw [hlo_lt]; omega)))
    dsimp only [w1] at hbe
    simp only [cc_a_f hbe, Bool.false_eq_true, ↓reduceIte] at h4
    have hlen_b0 : top + (56 + 8 * entryWord store i.toNat 0) + 8 ≤ env.stack.len := by
      cases store <;> simp [entryWord] <;> omega
    refine ExecReach.trans (ExecReach.of_steps (h4.reg fun mem _ cf zf is hM => by
      obtain rfl : mem = s0.proc.mm.mem := hM_mem hM
      have st := K.mov64rm is out out e _ env.stack (top + (56 + 8 * entryWord store i.toNat 0))
        (C h4 c6) (perm_of_at hM_mem h4 henv.stack_read) hlen_b0
        (by rw [hout3]; exact addr_up he_sext.1 rfl) rfl
      rw [hword 0 (by decide), Nat.add_assoc] at st
      exact st.mono fun _ h => ⟨cf, zf, h⟩)) fun s5 h5 => ?_
    have k5 := keep_set k3 keep_mem_out (v := w0)
    refine ExecReach.of_steps ((h5.reg fun _ _ _ _ is _ => by
      have st := K.add64rr is out va _ (C h5 c7) rfl
      rw [gprs_get_set_self, k5 va R.va_not_mem, hva, BitVec.add_comm, Nat.add_assoc] at st
      exact st.mono fun _ h => ⟨_, _, h⟩).mono fun s6 h6 => ?_)
    have k6 := keep_set k5 keep_mem_out (v := v.toBitVec + w0)
    have hl7 : (alu64rr .add out va).length = 3 := rfl
    refine ⟨_, k6, .inl ⟨h6.cast (by dsimp only [e]; simp only [asmLen, List.map, List.sum_cons, List.sum_nil, Asm.len, hl7]; omega) rfl, ?_, fun _ hj => by
      cases hj; have : w1.toNat ≤ 2 ^ 32 := entryLen_le (ver := ver) (cfg := cfg) (cw := fun k => env.field64 s0.proc.mm.mem (8 * k)) (wr := store) ht5; omega⟩⟩
    rw [gprs_get_set_self]
    have hhit := table_hit_mem (cfg := cfg) hm ht5 (by omega : 0 < n) (by omega : v.toNat % 2 ^ 32 + n ≤ w1.toNat)
    have hva_nat : i.toNat * 2 ^ 32 + v.toNat % 2 ^ 32 = v.toNat := by omega
    have hva_bv : BitVec.ofNat 64 (i.toNat * 2 ^ 32 + v.toNat % 2 ^ 32) = v.toBitVec := by
      rw [hva_nat]; exact BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt v.toNat_lt]; rfl)
    rw [hva_bv, hva_nat] at hhit
    exact hhit
  | any =>
    have hc2' := hc2 rfl
    have hk2' := hk2 rfl
    have hlCold' := hlCold rfl
    have hlWay1' := hlWay1 rfl
    have hlBack' := hlBack rfl
    have hcanCold' := hcanCold rfl
    have hcanWay1' := hcanWay1 rfl
    have hcanBack' := hcanBack rfl
    dsimp only [find] at hc1 hc2' hk1 hk2' hlBack' hcanBack' ⊢
    rw [asmAt_cons_ins, asmAt_cons_ins, asmAt_cons_ins, asmAt_cons_jcc, asmAt_cons_jcc,
        asmAt_cons_ins, asmAt_cons_ins, asmAt_cons_ins, asmAt_cons_ins, asmAt_cons_ins,
        asmAt_cons_jcc, asmAt_cons_ins, asmAt_cons_ins, asmAt_cons_lbl] at hc1
    obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, -⟩ := hc1
    -- Step 1..2: out := v >>> 32
    refine ExecReach.trans (ExecReach.of_steps (h0.reg fun _ _ _ _ is _ => by
      have st := K.mov64rr is out va _ (C h0 c1) rfl
      rw [hva, Nat.add_assoc] at st; exact st.mono fun _ h => ⟨_, _, h⟩)) fun s1 h1 => ?_
    have k1 := keep_set k0 keep_mem_out (v := v.toBitVec)
    refine ExecReach.trans (ExecReach.of_steps (h1.reg fun _ _ _ _ is _ => by
      have st := K.shift64imm is .shr out 32 _ (C h1 c2) rfl
      rw [gprs_get_set_self, evalShr32, Nat.add_assoc] at st; exact st)) fun s2 h2 => ?_
    have htag_bv : v.toBitVec >>> 32 = BitVec.ofNat 64 (v.toNat / 2 ^ 32) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]
      have := v.toNat_lt; show v.toNat / _ = _; omega
    rw [htag_bv] at h2
    have k2 := keep_set k1 keep_mem_out (v := BitVec.ofNat 64 (v.toNat / 2 ^ 32))
    -- Step 3..5: cmp out32, 4; ja lOut; je l
    have htag32 : ((BitVec.ofNat 64 (v.toNat / 2 ^ 32)).setWidth 32).toNat = v.toNat / 2 ^ 32 := by
      have := v.toNat_lt
      rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    have hk3_lt : k + (mov64rr out va).length + (shift64imm .shr out 32).length +
        (alu32ri32 .cmp out 4).length + 6 < 2 ^ 30 := by
      simp only [asmLen, List.map, List.sum_cons, List.sum_nil, Asm.len] at hk1; omega
    have hk4_lt : k + (mov64rr out va).length + (shift64imm .shr out 32).length +
        (alu32ri32 .cmp out 4).length + 6 + 6 < 2 ^ 30 := by
      simp only [asmLen, List.map, List.sum_cons, List.sum_nil, Asm.len] at hk1; omega
    have hc3_b := C h2 c3
    obtain ⟨mem2, vec2, cf2, zf2, is2, hM2⟩ := h2
    have hst3 := step_cmp32ri is2 out 4 hc3_b
    rw [gprs_get_set_self, show (4 : Int32).toBitVec = 4#32 by decide +kernel, Nat.add_assoc] at hst3
    refine ExecReach.trans (ExecReach.of_steps hst3) fun s3 is3 => ?_
    have h3 : At s0 env.code.base M (J + (k + (mov64rr out va).length + (shift64imm .shr out 32).length +
        (alu32ri32 .cmp out 4).length)) ((g.set out v.toBitVec).set out (BitVec.ofNat 64 (v.toNat / 2 ^ 32))) s3 :=
      ⟨mem2, vec2, _, _, is3, hM2⟩
    have h4_32 : (4#32 : BitVec 32).toNat = 4 := rfl
    have hl1_any : (mov64rr out va).length = 3 := rfl
    have hl2_any : (shift64imm .shr out 32).length = 4 := rfl
    by_cases hgt4 : 4 < v.toNat / 2 ^ 32
    · have hcf3 : decide (((BitVec.ofNat 64 (v.toNat / 2 ^ 32)).setWidth 32).toNat < (4#32).toNat) = false := by
        rw [htag32, h4_32]; exact decide_eq_false (by omega)
      have hzf3 : ((BitVec.ofNat 64 (v.toNat / 2 ^ 32)).setWidth 32 == 4#32) = false :=
        beq_eq_false_iff_ne.mpr fun e => by have := congrArg BitVec.toNat e; rw [htag32, h4_32] at this; omega
      have hja := K.jcc32_taken is3 .a _ _ (J + L lOut) (C h3 c4) rfl (cc_a_t hcf3 hzf3)
        (toward_exact env.code.base hk3_lt hlOut) hcanOut rfl
      exact ExecReach.of_steps (hja.mono fun _ h => ⟨_, k2, .inr ⟨mem2, vec2, _, _, h, hM2⟩⟩)
    have hle4 : v.toNat / 2 ^ 32 ≤ 4 := by omega
    have hbe3 : decide (((BitVec.ofNat 64 (v.toNat / 2 ^ 32)).setWidth 32).toNat < (4#32).toNat) = true ∨
        ((BitVec.ofNat 64 (v.toNat / 2 ^ 32)).setWidth 32 == 4#32) = true := by
      by_cases hlt4 : v.toNat / 2 ^ 32 < 4
      · exact Or.inl (by rw [htag32, h4_32]; exact decide_eq_true hlt4)
      · exact Or.inr (beq_iff_eq.mpr (BitVec.eq_of_toNat_eq (by rw [htag32, h4_32]; omega)))
    have hja_fall := K.jcc32_fall is3 .a _ _ (C h3 c4) rfl (cc_a_f hbe3) rfl
    rw [show J + (k + 3 + 4 + (alu32ri32 .cmp out 4).length) + 6 =
        J + (k + (mov64rr out va).length + (shift64imm .shr out 32).length +
        (alu32ri32 .cmp out 4).length + 6) by rw [hl1_any, hl2_any]; omega] at hja_fall
    refine ExecReach.trans (ExecReach.of_steps hja_fall) fun s4 is4 => ?_
    have h4 : At s0 env.code.base M (J + (k + (mov64rr out va).length + (shift64imm .shr out 32).length +
        (alu32ri32 .cmp out 4).length + 6)) ((g.set out v.toBitVec).set out (BitVec.ofNat 64 (v.toNat / 2 ^ 32))) s4 :=
      ⟨mem2, vec2, _, _, is4, hM2⟩
    by_cases heq4 : v.toNat / 2 ^ 32 = 4
    · have hzf4 : ((BitVec.ofNat 64 (v.toNat / 2 ^ 32)).setWidth 32 == 4#32) = true :=
        beq_iff_eq.mpr (BitVec.eq_of_toNat_eq (by rw [htag32, h4_32]; exact heq4))
      have hje := K.jcc32_taken is4 .e _ _ (J + L l) (C h4 c5) rfl (by unfold ccVal; exact hzf4)
        (toward_exact env.code.base hk4_lt (by rw [hlCold']; omega)) (by rw [hlCold']; exact hcanCold') rfl
      refine ExecReach.trans (ExecReach.of_steps hje) fun s5 is5 => ?_
      have h5 : At s0 env.code.base M (J + kc) ((g.set out v.toBitVec).set out (BitVec.ofNat 64 (v.toNat / 2 ^ 32))) s5 := by
        rw [← hlCold']; exact ⟨mem2, vec2, _, _, is5, hM2⟩
      refine (find_any_cold R C hM_mem henv hm (by omega) hctx hn1 hn2 heq4 hc2' hk2' hlWay1' hlOut
        (by rw [hlBack']; exact hk1) hcanWay1' hcanOut (by rw [hlBack']; exact hcanBack') h5
        (by rw [k2 va R.va_not_mem, hva]) (by rw [k2 rsp R.rsp_not_mem, hsp])).mono ?_
      rintro s' ⟨g', kg', hres⟩
      rw [hlBack'] at hres
      exact ⟨g', k2.trans kg', hres.imp (fun ⟨a, b⟩ => ⟨a, b, fun _ h => by cases h⟩) id⟩
    -- Tag < 4: fast window table lookup
    have hlt4 : v.toNat / 2 ^ 32 < 4 := by omega
    have hzf4 : ((BitVec.ofNat 64 (v.toNat / 2 ^ 32)).setWidth 32 == 4#32) = false :=
      beq_eq_false_iff_ne.mpr fun e => heq4 (by have := congrArg BitVec.toNat e; rw [htag32, h4_32] at this; exact this)
    have hje_fall := K.jcc32_fall is4 .e _ _ (C h4 c5) rfl (by unfold ccVal; exact hzf4) rfl
    rw [show J + (k + (mov64rr out va).length + (shift64imm .shr out 32).length +
        (alu32ri32 .cmp out 4).length + 6) + 6 =
        J + (k + (mov64rr out va).length + (shift64imm .shr out 32).length +
        (alu32ri32 .cmp out 4).length + 6 + 6) by omega] at hje_fall
    refine ExecReach.trans (ExecReach.of_steps hje_fall) fun s5 is5 => ?_
    have h5 : At s0 env.code.base M (J + (k + (mov64rr out va).length + (shift64imm .shr out 32).length +
        (alu32ri32 .cmp out 4).length + 6 + 6)) ((g.set out v.toBitVec).set out (BitVec.ofNat 64 (v.toNat / 2 ^ 32))) s5 :=
      ⟨mem2, vec2, _, _, is5, hM2⟩
    -- Step 6: shl out32, 4 -> 16 * tag
    refine ExecReach.trans (ExecReach.of_steps (h5.reg fun _ _ _ _ is _ => by
      have st := step_shl32 is out 4 (by decide) (by decide) (C h5 c6)
      rw [gprs_get_set_self, Nat.add_assoc] at st; exact st)) fun s6 h6 => ?_
    have hshl4 : (((BitVec.ofNat 64 (v.toNat / 2 ^ 32)).setWidth 32 <<< (4 : UInt8).toNat).setWidth 64) =
        BitVec.ofNat 64 (16 * (v.toNat / 2 ^ 32)) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_setWidth, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, htag32, BitVec.toNat_ofNat,
          show (4 : UInt8).toNat = 4 from rfl, show (2 : Nat) ^ 4 = 16 by decide]
      omega
    rw [hshl4] at h6
    have k6 := keep_set k2 keep_mem_out (v := BitVec.ofNat 64 (16 * (v.toNat / 2 ^ 32)))
    -- Step 7: add out, [rsp + 56] -> entry_rsp + 16 * tag
    refine ExecReach.trans (ExecReach.of_steps (h6.reg fun mem _ _ _ is hM => by
      obtain rfl : mem = s0.proc.mm.mem := hM_mem hM
      have st := K.add64rm_at is out rsp 56 _ env.stack (hp + 56) (C h6 c7)
        (perm_of_at hM_mem h6 henv.stack_read) (by omega)
        (by rw [k6 rsp R.rsp_not_mem, hsp]; exact addr_up (c := 56) (by decide +kernel) rfl) rfl
      rw [gprs_get_set_self, hent, BitVec.add_comm, addr_plus rfl, Nat.add_assoc] at st
      exact st)) fun s7 h7 => ?_
    have k7 := keep_set k6 keep_mem_out (v := Addr.add env.stack.base (top + 16 * (v.toNat / 2 ^ 32)))
    -- Step 8..9: mov32rr rax va; add rax, n
    refine ExecReach.trans (ExecReach.of_steps (h7.reg fun _ _ cf zf is _ => by
      have st := K.mov32rr is rax va _ (C h7 c8) rfl
      rw [k7 va R.va_not_mem, hva, Nat.add_assoc] at st
      exact st.mono fun _ h => ⟨cf, zf, h⟩)) fun s8 h8 => ?_
    have k8 := keep_set k7 keep_mem_ax (v := (v.toBitVec.setWidth 32).setWidth 64)
    refine ExecReach.trans (ExecReach.of_steps (h8.reg fun _ _ _ _ is _ => by
      have st := K.add64ri is rax (Int32.ofNat n) _ (C h8 c9) rfl
      rw [gprs_get_set_self, hsn, Nat.add_assoc] at st
      exact st.mono fun _ h => ⟨_, _, h⟩)) fun s9 h9 => ?_
    have he_lo : (v.toBitVec.setWidth 32).setWidth 64 + BitVec.ofNat 64 n =
        BitVec.ofNat 64 (v.toNat % 2 ^ 32 + n) := by
      apply BitVec.eq_of_toNat_eq
      have hv' : v.toBitVec.toNat = v.toNat := rfl
      simp only [BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ofNat, hv']; omega
    rw [he_lo] at h9
    have k9 := keep_set k8 keep_mem_ax (v := BitVec.ofNat 64 (v.toNat % 2 ^ 32 + n))
    have hax9 : ((((((g.set out v.toBitVec).set out (BitVec.ofNat 64 (v.toNat / 2 ^ 32))).set out
        (BitVec.ofNat 64 (16 * (v.toNat / 2 ^ 32)))).set out (Addr.add env.stack.base (top + 16 * (v.toNat / 2 ^ 32)))).set rax
        ((v.toBitVec.setWidth 32).setWidth 64)).set rax (BitVec.ofNat 64 (v.toNat % 2 ^ 32 + n))).get rax =
        BitVec.ofNat 64 (v.toNat % 2 ^ 32 + n) := gprs_get_set_self _ _ _
    have hout9 : ((((((g.set out v.toBitVec).set out (BitVec.ofNat 64 (v.toNat / 2 ^ 32))).set out
        (BitVec.ofNat 64 (16 * (v.toNat / 2 ^ 32)))).set out (Addr.add env.stack.base (top + 16 * (v.toNat / 2 ^ 32)))).set rax
        ((v.toBitVec.setWidth 32).setWidth 64)).set rax (BitVec.ofNat 64 (v.toNat % 2 ^ 32 + n))).get out =
        Addr.add env.stack.base (top + 16 * (v.toNat / 2 ^ 32)) := by
      rw [gprs_get_set_ne _ (Ne.symm R.out_ne_ax), gprs_get_set_ne _ (Ne.symm R.out_ne_ax), gprs_get_set_self]
    generalize ((((((g.set out v.toBitVec).set out (BitVec.ofNat 64 (v.toNat / 2 ^ 32))).set out
        (BitVec.ofNat 64 (16 * (v.toNat / 2 ^ 32)))).set out (Addr.add env.stack.base (top + 16 * (v.toNat / 2 ^ 32)))).set rax
        ((v.toBitVec.setWidth 32).setWidth 64)).set rax (BitVec.ofNat 64 (v.toNat % 2 ^ 32 + n))) = g9 at h9 k9 hax9 hout9
    -- Step 10..11: cmp rax, [out + tbl + 8]; ja lOut
    have hts := tblOf_sext store
    have hword : ∀ j, j < 2 →
        rd64 s0.proc.mm.mem (Addr.add env.stack.base (top + 16 * (v.toNat / 2 ^ 32) + ((if store then 136 else 56) + 8 * j))) =
        tblWords ver cfg (fun q => env.field64 s0.proc.mm.mem (8 * q)) (entryWord store (v.toNat / 2 ^ 32) j) := by
      intro j hj
      have := htab (entryWord store (v.toNat / 2 ^ 32) j) (by cases store <;> simp [entryWord] <;> omega)
      have heq : top + (56 + 8 * entryWord store (v.toNat / 2 ^ 32) j) =
          top + 16 * (v.toNat / 2 ^ 32) + ((if store then 136 else 56) + 8 * j) := by
        cases store <;> simp [entryWord] <;> omega
      rwa [heq] at this
    have hk10_lt : k + (mov64rr out va).length + (shift64imm .shr out 32).length +
        (alu32ri32 .cmp out 4).length + 6 + 6 + (shift32imm .shl out 4).length +
        (add64rm out rsp 56).length + (mov32rr rax va).length +
        (alu64ri32 .add rax (Int32.ofNat n)).length + (cmp64rm rax out (tblOf store + 8)).length + 6 < 2 ^ 30 := by
      simp only [asmLen, List.map, List.sum_cons, List.sum_nil, Asm.len] at hk1; omega
    have hlen_b1 : top + 16 * (v.toNat / 2 ^ 32) + ((if store then 136 else 56) + 8) + 8 ≤ env.stack.len := by
      cases store <;> simp <;> omega
    have t10 := at_jcc_step C h9 .a lOut
      (fun mem _ _ _ is hM => by
        obtain rfl : mem = s0.proc.mm.mem := hM_mem hM
        have st := K.cmp64rm is rax out (tblOf store + 8) _ env.stack
          (top + 16 * (v.toNat / 2 ^ 32) + ((if store then 136 else 56) + 8)) (C h9 c10)
          (perm_of_at hM_mem h9 henv.stack_read) hlen_b1
          (by rw [hout9]; exact addr_up hts.2 rfl) rfl
        rw [show rd64 s0.proc.mm.mem (Addr.add env.stack.base (top + 16 * (v.toNat / 2 ^ 32) + ((if store then 136 else 56) + 8))) =
            tblWords ver cfg (fun q => env.field64 s0.proc.mm.mem (8 * q)) (entryWord store (v.toNat / 2 ^ 32) 1) from hword 1 (by decide),
            hax9, Nat.add_assoc] at st
        exact st) c11 hk10_lt hlOut hcanOut rfl
    refine ExecReach.trans (ExecReach.of_steps t10) fun s10 h10 => ?_
    let w1 := tblWords ver cfg (fun q => env.field64 s0.proc.mm.mem (8 * q)) (entryWord store (v.toNat / 2 ^ 32) 1)
    let w0 := tblWords ver cfg (fun q => env.field64 s0.proc.mm.mem (8 * q)) (entryWord store (v.toNat / 2 ^ 32) 0)
    have hlo_lt : (BitVec.ofNat 64 (v.toNat % 2 ^ 32 + n)).toNat = v.toNat % 2 ^ 32 + n := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    by_cases hov : w1.toNat < v.toNat % 2 ^ 32 + n
    · have hcf10 : decide ((BitVec.ofNat 64 (v.toNat % 2 ^ 32 + n)).toNat < w1.toNat) = false := by
        rw [hlo_lt]; exact decide_eq_false (by omega)
      have hzf10 : (BitVec.ofNat 64 (v.toNat % 2 ^ 32 + n) == w1) = false :=
        beq_eq_false_iff_ne.mpr fun heq => by have := congrArg BitVec.toNat heq; rw [hlo_lt] at this; omega
      dsimp only [w1] at hcf10 hzf10
      simp only [cc_a_t hcf10 hzf10, ↓reduceIte] at h10
      exact ExecReach.refl ⟨_, k9, .inr h10⟩
    have hbe10 : decide ((BitVec.ofNat 64 (v.toNat % 2 ^ 32 + n)).toNat < w1.toNat) = true ∨
        (BitVec.ofNat 64 (v.toNat % 2 ^ 32 + n) == w1) = true := by
      by_cases hl' : v.toNat % 2 ^ 32 + n < w1.toNat
      · exact Or.inl (by rw [hlo_lt]; exact decide_eq_true hl')
      · exact Or.inr (beq_iff_eq.mpr (BitVec.eq_of_toNat_eq (by rw [hlo_lt]; omega)))
    dsimp only [w1] at hbe10
    simp only [cc_a_f hbe10, Bool.false_eq_true, ↓reduceIte] at h10
    have hlen_b0 : top + 16 * (v.toNat / 2 ^ 32) + (if store then 136 else 56) + 8 ≤ env.stack.len := by
      cases store <;> simp <;> omega
    refine ExecReach.trans (ExecReach.of_steps (h10.reg fun mem _ cf zf is hM => by
      obtain rfl : mem = s0.proc.mm.mem := hM_mem hM
      have st := K.mov64rm is out out (tblOf store) _ env.stack
        (top + 16 * (v.toNat / 2 ^ 32) + (if store then 136 else 56)) (C h10 c12)
        (perm_of_at hM_mem h10 henv.stack_read) hlen_b0
        (by rw [hout9]; exact addr_up hts.1 rfl) rfl
      have hw0 := hword 0 (by decide)
      rw [Nat.mul_zero, Nat.add_zero] at hw0
      rw [hw0, Nat.add_assoc] at st
      exact st.mono fun _ h => ⟨cf, zf, h⟩)) fun s11 h11 => ?_
    have k11 := keep_set k9 keep_mem_out (v := w0)
    refine ExecReach.of_steps ((h11.reg fun _ _ _ _ is _ => by
      have st := K.add64rr is out va _ (C h11 c13) rfl
      rw [gprs_get_set_self, k11 va R.va_not_mem, hva, BitVec.add_comm, Nat.add_assoc] at st
      exact st.mono fun _ h => ⟨_, _, h⟩).mono fun s12 h12 => ?_)
    have k12 := keep_set k11 keep_mem_out (v := v.toBitVec + w0)
    have hl13 : (alu64rr .add out va).length = 3 := rfl
    refine ⟨_, k12, .inl ⟨h12.cast (by simp only [asmLen, List.map, List.sum_cons, List.sum_nil, Asm.len, hl13]; omega) rfl, ?_, fun _ h => by cases h⟩⟩
    rw [gprs_get_set_self]
    have hhit := table_hit_mem (cfg := cfg) hm (tag := v.toNat / 2 ^ 32) (by omega) (by omega : 0 < n)
      (by omega : v.toNat % 2 ^ 32 + n ≤ w1.toNat)
    have hva_nat : (v.toNat / 2 ^ 32) * 2 ^ 32 + v.toNat % 2 ^ 32 = v.toNat := by omega
    have hva_bv : BitVec.ofNat 64 ((v.toNat / 2 ^ 32) * 2 ^ 32 + v.toNat % 2 ^ 32) = v.toBitVec := by
      rw [hva_nat]; exact BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt v.toNat_lt]; rfl)
    rw [hva_bv, hva_nat] at hhit
    exact hhit

end FindRun

#trjitt_verify_axioms sideValid_of_valsHold
#trjitt_verify_axioms find_any_cold
#trjitt_verify_axioms find_run

end Trjitt.Backend.X64MemCall
