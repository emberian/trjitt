-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Backend.X64FundedMulti3Core
import Trjitt.Backend.X64OpSimLatch
import Trjitt.Backend.X64ExitPaths
import Trjitt.Backend.X64CallKit

/-! # Local control flow at a funded multiply

Track the unexecuted suffix up to the cold transfer. A taken conditional branch
reaches that exact address. No guard writes memory or a pinned register.
-/

set_option autoImplicit false
namespace Trjitt.Backend.X64FundedMulti3.Native

open ZellicX86 Trjitt.Sbpf Trjitt.Tactics Trjitt.Tactics.ZellicX86Sim
open Trjitt.Emit.X64Encoder Trjitt.Emit.X64Step Trjitt.Emit.MemAndCallSim
open Trjitt.Backend.X64CodeBuf Trjitt.Backend.X64EmitOps Trjitt.Backend.X64Proofs
open Trjitt.Backend.X64RunKit Trjitt.Backend.X64OpSimLatch Trjitt.Backend.X64Adequacy

private structure Here (p : Profile) (s t : State) (endIp : Addr) (g : Gprs) (bs : List Byte) : Prop where
  kept : StateAt s t t.cpu.rip g
  code : BytesAt p.feat t t.cpu.rip bs
  dest : t.cpu.rip.add bs.length = endIp
  canon : Addr.canonical p.feat.la57 endIp = true
  small : bs.length < 2^31

variable {p : Profile} {s t u : State} {endIp : Addr} {g g' : Gprs} {xs ys : List Byte}

private theorem Here.drop (h : Here p s t endIp g (xs ++ ys))
    (step : StateAt t u (t.cpu.rip.add xs.length) g') : Here p s u endIp g' ys := by
  have he := h.dest
  have hn := h.small
  rw [List.length_append] at he hn
  exact ⟨by rw [step.rip_eq]; exact h.kept.trans step,
    by rw [step.rip_eq]; exact step.bytesAt h.code.append_right,
    by rw [step.rip_eq, addr_add_add]; exact he, h.canon, by omega⟩

private theorem Here.near {cc : X64Cond} {bad : Bool}
    (h : Here p s t endIp g (xs ++ (jccRel32 cc (Int32.ofInt ys.length) ++ ys)))
    (test : FlagInsn p xs g cc bad) :
    ExecReach p t fun v => (bad = true ∧ StateAt s v endIp g) ∨
      (bad = false ∧ Here p s v endIp g ys) := by
  refine (ExecReach.of_steps (test t h.kept.tf_false h.kept.gprs_eq h.code.append_left)).trans ?_
  intro a ha
  have hb := h.drop ha.base
  have he := hb.dest
  have hn := hb.small
  rw [List.length_append] at he hn
  have e : (a.cpu.rip.add 6) + (Int32.ofInt (ys.length : Int)).toBitVec.signExtend 64 = endIp := by
    rw [sext_ofInt_nat _ (by omega)]
    change (a.cpu.rip.add 6).add ys.length = _
    rw [addr_add_add]
    exact he
  have hc : Addr.canonical p.feat.la57 ((a.cpu.rip.add 6) +
      (Int32.ofInt (ys.length : Int)).toBitVec.signExtend 64) = true := e.symm ▸ hb.canon
  refine (ExecReach.of_steps (step_jccRel32 p a cc (Int32.ofInt ys.length)
    ha.base.tf_false (fun _ => hc) hb.code.append_left)).mono ?_
  intro v hv
  dsimp only at hv
  rw [rflags_cond_rf_false, ha.flags, ha.base.gprs_eq, h.kept.gprs_eq, e] at hv
  rw [h.kept.gprs_eq] at hb
  cases bad with
  | true => exact .inl ⟨rfl, hb.kept.trans hv⟩
  | false => exact .inr ⟨rfl, hb.drop hv⟩

private theorem Here.short {cc : X64Cond} {bad : Bool}
    (h : Here p s t endIp g (xs ++ (jccRel8 cc (Int8.ofInt ys.length) ++ ys)))
    (h8 : ys.length < 128) (test : FlagInsn p xs g cc bad) :
    ExecReach p t fun v => (bad = true ∧ StateAt s v endIp g) ∨
      (bad = false ∧ Here p s v endIp g ys) := by
  refine (ExecReach.of_steps (test t h.kept.tf_false h.kept.gprs_eq h.code.append_left)).trans ?_
  intro a ha
  have hb := h.drop ha.base
  have he := hb.dest
  rw [List.length_append] at he
  have e : (a.cpu.rip.add 2) + (Int8.ofInt (ys.length : Int)).toBitVec.signExtend 64 = endIp := by
    rw [Trjitt.Backend.X64CallKit.rel8_small _ h8]
    change (a.cpu.rip.add 2).add ys.length = _
    rw [addr_add_add]
    exact he
  have hc : Addr.canonical p.feat.la57 ((a.cpu.rip.add 2) +
      (Int8.ofInt (ys.length : Int)).toBitVec.signExtend 64) = true := e.symm ▸ hb.canon
  refine (ExecReach.of_steps (step_jccRel8 p a cc (Int8.ofInt ys.length)
    ha.base.tf_false (fun _ => hc) hb.code.append_left)).mono ?_
  intro v hv
  dsimp only at hv
  rw [rflags_cond_rf_false, ha.flags, ha.base.gprs_eq, h.kept.gprs_eq, e] at hv
  rw [h.kept.gprs_eq] at hb
  cases bad with
  | true => exact .inl ⟨rfl, hb.kept.trans hv⟩
  | false => exact .inr ⟨rfl, hb.drop hv⟩

private theorem Here.branch {cc : X64Cond} {bad : Bool}
    (h : Here p s t endIp g (xs ++ (guardJcc cc ys.length ++ ys)))
    (test : FlagInsn p xs g cc bad) :
    ExecReach p t fun v => (bad = true ∧ StateAt s v endIp g) ∨
      (bad = false ∧ Here p s v endIp g ys) := by
  unfold guardJcc at h
  split at h
  · exact h.short (by assumption) test
  · exact h.near test

private theorem Here.load {d : Int32} {sp : HostSpan} {o : Nat} {x : BitVec 64}
    (h : Here p s t endIp g (mov64rm rax rsp d ++ ys))
    (hac : s.cpu.rflags.ac = false) (hr : X86SpanPerm p.feat s sp .read)
    (hin : o + 8 ≤ sp.len) (hea : g.get rsp + d.toBitVec.signExtend 64 = Addr.add sp.base o)
    (hx : load64 s.proc.mm.mem (Addr.add sp.base o) = x) :
    ExecReach p t fun v => Here p s v endIp (g.set rax x) ys := by
  have ht : X86SpanPerm p.feat t sp .read := by
    unfold X86SpanPerm at hr ⊢
    intro i hi
    have hh := hr i hi
    exact ⟨hh.1, by rw [h.kept.proc_eq, h.kept.pkru_eq]; exact hh.2⟩
  refine (ExecReach.of_steps (step_mov64rm p t rax rsp d sp o h.kept.tf_false
    (h.kept.ac_eq.trans hac) ht hin (by rw [h.kept.gprs_eq]; exact hea) h.code.append_left)).mono ?_
  intro v hv
  rw [h.kept.proc_eq, h.kept.gprs_eq] at hv
  rw [← hx]
  exact h.drop hv

private theorem Here.add {d : Int32}
    (h : Here p s t endIp g (alu64ri32 .add rax d ++ ys)) :
    ExecReach p t fun v => Here p s v endIp (g.set rax (g.rax + d.toBitVec.signExtend 64)) ys := by
  refine (ExecReach.of_steps (step_alu64ri32 p t .add (by decide) rax d h.kept.tf_false
    h.code.append_left)).mono ?_
  intro v hv
  rw [h.kept.gprs_eq] at hv
  exact h.drop hv

/-- An unchanged caller, except for the flags and scratch register RAX. -/
def Scratch (s t : State) (ip : Addr) : Prop :=
  ∃ x, StateAt s t ip (s.cpu.gpr.set rax x)

def Passed (q : Shape) (g : Gprs) (depth : Nat) (fp : UInt64) (d : Int32) : Prop :=
  (q.bound : Int) ≤ g.r15.toInt ∧ depth < 63 ∧
    (q.byReg = false → g.rdi = fp.toBitVec + d.toBitVec.signExtend 64)

private def ptrBytes (pushed : Bool) (d : Int32) (n : Nat) : List Byte :=
  mov64rm rax rsp (if pushed then 40 else frameOffGuestR10) ++ alu64ri32 .add rax d ++ alu64rr .cmp rax rdi ++
    guardJcc .ne n

private def depBytes (pushed : Bool) (n : Nat) : List Byte :=
  mov64rm rax rsp (if pushed then 48 else frameOffCallDepth) ++ alu64ri32 .cmp rax 63 ++ guardJcc .ae n

private theorem Here.done {hot : List Byte} {x : BitVec 64} (h : Here p s t endIp (s.cpu.gpr.set rax x) hot)
    {ip : Addr} (he : ip.add hot.length = endIp) : Scratch s t ip := by
  have e : t.cpu.rip = ip := by
    have hh := h.dest.trans he.symm
    unfold Addr.add at hh
    have hsub := congrArg (fun a => a - BitVec.ofNat 64 hot.length) hh
    simpa only [BitVec.add_sub_cancel] using hsub
  exact ⟨x, by rw [← e]; exact h.kept⟩

variable {pushed : Bool}

private theorem ptr_exec {hot : List Byte} {d : Int32} {x : BitVec 64}
    {sp : HostSpan} {o : Nat} {fp : UInt64} {ip : Addr}
    (h : Here p s t endIp (s.cpu.gpr.set rax x) (ptrBytes pushed d hot.length ++ hot))
    (hac : s.cpu.rflags.ac = false) (hr : X86SpanPerm p.feat s sp .read)
    (hin : o + (if pushed then 56 else 48) ≤ sp.len) (hea : s.cpu.gpr.get rsp = Addr.add sp.base o)
    (hx : load64 s.proc.mm.mem (Addr.add (s.cpu.gpr.get rsp) (if pushed then 40 else 32)) = fp.toBitVec)
    (he : ip.add hot.length = endIp) :
    ExecReach p t fun v => Scratch s v endIp ∨
      (s.cpu.gpr.rdi = fp.toBitVec + d.toBitVec.signExtend 64 ∧ Scratch s v ip) := by
  simp only [ptrBytes, List.append_assoc] at h
  rw [hea, addr_add_add] at hx
  refine (h.load hac hr (by cases pushed <;> simp only [↓reduceIte, Bool.false_eq_true] at hin ⊢ <;> omega : o + (if pushed then 40 else 32) + 8 ≤ sp.len) ?_ hx).trans ?_
  · change s.cpu.gpr.get rsp + _ = _
    rw [hea, ← addr_add_add]; cases pushed <;> rfl
  intro u hu
  refine hu.add.trans ?_
  intro w hw
  refine (hw.branch (flag_cmp64rr p .ne (by decide)
    (x := UInt64.ofBitVec (fp.toBitVec + d.toBitVec.signExtend 64))
    (y := UInt64.ofBitVec s.cpu.gpr.rdi) rfl rfl)).mono ?_
  rintro v (⟨_,hv⟩ | ⟨hne,hv⟩)
  · exact .inl ⟨_,hv⟩
  · have eq : UInt64.ofBitVec (fp.toBitVec + d.toBitVec.signExtend 64) = UInt64.ofBitVec s.cpu.gpr.rdi := by
      simpa [evalJcc64] using hne
    exact .inr ⟨congrArg UInt64.toBitVec eq.symm, hv.done he⟩

/-- The guard either reaches the original call unchanged, or reaches the funded
    body with a sufficient signed budget, room for one call and the checked pointer. -/
theorem guards_exec {hot : List Byte} {q : Shape} {d : Int32} {sp : HostSpan} {o : Nat}
    {fp : UInt64} {depth : Nat}
    (ht : s.cpu.rflags.tf = false) (hac : s.cpu.rflags.ac = false)
    (hr : X86SpanPerm p.feat s sp .read) (hin : o + (if pushed then 56 else 48) ≤ sp.len)
    (hea : s.cpu.gpr.get rsp = Addr.add sp.base o)
    (hx : load64 s.proc.mm.mem (Addr.add (s.cpu.gpr.get rsp) (if pushed then 40 else 32)) = fp.toBitVec)
    (hd : load64 s.proc.mm.mem (Addr.add (s.cpu.gpr.get rsp) (if pushed then 48 else 40)) = BitVec.ofNat 64 depth)
    (hdn : depth < 2^64)
    (code : BytesAt p.feat s s.cpu.rip (guardsAt pushed q d hot.length ++ hot))
    (he : s.cpu.rip.add (guardsAt pushed q d hot.length ++ hot).length = endIp)
    (hc : Addr.canonical p.feat.la57 endIp = true)
    (hs : (guardsAt pushed q d hot.length ++ hot).length < 2^31) :
    ExecReach p s fun t => Scratch s t endIp ∨
      (Passed q s.cpu.gpr depth fp d ∧ Scratch s t (s.cpu.rip.add (guardsAt pushed q d hot.length).length)) := by
  let ptr := if q.byReg then [] else ptrBytes pushed d hot.length
  let dep := depBytes pushed (ptr.length + hot.length)
  let ip := s.cpu.rip.add (guardsAt pushed q d hot.length).length
  have hei : ip.add hot.length = endIp := by
    rw [List.length_append] at he
    exact (addr_add_add ..).trans he
  have h : Here p s s endIp s.cpu.gpr (guardsAt pushed q d hot.length ++ hot) :=
    ⟨⟨rfl,rfl,rfl,ht,rfl,rfl,rfl,rfl⟩,code,he,hc,hs⟩
  change Here _ _ _ _ _ (alu64ri32 .cmp r15 (Int32.ofInt q.bound) ++
    guardJcc .l (dep.length + ptr.length + hot.length) ++ dep ++ ptr ++ hot) at h
  rw [List.append_assoc, List.append_assoc, List.append_assoc,
    Nat.add_assoc, ← List.length_append, ← List.length_append] at h
  refine (h.branch (flag_cmp64ri p .slt (by decide) _ (x := UInt64.ofBitVec s.cpu.gpr.r15) rfl)).trans ?_
  rintro t (⟨_, ht'⟩ | ⟨hcu, ht'⟩)
  · exact .refl (.inl ⟨s.cpu.gpr.rax, ht'⟩)
  have hu : (q.bound : Int) ≤ s.cpu.gpr.r15.toInt := by
    have a := Int64.le_iff_toInt_le.mp (Int64.not_lt.mp (of_decide_eq_false hcu))
    have b : (Int64.ofUInt64 (sext32To64 (Int32.ofInt q.bound))).toInt = (q.bound : Int) := by
      cases q <;> rfl
    rwa [b] at a
  rw [hea, addr_add_add] at hd
  unfold dep depBytes at ht'
  rw [List.append_assoc, List.append_assoc, ← List.length_append] at ht'
  refine (ht'.load hac hr (by cases pushed <;> simp only [↓reduceIte, Bool.false_eq_true] at hin ⊢ <;> omega : o + (if pushed then 48 else 40) + 8 ≤ sp.len) ?_ hd).trans ?_
  · rw [hea, ← addr_add_add]; cases pushed <;> rfl
  intro u ha
  refine (ha.branch (flag_cmp64ri p .ge (by decide) 63 (x := UInt64.ofNat depth) rfl)).trans ?_
  rintro v (⟨_, hv⟩ | ⟨hlt, hv⟩)
  · exact .refl (.inl ⟨_,hv⟩)
  have hdep : depth < 63 := by
    have a : ¬ (63 : UInt64) ≤ UInt64.ofNat depth := of_decide_eq_false hlt
    rw [UInt64.le_iff_toNat_le, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hdn] at a
    exact Nat.lt_of_not_ge a
  unfold ptr at hv
  split at hv
  · rename_i hreg
    exact .refl (.inr ⟨⟨hu,hdep,by simp [hreg]⟩,hv.done hei⟩)
  · exact (ptr_exec hv hac hr hin hea hx hei).mono (fun _ hv' =>
      hv'.imp_right fun ⟨eq,hh⟩ => ⟨⟨hu,hdep,fun _ => eq⟩,hh⟩)

#trjitt_verify_axioms guards_exec
end Trjitt.Backend.X64FundedMulti3.Native
