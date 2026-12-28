-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Backend.SkewPrepare
import Trjitt.Backend.Arm64SkewHost
import Trjitt.Backend.Arm64TxHost

namespace Trjitt.Backend.Arm64SlowMem.LazyReader

open BitVec Trjitt.Sbpf Trjitt.Ir Trjitt.Tactics.LnsymSim
open Trjitt.Emit.MemAndCallSim Trjitt.Backend.Arm64IsaLemmas
open Trjitt.Backend.Arm64HostOracle
open Trjitt.Backend.X64HostOracle (HostLayout HostSide Owner span Capacity Complete SkewTableOk)

variable {ver : Version} {env : HostEnv} {L K : HostLayout} {m : GuestMem}
  {s t : ArmState} {C : Capacity}

theorem complete_owned (h : Complete C L) (c : Nat) : Complete C (owned L c) := by
  intro i
  by_cases e : i = c
  · subst i
    obtain ⟨a,b,_,d⟩ := owned_ext L c c
    rw [ite_eq_left rfl] at d
    refine Complete.write (h c) a b ?_ ?_ (by rw [d]; exact ownedFlags_low _)
    all_goals rw [d]; unfold ownedFlags; rw [BitVec.and_or_distrib_right, BitVec.and_assoc]
    · rw [show (~~~3#32 &&& (8 : BitVec 32)) = 8#32 by decide,
        show (1#32 &&& (8 : BitVec 32)) = 0#32 by decide, BitVec.or_zero]; rfl
    · rw [show (~~~3#32 &&& (4 : BitVec 32)) = 4#32 by decide,
        show (1#32 &&& (4 : BitVec 32)) = 0#32 by decide, BitVec.or_zero]; rfl
  · simp only [owned, ite_eq_right e]; exact h i

def fill (C : Capacity) (L : HostLayout) (s : ArmState) : Nat → ArmState
  | 0 => s
  | n+1 => write_mem_bytes 8 (BitVec.ofNat 64 (L.extPtr.toNat + 32*n + 8))
      ((L.ext n).reveal C).len (fill C L s n)

theorem fill_eq (s : ArmState) (C : Capacity) (hp : K.extPtr = L.extPtr) {n : Nat}
    (hs : ∀ k, k < n → K.ext k = L.ext k) : fill C K s n = fill C L s n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [fill, fill, ih (fun i hi => hs i (by omega)), hp, hs n (by omega)]

structure Quiet (L : HostLayout) (s t : ArmState) : Prop where
  reg : ∀ f, r f t = r f s
  code : t.program = s.program
  mem : ∀ x : BitVec 64, x.toNat < L.extPtr.toNat ∨ L.extPtr.toNat + 32*L.count ≤ x.toNat →
    t.mem x = s.mem x

theorem fill_map (hm : GuestMapped ver env L m s (SkewTableOk C)) (he : EnvWf env)
    (n : Nat) (hn : n ≤ L.count) :
    Quiet L s (fill C L s n) ∧
    GuestMapped ver env (L.prefixOpen C n) m (fill C L s n) (SkewTableOk C) := by
  induction n with
  | zero => rw [HostLayout.prefix_zero]; exact ⟨⟨fun _ => rfl, rfl, fun _ _ => rfl⟩, hm⟩
  | succ n ih =>
    obtain ⟨q, mp⟩ := ih (by omega)
    have top := hm.owned_canon _ .table
    unfold HostSpan.canonicalLa48 la48UserLimit at top
    dsimp only at top
    rw [HostLayout.prefix_next, fill]
    obtain ⟨cells, mem⟩ := Track.store
      (P := fun a => L.extPtr.toNat + 32*n + 8 ≤ a ∧ a < L.extPtr.toNat + 32*n + 16)
      (Cells.nil (fill C L s n)) (fun _ _ => rfl)
      (t := write_mem_bytes 8 (BitVec.ofNat 64 (L.extPtr.toNat + 32*n + 8))
        ((L.ext n).reveal C).len (fill C L s n)) rfl
      (L.extPtr.toNat + 32*n + 8) rfl (by omega) (by simp) (fun _ _ _ => by omega)
    refine ⟨⟨fun f => by rw [r_of_write_mem_bytes, q.reg], by rw [write_mem_bytes_program, q.code],
      fun x h => (mem x (by omega)).trans (q.mem x h)⟩, patched he mp (c := n) hn ?_
        (fun x hx => mem x fun h => hx (.inr h))⟩
    rw [HostLayout.prefix_row]
    exact cells.get (lo := L.extPtr.toNat + 32*n + 8) (List.mem_cons_self ..)

theorem prepare (hm : GuestMapped ver env L m s (SkewTableOk C)) (he : EnvWf env) :
    Quiet L s (fill C L s L.count) ∧
    GuestMapped ver env (L.reveal C) m (fill C L s L.count) := by
  obtain ⟨q, h⟩ := fill_map hm he L.count (Nat.le_refl _)
  have owns : ∀ sp, (L.reveal C).Owns m sp → (L.prefixOpen C L.count).Owns m sp := by
    intro sp o; cases o with
    | flat r => exact .flat r
    | table => exact .table
    | ext i hi => exact .ext i hi
  refine ⟨q, ?_⟩
  exact { h with
    ext_ok := hm.ext_ok.logical
    policy_ok := inferInstance
    ext_at := fun k hk => by rw [← L.prefix_done C k hk]; exact h.ext_at k hk
    owned_canon := fun sp o => h.owned_canon sp (owns sp o)
    owned_code := fun sp o => h.owned_code sp (owns sp o)
    owned_sep := fun sp o => h.owned_sep sp (owns sp o)
    owned_nonnull := fun sp o => h.owned_nonnull sp (owns sp o)
    apart := fun x y hx hy ne => by
      have eq : ∀ o, span (L.reveal C) m o = span (L.prefixOpen C L.count) m o := by
        intro o; cases o <;> rfl
      rw [eq, eq]; exact h.apart x y hx hy ne }

theorem Quiet.ctx (q : Quiet L s t) (hm : GuestMapped ver env L m s (SkewTableOk C))
    (x : BitVec 64) (a : env.ctx.toNat ≤ x.toNat) (b : x.toNat < env.ctx.toNat + 0x118) :
    t.mem x = s.mem x := by
  have sep := (hm.owned_sep _ .table).1
  unfold HostSpan.disjoint HostEnv.ctxSpan at sep
  dsimp only at sep
  exact q.mem x (by omega)

theorem Quiet.fields (q : Quiet L s t) (hm : GuestMapped ver env L m s (SkewTableOk C))
    (hw : EnvWf env) (n d : Nat) (hd : d+n ≤ 0x118) :
    read_mem_bytes n (env.ctx + BitVec.ofNat 64 d) t =
      read_mem_bytes n (env.ctx + BitVec.ofNat 64 d) s := by
  refine read_congr (by omega) fun k hk => ?_
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact q.ctx hm _ (by rw [hw.ctx_add (by omega)]; omega) (by rw [hw.ctx_add (by omega)]; omega)

theorem Quiet.call (q : Quiet L s t) (abi : CallAbi env s) : CallAbi env t :=
  ⟨(q.reg _).trans abi.x0, by rw [q.reg]; exact abi.align,
    by rw [q.reg]; exact abi.sp_in, (q.reg _).trans abi.err⟩

theorem Quiet.back {u : ArmState} (q : Quiet L s t) (hm : GuestMapped ver env L m s (SkewTableOk C))
    (hw : EnvWf env) (abi : CallAbi env s) (ret : AapcsReturn env t u) : AapcsReturn env s u := by
  refine ⟨ret.pc.trans (q.reg _), ret.sp.trans (q.reg _), fun i a b => (ret.saved i a b).trans (q.reg _),
    ret.err, ret.program.trans q.code, fun x a b => (ret.frames x (by rw [q.reg]; exact a) b).trans (q.mem x ?_),
    fun h => ret.ready (h.congr hw fun x hx => q.mem x ?_)⟩
  · have sep := (hm.owned_sep _ .table).2
    have := abi.sp_in
    unfold HostSpan.disjoint at sep
    dsimp only at sep
    omega
  · have hc := (hm.owned_sep _ .table).1
    have hi := hm.owned_code _ .table
    unfold HostSpan.disjoint HostEnv.ctxSpan at hc
    unfold HostSpan.disjoint at hi
    unfold ReadyByte at hx
    dsimp only at hc hi
    omega

#trjitt_verify_axioms prepare
#trjitt_verify_axioms complete_owned
#trjitt_verify_axioms Quiet.back
end Trjitt.Backend.Arm64SlowMem.LazyReader
