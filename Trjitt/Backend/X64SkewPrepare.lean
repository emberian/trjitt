-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Backend.SkewPrepare
import Trjitt.Backend.X64SkewHost
import Trjitt.Backend.X64TxHost

namespace Trjitt.Backend.X64ServingHost.LazyReader

open ZellicX86 Trjitt.Sbpf Trjitt.Tactics.ZellicX86Sim Trjitt.Emit.MemAndCallSim
open Trjitt.Backend.X64HostOracle

variable {ver : Version} {feat : Features} {env : HostEnv} {L K : HostLayout}
  {m : GuestMem} {s : State} {C : Capacity}

theorem complete_move (h : Complete C L) (i : Nat) (a : Addr) :
    Complete C (moveAcct L i a) := by
  intro k
  by_cases e : L.home k = .ext i
  · rw [moveAcct_mine e]
    refine Complete.write (h k) rfl rfl ?_ (writableFlags_grow _) (writableFlags_low _)
    change writableFlags _ &&& 8 = _
    rw [writableFlags_and, show (~~~3#32 &&& (8 : BitVec 32)) = 8#32 by decide,
      show (1#32 &&& (8 : BitVec 32)) = 0#32 by decide, BitVec.or_zero]
    rfl
  · rw [moveAcct_other e]; exact h k

theorem recheck (h : Complete C L) (hm : GuestMapped ver feat env L m s) :
    GuestMapped ver feat env L m s (ReadMap C) :=
  { hm with ext_ok := ⟨h.skew hm.ext_ok, fun k _ _ => congrArg ExtEntry.len (h k)⟩, policy_ok := inferInstance }

def fill (C : Capacity) (L : HostLayout) (s : State) : Nat → ZellicX86.Memory
  | 0 => s.proc.mm.mem
  | n+1 => patch C L n (s.withMem (fill C L s n))

theorem fill_eq (s : State) (C : Capacity) (hp : K.extPtr = L.extPtr) {n : Nat}
    (hs : ∀ k, k < n → K.ext k = L.ext k) : fill C K s n = fill C L s n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [fill, fill, ih (fun i hi => hs i (by omega))]
    unfold patch; rw [hp, hs n (by omega)]

theorem fill_map (hm : GuestMapped ver feat env L m s (ReadMap C)) (he : EnvOk feat env s)
    (n : Nat) (hn : n ≤ L.count) :
    Quiet env s (fill C L s n) ∧
    GuestMapped ver feat env (L.prefixOpen C n) m (s.withMem (fill C L s n)) (ReadMap C) := by
  induction n with
  | zero => rw [HostLayout.prefix_zero]; exact ⟨.refl he, hm⟩
  | succ n ih =>
    obtain ⟨q, mp⟩ := ih (by omega)
    have e : EnvOk feat env (s.withMem (fill C L s n)) := SameMap.envOk he rfl q.same
    obtain ⟨q', mp'⟩ := patched mp e (c := n) hn
    rw [HostLayout.prefix_next, fill]
    unfold patch at q' mp' ⊢
    rw [HostLayout.prefix_row] at q' mp'
    exact ⟨q.trans q', mp'⟩

theorem prepare (hm : GuestMapped ver feat env L m s (ReadMap C)) (he : EnvOk feat env s) :
    Quiet env s (fill C L s L.count) ∧
    GuestMapped ver feat env (L.reveal C) m (s.withMem (fill C L s L.count)) ∧
    (L.Servable feat env m s → (L.reveal C).Servable feat env m (s.withMem (fill C L s L.count))) := by
  obtain ⟨q, h⟩ := fill_map hm he L.count (Nat.le_refl _)
  refine ⟨q, ?_, fun sv => ?_⟩
  · have owns : ∀ sp, (L.reveal C).Owns m sp → (L.prefixOpen C L.count).Owns m sp := by
      intro sp o; cases o with
      | flat r => exact .flat r
      | table => exact .table
      | ext i hi => exact .ext i hi
    exact { h with
      ext_ok := hm.ext_ok.skew.logical
      policy_ok := inferInstance
      ext_at := fun k hk => by rw [← L.prefix_done C k hk]; exact h.ext_at k hk
      ext_write := fun k hk => by rw [← L.prefix_done C k hk]; exact h.ext_write k hk
      owned_canon := fun sp o => h.owned_canon sp (owns sp o)
      owned_read := fun sp o => h.owned_read sp (owns sp o)
      owned_sep := fun sp o => h.owned_sep sp (owns sp o)
      owned_nonnull := fun sp o => h.owned_nonnull sp (owns sp o)
      apart := fun x y hx hy ne => by
        have eq : ∀ o, span (L.reveal C) m o = span (L.prefixOpen C L.count) m o := by
          intro o; cases o <;> rfl
        rw [eq, eq]; exact h.apart x y hx hy ne }
  · have same : L.Servable feat env m (s.withMem (fill C L s L.count)) :=
      sv.frame rfl q.same.check (fun _ => rfl) rfl
    obtain ⟨sp, h1, h2⟩ := same
    refine ⟨sp, fun i hi hp => ?_, h2⟩
    obtain ⟨a,b,c,d,e,f,g⟩ := h1 i hi hp
    refine ⟨a,b,c,d,e,f,fun _ ho => g _ ?_⟩
    cases ho with
    | flat r => exact .flat r
    | table => exact .table
    | ext j hj => exact .ext j hj

theorem fields {mem : ZellicX86.Memory} (q : Quiet env s mem) (he : EnvOk feat env s) :
    (∀ d, d + 8 ≤ 0xD0 ∨ 0xF8 ≤ d ∧ d + 8 ≤ 0x918 →
      env.field64 mem d = env.field64 s.proc.mm.mem d) ∧
    (∀ d, d + 4 ≤ 0xD0 ∨ 0xF8 ≤ d ∧ d + 4 ≤ 0x918 →
      env.field32 mem d = env.field32 s.proc.mm.mem d) := by
  have := ctx_top he
  constructor <;> intro d hd
  · refine rd64_congr fun k hk => ?_
    rw [addr_add_add]
    exact q.ctx _ (by rw [add_toNat (by omega)]; omega) (by rw [add_toNat (by omega)]; omega)
      (by rw [add_toNat (by omega)]; omega)
  · refine rd32_congr fun k hk => ?_
    rw [addr_add_add]
    exact q.ctx _ (by rw [add_toNat (by omega)]; omega) (by rw [add_toNat (by omega)]; omega)
      (by rw [add_toNat (by omega)]; omega)

#trjitt_verify_axioms prepare
#trjitt_verify_axioms complete_move
end Trjitt.Backend.X64ServingHost.LazyReader
