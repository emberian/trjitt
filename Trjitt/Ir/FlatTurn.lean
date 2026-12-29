-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Ir.FlatEdges

set_option autoImplicit false

namespace Trjitt.Ir.FlatOptimizer

open Trjitt.Sbpf Trjitt.FastByteSlab

section
variable {p : PackedIrProg} {v num raw lead B0 : ByteArray} {nb : UInt32} (G : Given p v num raw B0 nb)
include G

theorem Given.turn {b : UInt32} (hb : b.toNat < nb.toNat) {next T C : UInt32} (nx : next = none32 ∨ next.toNat < nb.toNat) (nxt : ∀ a < nb.toNat, first B0 a = stop B0 b.toNat → a = next.toNat)
    (okT : T = none32 ∨ T.toNat < nb.toNat) (eT : ∀ a < nb.toNat, first B0 a = (target (stop B0 b.toNat - 1).toUInt32 (p.getSlotRaw (stop B0 b.toNat - 1)).1).toNat → a = T.toNat)
    (okC : C = none32 ∨ C.toNat < nb.toNat) (eC : ∀ a < nb.toNat, first B0 a = (p.getSlotRaw (stop B0 b.toNat - 1)).2.toUInt32.toNat → a = C.toNat)
    (old : ∀ c < b.toNat, ∀ d v, p.getSlot (stop B0 c - 1) ≠ .lddw d v) {B2 H : ByteArray} (ls : Lists nb.toNat (Goes p B0) b.toNat H)
    (P2 : Preds B0 nb.toNat (fun a => if a < b.toNat + 1 then capOf p lead B0 a else 0) (fun c a => c < b.toNat ∧ Flow p B0 c a)
      (fun a => (first B0 a = p.entryPc ∨ ∃ c < b.toNat, Barr p B0 c a) ∨ (textCall raw (stop B0 b.toNat - 1).toUInt32 = true ∧ a = next.toNat)) B2) (k : ByteArray → ByteArray → Edges) :
    (turn b (tagOf (p.getSlotRaw (stop B0 b.toNat - 1)).1) T C next B2 H k).H.size = 0 ∨
    ∃ B' H', turn b (tagOf (p.getSlotRaw (stop B0 b.toNat - 1)).1) T C next B2 H k = k B' H' ∧ Edged p lead B0 nb.toNat (b.toNat + 1) B' H' := by
  have hnb : nb.toNat < 2 ^ 27 := Nat.lt_of_le_of_lt G.tiles.nb_le G.pl.lt
  have hs : 32 * nb.toNat ≤ B0.size := G.tiled.size
  have hlt := G.tiles.lt _ hb
  have hq : stop B0 b.toNat - 1 < p.numSlots := by have := G.tiles.stop_num hb; omega
  have eqs : stop B0 b.toNat - 1 + 1 = stop B0 b.toNat := by omega
  have fo := fun a ha => G.flow_out (c := b.toNat) (a := a) hb ha
  have sh := G.shape hq
  have t19 := G.tag19 hq
  generalize tagOf (p.getSlotRaw (stop B0 b.toNat - 1)).1 = tag at sh t19 ⊢
  unfold FlatOptimizer.turn
  cases sh with
  | cond h bt c n f =>
    right
    have hc : tag - 11 < 4 := by rcases h with rfl | rfl | rfl | rfl <;> decide
    rw [ite_eq_left hc]
    refine ⟨_, _, rfl, ?_⟩
    have L := ls.far hnb hb okT fun a ha g => by
      rcases g with ⟨_, g1, g2⟩ | ⟨k, g1, _⟩
      · exact eT a ha (((f _).mp g1).resolve_right fun k => g2 (k.trans eqs))
      · rw [g1] at c; cases c
    have P3 := (P2.put hnb hs (k := 12) T hb (.inr (.inl rfl))).edge hnb hs hb
      okT
    have fl : ∀ a < nb.toNat, Flow p B0 b.toNat a → a = T.toNat ∨ a = next.toNat := fun a ha g => by
      rcases fo a ha g with g | ⟨g, _⟩
      · exact ((f _).mp g).imp (eT a ha) fun k => nxt a ha (k.trans eqs)
      · exact absurd g n
    split
    · rename_i et; have et := eq_of_beq et
      exact G.done hb nxt old P3 L (fun _ _ k => .inl k) (fun a ha g => .inr ⟨rfl, (fl a ha g).elim id fun k => by rw [et]; exact k⟩) (fun _ k => k) (fun k => by rw [c] at k; cases k) fun d w k => by rw [k] at bt; cases bt
    · exact G.done hb nxt old (P3.edge hnb hs hb nx) L (fun _ _ k => .inl (.inl k)) (fun a ha g => by
        rcases fl a ha g with k | k
        · exact .inl (.inr ⟨rfl, k⟩)
        · exact .inr ⟨rfl, k⟩) (fun _ k => k)
        (fun k => by rw [c] at k; cases k) fun d w k => by rw [k] at bt; cases bt
  | jump h bt c n f =>
    right; subst h
    rw [ite_eq_right (by decide), ite_eq_left (by decide)]
    refine ⟨_, _, rfl, ?_⟩
    have L := ls.far hnb hb okT fun a ha g => by
      rcases g with ⟨_, g1, g2⟩ | ⟨k, g1, _⟩
      · exact eT a ha ((f _).mp g1)
      · rw [g1] at c; cases c
    have P3 := (P2.put hnb hs (k := 8) T hb (.inl rfl)).edge hnb hs hb
      okT
    exact G.done hb nxt old P3 L (fun _ _ k => .inl k) (fun a ha g => .inr ⟨rfl, by
      rcases fo a ha g with g | ⟨g, _⟩
      · exact eT a ha ((f _).mp g)
      · exact absurd g n⟩) (fun _ k => k) (fun k => by rw [c] at k; cases k) fun d w k => by rw [k] at bt; cases bt
  | call h c o e =>
    right; subst h
    rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left (by decide)]
    refine ⟨_, _, rfl, ?_⟩
    have same : ∀ {k : UInt32}, p.getSlot (stop B0 b.toNat - 1) = .callImm k → k = c := fun k => by rw [o] at k; injection k with k; exact k.symm
    have nof : ∀ t, ¬ HasFlowEdge p (stop B0 b.toNat - 1) t := fun t => by unfold HasFlowEdge; rw [o]; exact id
    have L := ls.far hnb hb okC fun a ha g => by
      rcases g with ⟨_, g1, _⟩ | ⟨k, g1, g2⟩
      · exact absurd g1 (nof _)
      · rw [same g1] at g2; exact eC a ha (g2.symm.trans (congrArg UInt32.toNat e.symm))
    have P3 := ((P2.put hnb hs (k := 16) C hb (.inr (.inr rfl))).barrier hnb hs okC).barrier hnb hs nx
    exact G.done hb nxt old P3 L (fun _ _ k => k) (fun a ha g => by
      rcases fo a ha g with g | ⟨g, _⟩
      · exact absurd g (nof _)
      · rw [o] at g; cases g) (fun _ k => .inl (.inl k)) (fun _ a ha k => by
      rcases k with ⟨k, _⟩ | ⟨k, g1, g2⟩
      · exact .inr (nxt a ha k)
      · rw [same g1] at g2; exact .inl (.inr (eC a ha (g2.symm.trans (congrArg UInt32.toNat e.symm))))) fun d w k => by rw [o] at k; cases k
  | sys h c o =>
    right; subst h
    rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left (by decide)]
    refine ⟨_, _, rfl, ?_⟩
    have nof : ∀ t, ¬ HasFlowEdge p (stop B0 b.toNat - 1) t := fun t => by unfold HasFlowEdge; rw [o]; exact id
    exact G.done hb nxt old (P2.barrier hnb hs nx) (ls.none fun a ha g => by
        rcases g with ⟨_, g1, _⟩ | ⟨k, g1, _⟩
        · exact nof _ g1
        · rw [o] at g1; cases g1) (fun _ _ k => k) (fun a ha g => by
      rcases fo a ha g with g | ⟨g, _⟩
      · exact absurd g (nof _)
      · rw [o] at g; cases g) (fun _ k => .inl k) (fun _ a ha k => by
      rcases k with ⟨k, _⟩ | ⟨k, g1, _⟩
      · exact .inr (nxt a ha k)
      · rw [o] at g1; cases g1) fun d w k => by rw [o] at k; cases k
  | reg h c o =>
    right; subst h
    rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left (by decide)]
    refine ⟨_, _, rfl, ?_⟩
    have nof : ∀ t, ¬ HasFlowEdge p (stop B0 b.toNat - 1) t := fun t => by unfold HasFlowEdge; rw [o]; exact id
    exact G.done hb nxt old (P2.barrier hnb hs nx) (ls.none fun a ha g => by
        rcases g with ⟨_, g1, _⟩ | ⟨k, g1, _⟩
        · exact nof _ g1
        · rw [o] at g1; cases g1) (fun _ _ k => k) (fun a ha g => by
      rcases fo a ha g with g | ⟨g, _⟩
      · exact absurd g (nof _)
      · rw [o] at g; cases g) (fun _ k => .inl k) (fun _ a ha k => by
      rcases k with ⟨k, _⟩ | ⟨k, g1, _⟩
      · exact .inr (nxt a ha k)
      · rw [o] at g1; cases g1) fun d w k => by rw [o] at k; cases k
  | exit h o =>
    right; subst h
    rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left (by decide)]
    refine ⟨_, _, rfl, ?_⟩
    have nof : ∀ t, ¬ HasFlowEdge p (stop B0 b.toNat - 1) t := fun t => by unfold HasFlowEdge; rw [o]; exact id
    exact G.done hb nxt old (P2.put hnb hs (k := 8) none32 hb (.inl rfl)) (ls.none fun a ha g => by
        rcases g with ⟨_, g1, _⟩ | ⟨k, g1, _⟩
        · exact nof _ g1
        · rw [o] at g1; cases g1) (fun _ _ k => k) (fun a ha g => by
      rcases fo a ha g with g | ⟨g, _⟩
      · exact absurd g (nof _)
      · rw [o] at g; cases g) (fun _ k => k) (fun k => by rw [o] at k; cases k) fun d w k => by rw [o] at k; cases k
  | wide h d w o =>
    left; subst h
    rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left (by decide)]; rfl
  | step h bt c n w f =>
    right
    have hc : ¬ tag - 11 < 4 ∧ ¬ (tag == 10) = true ∧ ¬ (tag == 15) = true ∧ ¬ (tag == 16 || tag == 17) = true ∧ ¬ (tag == 18) = true ∧ ¬ (tag == 6) = true := by
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    obtain ⟨c1, c2, c3, c4, c5, c6⟩ := hc
    rw [ite_eq_right c1, ite_eq_right c2, ite_eq_right c3, ite_eq_right c4, ite_eq_right c5, ite_eq_right c6]
    refine ⟨_, _, rfl, ?_⟩
    exact G.done hb nxt old (P2.edge hnb hs hb nx) (ls.none fun a ha g => by
        rcases g with ⟨g1, _⟩ | ⟨k, g1, _⟩
        · rw [bt] at g1; cases g1
        · rw [g1] at c; cases c) (fun _ _ k => .inl k) (fun a ha g => .inr ⟨rfl, by
      rcases fo a ha g with g | ⟨g, _⟩
      · exact nxt a ha (((f _).mp g).trans eqs)
      · exact absurd g n⟩) (fun _ k => k) (fun k => by rw [c] at k; cases k) w
  | empty h o =>
    right; subst h
    rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide)]
    refine ⟨_, _, rfl, ?_⟩
    exact G.done hb nxt old (P2.edge hnb hs hb nx) (ls.none fun a ha g => by
        rcases g with ⟨g1, _⟩ | ⟨k, g1, _⟩
        · rw [o] at g1; cases g1
        · rw [o] at g1; cases g1) (fun _ _ k => .inl k) (fun a ha g => .inr ⟨rfl, by
      rcases fo a ha g with g | ⟨_, g⟩
      · unfold HasFlowEdge at g; rw [o] at g; exact g.elim
      · exact nxt a ha g⟩) (fun _ k => k) (fun k => by rw [o] at k; cases k) fun d w k => by rw [o] at k; cases k
  | other h => exact (t19 h).elim

end

end Trjitt.Ir.FlatOptimizer
