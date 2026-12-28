import Trjitt.Backend.Arm64StoreFind
import Trjitt.Backend.Arm64Lookup

/-!
# The address lookup of the ARM64 store helper

`storeLookup` runs words 9 to 71 of the store helper, the point the copy-on-write callback retries
from: the writable views of stack, input and heap, then the search of the ext-region table.
-/

namespace Trjitt.Backend.Arm64SlowMem
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

open BitVec
open Trjitt.Sbpf Trjitt.Tactics.FrameSpec Trjitt.Tactics.LnsymSim
open Trjitt.Emit.Arm64Encoder Trjitt.Emit.Arm64Stepper Trjitt.Emit.MemAndCallSim
open Trjitt.Emit.Arm64BranchFrames
open Trjitt.Backend.Arm64IsaLemmas Trjitt.Backend.Arm64Emit Trjitt.Backend.Arm64ExtStepper
open Trjitt.Backend.Arm64ProofBase
open Trjitt.Backend.Arm64HostOracle (add_toNat read_congr)

/-- Load the table bounds; an empty table refuses the store. -/
def storeTableWords : List (BitVec 32) :=
  [encodeLdp64Signed xCallDepth xFrameTop xCtx 33#7, encodeCbz64 xFrameTop 32#19]

/-- Words 9 to 71 of the store helper without stack-frame gaps. -/
def storeLookupWords : List (BitVec 32) :=
  probeWords 2#16 25#7 60 ++ (probeWords 4#16 29#7 50 ++ (probeWords 3#16 27#7 40 ++
    (storeTableWords ++ (storeSearchWords ++ storeEntryWords))))

/-- What the store lookup reads: the store views of the flat regions (length 0 when the region is
    read-only) and the ext-region table with flags. -/
structure StoreTables (s : ArmState) (stack input heap : Entry) (tab : BitVec 64)
    (es : List StoreEntry) : Prop where
  stack_vm  : stack.vm = 0x200000000#64
  input_vm  : input.vm = 0x400000000#64
  heap_vm   : heap.vm = 0x300000000#64
  stack_at  : read_mem_bytes 16 (r (.GPR xCtx) s + 0xC8#64) s = (stack.len ++ stack.host).cast (by decide)
  input_at  : read_mem_bytes 16 (r (.GPR xCtx) s + 0xE8#64) s = (input.len ++ input.host).cast (by decide)
  heap_at   : read_mem_bytes 16 (r (.GPR xCtx) s + 0xD8#64) s = (heap.len ++ heap.host).cast (by decide)
  table_at  : read_mem_bytes 16 (r (.GPR xCtx) s + 0x108#64) s =
                (BitVec.ofNat 64 es.length ++ tab).cast (by decide)
  table_len : tab.toNat + 32 * es.length < 2 ^ 64
  sorted    : ∀ j k (hj : j < es.length) (hk : k < es.length), j ≤ k → es[j].vm.toNat ≤ es[k].vm.toNat
  entries   : ∀ k (hk : k < es.length), StoreEntryIs s (tab + BitVec.ofNat 64 (32 * k))
                es[k].vm es[k].len es[k].host es[k].flags

theorem StoreTables.keep {s t : ArmState} {st inp hp : Entry} {tab : BitVec 64}
    {es : List StoreEntry} (h : StoreTables s st inp hp tab es) (hm : t.mem = s.mem)
    (hx : r (.GPR xCtx) t = r (.GPR xCtx) s) : StoreTables t st inp hp tab es := by
  have rd : ∀ n a, n < 2 ^ 64 → read_mem_bytes n a t = read_mem_bytes n a s :=
    fun n a hn => read_congr hn (fun k _ => congrFun hm _)
  refine ⟨h.stack_vm, h.input_vm, h.heap_vm, ?_, ?_, ?_, ?_, h.table_len, h.sorted, fun k hk =>
    ⟨⟨(rd _ _ (by decide)).trans (h.entries k hk).pair, (rd _ _ (by decide)).trans (h.entries k hk).host⟩,
      (rd _ _ (by decide)).trans (h.entries k hk).flags⟩⟩
  all_goals rw [hx, rd _ _ (by decide)]
  · exact h.stack_at
  · exact h.input_at
  · exact h.heap_at
  · exact h.table_at

/-- The whole store search: flat store views first, then the table. -/
def storeAll (l : List Entry) (es : List StoreEntry) (v n : BitVec 64) : Found :=
  match serve l v n with
  | some e => .hit (e.host + (v - e.vm))
  | none => storeFind v n es

/-- Where the lookup from word `j` ends. -/
def Ended (base : BitVec 64) (j : Nat) (s : ArmState) : Found → Prop
  | .hit h => ∃ t, Cur base restMask s (j + 70) t ∧ r (.GPR xTmp1) t = h
  | .cow => ∃ t, Cur base restMask s (j + 74) t
  | .refuse => ∃ t, Cur base restMask s (j + 63) t

theorem Ended.after {base : BitVec 64} {i j : Nat} {s t : ArmState} {f : Found}
    (c : Cur base restMask s i t) (h : Ended base j t f) : Ended base j s f := by
  cases f with
  | hit h0 => obtain ⟨u, cu, hu⟩ := h; exact ⟨u, c.then cu, hu⟩
  | cow => obtain ⟨u, cu⟩ := h; exact ⟨u, c.then cu⟩
  | refuse => obtain ⟨u, cu⟩ := h; exact ⟨u, c.then cu⟩

/-- One flat probe in front of the rest. -/
theorem Ended.probe {base : BitVec 64} {i j d : Nat} {s : ArmState} {e : Entry} {l : List Entry}
    {es : List StoreEntry} {v n : BitVec 64} (hj : i + 10 + d = j + 70)
    (hp : (InRegion e.vm e.len v n → ∃ t, Cur base probeMask s (i + 10 + d) t ∧
        r (.GPR xTmp1) t = e.host + (v - e.vm)) ∧
      (¬ InRegion e.vm e.len v n → ∃ t, Cur base probeMask s (i + 10) t))
    (rest : ∀ t, Cur base restMask s (i + 10) t → Ended base j t (storeAll l es v n)) :
    Ended base j s (storeAll (e :: l) es v n) := by
  unfold storeAll serve
  by_cases hin : InRegion e.vm e.len v n
  · obtain ⟨t, c, ht⟩ := hp.1 hin
    simp only [List.find?_cons, hin, decide_true]
    exact ⟨t, hj ▸ c.widen (by decide), ht⟩
  · obtain ⟨t, c⟩ := hp.2 hin
    simp only [List.find?_cons, hin, decide_false]
    have c' : Cur base restMask s (i + 10) t := c.widen (by decide)
    exact (rest t c').after c'

/-- **The table search from its setup words**, for a sorted table of any length. Entries may overlap. -/
theorem storeTable (base : BitVec 64) (i : Nat) (es : List StoreEntry) (tab : BitVec 64) (s : ArmState)
    (hpc : r .PC s = wordAddr base i) (herr : r .ERR s = .None)
    (hws : HasWords base i s (storeTableWords ++ (storeSearchWords ++ storeEntryWords)))
    (hlen : tab.toNat + 32 * es.length < 2 ^ 64)
    (hb : read_mem_bytes 16 (r (.GPR xCtx) s + 0x108#64) s =
      (BitVec.ofNat 64 es.length ++ tab).cast (by decide))
    (hsort : ∀ j k (hj : j < es.length) (hk : k < es.length), j ≤ k → es[j].vm.toNat ≤ es[k].vm.toNat)
    (hes : ∀ k (hk : k < es.length), StoreEntryIs s (tab + BitVec.ofNat 64 (32 * k))
      es[k].vm es[k].len es[k].host es[k].flags) :
    StoreDone base restMask (i + 12) s (storeFind (r (.GPR xWin0) s) (r (.GPR xWin1) s) es) := by
  obtain ⟨hw, hl⟩ := hws.append
  obtain ⟨hl, he⟩ := hl.append
  obtain ⟨s1, c1, g1, _, p1, l1⟩ := (Cur.start hpc herr).step (j := i + 1)
    (stepSpec_ldp64Signed _ (wordAddr base i) xCallDepth xFrameTop xCtx 33#7 (by decide) (by decide) (by decide))
    ⟨hpc, hw 0 (by decide), fun h => absurd h (by decide)⟩ (fun u hu => hu.1.trans (wordAddr_succ _ _))
  rw [show (BitVec.signExtend 64 33#7 <<< 3 : BitVec 64) = 0x108#64 by decide, hb] at p1 l1
  have p1' : r (.GPR xCallDepth) s1 = tab := p1.trans (pair_lo _ tab)
  have l1' : r (.GPR xFrameTop) s1 = BitVec.ofNat 64 es.length := l1.trans (pair_hi _ tab)
  have b1 := stepSpec_cbz64 defaultZoneMap (wordAddr base (i + 1)) xFrameTop 32#19 (by decide)
  by_cases hz : BitVec.ofNat 64 es.length = 0#64
  · have : es = [] := by
      have h := congrArg BitVec.toNat hz
      simp only [BitVec.toNat_ofNat] at h
      rw [Nat.mod_eq_of_lt (by omega)] at h
      exact List.eq_nil_of_length_eq_zero (by simpa using h)
    subst this
    obtain ⟨s2, c2, _⟩ := c1.step (j := i + 12 + 21) b1 ⟨c1.pc, c1.fetch (hw 1 (by decide))⟩ (fun u hu => by
      rw [hu, l1', ite_eq_left hz]; exact branch19 base (i + 1) 32 (by decide))
    exact ⟨s2, c2.widen (by decide)⟩
  have h0 : 0 < es.length := Nat.pos_of_ne_zero fun h => hz (by rw [h])
  obtain ⟨s2, c2, g2, _⟩ := c1.step (j := i + 2) b1 ⟨c1.pc, c1.fetch (hw 1 (by decide))⟩ (fun u hu => by
    rw [hu, l1', ite_eq_right hz]; exact wordAddr_succ _ _)
  have c2 : Cur base restMask s (i + 2) s2 := c2.widen (by decide)
  let key : Nat → BitVec 64 := fun k => if h : k < es.length then es[k].vm else 0#64
  have hkey : ∀ k (h : k < es.length), key k = es[k].vm := fun k h => dite_eq_left h
  have keys : Keys s tab es.length key :=
    ⟨fun k hk => (read16_split' (hes k hk).pair).trans (hkey k hk).symm, fun j k hjk hk => by
      rw [hkey j (by omega), hkey k hk]; exact hsort j k (by omega) hk hjk, by omega⟩
  obtain ⟨t, k, ct, ⟨hk, e1, e2⟩, xt⟩ := storeSearch base (i + 2) c2.pc c2.frame.err (hl.keep c2)
    (keys.keep c2.frame.mem_eq_of_pure) h0 ((g2.gpr _ (by decide)).trans p1') ((g2.gpr _ (by decide)).trans l1')
  have ct : Cur base restMask s (i + 12) t := c2.then ct
  have mt : t.mem = s.mem := ct.frame.mem_eq_of_pure
  rw [c2.frame.gpr xWin0 (by decide)] at e1 e2
  rw [hkey k hk] at e1
  have h := storeEntry base (i + 12) t ct.pc ct.frame.err (HasWords.keep he ct) (e := es[k]) (by
    rw [xt]
    exact ⟨⟨(read_congr (by decide) (fun j _ => congrFun mt _)).trans (hes k hk).pair,
      (read_congr (by decide) (fun j _ => congrFun mt _)).trans (hes k hk).host⟩,
      (read_congr (by decide) (fun j _ => congrFun mt _)).trans (hes k hk).flags⟩)
  rw [ct.frame.gpr xWin0 (by decide), ct.frame.gpr xWin1 (by decide)] at h
  rw [storeFind_at hk e1 fun j hj hkj => by have := e2 j hkj hj; rwa [hkey j hj] at this]
  revert h
  cases es[k].find (r (.GPR xWin0) s) (r (.GPR xWin1) s) with
  | hit h0 => rintro ⟨u, cu, hu⟩; exact ⟨u, ct.then (cu.widen (by decide)), hu⟩
  | cow => rintro ⟨u, cu⟩; exact ⟨u, ct.then (cu.widen (by decide))⟩
  | refuse => rintro ⟨u, cu⟩; exact ⟨u, ct.then (cu.widen (by decide))⟩

/-- **The store lookup.** -/
theorem storeLookup (base : BitVec 64) (j : Nat) (s : ArmState)
    (hpc : r .PC s = wordAddr base j) (herr : r .ERR s = .None)
    (hw : HasWords base j s storeLookupWords) {st inp hp : Entry} {tab : BitVec 64}
    {es : List StoreEntry} (ht : StoreTables s st inp hp tab es) :
    Ended base j s (storeAll [st, inp, hp] es (r (.GPR xWin0) s) (r (.GPR xWin1) s)) := by
  obtain ⟨w1, hw⟩ := hw.append
  obtain ⟨w2, hw⟩ := hw.append
  obtain ⟨w3, w4⟩ := hw.append
  have at0 : ∀ {i : Nat} {t : ArmState}, Cur base restMask s i t →
      r (.GPR xWin0) t = r (.GPR xWin0) s ∧ r (.GPR xWin1) t = r (.GPR xWin1) s ∧
        StoreTables t st inp hp tab es :=
    fun c => ⟨c.frame.gpr _ (by decide), c.frame.gpr _ (by decide),
      ht.keep c.frame.mem_eq_of_pure (c.frame.gpr _ (by decide))⟩
  refine Ended.probe (i := j) (d := 60) (by omega) ?_ fun t1 k1 => ?_
  · exact probe base j 2#16 25#7 60 (by decide) s hpc herr w1
      (b := st.vm) (by rw [ht.stack_vm]; decide)
      (by rw [show (BitVec.signExtend 64 25#7 <<< 3 : BitVec 64) = 0xC8#64 by decide]; exact ht.stack_at)
  obtain ⟨v1, n1, h1⟩ := at0 k1
  refine Ended.probe (i := j + 10) (d := 50) (by omega) ?_ fun t2 k2 => ?_
  · have h := probe base (j + 10) 4#16 29#7 50 (by decide) t1 k1.pc k1.frame.err (w2.keep k1)
      (b := inp.vm) (by rw [h1.input_vm]; decide)
      (by rw [show (BitVec.signExtend 64 29#7 <<< 3 : BitVec 64) = 0xE8#64 by decide]; exact h1.input_at)
    dsimp only at h
    rwa [v1, n1] at h
  have k2 := k1.then k2
  obtain ⟨v2, n2, h2⟩ := at0 k2
  refine Ended.probe (i := j + 20) (d := 40) (by omega) ?_ fun t3 k3 => ?_
  · have h := probe base (j + 20) 3#16 27#7 40 (by decide) t2 k2.pc k2.frame.err (w3.keep k2)
      (b := hp.vm) (by rw [h2.heap_vm]; decide)
      (by rw [show (BitVec.signExtend 64 27#7 <<< 3 : BitVec 64) = 0xD8#64 by decide]; exact h2.heap_at)
    dsimp only at h
    rwa [v2, n2] at h
  have k3 := k2.then k3
  obtain ⟨v3, n3, h3⟩ := at0 k3
  have h := storeTable base (j + 30) es tab t3 k3.pc k3.frame.err (w4.keep k3) h3.table_len h3.table_at h3.sorted h3.entries
  rw [v3, n3] at h
  exact h

#trjitt_verify_axioms storeTable
#trjitt_verify_axioms storeLookup

end Trjitt.Backend.Arm64SlowMem
