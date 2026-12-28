import Trjitt.Backend.Arm64WinResolver
import Trjitt.Backend.Arm64StoreHelper
import Trjitt.Backend.Arm64IndexedWinGuard

/-!
# The tables the inline window check reads, on ARM64

The check at the head of a slice indexes one of two tables at `x29` with the high half of the window's start. `tables_loaded`: the
tables the prologue, the syscall helper and the store callback leave there (`RegionTables`) are the ones its specification
asks for. An entry without bytes may hold any base; the check never adds it. `winPtr_checked` turns the pointer it finds into
`WinPtr`, what the resolver gives too.
-/

namespace Trjitt.Backend.Arm64SlowMem
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

open BitVec
open Trjitt.Sbpf Trjitt.Ir Trjitt.Tactics.FrameSpec
open Trjitt.Emit.MemAndCallSim
open Trjitt.Backend.Arm64IsaLemmas Trjitt.Backend.Arm64Emit
open Trjitt.Backend.Arm64HostOracle
open Trjitt.Backend.X64HostOracle (HostLayout flatPtrOff flatLenOff flatWptrOff flatWlenOff)
open Trjitt.Backend.X64OpSimMem (WinPtr)
open Trjitt.Backend.X64Adequacy (slotAdj slotEff effLenWord)
open Trjitt.Backend.IndexedWinGuard
open Trjitt.Backend.X64EmitOps (canonicalTagVaddr)

set_option autoImplicit false

variable {ver : Version} {env : HostEnv} {L : HostLayout} {m : GuestMem} {s : ArmState} {arena : NativeArena} {cfg : AgaveConfig}

/-- The stored pair `(adj, eff)` is the table entry `tag` of the specification, or stops short of it. -/
def SameEntry (e : RegionTableEntry) (adj eff : BitVec 64) : Prop := (e.effLen ≠ 0 → adj = e.adjBase) ∧ eff.toNat ≤ e.effLen.toNat

theorem canon_ne (tag : Nat) (h : tag ≤ 4) (p : BitVec 64) : slotAdj tag p = p - (canonicalTagVaddr tag).toBitVec := by
  unfold slotAdj
  split
  · next h => subst h; rw [show (canonicalTagVaddr 0).toBitVec = 0#64 by decide, BitVec.sub_zero]
  · rfl

/-- A flat region at its band's start; `o` bytes of it are open. -/
theorem entry_flat {wr : Bool} {tag : Nat} {rid : MemRegionId} (ht : tag ≤ 4) (hr : tagToRegion? ver tag = some rid) (hg : cfg.enableStackFrameGaps = false)
    (hv : (getRegion m rid).vaddr = canonicalTagVaddr tag) (hz : (getRegion m rid).data.size ≤ 2 ^ 32) (hw : wr = true → rid ≠ .rodata)
    {o : Nat} (ho : wr = true → o ≤ if (getRegion m rid).writable = true then (getRegion m rid).data.size else 0) :
    SameEntry (mkRegionTableEntry ver cfg arena m wr tag) (slotAdj tag (arena.regionPtr rid))
      (effLenWord (BitVec.ofNat 64 (if wr = true then o else (getRegion m rid).data.size))) := by
  have hz' : (getRegion m rid).data.size ≤ 0x100000000 := hz
  have eff : ∀ n, n ≤ 2 ^ 32 → (effLenWord (BitVec.ofNat 64 n)).toNat = n := fun n hn => by
    unfold effLenWord; rw [ite_eq_left (by rw [BitVec.toNat_ofNat]; omega), BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have size : (UInt64.ofNat (getRegion m rid).data.size).toNat = (getRegion m rid).data.size := by
    rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
  unfold SameEntry mkRegionTableEntry
  rw [hr]
  dsimp only
  cases wr with
  | false =>
    rw [ite_eq_left (by simp [hg, hv, hz'])]
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact ⟨fun _ => canon_ne tag ht _, by rw [eff _ hz, size]; exact Nat.le_refl _⟩
  | true =>
    have hb : (rid != .rodata) = true := by
      have := hw rfl
      cases rid <;> first | rfl | exact absurd rfl this
    have ho := ho rfl
    cases hwr : (getRegion m rid).writable with
    | true =>
      rw [ite_eq_left (by simp [hg, hv, hz', hb])]
      simp only [hwr, ↓reduceIte] at ho ⊢
      exact ⟨fun _ => canon_ne tag ht _, by rw [eff _ (Nat.le_trans ho hz), size]; exact ho⟩
    | false =>
      rw [ite_eq_right (by simp)]
      simp only [hwr, Bool.false_eq_true, ↓reduceIte] at ho ⊢
      exact ⟨fun h => absurd rfl h, by rw [eff _ (by omega)]; exact ho⟩

/-- **The stored tables are the specified ones**, as far as the regions are open. -/
theorem tables_loaded (hm : GuestMapped ver env L m s) (ht : RegionTables ver L m (r (.GPR 29#5) s).toNat s) (hp : ∀ rid, L.flatPtr rid = arena.regionPtr rid)
    (hg : cfg.enableStackFrameGaps = false) (wr : Bool) : Arm64IndexedTableLoaded ver cfg arena m wr (if wr then 80 else 0) s := by
  obtain ⟨W, hW, hc⟩ := ht
  -- one entry, given where it is stored
  have get : ∀ (tag : Nat) (it : Item), it ∈ tableItems ver → it.d = (if wr then 80 else 0) + tag * 16 →
      SameEntry (mkRegionTableEntry ver cfg arena m wr tag) (BitVec.extractLsb' 0 64 (it.val W)) (BitVec.extractLsb' 64 64 (it.val W)) →
      let entry := mkRegionTableEntry ver cfg arena m wr tag
      let full := read_mem_bytes 16 (r (.GPR 29#5) s + BitVec.ofNat 64 ((if wr then 80 else 0) + tag * 16)) s
      (entry.effLen ≠ 0 → BitVec.extractLsb' 0 64 full = entry.adjBase) ∧ (BitVec.extractLsb' 64 64 full).toNat ≤ entry.effLen.toNat := by
    intro tag it hi hd he
    obtain ⟨h1, h2, h3⟩ := hc (it.cell W (r (.GPR 29#5) s).toNat) (List.mem_reverse.mpr (List.mem_map_of_mem hi))
    have e : r (.GPR 29#5) s + BitVec.ofNat 64 ((if wr then 80 else 0) + tag * 16) = BitVec.ofNat 64 ((r (.GPR 29#5) s).toNat + it.d) := by
      rw [← hd, BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    dsimp only
    rw [e]
    have h3 : read_mem_bytes 16 (BitVec.ofNat 64 ((r (.GPR 29#5) s).toNat + it.d)) s = it.val W := h3
    rw [h3]
    exact he
  have used : ∀ {it : Item} {e : RegionTableEntry}, it.used = true → SameEntry e (slotAdj it.tag (W it.off)) (slotEff it.tag it.check (W (it.off + 8)) (W 0xA8)) →
      SameEntry e (BitVec.extractLsb' 0 64 (it.val W)) (BitVec.extractLsb' 64 64 (it.val W)) := by
    intro it e hu h
    unfold Item.val
    rw [ite_eq_left hu, pair_lo, pair_hi]
    exact h
  have off : ∀ {it : Item} {tag : Nat}, it.used = false → tagToRegion? ver tag = none ∨ (wr = true ∧ tagToRegion? ver tag = some .rodata) →
      SameEntry (mkRegionTableEntry ver cfg arena m wr tag) (BitVec.extractLsb' 0 64 (it.val W)) (BitVec.extractLsb' 64 64 (it.val W)) := by
    intro it tag hu h
    unfold Item.val SameEntry mkRegionTableEntry
    rw [ite_eq_right (by rw [hu]; decide)]
    rcases h with h | ⟨rfl, h⟩ <;> rw [h] <;> dsimp only
    · exact ⟨fun h => absurd rfl h, by decide⟩
    · rw [ite_eq_right (by simp [show (MemRegionId.rodata != MemRegionId.rodata) = false from rfl])]
      exact ⟨fun h => absurd rfl h, by decide⟩
  have flat : ∀ (tag : Nat) (rid : MemRegionId), tag ≤ 4 → tagToRegion? ver tag = some rid → rid ≠ .rodata → canonicalTagVaddr tag = X64HostOracle.flatBase rid →
      SameEntry (mkRegionTableEntry ver cfg arena m wr tag) (slotAdj tag (W (if wr then flatWptrOff rid else flatPtrOff rid)))
        (slotEff tag false (W (if wr then flatWlenOff rid else flatLenOff rid)) (W 0xA8)) := by
    intro tag rid h1 h2 h3 h4
    have h := entry_flat (arena := arena) (wr := wr) h1 h2 hg ((hm.flat_vaddr rid h3).trans h4.symm) (hm.flat_size rid h3) (fun _ => h3) (fun _ => hm.policy_ok.opened hm.ext_ok rid)
    rw [X64Adequacy.slotEff_false]
    cases wr <;> simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
    · rw [hW.ptr, hW.len, hp]; exact h
    · rw [hW.wptr rid h3, hW.wlen rid h3, hp]; exact h
  have hz : (getRegion m .rodata).data.size ≤ 2 ^ 32 := hm.rodata_size
  have rv := hm.rodata_vaddr
  intro tag htag
  have hcases : tag = 0 ∨ tag = 1 ∨ tag = 2 ∨ tag = 3 ∨ tag = 4 := by omega
  cases hl : ver.lowerRodataVaddr
  · -- rodata at its own address, in band 1 if anywhere
    rw [hl, ite_eq_right (by decide)] at rv
    have hro := hW.rodata hl
    cases wr
    · rcases hcases with rfl | rfl | rfl | rfl | rfl
      · exact get 0 ⟨0, false, 0, 0#7, 0, false⟩ (by simp [tableItems, hl]) rfl (off rfl (.inl (by simp [tagToRegion?, hl])))
      · refine get 1 ⟨16, true, 1, 13#7, 0x68, true⟩ (by simp [tableItems, hl]) rfl (used rfl ?_)
        dsimp only
        have hr : tagToRegion? ver 1 = some .rodata := by simp [tagToRegion?, hl]
        by_cases hv : (getRegion m .rodata).vaddr = canonicalTagVaddr 1
        · have h := entry_flat (arena := arena) (wr := false) (tag := 1) (by decide) hr hg hv hz (fun h => absurd h (by decide)) (o := 0) (fun h => absurd h (by decide))
          have e : slotEff 1 true (W (0x68 + 8)) (W 0xA8) = effLenWord (W (0x68 + 8)) := by
            unfold slotEff
            refine ite_eq_right fun h => h.2 ?_
            rw [hro, show m.rodata.vaddr = canonicalTagVaddr 1 from hv, BitVec.xor_self]; rfl
          rw [e, show W 0x68 = _ from hW.ptr .rodata, show W (0x68 + 8) = _ from hW.len .rodata, hp]
          exact h
        · have e : slotEff 1 true (W (0x68 + 8)) (W 0xA8) = 0#64 := by
            unfold slotEff
            refine ite_eq_left ⟨rfl, fun h => hv ?_⟩
            rw [hro] at h
            exact (UInt64.toBitVec_inj.mp (BitVec.xor_eq_zero_iff.mp h)).symm
          rw [e]
          unfold SameEntry mkRegionTableEntry
          rw [hr]
          dsimp only
          have hb : ((getRegion m .rodata).vaddr == canonicalTagVaddr 1) = false := beq_eq_false_iff_ne.mpr hv
          rw [ite_eq_right (by simp [hb])]
          exact ⟨fun h => absurd rfl h, Nat.le_refl _⟩
      · exact get 2 ⟨32, true, 2, 15#7, 0x78, false⟩ (by simp [tableItems]) rfl (used rfl (flat 2 .stack (by decide) rfl (by decide) (by decide)))
      · exact get 3 ⟨48, true, 3, 17#7, 0x88, false⟩ (by simp [tableItems]) rfl (used rfl (flat 3 .heap (by decide) rfl (by decide) (by decide)))
      · exact get 4 ⟨64, true, 4, 19#7, 0x98, false⟩ (by simp [tableItems]) rfl (used rfl (flat 4 .input (by decide) rfl (by decide) (by decide)))
    · rcases hcases with rfl | rfl | rfl | rfl | rfl
      · exact get 0 ⟨80, false, 0, 0#7, 0, false⟩ (by simp [tableItems]) rfl (off rfl (.inl (by simp [tagToRegion?, hl])))
      · exact get 1 ⟨96, false, 0, 0#7, 0, false⟩ (by simp [tableItems]) rfl (off rfl (.inr ⟨rfl, by simp [tagToRegion?, hl]⟩))
      · exact get 2 ⟨112, true, 2, 25#7, 0xC8, false⟩ (by simp [tableItems]) rfl (used rfl (flat 2 .stack (by decide) rfl (by decide) (by decide)))
      · exact get 3 ⟨128, true, 3, 27#7, 0xD8, false⟩ (by simp [tableItems]) rfl (used rfl (flat 3 .heap (by decide) rfl (by decide) (by decide)))
      · exact get 4 ⟨144, true, 4, 29#7, 0xE8, false⟩ (by simp [tableItems]) rfl (used rfl (flat 4 .input (by decide) rfl (by decide) (by decide)))
  · rw [hl, ite_eq_left rfl] at rv
    have hv : (getRegion m .rodata).vaddr = canonicalTagVaddr 0 := (show m.rodata.vaddr = 0 from rv).trans (by decide)
    cases wr
    · rcases hcases with rfl | rfl | rfl | rfl | rfl
      · refine get 0 ⟨0, true, 0, 13#7, 0x68, false⟩ (by simp [tableItems, hl]) rfl (used rfl ?_)
        have h := entry_flat (arena := arena) (wr := false) (tag := 0) (ver := ver) (by decide) (by simp [tagToRegion?, hl]) hg hv hz (fun h => absurd h (by decide)) (o := 0) (fun h => absurd h (by decide))
        dsimp only
        rw [X64Adequacy.slotEff_false, show W 0x68 = _ from hW.ptr .rodata, show W (0x68 + 8) = _ from hW.len .rodata, hp]
        exact h
      · exact get 1 ⟨16, false, 0, 0#7, 0, false⟩ (by simp [tableItems, hl]) rfl (off rfl (.inl (by simp [tagToRegion?, hl])))
      · exact get 2 ⟨32, true, 2, 15#7, 0x78, false⟩ (by simp [tableItems]) rfl (used rfl (flat 2 .stack (by decide) rfl (by decide) (by decide)))
      · exact get 3 ⟨48, true, 3, 17#7, 0x88, false⟩ (by simp [tableItems]) rfl (used rfl (flat 3 .heap (by decide) rfl (by decide) (by decide)))
      · exact get 4 ⟨64, true, 4, 19#7, 0x98, false⟩ (by simp [tableItems]) rfl (used rfl (flat 4 .input (by decide) rfl (by decide) (by decide)))
    · rcases hcases with rfl | rfl | rfl | rfl | rfl
      · exact get 0 ⟨80, false, 0, 0#7, 0, false⟩ (by simp [tableItems]) rfl (off rfl (.inr ⟨rfl, by simp [tagToRegion?, hl]⟩))
      · exact get 1 ⟨96, false, 0, 0#7, 0, false⟩ (by simp [tableItems]) rfl (off rfl (.inl (by simp [tagToRegion?, hl])))
      · exact get 2 ⟨112, true, 2, 25#7, 0xC8, false⟩ (by simp [tableItems]) rfl (used rfl (flat 2 .stack (by decide) rfl (by decide) (by decide)))
      · exact get 3 ⟨128, true, 3, 27#7, 0xD8, false⟩ (by simp [tableItems]) rfl (used rfl (flat 3 .heap (by decide) rfl (by decide) (by decide)))
      · exact get 4 ⟨144, true, 4, 29#7, 0xE8, false⟩ (by simp [tableItems]) rfl (used rfl (flat 4 .input (by decide) rfl (by decide) (by decide)))

/-- Guest memory keeps to the bands the check divides addresses into. -/
theorem bands_of_mapped (hm : GuestMapped ver env L m s) : CanonicalRegionBands m := by
  have f1 := congrArg UInt64.toNat (hm.flat_vaddr .stack (by decide))
  have f2 := congrArg UInt64.toNat (hm.flat_vaddr .heap (by decide))
  have f3 := congrArg UInt64.toNat (hm.flat_vaddr .input (by decide))
  have z1 := hm.flat_size .stack (by decide)
  have z2 := hm.flat_size .heap (by decide)
  have z3 := hm.flat_size .input (by decide)
  simp only [getRegion, X64HostOracle.flatBase] at f1 f2 f3 z1 z2 z3
  have e1 : (0x200000000 : UInt64).toNat = 0x200000000 := rfl
  have e2 : (0x300000000 : UInt64).toNat = 0x300000000 := rfl
  have e3 : (0x400000000 : UInt64).toNat = 0x400000000 := rfl
  have := hm.rodata_low
  exact ⟨this, by omega, by omega, by omega, by omega, by omega, by omega⟩

/-- The pointer the check finds is a window pointer. -/
theorem winPtr_checked {vm : VmState} {g : WindowGuardPlan} {p : BitVec 64} (hp : ∀ rid, L.flatPtr rid = arena.regionPtr rid) (h : CheckedWinPtrValid arena vm g p) :
    (vm.getReg g.baseReg + sextInt64 g.minOff.toInt).toNat + g.span.toNat ≤ 2 ^ 64 ∧
    WinPtr L vm.mem (vm.getReg g.baseReg + sextInt64 g.minOff.toInt).toNat g.span.toNat g.writable p := by
  obtain ⟨rid, off, rfl, hv, hz⟩ := h
  obtain ⟨-, h1, h2, h3, h4, -⟩ := hv
  dsimp only at h1 h2 h3 h4
  have hs : (UInt64.ofNat g.span.toNat).toNat = g.span.toNat := by rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (Nat.lt_trans g.span.toNat_lt (by decide))
  obtain ⟨⟨a, b⟩, e⟩ := X64StoreFaultGuest.offsetOf_eq_some_iff.mp h3
  rw [hs] at b
  have h2 : (vm.getReg g.baseReg + sextInt64 g.minOff.toInt).toNat + g.span.toNat < 2 ^ 64 := h2
  refine ⟨Nat.le_of_lt h2, .flat rid a (by omega) (fun hw => (h4 hw).1) ?_⟩
  rw [hp, e]

#trjitt_verify_axioms tables_loaded
#trjitt_verify_axioms winPtr_checked

end Trjitt.Backend.Arm64SlowMem
