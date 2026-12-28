import Trjitt.Backend.X64TranslateSpec
import Trjitt.Backend.X64Rel

/-!
# A host that serves store faults

On a `FAULT_STORE_AV` callback for a store the guest semantics accepts, this host copies the
account that is still copy-on-write into its spare memory, points every table entry that shows a piece of it at the
copy, marks these entries writable, clears the fault fields of the context and returns with `exit_code = 0`.
-/

namespace Trjitt.Backend.X64ServingHost

open ZellicX86
open Trjitt.Sbpf Trjitt.Tactics.ZellicX86Sim Trjitt.Emit.MemAndCallSim
open Trjitt.Backend Trjitt.Backend.X64HostOracle Trjitt.Backend.X64StoreFault

/-! ## 1. Two layouts mapped at one state agree -/

/-- Two layouts with the same host spans and the same table, for guests of the same shape. -/
structure Agree (L : HostLayout) (m : GuestMem) (L' : HostLayout) (m' : GuestMem) : Prop where
  flatPtr : L'.flatPtr = L.flatPtr
  extPtr  : L'.extPtr = L.extPtr
  count   : L'.count = L.count
  size    : m'.extRegions.size = m.extRegions.size
  ext     : ∀ k, k < L.count → L'.ext k = L.ext k
  home    : ∀ k, k < L.count → L'.home k = L.home k
  flat    : ∀ rid, (getRegion m' rid).data.size = (getRegion m rid).data.size
  opened  : L'.opened = L.opened
  rw      : ∀ rid, rid ≠ .rodata → (getRegion m rid).data.size ≠ 0 → (getRegion m' rid).writable = (getRegion m rid).writable
  acct    : ∀ i, i < m.extRegions.size → (m'.extRegions[i]!).vaddr = (m.extRegions[i]!).vaddr ∧
              (m'.extRegions[i]!).data.size = (m.extRegions[i]!).data.size ∧
              (m'.extRegions[i]!).writable = (m.extRegions[i]!).writable ∧ L'.acct i = L.acct i

theorem flat_size_le {ver : Version} {feat : Features} {env : HostEnv} {L : HostLayout}
    {m : GuestMem} {s : State} (h : GuestMapped ver feat env L m s) (rid : MemRegionId) :
    (getRegion m rid).data.size ≤ 2 ^ 32 := by
  by_cases hr : rid = .rodata
  · subst hr; exact h.rodata_size
  · exact h.flat_size rid hr

theorem agree_of_mapped {ver : Version} {feat : Features} {env : HostEnv} {L L' : HostLayout}
    {m m' : GuestMem} {s : State} (h : GuestMapped ver feat env L m s)
    (h' : GuestMapped ver feat env L' m' s) : Agree L m L' m' := by
  have hp : L'.extPtr = L.extPtr := h'.ext_ptr.symm.trans h.ext_ptr
  have hn : L'.count = L.count := by
    have e := congrArg BitVec.toNat (h'.ext_count.symm.trans h.ext_count)
    have b := h.owned_canon _ .table
    have b' := h'.owned_canon _ .table
    unfold HostSpan.canonicalLa48 la48UserLimit at b b'
    dsimp only at b b'
    simp only [BitVec.toNat_ofNat] at e
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at e
    exact e
  have he : ∀ k, k < L.count → L'.ext k = L.ext k := by
    intro i hi
    obtain ⟨a1, a2, a3, a4⟩ := h.ext_at i hi
    obtain ⟨b1, b2, b3, b4⟩ := h'.ext_at i (by omega)
    rw [hp] at b1 b2 b3 b4
    have e1 := b1.symm.trans a1
    have e2 := b2.symm.trans a2
    have e3 := b3.symm.trans a3
    have e4 := b4.symm.trans a4
    cases hx : L'.ext i
    cases hy : L.ext i
    simp only [hx, hy] at e1 e2 e3 e4
    subst e1 e2 e3 e4
    rfl
  have hfl : ∀ rid, (getRegion m' rid).data.size = (getRegion m rid).data.size := by
    intro rid
    have e := congrArg BitVec.toNat ((h'.flat_len rid).symm.trans (h.flat_len rid))
    have b := flat_size_le h rid
    have b' := flat_size_le h' rid
    simp only [BitVec.toNat_ofNat] at e
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at e
    exact e
  have o : OneTable L m L' m' := ⟨h.ext_ok, h'.ext_ok, X64StoreFaultGuest.regions_of_mapped h, X64StoreFaultGuest.regions_of_mapped h', hn, he, fun rid _ => hfl rid⟩
  have hop : L'.opened = L.opened := by
    funext rid
    by_cases hr : rid = .rodata
    · subst hr
      have b := h.ext_ok.opened .rodata
      have b' := h'.ext_ok.opened .rodata
      rw [show (getRegion m .rodata).writable = false from h.rodata_ro] at b
      rw [show (getRegion m' .rodata).writable = false from h'.rodata_ro] at b'
      exact (Nat.le_zero.mp b').trans (Nat.le_zero.mp b).symm
    have e := congrArg BitVec.toNat ((h'.flat_wlen rid hr).symm.trans (h.flat_wlen rid hr))
    have b := Nat.le_trans (h.ext_ok.opened_le rid) (flat_size_le h rid)
    have b' := Nat.le_trans (h'.ext_ok.opened_le rid) (flat_size_le h' rid)
    simp only [BitVec.toNat_ofNat] at e
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at e
    exact e
  exact ⟨funext fun rid => (h'.flat_ptr rid).symm.trans (h.flat_ptr rid), hp, hn, o.size, he, o.home, hfl, hop,
    fun rid hr hz => o.flat_rw hr (congrFun hop rid) hz, fun _ hi => o.same hi⟩

theorem Agree.owns {L L' : HostLayout} {m m' : GuestMem} (h : Agree L m L' m') {sp : HostSpan}
    (ho : L'.Owns m' sp) : L.Owns m sp := by
  cases ho with
  | flat rid => rw [h.flatPtr, h.flat rid]; exact .flat rid
  | table => rw [h.extPtr, h.count]; exact .table
  | ext i hi =>
    have hi' : i < m.extRegions.size := by rw [← h.size]; exact hi
    obtain ⟨-, e2, -, e4⟩ := h.acct i hi'
    rw [e2, e4]; exact .ext i hi'

theorem Agree.pending {L L' : HostLayout} {m m' : GuestMem} (h : Agree L m L' m') {i : Nat} (hp : L'.Pending i) : L.Pending i := by
  obtain ⟨k, hk, h1, h2⟩ := hp
  have hk' : k < L.count := by rw [← h.count]; exact hk
  exact ⟨k, hk', (h.home k hk').symm.trans h1, by rw [← h.ext k hk']; exact h2⟩

/-! ## 2. Memory writes -/

theorem add_toNat {a : Addr} {i : Nat} (h : a.toNat + i < 2 ^ 64) :
    (Addr.add a i).toNat = a.toNat + i := by
  simp only [Addr.add, BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (a := i) (by omega), Nat.mod_eq_of_lt (by omega)]

/-- A write leaves every byte outside `[a, a + bs.length)` alone. -/
theorem write_other {mem : ZellicX86.Memory} (hna : X86PrivNoAlias mem) {a b : Addr}
    {bs : List Byte} (hw : a.toNat + bs.length ≤ 2 ^ 64)
    (hb : ¬ (a.toNat ≤ b.toNat ∧ b.toNat < a.toNat + bs.length)) :
    (writeBytes mem a bs).readByte b = mem.readByte b := by
  apply x86_readByte_writeBytes_other _ _ _ _ hna
  intro i hi heq
  rw [heq, add_toNat (by omega)] at hb
  omega

/-- Same access rights, and still no two pages on one frame. -/
structure SameMap (mem mem' : ZellicX86.Memory) : Prop where
  check   : ∀ (feat : Features) (pkru : BitVec 32) (acc : Access) (a : Addr),
              mem'.check feat pkru acc a = mem.check feat pkru acc a
  map     : mem'.map = mem.map
  noalias : X86PrivNoAlias mem'

theorem SameMap.refl {mem : ZellicX86.Memory} (h : X86PrivNoAlias mem) : SameMap mem mem :=
  ⟨fun _ _ _ _ => rfl, rfl, h⟩

theorem SameMap.write {mem mem' : ZellicX86.Memory} (h : SameMap mem mem') (a : Addr)
    (bs : List Byte) : SameMap mem (writeBytes mem' a bs) :=
  ⟨fun feat pkru acc b =>
      (x86_writeBytes_preserves_check _ _ _ _ _ _ _ h.noalias).trans (h.check feat pkru acc b),
    (x86_writeBytes_map _ _ _ h.noalias).trans h.map,
    x86_writeBytes_preserves_noAlias _ _ _ h.noalias⟩

theorem SameMap.envOk {feat : Features} {env : HostEnv} {s t : State} (henv : EnvOk feat env s)
    (hpk : t.cpu.pkru = s.cpu.pkru) (h : SameMap s.proc.mm.mem t.proc.mm.mem) :
    EnvOk feat env t :=
  { ctx_canon := henv.ctx_canon
    stack_canon := henv.stack_canon
    code_canon := henv.code_canon
    ctx_stack := henv.ctx_stack
    ctx_code := henv.ctx_code
    stack_code := henv.stack_code
    ctx_read := spanPerm_frame hpk h.check henv.ctx_read
    ctx_write := spanPerm_frame hpk h.check henv.ctx_write
    stack_read := spanPerm_frame hpk h.check henv.stack_read
    stack_write := spanPerm_frame hpk h.check henv.stack_write
    noalias := h.noalias }

/-- `mem` with each listed run of bytes at its address. -/
def putAll (mem : ZellicX86.Memory) : List (Addr × List Byte) → ZellicX86.Memory
  | [] => mem
  | (a, bs) :: r => writeBytes (putAll mem r) a bs

theorem putAll_same {mem : ZellicX86.Memory} (h : X86PrivNoAlias mem) : ∀ l, SameMap mem (putAll mem l)
  | [] => .refl h
  | (a, bs) :: r => (putAll_same h r).write a bs

theorem putAll_other {mem : ZellicX86.Memory} (h : X86PrivNoAlias mem) {x : Addr} : ∀ l : List (Addr × List Byte),
    (∀ p ∈ l, p.1.toNat + p.2.length ≤ 2 ^ 64 ∧ ¬ (p.1.toNat ≤ x.toNat ∧ x.toNat < p.1.toNat + p.2.length)) →
    (putAll mem l).readByte x = mem.readByte x
  | [], _ => rfl
  | (a, bs) :: r, hl => by
    have h1 := hl (a, bs) List.mem_cons_self
    exact (write_other (putAll_same h r).noalias h1.1 h1.2).trans (putAll_other h r fun p hp => hl p (List.mem_cons_of_mem _ hp))

/-- Runs of bytes that do not overlap are all there. -/
theorem putAll_hit {mem : ZellicX86.Memory} (h : X86PrivNoAlias mem) : ∀ l : List (Addr × List Byte),
    (∀ p ∈ l, p.1.toNat + p.2.length ≤ 2 ^ 64) →
    l.Pairwise (fun p q => p.1.toNat + p.2.length ≤ q.1.toNat ∨ q.1.toNat + q.2.length ≤ p.1.toNat) →
    ∀ p ∈ l, ∀ k (hk : k < p.2.length), (mem.map (pageOf (p.1.add k))).isSome = true → (putAll mem l).readByte (p.1.add k) = p.2[k]
  | [], _, _, _, hp, _, _, _ => nomatch hp
  | (a, bs) :: r, hf, hd, p, hp, k, hk, hmap => by
    have hs := putAll_same h r
    rcases List.mem_cons.mp hp with rfl | hp
    · exact x86_readByte_writeBytes_hit _ _ _ k hk hs.noalias (hf _ List.mem_cons_self) (by rw [hs.map]; exact hmap)
    · have hd' := List.pairwise_cons.mp hd
      have h1 := hf _ List.mem_cons_self
      have h2 := hf p (List.mem_cons_of_mem _ hp)
      have h3 := hd'.1 p hp
      have e : (p.1.add k).toNat = p.1.toNat + k := add_toNat (by omega)
      dsimp only at h1 h3
      exact (write_other hs.noalias h1 (by rw [e]; omega)).trans
        (putAll_hit h r (fun q hq => hf q (List.mem_cons_of_mem _ hq)) hd'.2 p hp k hk hmap)

/-! ## 3. Moving one account into spare memory -/

/-- `flags` with the low two bits set to `WRITABLE`. -/
def writableFlags (f : BitVec 32) : BitVec 32 := (f &&& ~~~3) ||| 1

theorem writableFlags_and (f c : BitVec 32) :
    writableFlags f &&& c = (f &&& (~~~3#32 &&& c)) ||| (1#32 &&& c) := by
  unfold writableFlags
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, Bool.and_or_distrib_right, Bool.and_assoc]
  rfl

theorem writableFlags_low (f : BitVec 32) : writableFlags f &&& 3 = 1 := by
  have e : (~~~3#32 &&& (3 : BitVec 32)) = 0#32 := by decide
  have e1 : (1#32 &&& (3 : BitVec 32)) = 1#32 := by decide
  rw [writableFlags_and, e, e1]
  simp

theorem writableFlags_grow (f : BitVec 32) : writableFlags f &&& 4 = f &&& 4 := by
  have e : (~~~3#32 &&& (4 : BitVec 32)) = 4#32 := by decide
  have e1 : (1#32 &&& (4 : BitVec 32)) = 0#32 := by decide
  rw [writableFlags_and, e, e1]
  simp

/-- `L` with account `i` at `base` and all its entries writable there. -/
def moveAcct (L : HostLayout) (i : Nat) (base : Addr) : HostLayout :=
  { L with
    acct := fun j => if j = i then base else L.acct j
    ext := fun k =>
      if L.home k = .ext i then ⟨(L.ext k).vmAddr, (L.ext k).len, base + ((L.ext k).hostPtr - L.acct i), writableFlags (L.ext k).flags⟩
      else L.ext k }

theorem moveAcct_mine {L : HostLayout} {i k : Nat} {base : Addr} (h : L.home k = .ext i) :
    (moveAcct L i base).ext k = ⟨(L.ext k).vmAddr, (L.ext k).len, base + ((L.ext k).hostPtr - L.acct i), writableFlags (L.ext k).flags⟩ := by
  simp [moveAcct, h]

theorem moveAcct_other {L : HostLayout} {i k : Nat} {base : Addr} (h : L.home k ≠ .ext i) : (moveAcct L i base).ext k = L.ext k := by
  simp [moveAcct, h]

theorem moveAcct_shape (L : HostLayout) (i : Nat) (base : Addr) (k : Nat) :
    ((moveAcct L i base).ext k).vmAddr = (L.ext k).vmAddr ∧ ((moveAcct L i base).ext k).len = (L.ext k).len := by
  by_cases h : L.home k = .ext i
  · rw [moveAcct_mine h]; exact ⟨rfl, rfl⟩
  · rw [moveAcct_other h]; exact ⟨rfl, rfl⟩

theorem moveAcct_owns {L : HostLayout} {m : GuestMem} {i : Nat} {base : Addr} {sp : HostSpan}
    (h : (moveAcct L i base).Owns m sp) :
    (∃ o, o.Valid m ∧ o ≠ .ext i ∧ sp = span L m o) ∨ sp = ⟨base, (m.extRegions[i]!).data.size⟩ := by
  cases h with
  | flat rid => exact Or.inl ⟨.flat rid, trivial, by simp, rfl⟩
  | table => exact Or.inl ⟨.table, trivial, by simp, rfl⟩
  | ext j hj =>
    by_cases e : j = i
    · subst e; exact Or.inr (by simp [moveAcct])
    · exact Or.inl ⟨.ext j, hj, by simpa using e, by simp [moveAcct, e, span]⟩

/-- What moving account `i`, of `n` bytes, to `base` leaves in memory. -/
structure Moved (L : HostLayout) (i n : Nat) (base : Addr) (mem mem' : ZellicX86.Memory) : Prop where
  same   : SameMap mem mem'
  other  : ∀ a : Addr, ¬ (base.toNat ≤ a.toNat ∧ a.toNat < base.toNat + n) →
             (∀ k, k < L.count → L.home k = .ext i → ¬ (L.extPtr.toNat + 32 * k + 16 ≤ a.toNat ∧ a.toNat < L.extPtr.toNat + 32 * k + 28)) →
             mem'.readByte a = mem.readByte a
  copied : ∀ j, j < n → mem'.readByte (base.add j) = mem.readByte ((L.acct i).add j)
  ptr    : ∀ k, k < L.count → L.home k = .ext i → rd64 mem' ((L.extPtr.add (32 * k)).add 16) = base + ((L.ext k).hostPtr - L.acct i)
  flags  : ∀ k, k < L.count → L.home k = .ext i → rd32 mem' ((L.extPtr.add (32 * k)).add 24) = writableFlags (L.ext k).flags

/-- Pointer and flags of entry `k`, as written. -/
def entryRun (L : HostLayout) (i : Nat) (base : Addr) (k : Nat) : Addr × List Byte :=
  ((L.extPtr.add (32 * k)).add 16, toBytesLE (base + ((L.ext k).hostPtr - L.acct i)) 8 ++ toBytesLE (writableFlags (L.ext k).flags) 4)

/-- The account's bytes at the new place, and its entries. -/
def moveRuns (L : HostLayout) (i n : Nat) (base : Addr) (mem : ZellicX86.Memory) : List (Addr × List Byte) :=
  (base, (List.range n).map fun j => mem.readByte ((L.acct i).add j)) ::
    ((List.range L.count).filter fun k => decide (L.home k = .ext i)).map (entryRun L i base)

theorem entryRun_length (L : HostLayout) (i : Nat) (base : Addr) (k : Nat) : (entryRun L i base k).2.length = 12 := by
  simp [entryRun, zellicX86_toBytesLE_length]

theorem moveRuns_moved {L : HostLayout} {i n : Nat} {base : Addr} {mem : ZellicX86.Memory} (hna : X86PrivNoAlias mem)
    (hT : L.extPtr.toNat + 32 * L.count ≤ 2 ^ 47) (hB : base.toNat + n ≤ 2 ^ 47)
    (hsep : base.toNat + n ≤ L.extPtr.toNat ∨ L.extPtr.toNat + 32 * L.count ≤ base.toNat)
    (hmb : ∀ j, j < n → (mem.map (pageOf (base.add j))).isSome = true)
    (hmt : ∀ j, j < 32 * L.count → (mem.map (pageOf (L.extPtr.add j))).isSome = true) :
    Moved L i n base mem (putAll mem (moveRuns L i n base mem)) := by
  have at_ : ∀ k, k < L.count → ((L.extPtr.add (32 * k)).add 16).toNat = L.extPtr.toNat + 32 * k + 16 := fun k hk => by
    rw [addr_add_add, add_toNat (by omega)]; omega
  have mem_ : ∀ p ∈ moveRuns L i n base mem, p = (base, (List.range n).map fun j => mem.readByte ((L.acct i).add j)) ∨
      ∃ k, k < L.count ∧ L.home k = .ext i ∧ p = entryRun L i base k := by
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact .inl rfl
    · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hp
      obtain ⟨h1, h2⟩ := List.mem_filter.mp hk
      exact .inr ⟨k, List.mem_range.mp h1, of_decide_eq_true h2, rfl⟩
  have len0 : ((List.range n).map fun j => mem.readByte ((L.acct i).add j)).length = n := by simp
  have fit : ∀ p ∈ moveRuns L i n base mem, p.1.toNat + p.2.length ≤ 2 ^ 64 := by
    intro p hp
    rcases mem_ p hp with rfl | ⟨k, hk, -, rfl⟩
    · dsimp only; rw [len0]; omega
    · rw [entryRun_length]; show ((L.extPtr.add (32 * k)).add 16).toNat + 12 ≤ _; rw [at_ k hk]; omega
  have apart : (moveRuns L i n base mem).Pairwise (fun p q => p.1.toNat + p.2.length ≤ q.1.toNat ∨ q.1.toNat + q.2.length ≤ p.1.toNat) := by
    refine List.pairwise_cons.mpr ⟨fun q hq => ?_, List.pairwise_map.mpr ((List.pairwise_lt_range.filter _).imp_of_mem fun {j k} hj hk hlt => ?_)⟩
    · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hq
      have hk := List.mem_range.mp (List.mem_filter.mp hk).1
      rw [entryRun_length]; dsimp only; rw [len0]
      have e : (entryRun L i base k).1.toNat = L.extPtr.toNat + 32 * k + 16 := at_ k hk
      rw [e]; omega
    · have hj := List.mem_range.mp (List.mem_filter.mp hj).1
      have hk := List.mem_range.mp (List.mem_filter.mp hk).1
      rw [entryRun_length, entryRun_length]
      have e : (entryRun L i base j).1.toNat = L.extPtr.toNat + 32 * j + 16 := at_ j hj
      have e' : (entryRun L i base k).1.toNat = L.extPtr.toNat + 32 * k + 16 := at_ k hk
      rw [e, e']; omega
  have hit := putAll_hit hna _ fit apart
  have run : ∀ k, k < L.count → L.home k = .ext i → ∀ j (hj : j < 12),
      (putAll mem (moveRuns L i n base mem)).readByte (((L.extPtr.add (32 * k)).add 16).add j) = (entryRun L i base k).2[j]'(by rw [entryRun_length]; exact hj) := by
    intro k hk hh j hj
    refine hit (entryRun L i base k) (List.mem_cons_of_mem _ (List.mem_map_of_mem (List.mem_filter.mpr ⟨List.mem_range.mpr hk, decide_eq_true hh⟩))) j
      (by rw [entryRun_length]; exact hj) ?_
    show (mem.map (pageOf (((L.extPtr.add (32 * k)).add 16).add j))).isSome = true
    rw [addr_add_add, addr_add_add]; exact hmt _ (by omega)
  refine ⟨putAll_same hna _, fun a h1 h2 => putAll_other hna _ fun p hp => ⟨fit p hp, ?_⟩, fun j hj => ?_, fun k hk hh => ?_, fun k hk hh => ?_⟩
  · rcases mem_ p hp with rfl | ⟨k, hk, hh, rfl⟩
    · dsimp only; rw [len0]; exact h1
    · rw [entryRun_length]
      have e : (entryRun L i base k).1.toNat = L.extPtr.toNat + 32 * k + 16 := at_ k hk
      rw [e]; have := h2 k hk hh; omega
  · have := hit _ List.mem_cons_self j (by rw [len0]; exact hj) (hmb j hj)
    dsimp only at this
    rw [this]; simp
  · have e : readBytes (putAll mem (moveRuns L i n base mem)) ((L.extPtr.add (32 * k)).add 16) 8 =
        toBytesLE (base + ((L.ext k).hostPtr - L.acct i)) 8 := by
      apply List.ext_getElem
      · simp [readBytes, byteAddrs, zellicX86_toBytesLE_length]
      · intro j h1 h2
        rw [zellicX86_toBytesLE_length] at h2
        simp only [readBytes, byteAddrs, List.getElem_map, List.getElem_range]
        rw [run k hk hh j (by omega)]
        exact List.getElem_append_left (by rw [zellicX86_toBytesLE_length]; exact h2)
    unfold rd64
    rw [e]; exact zellicX86_ofBytesLE_toBytesLE_64 _
  · have e : readBytes (putAll mem (moveRuns L i n base mem)) ((L.extPtr.add (32 * k)).add 24) 4 = toBytesLE (writableFlags (L.ext k).flags) 4 := by
      apply List.ext_getElem
      · simp [readBytes, byteAddrs, zellicX86_toBytesLE_length]
      · intro j h1 h2
        rw [zellicX86_toBytesLE_length] at h2
        simp only [readBytes, byteAddrs, List.getElem_map, List.getElem_range]
        have q := run k hk hh (8 + j) (by omega)
        rw [addr_add_add (L.extPtr.add (32 * k)) 16 (8 + j)] at q
        rw [addr_add_add (L.extPtr.add (32 * k)) 24 j, show 24 + j = 16 + (8 + j) by omega, q]
        simp only [entryRun]
        rw [List.getElem_append_right (by rw [zellicX86_toBytesLE_length]; omega)]
        congr 1; rw [zellicX86_toBytesLE_length]; omega
    unfold rd32
    rw [e]; exact ofBytesLE_toBytesLE_32 _

section Move

variable {ver : Version} {feat : Features} {env : HostEnv} {L : HostLayout} {m : GuestMem}
  {s : State} {i : Nat} {sp : HostSpan}

/-- The table still serves the guest: the same pieces, of the account at its new place. -/
theorem moved_table (T : TableOk L m) (hwr : (m.extRegions[i]!).writable = true) (base : Addr) : TableOk (moveAcct L i base) m := by
  have sh := moveAcct_shape L i base
  refine ⟨T.home, fun k hk => ?_, fun j k h1 h2 => by rw [(sh j).1, (sh k).1]; exact T.mono j k h1 h2, fun j hj a n h1 h2 h3 h4 => ?_, T.seen, T.order,
    fun k hk => by rw [(sh k).2]; exact T.full k hk, T.opened, fun rid hr hw h a n h1 h2 h3 h4 => ?_⟩
  rotate_right
  · obtain ⟨k, c, h5, h6⟩ := T.shut rid hr hw h a n h1 h2 h3 h4
    exact ⟨k, ⟨c.lt, by rw [(sh k).1]; exact c.le, fun x h7 h8 => by rw [(sh x).1]; exact c.last x h7 h8⟩, h5, by rw [(sh k).1, (sh k).2]; exact h6⟩
  · have p := T.piece k hk
    show Piece (regionOf m (L.home k)) ((moveAcct L i base).base (L.home k)) _
    by_cases h : L.home k = .ext i
    · rw [moveAcct_mine h]
      rw [h] at p ⊢
      refine ⟨p.lo, p.hi, ?_, fun _ => .inl (writableFlags_low _), fun _ => hwr⟩
      have e := p.host
      have b : (moveAcct L i base).base (.ext i) = base := by simp [moveAcct, HostLayout.base]
      rw [b]
      show base + ((L.ext k).hostPtr - L.acct i) = _
      rw [e]
      show base + (L.acct i + _ - L.acct i) = base + _
      generalize BitVec.ofNat 64 _ = z
      generalize L.acct i = x
      bv_omega
    · rw [moveAcct_other h]
      have b : (moveAcct L i base).base (L.home k) = L.base (L.home k) := by
        cases e : L.home k with
        | ext j =>
          have : j ≠ i := fun x => h (by rw [e, x])
          simp [moveAcct, HostLayout.base, this]
        | flat rid => rfl
        | table => rfl
      rw [b]; exact p
  · obtain ⟨k, c, h5, h6⟩ := T.covers j hj a n h1 h2 h3 h4
    exact ⟨k, ⟨c.lt, by rw [(sh k).1]; exact c.le, fun x h7 h8 => by rw [(sh x).1]; exact c.last x h7 h8⟩, h5, by rw [(sh k).1, (sh k).2]; exact h6⟩

/-- The guest memory is still mapped after account `i` moved to its spare memory. -/
theorem moved_mapped (hm : GuestMapped ver feat env L m s) (henv : EnvOk feat env s)
    (hi : i < m.extRegions.size) (hwr : (m.extRegions[i]!).writable = true) (hsp : SpareFor feat env L m s i sp)
    {mem' : ZellicX86.Memory}
    (hmv : Moved L i (m.extRegions[i]!).data.size sp.base s.proc.mm.mem mem') :
    GuestMapped ver feat env (moveAcct L i sp.base) m (s.withMem mem') := by
  have hspE : (⟨sp.base, (m.extRegions[i]!).data.size⟩ : HostSpan) = sp := by rw [← hsp.len]
  have hcT := hm.owned_canon _ .table
  have hcS := hsp.canon
  have hTS := hsp.owned _ .table
  have hTx := (hm.owned_sep _ .table).1
  have hSx := hsp.sep.1
  unfold HostSpan.canonicalLa48 la48UserLimit at hcT hcS
  unfold HostSpan.disjoint at hTS
  unfold HostSpan.disjoint HostEnv.ctxSpan at hTx hSx
  dsimp only at hcT hTS hTx hSx
  have hlen := hsp.len
  -- bytes of an owner other than the table
  have hown : ∀ sp', L.Owns m sp' → sp'.disjoint ⟨L.extPtr, 32 * L.count⟩ →
      ∀ k, k < sp'.len →
        mem'.readByte (Addr.add sp'.base k) = s.proc.mm.mem.readByte (Addr.add sp'.base k) := by
    intro sp' ho hd k hk
    have hn := span_add_toNat (hm.owned_canon _ ho) (Nat.le_of_lt hk)
    have hd' := hsp.owned _ ho
    unfold HostSpan.disjoint at hd hd'
    dsimp only at hd
    exact hmv.other _ (by omega) (fun j hj _ => by omega)
  have henvc : env.ctx.toNat + 0x918 ≤ 2 ^ 47 := by
    have h := henv.ctx_canon
    unfold HostSpan.canonicalLa48 la48UserLimit HostEnv.ctxSpan at h
    dsimp only at h
    omega
  have hcx : ∀ {o}, o + 8 ≤ 0x918 → env.field64 mem' o = env.field64 s.proc.mm.mem o := by
    intro o ho
    apply rd64_congr
    intro k hk
    have hn : ((env.ctx.add o).add k).toNat = env.ctx.toNat + (o + k) := by
      rw [addr_add_add]; exact add_toNat (by omega)
    exact hmv.other _ (by omega) (fun j hj _ => by omega)
  have hpk : (s.withMem mem').cpu.pkru = s.cpu.pkru := rfl
  have hchk := hmv.same.check
  have hap := hm.apart
  have hrdP : X86SpanPerm feat (s.withMem mem') sp .read := spanPerm_frame hpk hchk hsp.read
  have hwrP : X86SpanPerm feat (s.withMem mem') sp .write := spanPerm_frame hpk hchk hsp.write
  have hT := moved_table hm.ext_ok hwr sp.base
  refine
    { flat_vaddr := hm.flat_vaddr
      flat_size := hm.flat_size
      rodata_vaddr := ?_
      rodata_ro := hm.rodata_ro
      rodata_nowrap := hm.rodata_nowrap
      rodata_low := hm.rodata_low
      rodata_size := hm.rodata_size
      leave := fun e => hm.leave ((hcx (by decide)).symm.trans e)
      flat_ptr := fun rid => (hcx (by cases rid <;> decide)).trans (hm.flat_ptr rid)
      flat_len := fun rid => (hcx (by cases rid <;> decide)).trans (hm.flat_len rid)
      flat_wptr := fun rid hr => (hcx (by cases rid <;> decide)).trans (hm.flat_wptr rid hr)
      flat_wlen := fun rid hr => (hcx (by cases rid <;> decide)).trans (hm.flat_wlen rid hr)
      flat_sync := fun rid k hk => (hown _ (.flat rid) (hap (.flat rid) .table trivial trivial (by simp)) k hk).trans (hm.flat_sync rid k hk)
      flat_write := fun rid hw => spanPerm_frame hpk hchk (hm.flat_write rid hw)
      ext_count := (hcx (by decide)).trans hm.ext_count
      ext_ptr := (hcx (by decide)).trans hm.ext_ptr
      ext_ptr_ne := hm.ext_ptr_ne
      ext_at := ?_
      ext_ok := hT
      ext_write := ?_
      ext_sync := ?_
      ext_sorted := hm.ext_sorted
      ext_nowrap := hm.ext_nowrap
      ext_flat_disj := hm.ext_flat_disj
      owned_canon := ?_
      owned_read := ?_
      owned_sep := ?_
      owned_nonnull := ?_
      apart := ?_ }
  · have h0 := hm.rodata_vaddr
    split
    · rename_i hv; simpa [hv] using h0
    · rename_i hv
      have e : env.field64 (s.withMem mem').proc.mm.mem 0xA8 = env.field64 s.proc.mm.mem 0xA8 :=
        hcx (by decide)
      rw [e]
      simpa [hv] using h0
  · intro j hj
    obtain ⟨h1, h2, h3, h4⟩ := hm.ext_at j hj
    have hj : j < L.count := hj
    have nj : ∀ k, k < 32 → ((L.extPtr.add (32 * j)).add k).toNat = L.extPtr.toNat + 32 * j + k := by
      intro k hk
      rw [addr_add_add, add_toNat (by omega)]; omega
    have hb : ∀ k, k < 32 → (L.home j ≠ .ext i ∨ k < 16 ∨ 28 ≤ k) →
        mem'.readByte ((L.extPtr.add (32 * j)).add k) =
          s.proc.mm.mem.readByte ((L.extPtr.add (32 * j)).add k) := by
      intro k hk hc
      have := nj k hk
      refine hmv.other _ (by omega) (fun x hx hh => ?_)
      rcases Nat.lt_trichotomy x j with h | h | h
      · omega
      · subst h
        rcases hc with hc | hc
        · exact absurd hh hc
        · omega
      · omega
    have g1 : rd64 mem' (L.extPtr.add (32 * j)) = (L.ext j).vmAddr := by
      rw [← h1]; apply rd64_congr; intro k hk; exact hb k (by omega) (by omega)
    have g2 : rd64 mem' ((L.extPtr.add (32 * j)).add 8) = (L.ext j).len := by
      rw [← h2]; apply rd64_congr; intro k hk
      rw [addr_add_add _ 8 k]; exact hb (8 + k) (by omega) (by omega)
    show ((moveAcct L i sp.base).ext j).At mem' (L.extPtr.add (32 * j))
    by_cases e : L.home j = .ext i
    · rw [moveAcct_mine e]
      exact ⟨g1, g2, hmv.ptr j hj e, hmv.flags j hj e⟩
    · rw [moveAcct_other e]
      refine ⟨g1, g2, ?_, ?_⟩
      · rw [← h3]; apply rd64_congr; intro k hk
        rw [addr_add_add _ 16 k]; exact hb (16 + k) (by omega) (Or.inl e)
      · rw [← h4]; apply rd32_congr; intro k hk
        rw [addr_add_add _ 24 k]; exact hb (24 + k) (by omega) (Or.inl e)
  · intro k hk hf
    have hk : k < L.count := hk
    by_cases e : L.home k = .ext i
    · have p := hT.piece k hk
      have eh : (moveAcct L i sp.base).home k = .ext i := e
      rw [eh] at p
      have b : (moveAcct L i sp.base).base (.ext i) = sp.base := by simp [moveAcct, HostLayout.base]
      rw [b] at p
      have p1 := p.lo; have p2 := p.hi
      simp only [regionOf] at p1 p2
      rw [p.host]
      refine X64StoreFault.subspan_perm (len := sp.len) hwrP ?_
      simp only [regionOf]
      omega
    · rw [moveAcct_other e] at hf ⊢
      exact spanPerm_frame hpk hchk (hm.ext_write k hk hf)
  · intro j hj k hk
    by_cases e : j = i
    · subst e
      have b : (moveAcct L j sp.base).acct j = sp.base := by simp [moveAcct]
      rw [b]
      exact (hmv.copied k hk).trans (hm.ext_sync j hj k hk)
    · have b : (moveAcct L i sp.base).acct j = L.acct j := by simp [moveAcct, e]
      rw [b]
      exact (hown _ (.ext j hj) (hap (.ext j) .table hj trivial (by simp)) k hk).trans (hm.ext_sync j hj k hk)
  · intro sp' h
    rcases moveAcct_owns h with ⟨o, ho, -, rfl⟩ | rfl
    · exact hm.owned_canon _ (owns_of_valid ho)
    · rw [hspE]; exact hsp.canon
  · intro sp' h
    rcases moveAcct_owns h with ⟨o, ho, -, rfl⟩ | rfl
    · exact spanPerm_frame hpk hchk (hm.owned_read _ (owns_of_valid ho))
    · rw [hspE]; exact hrdP
  · intro sp' h
    rcases moveAcct_owns h with ⟨o, ho, -, rfl⟩ | rfl
    · exact hm.owned_sep _ (owns_of_valid ho)
    · rw [hspE]; exact hsp.sep
  · intro sp' h
    rcases moveAcct_owns h with ⟨o, ho, -, rfl⟩ | rfl
    · exact hm.owned_nonnull _ (owns_of_valid ho)
    · exact fun _ => hsp.nonnull
  · have hsame : ∀ o, o ≠ .ext i → span (moveAcct L i sp.base) m o = span L m o := by
      intro o ho
      cases o with
      | flat rid => rfl
      | table => rfl
      | ext j =>
        have : j ≠ i := fun e => ho (by rw [e])
        simp [span, moveAcct, this]
    have hself : span (moveAcct L i sp.base) m (.ext i) = sp := by
      refine Eq.trans ?_ hspE
      simp [span, moveAcct]
    intro o o' ho ho' hne
    by_cases e : o = .ext i
    · subst e
      rw [hself, hsame o' (Ne.symm hne)]
      exact hsp.owned _ (owns_of_valid ho')
    · by_cases e' : o' = .ext i
      · subst e'
        rw [hself, hsame o e]
        exact HostSpan.disjoint_symm (hsp.owned _ (owns_of_valid ho))
      · rw [hsame o e, hsame o' e']
        exact hap o o' ho ho' hne

theorem moved_pending {j : Nat} {base : Addr} (h : (moveAcct L i base).Pending j) : j ≠ i ∧ L.Pending j := by
  obtain ⟨k, hk, h1, h2⟩ := h
  have h1 : L.home k = .ext j := h1
  by_cases e : L.home k = .ext i
  · rw [moveAcct_mine e] at h2
    exact absurd ((writableFlags_low _).symm.trans h2) (by decide)
  · rw [moveAcct_other e] at h2
    exact ⟨fun x => e (by rw [h1, x]), k, hk, h1, h2⟩

/-- Accounts still pending after account `i` moved keep their spare memory. -/
theorem moved_servable {spare : Nat → HostSpan} (hi : i < m.extRegions.size) (hpen : L.Pending i)
    (h1 : ∀ i, i < m.extRegions.size → L.Pending i → SpareFor feat env L m s i (spare i))
    (h2 : ∀ i j, i < m.extRegions.size → j < m.extRegions.size → i ≠ j →
      L.Pending i → L.Pending j → (spare i).disjoint (spare j))
    {t : State} (hpk : t.cpu.pkru = s.cpu.pkru)
    (hchk : ∀ (feat : Features) (pkru : BitVec 32) (acc : Access) (a : Addr),
      t.proc.mm.mem.check feat pkru acc a = s.proc.mm.mem.check feat pkru acc a) :
    (moveAcct L i (spare i).base).Servable feat env m t := by
  refine ⟨spare, ?_, ?_⟩
  · intro j hj hf
    obtain ⟨e, hf⟩ := moved_pending hf
    obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := h1 j hj hf
    refine ⟨a1, a2, a3, spanPerm_frame hpk hchk a4, spanPerm_frame hpk hchk a5, a6, fun sp' ho => ?_⟩
    rcases moveAcct_owns ho with ⟨o, ho', -, rfl⟩ | rfl
    · exact a7 _ (owns_of_valid ho')
    · have hd := h2 j i hj hi e hf hpen
      have hl := (h1 i hi hpen).len
      unfold HostSpan.disjoint at hd ⊢
      dsimp only
      omega
  · intro j k hj hk hjk hf hg
    exact h2 j k hj hk hjk (moved_pending hf).2 (moved_pending hg).2

end Move

/-! ## 4. Returning success -/

/-- The state after a callback entered in `s` left memory `mem`, cleared the fault fields of the
    context and returned. -/
def doneState (env : HostEnv) (s : State) (mem : ZellicX86.Memory) : State :=
  (s.withMem (writeBytes mem (env.ctx.add 0xF8) (List.replicate 16 0))).modCpu
    fun c => { c with
      rip := rd64 s.proc.mm.mem s.cpu.gpr.rsp
      gpr := { c.gpr with rsp := c.gpr.rsp + 8 }
      rflags := { c.rflags with tf := false, ac := false, df := false } }

section Done

variable {feat : Features} {env : HostEnv} {s : State} {mem : ZellicX86.Memory}

theorem done_same (h : SameMap s.proc.mm.mem mem) :
    SameMap s.proc.mm.mem (doneState env s mem).proc.mm.mem := h.write _ _

theorem ctx_top (henv : EnvOk feat env s) : env.ctx.toNat + 0x918 ≤ 2 ^ 47 := by
  have h := henv.ctx_canon
  unfold HostSpan.canonicalLa48 la48UserLimit HostEnv.ctxSpan at h
  dsimp only at h
  omega

theorem done_readByte (henv : EnvOk feat env s) (h : SameMap s.proc.mm.mem mem) (a : Addr)
    (ha : ¬ (env.ctx.toNat + 0xF8 ≤ a.toNat ∧ a.toNat < env.ctx.toNat + 0x108)) :
    (doneState env s mem).proc.mm.mem.readByte a = mem.readByte a := by
  have hc := ctx_top henv
  have hn : (env.ctx.add 0xF8).toNat = env.ctx.toNat + 0xF8 := add_toNat (by omega)
  exact write_other h.noalias (by rw [List.length_replicate]; omega)
    (by rw [List.length_replicate]; omega)

theorem done_zero (henv : EnvOk feat env s) (h : SameMap s.proc.mm.mem mem) (k : Nat)
    (hk : k < 16) :
    (doneState env s mem).proc.mm.mem.readByte (env.ctx.add (0xF8 + k)) = 0 := by
  have hc := ctx_top henv
  have hn : (env.ctx.add 0xF8).toNat = env.ctx.toNat + 0xF8 := add_toNat (by omega)
  rw [← addr_add_add]
  refine (x86_readByte_writeBytes_hit mem (env.ctx.add 0xF8) (List.replicate 16 0) k
    (by rw [List.length_replicate]; exact hk) h.noalias (by rw [List.length_replicate]; omega)
    ?_).trans (List.getElem_replicate _)
  rw [h.map, addr_add_add]
  exact x86_mapped_of_check_none
    (henv.ctx_write (0xF8 + k) (by show 0xF8 + k < 0x918; omega)).2

theorem done_fields (henv : EnvOk feat env s) (h : SameMap s.proc.mm.mem mem) :
    env.faultVaddr (doneState env s mem).proc.mm.mem = 0 ∧
    env.faultLen (doneState env s mem).proc.mm.mem = 0 ∧
    env.faultKind (doneState env s mem).proc.mm.mem = 0 := by
  have hz : ∀ o n, o + n ≤ 16 →
      readBytes (doneState env s mem).proc.mm.mem (env.ctx.add (0xF8 + o)) n =
        List.replicate n 0 := by
    intro o n ho
    apply List.ext_getElem
    · simp [readBytes, byteAddrs]
    · intro k h1 h2
      rw [List.length_replicate] at h2
      simp only [readBytes, byteAddrs, List.getElem_map, List.getElem_range,
        List.getElem_replicate]
      rw [addr_add_add, Nat.add_assoc]
      exact done_zero henv h (o + k) (by omega)
  refine ⟨?_, ?_, ?_⟩
  · exact (congrArg (ofBytesLE 64) (hz 0 8 (by decide))).trans (by decide)
  · exact (congrArg (ofBytesLE 32) (hz 8 4 (by decide))).trans (by decide)
  · exact (congrArg (ofBytesLE 32) (hz 12 4 (by decide))).trans (by decide)

/-- The host changed nothing of the context, how far stores are open excepted, of the native stack or of the code image. -/
structure Quiet (env : HostEnv) (s : State) (mem : ZellicX86.Memory) : Prop where
  same  : SameMap s.proc.mm.mem mem
  ctx   : ∀ a : Addr, env.ctx.toNat ≤ a.toNat → a.toNat < env.ctx.toNat + 0x918 →
            ¬ (env.ctx.toNat + 0xD0 ≤ a.toNat ∧ a.toNat < env.ctx.toNat + 0xF8) →
            mem.readByte a = s.proc.mm.mem.readByte a
  stack : ∀ a : Addr, env.stack.base.toNat ≤ a.toNat →
            a.toNat < env.stack.base.toNat + env.stack.len →
            mem.readByte a = s.proc.mm.mem.readByte a
  code  : ∀ a : Addr, env.code.base.toNat ≤ a.toNat →
            a.toNat < env.code.base.toNat + env.code.len →
            mem.readByte a = s.proc.mm.mem.readByte a

theorem done_ctxByte (henv : EnvOk feat env s) (h : Quiet env s mem) (o : Nat)
    (ho : o < 0xD0 ∨ (0x108 ≤ o ∧ o < 0x118)) :
    (doneState env s mem).proc.mm.mem.readByte (env.ctx.add o) =
      s.proc.mm.mem.readByte (env.ctx.add o) := by
  have hc := ctx_top henv
  have hn : (env.ctx.add o).toNat = env.ctx.toNat + o := add_toNat (by omega)
  exact (done_readByte henv h.same _ (by omega)).trans (h.ctx _ (by omega) (by omega) (by omega))

theorem done_field64 (henv : EnvOk feat env s) (h : Quiet env s mem) (o : Nat)
    (ho : o + 8 ≤ 0xD0) :
    env.field64 (doneState env s mem).proc.mm.mem o = env.field64 s.proc.mm.mem o := by
  apply rd64_congr
  intro k hk
  rw [addr_add_add]
  exact done_ctxByte henv h _ (by omega)

theorem done_exitCode (henv : EnvOk feat env s) (h : Quiet env s mem) :
    env.exitCode (doneState env s mem).proc.mm.mem = env.exitCode s.proc.mm.mem := by
  apply rd32_congr
  intro k hk
  rw [addr_add_add]
  exact done_ctxByte henv h _ (by omega)

theorem done_envOk (henv : EnvOk feat env s) (h : SameMap s.proc.mm.mem mem) :
    EnvOk feat env (doneState env s mem) :=
  SameMap.envOk henv rfl (done_same h)

theorem done_sysv (henv : EnvOk feat env s) (habi : CallAbi env s) (h : Quiet env s mem) :
    SysVReturn feat env s (doneState env s mem) := by
  have hcc := henv.ctx_code
  have hcs := henv.ctx_stack
  unfold HostSpan.disjoint HostEnv.ctxSpan at hcc hcs
  dsimp only at hcc hcs
  refine
    { rip := rfl, rsp := rfl, rbx := rfl, rbp := rfl, r12 := rfl, r13 := rfl, r14 := rfl,
      r15 := rfl, tf := rfl, ac := rfl, df := rfl, pkru := rfl, shstk := rfl
      code := ?_
      frames := ?_
      env_ok := fun _ => done_envOk henv h.same
      tramp := fun ht => by
        have e : env.tramp (doneState env s mem).proc.mm.mem = env.tramp s.proc.mm.mem :=
          done_field64 henv h 0xB0 (by decide)
        exact ⟨by rw [e]; exact ht.ne, by rw [e]; exact ht.canon, by rw [e]; exact ht.out⟩ }
  · intro k hk
    have hn := span_add_toNat henv.code_canon (Nat.le_of_lt hk)
    exact ⟨(done_readByte henv h.same _ (by omega)).trans (h.code _ (by omega) (by omega)),
      fun feat' pkru acc => (done_same h.same).check feat' pkru acc _⟩
  · intro a h1 h2
    have := habi.ret_slot
    exact (done_readByte henv h.same a (by omega)).trans (h.stack a (by omega) h2)

/-- Clearing the fault fields and returning keeps the guest memory mapped. -/
theorem done_mapped {ver : Version} {L : HostLayout} {m : GuestMem} (henv : EnvOk feat env s)
    (h : SameMap s.proc.mm.mem mem) (hm : GuestMapped ver feat env L m (s.withMem mem)) :
    GuestMapped ver feat env L m (doneState env s mem) := by
  have henv' : EnvOk feat env (s.withMem mem) := SameMap.envOk henv rfl h
  refine hm.frame henv' rfl ?_ ?_
  · intro feat' pkru acc a
    exact ((done_same h).check feat' pkru acc a).trans (h.check feat' pkru acc a).symm
  · intro a ha
    exact done_readByte henv h a (mappedBytes_not_scratch hm henv' ha).2.1

end Done

/-! ## 5. Opening a flat region -/

/-- The length of the store view of `rid`, written to the context. -/
def openMem (env : HostEnv) (rid : MemRegionId) (n : Nat) (mem : ZellicX86.Memory) : ZellicX86.Memory :=
  writeBytes mem (env.ctx.add (flatWlenOff rid)) (toBytesLE (BitVec.ofNat 64 n) 8)

section Open

variable {ver : Version} {feat : Features} {env : HostEnv} {L : HostLayout} {m : GuestMem} {s : State} {rid : MemRegionId} {n : Nat}

theorem wlenOff_in (hr : rid ≠ .rodata) : 0xD0 ≤ flatWlenOff rid ∧ flatWlenOff rid + 8 ≤ 0xF8 := by
  cases rid <;> first | exact absurd rfl hr | decide

theorem openMem_other (henv : EnvOk feat env s) (hr : rid ≠ .rodata) {a : Addr}
    (h : ¬ (env.ctx.toNat + flatWlenOff rid ≤ a.toNat ∧ a.toNat < env.ctx.toNat + flatWlenOff rid + 8)) :
    (openMem env rid n s.proc.mm.mem).readByte a = s.proc.mm.mem.readByte a := by
  have ho := wlenOff_in hr
  have hc := ctx_top henv
  have hat : (env.ctx.add (flatWlenOff rid)).toNat = env.ctx.toNat + flatWlenOff rid := add_toNat (by omega)
  have hlen : (toBytesLE (BitVec.ofNat 64 n) 8).length = 8 := zellicX86_toBytesLE_length _ _
  exact write_other henv.noalias (by rw [hlen]; omega) (by rw [hlen, hat]; exact h)

theorem open_quiet (henv : EnvOk feat env s) (hr : rid ≠ .rodata) (n : Nat) : Quiet env s (openMem env rid n s.proc.mm.mem) := by
  have ho := wlenOff_in hr
  have hs := henv.ctx_stack
  have hc := henv.ctx_code
  unfold HostSpan.disjoint HostEnv.ctxSpan at hs hc
  dsimp only at hs hc
  exact ⟨(SameMap.refl henv.noalias).write _ _, fun a _ _ h => openMem_other henv hr (by omega), fun a _ _ => openMem_other henv hr (by omega),
    fun a _ _ => openMem_other henv hr (by omega)⟩

/-- What is open does not matter for the accounts. -/
theorem openAll_servable (h : L.Servable feat env m s) : (openAll L rid n).Servable feat env m s := by
  obtain ⟨spare, h1, h2⟩ := h
  refine ⟨spare, fun i hi hp => ?_, fun i j hi hj hne hp hq => h2 i j hi hj hne hp hq⟩
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := h1 i hi hp
  exact ⟨a1, a2, a3, a4, a5, a6, fun sp ho => a7 sp (openAll_owns ho)⟩

/-- **The guest memory is still mapped** after the host opened a region that may be written. -/
theorem open_mapped (hm : GuestMapped ver feat env L m s) (henv : EnvOk feat env s) (hr : rid ≠ .rodata) (hw : (getRegion m rid).writable = true)
    (hn : n = (getRegion m rid).data.size) :
    GuestMapped ver feat env (openAll L rid n) m (s.withMem (openMem env rid n s.proc.mm.mem)) := by
  have ho := wlenOff_in hr
  have hc := ctx_top henv
  have hq := open_quiet henv hr n
  have hchk := hq.same.check
  have hpk : (s.withMem (openMem env rid n s.proc.mm.mem)).cpu.pkru = s.cpu.pkru := rfl
  have fld : ∀ o, o + 8 ≤ flatWlenOff rid ∨ (flatWlenOff rid + 8 ≤ o ∧ o + 8 ≤ 0x918) →
      env.field64 (openMem env rid n s.proc.mm.mem) o = env.field64 s.proc.mm.mem o := by
    intro o h
    refine rd64_congr fun k hk => ?_
    rw [addr_add_add]
    have e : (env.ctx.add (o + k)).toNat = env.ctx.toNat + (o + k) := add_toNat (by omega)
    exact openMem_other henv hr (by rw [e]; omega)
  have new : env.field64 (openMem env rid n s.proc.mm.mem) (flatWlenOff rid) = BitVec.ofNat 64 n := by
    have hat : (env.ctx.add (flatWlenOff rid)).toNat = env.ctx.toNat + flatWlenOff rid := add_toNat (by omega)
    unfold HostEnv.field64 rd64 openMem
    rw [readBytes_writeBytes_self _ _ _ (zellicX86_toBytesLE_length _ _) henv.noalias (by rw [hat]; omega) (fun k hk => by
      rw [addr_add_add]
      exact x86_mapped_of_check_none (henv.ctx_write (flatWlenOff rid + k) (by show flatWlenOff rid + k < 0x918; omega)).2)]
    exact zellicX86_ofBytesLE_toBytesLE_64 _
  have hown : ∀ sp, L.Owns m sp → ∀ k, k < sp.len →
      (openMem env rid n s.proc.mm.mem).readByte (Addr.add sp.base k) = s.proc.mm.mem.readByte (Addr.add sp.base k) := by
    intro sp h k hk
    have e := span_add_toNat (hm.owned_canon sp h) (Nat.le_of_lt hk)
    have hd := (hm.owned_sep sp h).1
    unfold HostSpan.disjoint HostEnv.ctxSpan at hd
    dsimp only at hd
    exact openMem_other henv hr (by omega)
  have htab : ∀ i, i < L.count → ∀ j, j < 32 → (openMem env rid n s.proc.mm.mem).readByte (L.extPtr.add (32 * i + j)) =
      s.proc.mm.mem.readByte (L.extPtr.add (32 * i + j)) := fun i hi j hj => hown _ .table (32 * i + j) (by show 32 * i + j < 32 * L.count; omega)
  have hsp : ∀ o, span (openAll L rid n) m o = span L m o := fun o => by cases o <;> rfl
  exact
    { flat_vaddr := hm.flat_vaddr
      flat_size := hm.flat_size
      rodata_vaddr := by
        have h0 := hm.rodata_vaddr
        by_cases hv : ver.lowerRodataVaddr = true
        · rw [ite_eq_left hv] at h0 ⊢; exact h0
        · rw [ite_eq_right hv] at h0 ⊢; exact (fld 0xA8 (by omega)).trans h0
      rodata_ro := hm.rodata_ro
      rodata_nowrap := hm.rodata_nowrap
      rodata_low := hm.rodata_low
      rodata_size := hm.rodata_size
      leave := fun e => hm.leave ((fld 0xC0 (by omega)).symm.trans e)
      flat_ptr := fun r => (fld _ (by have : flatPtrOff r + 8 ≤ 0xD0 := by cases r <;> decide
                                      omega)).trans (hm.flat_ptr r)
      flat_len := fun r => (fld _ (by have : flatLenOff r + 8 ≤ 0xD0 := by cases r <;> decide
                                      omega)).trans (hm.flat_len r)
      flat_wptr := fun r hr' => (fld _ (by cases r <;> cases rid <;> first | exact absurd rfl hr' | exact absurd rfl hr | decide)).trans (hm.flat_wptr r hr')
      flat_wlen := fun r hr' => by
        show _ = BitVec.ofNat 64 (if r = rid then n else L.opened r)
        split
        · next e => subst e; exact new
        · next e =>
          refine (fld _ ?_).trans (hm.flat_wlen r hr')
          cases r <;> cases rid <;> first | exact absurd rfl hr' | exact absurd rfl hr | exact absurd rfl e | decide
      flat_sync := fun r k hk => (hown _ (.flat r) k hk).trans (hm.flat_sync r k hk)
      flat_write := fun r h => spanPerm_frame hpk hchk (hm.flat_write r h)
      ext_count := (fld 0x110 (by omega)).trans hm.ext_count
      ext_ptr := (fld 0x108 (by omega)).trans hm.ext_ptr
      ext_ptr_ne := hm.ext_ptr_ne
      ext_at := fun i hi => by
        obtain ⟨h1, h2, h3, h4⟩ := hm.ext_at i hi
        refine ⟨?_, ?_, ?_, ?_⟩
        · refine Eq.trans (rd64_congr fun k hk => ?_) h1
          rw [addr_add_add]; exact htab i hi k (by omega)
        · refine Eq.trans (rd64_congr fun k hk => ?_) h2
          rw [addr_add_add, addr_add_add]; exact htab i hi (8 + k) (by omega)
        · refine Eq.trans (rd64_congr fun k hk => ?_) h3
          rw [addr_add_add, addr_add_add]; exact htab i hi (16 + k) (by omega)
        · refine Eq.trans (rd32_congr fun k hk => ?_) h4
          rw [addr_add_add, addr_add_add]; exact htab i hi (24 + k) (by omega)
      ext_ok := openAll_table hm.ext_ok hr hw hn
      ext_write := fun k hk h => spanPerm_frame hpk hchk (hm.ext_write k hk h)
      ext_sync := fun i hi k hk => (hown _ (.ext i hi) k hk).trans (hm.ext_sync i hi k hk)
      ext_sorted := hm.ext_sorted
      ext_nowrap := hm.ext_nowrap
      ext_flat_disj := hm.ext_flat_disj
      owned_canon := fun sp h => hm.owned_canon sp (openAll_owns h)
      owned_read := fun sp h => spanPerm_frame hpk hchk (hm.owned_read sp (openAll_owns h))
      owned_sep := fun sp h => hm.owned_sep sp (openAll_owns h)
      owned_nonnull := fun sp h => hm.owned_nonnull sp (openAll_owns h)
      apart := fun o o' h1 h2 hne => by rw [hsp, hsp]; exact hm.apart o o' h1 h2 hne }

end Open

#trjitt_verify_axioms open_mapped

/-! ## 6. The served fault -/

section Serve

variable {ver : Version} {feat : Features} {env : HostEnv} {s : State}

theorem moved_quiet {L : HostLayout} {m : GuestMem} {i : Nat} {sp : HostSpan}
    (hm : GuestMapped ver feat env L m s)
    (hsp : SpareFor feat env L m s i sp) {mem' : ZellicX86.Memory}
    (hmv : Moved L i (m.extRegions[i]!).data.size sp.base s.proc.mm.mem mem') :
    Quiet env s mem' := by
  obtain ⟨t1, t2, t3⟩ := hm.owned_sep _ .table
  obtain ⟨u1, u2, u3⟩ := hsp.sep
  unfold HostSpan.disjoint at t1 t2 t3 u1 u2 u3
  unfold HostEnv.ctxSpan at t1 u1
  dsimp only at t1 t2 t3 u1 u2 u3
  have hlen := hsp.len
  exact ⟨hmv.same, fun a _ _ _ => hmv.other a (by omega) (fun _ _ _ => by omega),
    fun a _ _ => hmv.other a (by omega) (fun _ _ _ => by omega),
    fun a _ _ => hmv.other a (by omega) (fun _ _ _ => by omega)⟩

theorem spare_moved {L : HostLayout} {m : GuestMem} {i : Nat} {sp : HostSpan}
    (hm : GuestMapped ver feat env L m s) (henv : EnvOk feat env s)
    (hsp : SpareFor feat env L m s i sp) :
    Moved L i (m.extRegions[i]!).data.size sp.base s.proc.mm.mem
      (putAll s.proc.mm.mem (moveRuns L i (m.extRegions[i]!).data.size sp.base s.proc.mm.mem)) := by
  have hcT := hm.owned_canon _ .table
  have hcS := hsp.canon
  have hTS := hsp.owned _ .table
  unfold HostSpan.canonicalLa48 la48UserLimit at hcT hcS
  unfold HostSpan.disjoint at hTS
  dsimp only at hcT hTS
  have hlen := hsp.len
  exact moveRuns_moved henv.noalias (by omega) (by omega) (by omega)
    (fun k hk => x86_mapped_of_check_none (hsp.read k (by omega)).2)
    (fun k hk => x86_mapped_of_check_none (hm.owned_read _ .table k hk).2)

/-- An account with no entry left that asks first takes stores directly wherever it is shown. -/
theorem direct_of_not_pending {L : HostLayout} {m : GuestMem} (hm : GuestMapped ver feat env L m s) {i : Nat} (hwr : (m.extRegions[i]!).writable = true)
    (hp : ¬ L.Pending i) {k : Nat} (hk : k < L.count) (hh : L.home k = .ext i) : (L.ext k).flags &&& 3 = 1 := by
  have w := (hm.ext_ok.piece k hk).writable_iff
  rw [hh] at w
  rcases w.mp hwr with h | h
  · exact h
  · exact absurd ⟨k, hk, hh, h⟩ hp

/-- A fault the guest semantics accepts, in a layout with spare memory, has a successful return
    that is a correct result for every guest memory mapped at the same state. -/
theorem serve_fault_with {P : HostLayout → GuestMem → Prop} [TablePolicy P] {Q : HostLayout → Prop}
    (check : ∀ {L m}, Q L → TableOk L m → P L m)
    (move : ∀ {L}, Q L → ∀ i a, Q (moveAcct L i a))
    (opens : ∀ {L}, Q L → ∀ r n, Q (openAll L r n))
    {L : HostLayout} {m : GuestMem} {vaddr : UInt64} {width : Nat} {cu : BitVec 64}
    (he : FaultEntry ver feat env L m vaddr width cu s)
    (hs : L.Servable feat env m s) (hok : GuestStoreOk m vaddr width) :
    ∃ t, SysVReturn feat env s t ∧ env.exitCode t.proc.mm.mem = 0 ∧
      (∀ L' m' vaddr' width' cu', FaultEntry ver feat env L' m' vaddr' width' cu' s → Q L' →
        FaultResult ver feat env L' m' vaddr' width' cu' s t P) ∧
      t.proc.mm.mem.map = s.proc.mm.mem.map ∧ t.proc.sighand = s.proc.sighand ∧
      t.proc.signal = s.proc.signal ∧ t.thread.pending = s.thread.pending := by
  have henv := he.env_ok
  have hm := he.mapped
  have hargs : ∀ {L' m' vaddr' width' cu'}, FaultEntry ver feat env L' m' vaddr' width' cu' s →
      vaddr' = vaddr ∧ width' = width ∧ cu' = cu := by
    intro L' m' vaddr' width' cu' he'
    refine ⟨UInt64.toBitVec_inj.mp (he'.fvaddr.symm.trans he.fvaddr), ?_, he'.cu.symm.trans he.cu⟩
    have e := congrArg BitVec.toNat (he'.flen.symm.trans he.flen)
    simp only [BitVec.toNat_ofNat] at e
    rw [Nat.mod_eq_of_lt (by have := he'.width_le; omega), Nat.mod_eq_of_lt (by have := he.width_le; omega)] at e
    exact e
  rcases hok with ⟨rid, hr, hw, h1, h2⟩ | ⟨i, hi, hwr, hlo, hhi⟩
  · -- a store behind the open part of a flat region: open all of it
    have hq := open_quiet henv hr (getRegion m rid).data.size
    refine ⟨doneState env s _, done_sysv henv he.abi hq, (done_exitCode henv hq).trans he.exit0, ?_, (done_same hq.same).map, rfl, rfl, rfl⟩
    intro L' m' vaddr' width' cu' he' hq'
    obtain ⟨rfl, rfl, rfl⟩ := hargs he'
    have ha := agree_of_mapped hm he'.mapped
    have hz : (getRegion m rid).data.size ≠ 0 := by have := he.width_pos; omega
    refine ⟨(done_field64 henv hq 0x58 (by decide)).trans he'.cu, fun i hi => done_field64 henv hq (8 * i) (by omega),
      openAll L' rid (getRegion m rid).data.size, rfl,
      let u := done_mapped henv hq.same (open_mapped he'.mapped henv hr ((ha.rw rid hr hz).trans hw) (ha.flat rid).symm)
      { u with ext_ok := check (opens hq' _ _) u.ext_ok, policy_ok := inferInstance },
      fun h => (openAll_servable h).frame rfl (done_same hq.same).check (fun _ => rfl) rfl,
      fun _ => ⟨.inl ⟨rid, hr, ?_, ?_⟩, done_fields henv hq.same⟩,
      fun h => absurd ((done_exitCode henv hq).trans he.exit0) h⟩
    · rw [← hm.flat_vaddr rid hr]; exact h1
    · rw [← hm.flat_vaddr rid hr]; show _ ≤ (if rid = rid then _ else _); rw [ite_eq_left rfl]; exact h2
  obtain ⟨spare, hs1, hs2⟩ := hs
  obtain ⟨c, hc, hh, hb⟩ := X64StoreFaultGuest.candidate_holds hm he.width_pos he.width_le hi ⟨hlo, hhi⟩
  by_cases hpen : L.Pending i
  · have hsp := hs1 i hi hpen
    have hmv := spare_moved hm henv hsp
    have hq := moved_quiet hm hsp hmv
    refine ⟨doneState env s _, done_sysv henv he.abi hq,
      (done_exitCode henv hq).trans he.exit0, ?_, (done_same hq.same).map, rfl, rfl, rfl⟩
    intro L' m' vaddr' width' cu' he' hq'
    obtain ⟨rfl, rfl, rfl⟩ := hargs he'
    have ha := agree_of_mapped hm he'.mapped
    have hi' : i < m'.extRegions.size := by rw [ha.size]; exact hi
    obtain ⟨-, e2, e3, e4⟩ := ha.acct i hi
    have hsp' : ∀ j, j < m'.extRegions.size → L'.Pending j → SpareFor feat env L' m' s j (spare j) := by
      intro j hj hf
      have hj' : j < m.extRegions.size := by rw [← ha.size]; exact hj
      obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := hs1 j hj' (ha.pending hf)
      exact ⟨by rw [(ha.acct j hj').2.1]; exact a1, a2, a3, a4, a5, a6, fun _ ho => a7 _ (ha.owns ho)⟩
    have hpen' : L'.Pending i := by
      obtain ⟨k, hk, h1, h2⟩ := hpen
      exact ⟨k, by rw [ha.count]; exact hk, (ha.home k hk).trans h1, by rw [ha.ext k hk]; exact h2⟩
    have hmv' : Moved L' i (m'.extRegions[i]!).data.size (spare i).base s.proc.mm.mem
        (putAll s.proc.mm.mem (moveRuns L i (m.extRegions[i]!).data.size (spare i).base s.proc.mm.mem)) := by
      rw [e2]
      refine ⟨hmv.same, fun a h1 h2 => hmv.other a h1 fun k hk h3 => ?_, fun j hj => by rw [e4]; exact hmv.copied j hj, fun k hk h3 => ?_, fun k hk h3 => ?_⟩
      · have := h2 k (by rw [ha.count]; exact hk) ((ha.home k hk).trans h3)
        rwa [ha.extPtr] at this
      · have hk' : k < L.count := by rw [← ha.count]; exact hk
        rw [ha.extPtr, ha.ext k hk', e4]; exact hmv.ptr k hk' ((ha.home k hk').symm.trans h3)
      · have hk' : k < L.count := by rw [← ha.count]; exact hk
        rw [ha.extPtr, ha.ext k hk']; exact hmv.flags k hk' ((ha.home k hk').symm.trans h3)
    have hc' := hc.of_eq ha.count ha.ext
    have sh := moveAcct_shape L' i (spare i).base
    refine ⟨(done_field64 henv hq 0x58 (by decide)).trans he'.cu,
      fun i hi => done_field64 henv hq (8 * i) (by omega),
      moveAcct L' i (spare i).base, rfl, ?_, fun _ => ?_,
      fun _ => ⟨.inr ⟨c, ⟨hc'.lt, by rw [(sh c).1]; exact hc'.le, fun x h1 h2 => by rw [(sh x).1]; exact hc'.last x h1 h2⟩, ?_, ?_⟩, done_fields henv hq.same⟩,
      fun _ => rfl⟩
    · have u := done_mapped henv hq.same
        (moved_mapped he'.mapped henv hi' (e3.trans hwr) (hsp' i hi' hpen') hmv')
      exact { u with ext_ok := check (move hq' _ _) u.ext_ok, policy_ok := inferInstance }
    · refine moved_servable hi' hpen' hsp' ?_ rfl (done_same hq.same).check
      intro j k hj hk hjk hf hg
      exact hs2 j k (by rw [← ha.size]; exact hj) (by rw [← ha.size]; exact hk) hjk (ha.pending hf) (ha.pending hg)
    · rw [moveAcct_mine ((ha.home c hc.lt).trans hh)]
      exact writableFlags_low _
    · rw [(sh c).1, (sh c).2, ha.ext c hc.lt]; exact hb
  · have hq : Quiet env s s.proc.mm.mem :=
      ⟨.refl henv.noalias, fun _ _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩
    refine ⟨doneState env s s.proc.mm.mem, done_sysv henv he.abi hq,
      (done_exitCode henv hq).trans he.exit0, ?_, (done_same hq.same).map, rfl, rfl, rfl⟩
    intro L' m' vaddr' width' cu' he' hq'
    obtain ⟨rfl, rfl, rfl⟩ := hargs he'
    have ha := agree_of_mapped hm he'.mapped
    refine ⟨(done_field64 henv hq 0x58 (by decide)).trans he'.cu,
      fun i hi => done_field64 henv hq (8 * i) (by omega), L', rfl,
      let u := done_mapped henv hq.same he'.mapped
      { u with ext_ok := check hq' u.ext_ok, policy_ok := inferInstance },
      fun h => h.frame rfl (done_same hq.same).check (fun _ => rfl) rfl,
      fun _ => ⟨.inr ⟨c, hc.of_eq ha.count ha.ext, ?_⟩, done_fields henv hq.same⟩, fun _ => rfl⟩
    rw [ha.ext c hc.lt]
    exact ⟨direct_of_not_pending hm hwr hpen hc.lt hh, hb⟩

theorem serve_fault {L : HostLayout} {m : GuestMem} {vaddr : UInt64} {width : Nat} {cu : BitVec 64}
    (he : FaultEntry ver feat env L m vaddr width cu s)
    (hs : L.Servable feat env m s) (hok : GuestStoreOk m vaddr width) :
    ∃ t, SysVReturn feat env s t ∧ env.exitCode t.proc.mm.mem = 0 ∧
      ∀ L' m' vaddr' width' cu', FaultEntry ver feat env L' m' vaddr' width' cu' s →
        FaultResult ver feat env L' m' vaddr' width' cu' s t := by
  obtain ⟨t, ret, ok, res, -⟩ := serve_fault_with (P := TableOk) (Q := fun _ => True)
    (fun _ h => h) (fun _ _ _ => trivial) (fun _ _ _ => trivial) he hs hok
  exact ⟨t, ret, ok, fun _ _ _ _ _ e => res _ _ _ _ _ e trivial⟩

#trjitt_verify_axioms serve_fault_with
#trjitt_verify_axioms serve_fault

end Serve

/-! ## 7. The host -/

/-- A state with a store fault the guest semantics accepts and spare memory to serve it. -/
def CanServe (ver : Version) (feat : Features) (env : HostEnv) (s : State) : Prop :=
  ∃ L m vaddr width cu, FaultEntry ver feat env L m vaddr width cu s ∧
    L.Servable feat env m s ∧ GuestStoreOk m vaddr width

/-- A host for the default syscall handler that serves every store fault it has the memory for.
    It refuses the other faults and aborts every syscall, and returns from every call. -/
def servingHost (ver : Version) (prof : Profile) (env : HostEnv) :
    HostCallContract ver prof env defaultSyscallHandler where
  call := fun s g t g' => specCall ver prof env defaultSyscallHandler s g t g' ∧
    (CanServe ver prof.feat env s → env.exitCode t.proc.mm.mem = 0)
  canServe := CanServe ver prof.feat env
  sysv := fun h => h.1.1
  fault_sound := fun h he => h.1.2.1 _ _ _ _ _ he
  load_sound := fun h he => h.1.2.2.1 _ _ _ _ _ he
  load_live := fun _ he ok => (he.missed (he.mapped.ext_ok.loadHit ok)).elim
  fault_live := fun h _ _ hc => h.2 hc
  sys_sound := fun h he => h.1.2.2.2 _ _ _ he rfl
  returns := by
    intro s g h
    by_cases hc : CanServe ver prof.feat env s
    · obtain ⟨L, m, vaddr, width, cu, he, hs, hok⟩ := hc
      obtain ⟨t, h1, h2, h3⟩ := serve_fault he hs hok
      refine ⟨t, g, ⟨h1, fun L' m' vaddr' width' cu' he' => ⟨h3 L' m' vaddr' width' cu' he', rfl⟩,
        fun _ _ _ _ _ he' => absurd (he'.kind.symm.trans he.kind) (by decide),
        fun L' vm hash he' _ => ?_⟩, fun _ => h2⟩
      exact absurd (he'.kind.symm.trans he.kind) (by decide)
    · obtain ⟨t, g', ht⟩ := (refusingHost ver prof env).returns h
      exact ⟨t, g', ht, fun h => absurd h hc⟩

theorem servingHost_serves (ver : Version) (prof : Profile) (env : HostEnv) :
    ServesFaults (servingHost ver prof env) :=
  fun he hs hok => ⟨_, _, _, _, _, he, hs, hok⟩

#trjitt_verify_axioms servingHost
#trjitt_verify_axioms servingHost_serves

/-! ## 8. A concrete fault to serve

One guest account of eight bytes at `0x500000000`, pending copy-on-write. Host page `0x400` holds
the one-entry table, the entry's bytes at `+0x40` and spare memory at `+0x80`. -/

/-- The context of the callback for an eight-byte store at `0x500000000`. -/
def faultCtx : ByteArray :=
  ⟨(List.replicate 0xB0 (0 : UInt8) ++ [0, 0, 0x50, 0, 0, 0, 0, 0] ++ List.replicate 0x40 0 ++
    [0, 0, 0, 0, 5, 0, 0, 0] ++ [8, 0, 0, 0] ++ [2, 0, 0, 0] ++
    [0, 0, 0x40, 0, 0, 0, 0, 0] ++ [1, 0, 0, 0, 0, 0, 0, 0]).toArray⟩

/-- The table entry `{0x500000000, 8, 0x400040, COW}` and the bytes `1 .. 8` it points to. -/
def faultPage : ByteArray :=
  ⟨([0, 0, 0, 0, 5, 0, 0, 0] ++ [8, 0, 0, 0, 0, 0, 0, 0] ++ [0x40, 0, 0x40, 0, 0, 0, 0, 0] ++
    [2, 0, 0, 0, 0, 0, 0, 0] ++ List.replicate 0x20 (0 : UInt8) ++
    [1, 2, 3, 4, 5, 6, 7, 8]).toArray⟩

def faultEnv : HostEnv := ⟨0x200000, ⟨0x100000, 16⟩, ⟨0x300F00, 0x100⟩, false⟩

def faultGuest : GuestMem :=
  { canonicalEmptyGuestMem .v3 with
    extRegions := #[⟨0x500000000, ⟨#[1, 2, 3, 4, 5, 6, 7, 8]⟩, true⟩] }

def faultLayout : HostLayout :=
  ⟨fun _ => 0, fun _ => 0, fun _ => 0x400040, 0x400000, 1, fun _ => ⟨0x500000000, 8, 0x400040, 2⟩, fun _ => .ext 0⟩

def faultState : State :=
  let s := X64Machine.loadImage ByteArray.empty faultCtx faultPage
  { s with cpu := { s.cpu with
      gpr := { s.cpu.gpr with rsp := 0x300FF8, rdi := 0x200000 }
      rflags := { s.cpu.rflags with df := false } } }

theorem fault_owns {P : HostSpan → Prop} (h0 : P ⟨0, 0⟩) (h1 : P ⟨0x400000, 32⟩)
    (h2 : P ⟨0x400040, 8⟩) : ∀ sp, faultLayout.Owns faultGuest sp → P sp := by
  intro sp h
  cases h with
  | flat rid => cases rid <;> exact h0
  | table => exact h1
  | ext i hi => obtain rfl : i = 0 := Nat.lt_one_iff.mp hi; exact h2

theorem fault_ext {P : Nat → Prop} (h0 : P 0) : ∀ i, i < faultGuest.extRegions.size → P i := by
  intro i hi
  have : i = 0 := Nat.lt_one_iff.mp hi
  subst this; exact h0

set_option maxRecDepth 20000 in
theorem fault_envOk : EnvOk X64Machine.zellicBaseProfile.feat faultEnv faultState := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, X64Rel.loadImage_noAlias _ _ _⟩
  all_goals first
    | (unfold HostSpan.canonicalLa48; decide +kernel)
    | (unfold HostSpan.disjoint; decide +kernel)
    | (unfold X86SpanPerm; decide +kernel)

set_option maxRecDepth 20000 in
theorem fault_mapped : GuestMapped .v3 X64Machine.zellicBaseProfile.feat faultEnv faultLayout
    faultGuest faultState := by
  refine
    { flat_vaddr := fun rid hr => by cases rid <;> first | rfl | exact absurd rfl hr
      flat_size := fun rid _ => by cases rid <;> decide +kernel
      rodata_vaddr := by decide +kernel
      rodata_ro := rfl
      rodata_nowrap := by decide +kernel
      rodata_low := by decide +kernel
      rodata_size := by decide +kernel
      leave := by decide +kernel
      flat_ptr := fun rid => by cases rid <;> decide +kernel
      flat_len := fun rid => by cases rid <;> decide +kernel
      flat_wptr := fun rid _ => by cases rid <;> decide +kernel
      flat_wlen := fun rid _ => by cases rid <;> decide +kernel
      flat_sync := fun rid i hi => by cases rid <;> exact absurd hi (Nat.not_lt_zero i)
      flat_write := fun rid _ i hi => by cases rid <;> exact absurd hi (Nat.not_lt_zero i)
      ext_count := by decide +kernel
      ext_ptr := by decide +kernel
      ext_ptr_ne := fun _ => by decide +kernel
      ext_at := fun k hk => by
        obtain rfl : k = 0 := Nat.lt_one_iff.mp hk
        unfold ExtEntry.At; decide +kernel
      ext_ok := ?_
      ext_write := fun k _ h => absurd h (by show ¬ ((2 : BitVec 32) &&& 3 = 1); decide)
      ext_sync := fault_ext (by unfold X86RegionBytesSynced; decide +kernel)
      ext_sorted := fun i j hij hj => absurd (Nat.lt_one_iff.mp hj) (by omega)
      ext_nowrap := fault_ext (by decide +kernel)
      ext_flat_disj := fault_ext fun rid => by
        unfold guestDisjoint; cases rid <;> decide +kernel
      owned_canon := fault_owns ?_ ?_ ?_
      owned_read := fault_owns ?_ ?_ ?_
      owned_sep := fault_owns ?_ ?_ ?_
      owned_nonnull := fault_owns ?_ ?_ ?_
      apart := ?_ }
  · have one : ∀ {k}, k < faultLayout.count → k = 0 := fun h => Nat.lt_one_iff.mp h
    have hv : (faultGuest.extRegions[0]!).vaddr.toNat = 0x500000000 := by decide +kernel
    have hz : (faultGuest.extRegions[0]!).data.size = 8 := by decide +kernel
    refine ⟨fun k hk => ⟨show 0 < faultGuest.extRegions.size by decide, by simp [faultLayout], by simp [faultLayout]⟩, fun k hk => ?_, fun j k _ _ => Nat.le_refl _,
      fault_ext fun a n h1 h2 h3 h4 => ?_, fault_ext ⟨0, by decide, rfl⟩, fun j k i i' h1 h2 _ _ => absurd (one h2) (by omega), fun k hk => .inl (by show 0 < (8 : BitVec 64).toNat; decide),
      fun _ => Nat.zero_le _, fun rid _ _ h => absurd h (by cases rid <;> decide +kernel)⟩
    · show Piece (faultGuest.extRegions[0]!) 0x400040 ⟨0x500000000, 8, 0x400040, 2⟩
      exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
    · rw [hv] at h3 h4; rw [hz] at h4
      exact ⟨0, ⟨by decide, h3, fun j h5 h6 => absurd (one h6) (by omega)⟩, rfl, h4⟩
  any_goals (unfold HostSpan.canonicalLa48; decide +kernel)
  any_goals (unfold X86SpanPerm; decide +kernel)
  any_goals (unfold HostSpan.disjoint; decide +kernel)
  any_goals decide +kernel
  · intro o o' ho ho' hne
    have h0 : ∀ o : Owner, o.Valid faultGuest →
        (∃ rid, o = .flat rid) ∨ o = .table ∨ o = .ext 0 := by
      intro o ho
      cases o with
      | flat rid => exact Or.inl ⟨rid, rfl⟩
      | table => exact Or.inr (Or.inl rfl)
      | ext i => exact Or.inr (Or.inr (by rw [Nat.lt_one_iff.mp ho]))
    unfold HostSpan.disjoint
    rcases h0 o ho with ⟨rid, rfl⟩ | rfl | rfl <;> rcases h0 o' ho' with ⟨rid', rfl⟩ | rfl | rfl
    all_goals first
      | exact absurd rfl hne
      | (cases rid <;> cases rid' <;> decide +kernel)
      | (cases rid <;> decide +kernel)
      | (cases rid' <;> decide +kernel)
      | decide +kernel

set_option maxRecDepth 20000 in
theorem fault_servable :
    faultLayout.Servable X64Machine.zellicBaseProfile.feat faultEnv faultGuest faultState := by
  refine ⟨fun _ => ⟨0x400080, 8⟩, fault_ext fun _ => ?_, ?_⟩
  · refine ⟨by decide +kernel, ?_, by decide +kernel, ?_, ?_, ?_, fault_owns ?_ ?_ ?_⟩
    all_goals first
      | (unfold HostSpan.canonicalLa48; decide +kernel)
      | (unfold HostSpan.disjoint; decide +kernel)
      | (unfold X86SpanPerm; decide +kernel)
  · intro i j hi hj hij
    have : i = 0 := Nat.lt_one_iff.mp hi
    have : j = 0 := Nat.lt_one_iff.mp hj
    omega

set_option maxRecDepth 20000 in
theorem fault_entry : FaultEntry .v3 X64Machine.zellicBaseProfile.feat faultEnv faultLayout
    faultGuest 0x500000000 8 0 faultState :=
  { abi := ⟨rfl, by decide +kernel, by decide +kernel, rfl⟩
    env_ok := fault_envOk
    kind := by decide +kernel
    fvaddr := by decide +kernel
    flen := by decide +kernel
    width_pos := by decide
    width_le := by decide
    exit0 := by decide +kernel
    cu := by decide +kernel
    mapped := fault_mapped }

/-- A pending entry for the only external account covers a writable
    eight-byte guest store. The host has space to serve the fault. -/
theorem fault_state_external : ∃ (env : HostEnv) (L : HostLayout) (m : GuestMem) (s : State),
    FaultEntry .v3 X64Machine.zellicBaseProfile.feat env L m 0x500000000 8 0 s ∧
    L.Servable X64Machine.zellicBaseProfile.feat env m s ∧
    GuestExtStoreOk m 0x500000000 8 ∧ m.extRegions.size = 1 ∧ L.count = 1 ∧ L.Pending 0 :=
  ⟨faultEnv, faultLayout, faultGuest, faultState, fault_entry, fault_servable,
    ⟨0, by decide, rfl, by decide +kernel, by decide +kernel⟩, rfl, rfl, ⟨0, by decide, rfl, by decide⟩⟩

/-- The general store witness keeps the guest account count. See
    `fault_state_external` for the table count, address, width and external store. -/
theorem fault_state_exists : ∃ (env : HostEnv) (L : HostLayout) (m : GuestMem) (vaddr : UInt64)
    (width : Nat) (cu : BitVec 64) (s : State),
    FaultEntry .v3 X64Machine.zellicBaseProfile.feat env L m vaddr width cu s ∧
    L.Servable X64Machine.zellicBaseProfile.feat env m s ∧ GuestStoreOk m vaddr width ∧
    m.extRegions.size = 1 ∧ L.Pending 0 := by
  obtain ⟨env, L, m, s, entry, room, ext, size, -, pending⟩ := fault_state_external
  exact ⟨env, L, m, 0x500000000, 8, 0, s, entry, room, .inr ext, size, pending⟩

#trjitt_verify_axioms fault_state_external
#trjitt_verify_axioms fault_state_exists

#trjitt_verify_axioms flat_size_le
#trjitt_verify_axioms agree_of_mapped
#trjitt_verify_axioms Agree.owns
#trjitt_verify_axioms add_toNat
#trjitt_verify_axioms write_other
#trjitt_verify_axioms SameMap.refl
#trjitt_verify_axioms SameMap.write
#trjitt_verify_axioms SameMap.envOk
#trjitt_verify_axioms writableFlags_and
#trjitt_verify_axioms writableFlags_low
#trjitt_verify_axioms moved_table
#trjitt_verify_axioms moveRuns_moved
#trjitt_verify_axioms moveAcct_mine
#trjitt_verify_axioms moveAcct_other
#trjitt_verify_axioms moveAcct_owns
#trjitt_verify_axioms moved_mapped
#trjitt_verify_axioms moved_servable
#trjitt_verify_axioms done_same
#trjitt_verify_axioms ctx_top
#trjitt_verify_axioms done_readByte
#trjitt_verify_axioms done_zero
#trjitt_verify_axioms done_fields
#trjitt_verify_axioms done_ctxByte
#trjitt_verify_axioms done_field64
#trjitt_verify_axioms done_exitCode
#trjitt_verify_axioms done_envOk
#trjitt_verify_axioms done_sysv
#trjitt_verify_axioms done_mapped
#trjitt_verify_axioms moved_quiet
#trjitt_verify_axioms spare_moved
#trjitt_verify_axioms fault_owns
#trjitt_verify_axioms fault_ext
#trjitt_verify_axioms fault_envOk
#trjitt_verify_axioms fault_mapped
#trjitt_verify_axioms fault_servable
#trjitt_verify_axioms fault_entry

end Trjitt.Backend.X64ServingHost
