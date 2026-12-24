import Trjitt.Backend.X64TranslateSpec
import Trjitt.Backend.X64Rel

/-!
# A host that serves store faults

On a `FAULT_STORE_AV` callback for a store the guest semantics accepts, this host copies the
pending copy-on-write entry into its spare memory, points the table entry at the copy, marks it
writable, clears the fault fields of the context and returns with `exit_code = 0`.
-/

namespace Trjitt.Backend.X64ServingHost

open ZellicX86
open Trjitt.Sbpf Trjitt.Tactics.ZellicX86Sim Trjitt.Emit.MemAndCallSim
open Trjitt.Backend Trjitt.Backend.X64HostOracle Trjitt.Backend.X64StoreFault

/-! ## 1. Two layouts mapped at one state agree -/

/-- Two layouts with the same host spans and the same table. -/
structure Agree (L : HostLayout) (m : GuestMem) (L' : HostLayout) (m' : GuestMem) : Prop where
  flatPtr : L'.flatPtr = L.flatPtr
  extPtr  : L'.extPtr = L.extPtr
  size    : m'.extRegions.size = m.extRegions.size
  ext     : ∀ i, i < m.extRegions.size → L'.ext i = L.ext i
  flat    : ∀ rid, (getRegion m' rid).data.size = (getRegion m rid).data.size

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
  have hn : m'.extRegions.size = m.extRegions.size := by
    have e := congrArg BitVec.toNat (h'.ext_count.symm.trans h.ext_count)
    have b := h.owned_canon _ .table
    have b' := h'.owned_canon _ .table
    unfold HostSpan.canonicalLa48 la48UserLimit at b b'
    dsimp only at b b'
    simp only [BitVec.toNat_ofNat] at e
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at e
    exact e
  refine ⟨funext fun rid => (h'.flat_ptr rid).symm.trans (h.flat_ptr rid), hp, hn, ?_, ?_⟩
  · intro i hi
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
  · intro rid
    have e := congrArg BitVec.toNat ((h'.flat_len rid).symm.trans (h.flat_len rid))
    have b := flat_size_le h rid
    have b' := flat_size_le h' rid
    simp only [BitVec.toNat_ofNat] at e
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at e
    exact e

theorem Agree.owns {L L' : HostLayout} {m m' : GuestMem} (h : Agree L m L' m') {sp : HostSpan}
    (ho : L'.Owns m' sp) : L.Owns m sp := by
  cases ho with
  | flat rid => rw [h.flatPtr, h.flat rid]; exact .flat rid
  | table => rw [h.extPtr, h.size]; exact .table
  | ext i hi =>
    have hi' : i < m.extRegions.size := by rw [← h.size]; exact hi
    rw [h.ext i hi']; exact .ext i hi'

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

/-! ## 3. Moving one entry into spare memory -/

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

/-- The bytes of the entry `e`. -/
def entryBytes (mem : ZellicX86.Memory) (e : ExtEntry) : List Byte :=
  (List.range e.len.toNat).map fun k => mem.readByte (e.hostPtr.add k)

/-- Copy the entry `e` at `at_` to `base`, and make the table entry a writable one over the copy. -/
def privMem (mem : ZellicX86.Memory) (at_ : Addr) (e : ExtEntry) (base : Addr) :
    ZellicX86.Memory :=
  writeBytes (writeBytes (writeBytes mem base (entryBytes mem e))
    (at_.add 16) (toBytesLE base 8)) (at_.add 24) (toBytesLE (writableFlags e.flags) 4)

/-- What `privMem` leaves in memory. -/
structure Moved (mem mem' : ZellicX86.Memory) (at_ : Addr) (e : ExtEntry) (base : Addr) :
    Prop where
  same   : SameMap mem mem'
  other  : ∀ a : Addr, ¬ (base.toNat ≤ a.toNat ∧ a.toNat < base.toNat + e.len.toNat) →
             ¬ (at_.toNat + 16 ≤ a.toNat ∧ a.toNat < at_.toNat + 28) →
             mem'.readByte a = mem.readByte a
  copied : ∀ k, k < e.len.toNat → mem'.readByte (base.add k) = mem.readByte (e.hostPtr.add k)
  ptr    : rd64 mem' (at_.add 16) = base
  flags  : rd32 mem' (at_.add 24) = writableFlags e.flags

theorem privMem_moved {mem : ZellicX86.Memory} (hna : X86PrivNoAlias mem) {at_ : Addr}
    {e : ExtEntry} {base : Addr} (hat : at_.toNat + 32 ≤ 2 ^ 47)
    (hbase : base.toNat + e.len.toNat ≤ 2 ^ 47)
    (hsep : base.toNat + e.len.toNat ≤ at_.toNat ∨ at_.toNat + 32 ≤ base.toNat)
    (hmb : ∀ k, k < e.len.toNat → (mem.map (pageOf (base.add k))).isSome = true)
    (hmt : ∀ k, k < 32 → (mem.map (pageOf (at_.add k))).isSome = true) :
    Moved mem (privMem mem at_ e base) at_ e base := by
  have hl : (entryBytes mem e).length = e.len.toNat := by simp [entryBytes]
  have l8 : (toBytesLE base 8).length = 8 := zellicX86_toBytesLE_length _ _
  have l4 : (toBytesLE (writableFlags e.flags) 4).length = 4 := zellicX86_toBytesLE_length _ _
  have n16 : (at_.add 16).toNat = at_.toNat + 16 := add_toNat (by omega)
  have n24 : (at_.add 24).toNat = at_.toNat + 24 := add_toNat (by omega)
  have s1 := (SameMap.refl hna).write base (entryBytes mem e)
  have s2 := s1.write (at_.add 16) (toBytesLE base 8)
  have s3 := s2.write (at_.add 24) (toBytesLE (writableFlags e.flags) 4)
  have o1 := fun b => write_other hna (a := base) (b := b) (bs := entryBytes mem e) (by omega)
  have o2 := fun b => write_other s1.noalias (a := at_.add 16) (b := b) (bs := toBytesLE base 8)
    (by omega)
  have o3 := fun b => write_other s2.noalias (a := at_.add 24) (b := b)
    (bs := toBytesLE (writableFlags e.flags) 4) (by omega)
  refine ⟨s3, ?_, ?_, ?_, ?_⟩
  · intro a h1 h2
    exact (o3 a (by omega)).trans ((o2 a (by omega)).trans (o1 a (by omega)))
  · intro k hk
    have nk : (base.add k).toNat = base.toNat + k := add_toNat (by omega)
    refine (o3 _ (by omega)).trans ((o2 _ (by omega)).trans ?_)
    rw [x86_readByte_writeBytes_hit mem base (entryBytes mem e) k (by omega) hna (by omega)
      (hmb k hk)]
    simp [entryBytes]
  · have e1 : rd64 (privMem mem at_ e base) (at_.add 16) =
        rd64 (writeBytes (writeBytes mem base (entryBytes mem e)) (at_.add 16) (toBytesLE base 8))
          (at_.add 16) := by
      apply rd64_congr
      intro k hk
      have nk : ((at_.add 16).add k).toNat = (at_.add 16).toNat + k := add_toNat (by omega)
      exact o3 _ (by omega)
    rw [e1]
    unfold rd64
    rw [readBytes_writeBytes_self _ _ _ l8 s1.noalias (by omega) (fun k hk => by
      rw [s1.map, addr_add_add]; exact hmt _ (by omega))]
    exact zellicX86_ofBytesLE_toBytesLE_64 _
  · unfold rd32 privMem
    rw [readBytes_writeBytes_self _ _ _ l4 s2.noalias (by omega) (fun k hk => by
      rw [s2.map, addr_add_add]; exact hmt _ (by omega))]
    exact ofBytesLE_toBytesLE_32 _

/-- `L` with entry `i` moved to `base` and made writable. -/
def moveEntry (L : HostLayout) (i : Nat) (base : Addr) : HostLayout :=
  { L with ext := fun j =>
      if j = i then ⟨(L.ext i).vmAddr, (L.ext i).len, base, writableFlags (L.ext i).flags⟩
      else L.ext j }

theorem moveEntry_self (L : HostLayout) (i : Nat) (base : Addr) :
    (moveEntry L i base).ext i =
      ⟨(L.ext i).vmAddr, (L.ext i).len, base, writableFlags (L.ext i).flags⟩ := by
  simp [moveEntry]

theorem moveEntry_ne (L : HostLayout) {i j : Nat} (base : Addr) (h : j ≠ i) :
    (moveEntry L i base).ext j = L.ext j := by simp [moveEntry, h]

theorem moveEntry_owns {L : HostLayout} {m : GuestMem} {i : Nat} {base : Addr} {sp : HostSpan}
    (h : (moveEntry L i base).Owns m sp) :
    L.Owns m sp ∨ sp = ⟨base, (L.ext i).len.toNat⟩ := by
  cases h with
  | flat rid => exact Or.inl (.flat rid)
  | table => exact Or.inl .table
  | ext j hj =>
    by_cases e : j = i
    · subst e; rw [moveEntry_self]; exact Or.inr rfl
    · rw [moveEntry_ne L base e]; exact Or.inl (.ext j hj)

section Move

variable {ver : Version} {feat : Features} {env : HostEnv} {L : HostLayout} {m : GuestMem}
  {s : State} {i : Nat} {sp : HostSpan}

/-- The guest memory is still mapped after entry `i` moved to its spare memory. -/
theorem moved_mapped (hm : GuestMapped ver feat env L m s) (henv : EnvOk feat env s)
    (hi : i < m.extRegions.size)
    (hcow : (L.ext i).flags &&& 3 = 2) (hsp : SpareFor feat env L m s i sp)
    {mem' : ZellicX86.Memory}
    (hmv : Moved s.proc.mm.mem mem' (L.extPtr.add (32 * i)) (L.ext i) sp.base) :
    GuestMapped ver feat env (moveEntry L i sp.base) m (s.withMem mem') := by
  have hspE : (⟨sp.base, (L.ext i).len.toNat⟩ : HostSpan) = sp := by rw [← hsp.len]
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
  have nat_ : (L.extPtr.add (32 * i)).toNat = L.extPtr.toNat + 32 * i := add_toNat (by omega)
  have hot := hmv.other
  rw [nat_] at hot
  -- bytes of an owner other than the table
  have hown : ∀ sp', L.Owns m sp' → sp'.disjoint ⟨L.extPtr, 32 * m.extRegions.size⟩ →
      ∀ k, k < sp'.len →
        mem'.readByte (Addr.add sp'.base k) = s.proc.mm.mem.readByte (Addr.add sp'.base k) := by
    intro sp' ho hd k hk
    have hn := span_add_toNat (hm.owned_canon _ ho) (Nat.le_of_lt hk)
    have hd' := hsp.owned _ ho
    unfold HostSpan.disjoint at hd hd'
    dsimp only at hd
    exact hot _ (by omega) (by omega)
  have hf : ∀ o, o + 8 ≤ 0x918 → env.ctx.toNat + 0x918 ≤ 2 ^ 47 →
      env.field64 mem' o = env.field64 s.proc.mm.mem o := by
    intro o ho hc
    apply rd64_congr
    intro k hk
    have hn : ((env.ctx.add o).add k).toNat = env.ctx.toNat + (o + k) := by
      rw [addr_add_add]; exact add_toNat (by omega)
    exact hot _ (by omega) (by omega)
  have henvc : env.ctx.toNat + 0x918 ≤ 2 ^ 47 := by
    have h := henv.ctx_canon
    unfold HostSpan.canonicalLa48 la48UserLimit HostEnv.ctxSpan at h
    dsimp only at h
    omega
  have hcx : ∀ {o}, o + 8 ≤ 0x918 → env.field64 mem' o = env.field64 s.proc.mm.mem o :=
    fun h => hf _ h henvc
  have hpk : (s.withMem mem').cpu.pkru = s.cpu.pkru := rfl
  have hchk := hmv.same.check
  have hap := hm.apart
  have hflatK : ∀ rid, ∀ k, k < (getRegion m rid).data.size →
      mem'.readByte (Addr.add (L.flatPtr rid) k) =
        s.proc.mm.mem.readByte (Addr.add (L.flatPtr rid) k) := fun rid =>
    hown _ (.flat rid) (hap (.flat rid) .table trivial trivial (by simp))
  have hextK : ∀ j, j < m.extRegions.size → ∀ k, k < (L.ext j).len.toNat →
      mem'.readByte (Addr.add (L.ext j).hostPtr k) =
        s.proc.mm.mem.readByte (Addr.add (L.ext j).hostPtr k) := fun j hj =>
    hown _ (.ext j hj) (hap (.ext j) .table hj trivial (by simp))
  have hrdP : X86SpanPerm feat (s.withMem mem') sp .read := spanPerm_frame hpk hchk hsp.read
  have hwrP : X86SpanPerm feat (s.withMem mem') sp .write := spanPerm_frame hpk hchk hsp.write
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
      flat_sync := fun rid k hk => (hflatK rid k hk).trans (hm.flat_sync rid k hk)
      flat_write := fun rid hw => spanPerm_frame hpk hchk (hm.flat_write rid hw)
      ext_count := (hcx (by decide)).trans hm.ext_count
      ext_ptr := (hcx (by decide)).trans hm.ext_ptr
      ext_ptr_ne := hm.ext_ptr_ne
      ext_at := ?_
      ext_rel := ?_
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
    have nj : ∀ k, k < 32 → ((L.extPtr.add (32 * j)).add k).toNat = L.extPtr.toNat + 32 * j + k := by
      intro k hk
      rw [addr_add_add, add_toNat (by omega)]; omega
    have hb : ∀ k, k < 32 → (j ≠ i ∨ k < 16 ∨ 28 ≤ k) →
        mem'.readByte ((L.extPtr.add (32 * j)).add k) =
          s.proc.mm.mem.readByte ((L.extPtr.add (32 * j)).add k) := by
      intro k hk hc
      have := nj k hk
      refine hot _ (by omega) ?_
      rcases Nat.lt_trichotomy i j with h | h | h <;> omega
    have g1 : rd64 mem' (L.extPtr.add (32 * j)) = (L.ext j).vmAddr := by
      rw [← h1]; apply rd64_congr; intro k hk; exact hb k (by omega) (by omega)
    have g2 : rd64 mem' ((L.extPtr.add (32 * j)).add 8) = (L.ext j).len := by
      rw [← h2]; apply rd64_congr; intro k hk
      rw [addr_add_add _ 8 k]; exact hb (8 + k) (by omega) (by omega)
    by_cases e : j = i
    · subst e
      rw [moveEntry_self]
      exact ⟨g1, g2, hmv.ptr, hmv.flags⟩
    · rw [moveEntry_ne L _ e]
      refine ⟨g1, g2, ?_, ?_⟩
      · rw [← h3]; apply rd64_congr; intro k hk
        rw [addr_add_add _ 16 k]; exact hb (16 + k) (by omega) (Or.inl e)
      · rw [← h4]; apply rd32_congr; intro k hk
        rw [addr_add_add _ 24 k]; exact hb (24 + k) (by omega) (Or.inl e)
  · intro j hj
    have hr := hm.ext_rel j hj
    by_cases e : j = i
    · subst e
      rw [moveEntry_self]
      exact
        { vaddr_eq := hr.vaddr_eq
          writable_iff := ⟨fun _ => Or.inl (writableFlags_low _),
            fun _ => hr.writable_iff.mpr (Or.inr hcow)⟩
          len_le := hr.len_le
          len_eq := fun h => hr.len_eq (by rw [← writableFlags_grow]; exact h)
          synced := fun k hk => (hmv.copied k hk).trans (hr.synced k hk)
          tail_zero := hr.tail_zero
          write := fun _ => by
            show X86SpanPerm feat (s.withMem mem') ⟨sp.base, (L.ext j).len.toNat⟩ .write
            rw [hspE]; exact hwrP }
    · rw [moveEntry_ne L _ e]
      exact
        { vaddr_eq := hr.vaddr_eq
          writable_iff := hr.writable_iff
          len_le := hr.len_le
          len_eq := hr.len_eq
          synced := fun k hk => (hextK j hj k hk).trans (hr.synced k hk)
          tail_zero := hr.tail_zero
          write := fun h => spanPerm_frame hpk hchk (hr.write h) }
  · intro sp' h
    rcases moveEntry_owns h with h | rfl
    · exact hm.owned_canon _ h
    · rw [hspE]; exact hsp.canon
  · intro sp' h
    rcases moveEntry_owns h with h | rfl
    · exact spanPerm_frame hpk hchk (hm.owned_read _ h)
    · rw [hspE]; exact hrdP
  · intro sp' h
    rcases moveEntry_owns h with h | rfl
    · exact hm.owned_sep _ h
    · rw [hspE]; exact hsp.sep
  · intro sp' h
    rcases moveEntry_owns h with h | rfl
    · exact hm.owned_nonnull _ h
    · exact fun _ => hsp.nonnull
  · have hsame : ∀ o, o ≠ .ext i → span (moveEntry L i sp.base) m o = span L m o := by
      intro o ho
      cases o with
      | flat rid => rfl
      | table => rfl
      | ext j =>
        have : j ≠ i := fun e => ho (by rw [e])
        show HostSpan.mk _ _ = HostSpan.mk _ _
        rw [moveEntry_ne L _ this]
    have hself : span (moveEntry L i sp.base) m (.ext i) = sp := by
      show HostSpan.mk _ _ = _
      rw [moveEntry_self]; exact hspE
    intro o o' ho ho' hne
    by_cases e : o = .ext i
    · subst e
      rw [hself, hsame o' (Ne.symm hne)]
      exact hsp.owned _ (X64StoreFaultGuest.owns_span ho')
    · by_cases e' : o' = .ext i
      · subst e'
        rw [hself, hsame o e]
        exact HostSpan.disjoint_symm (hsp.owned _ (X64StoreFaultGuest.owns_span ho))
      · rw [hsame o e, hsame o' e']
        exact hap o o' ho ho' hne

/-- Entries still pending after entry `i` moved keep their spare memory. -/
theorem moved_servable {spare : Nat → HostSpan} (hi : i < m.extRegions.size)
    (hcow : (L.ext i).flags &&& 3 = 2) (hfix : L.Fixed m)
    (h1 : ∀ i, i < m.extRegions.size → (L.ext i).flags &&& 3 = 2 →
      SpareFor feat env L m s i (spare i))
    (h2 : ∀ i j, i < m.extRegions.size → j < m.extRegions.size → i ≠ j →
      (L.ext i).flags &&& 3 = 2 → (L.ext j).flags &&& 3 = 2 → (spare i).disjoint (spare j))
    {t : State} (hpk : t.cpu.pkru = s.cpu.pkru)
    (hchk : ∀ (feat : Features) (pkru : BitVec 32) (acc : Access) (a : Addr),
      t.proc.mm.mem.check feat pkru acc a = s.proc.mm.mem.check feat pkru acc a) :
    (moveEntry L i (spare i).base).Servable feat env m t := by
  have hne : ∀ j, ((moveEntry L i (spare i).base).ext j).flags &&& 3 = 2 → j ≠ i := by
    intro j h e
    subst e
    rw [moveEntry_self] at h
    have h' := (writableFlags_low (L.ext j).flags).symm.trans h
    exact absurd h' (by decide)
  refine ⟨?_, spare, ?_, ?_⟩
  · intro j hj
    by_cases e : j = i
    · subst e; rw [moveEntry_self]
      exact (writableFlags_grow _).trans (hfix j hj)
    · rw [moveEntry_ne L _ e]; exact hfix j hj
  · intro j hj hf
    have e := hne j hf
    rw [moveEntry_ne L _ e] at hf
    obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := h1 j hj hf
    refine ⟨by rw [moveEntry_ne L _ e]; exact a1, a2, a3, spanPerm_frame hpk hchk a4,
      spanPerm_frame hpk hchk a5, a6, fun sp' ho => ?_⟩
    rcases moveEntry_owns ho with ho | rfl
    · exact a7 _ ho
    · have hd := h2 j i hj hi e hf hcow
      have hl := (h1 i hi hcow).len
      unfold HostSpan.disjoint at hd ⊢
      dsimp only
      omega
  · intro j k hj hk hjk hf hg
    have e := hne j hf
    have e' := hne k hg
    rw [moveEntry_ne L _ e] at hf
    rw [moveEntry_ne L _ e'] at hg
    exact h2 j k hj hk hjk hf hg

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

/-- The host changed nothing of the context, the native stack or the code image. -/
structure Quiet (env : HostEnv) (s : State) (mem : ZellicX86.Memory) : Prop where
  same  : SameMap s.proc.mm.mem mem
  ctx   : ∀ a : Addr, env.ctx.toNat ≤ a.toNat → a.toNat < env.ctx.toNat + 0x918 →
            mem.readByte a = s.proc.mm.mem.readByte a
  stack : ∀ a : Addr, env.stack.base.toNat ≤ a.toNat →
            a.toNat < env.stack.base.toNat + env.stack.len →
            mem.readByte a = s.proc.mm.mem.readByte a
  code  : ∀ a : Addr, env.code.base.toNat ≤ a.toNat →
            a.toNat < env.code.base.toNat + env.code.len →
            mem.readByte a = s.proc.mm.mem.readByte a

theorem done_ctxByte (henv : EnvOk feat env s) (h : Quiet env s mem) (o : Nat)
    (ho : o < 0xF8 ∨ (0x108 ≤ o ∧ o < 0x118)) :
    (doneState env s mem).proc.mm.mem.readByte (env.ctx.add o) =
      s.proc.mm.mem.readByte (env.ctx.add o) := by
  have hc := ctx_top henv
  have hn : (env.ctx.add o).toNat = env.ctx.toNat + o := add_toNat (by omega)
  exact (done_readByte henv h.same _ (by omega)).trans (h.ctx _ (by omega) (by omega))

theorem done_field64 (henv : EnvOk feat env s) (h : Quiet env s mem) (o : Nat)
    (ho : o + 8 ≤ 0xF8) :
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

/-! ## 5. The served fault -/

section Serve

variable {ver : Version} {feat : Features} {env : HostEnv} {s : State}

theorem moved_quiet {L : HostLayout} {m : GuestMem} {i : Nat} {sp : HostSpan}
    (hm : GuestMapped ver feat env L m s) (hi : i < m.extRegions.size)
    (hsp : SpareFor feat env L m s i sp) {mem' : ZellicX86.Memory}
    (hmv : Moved s.proc.mm.mem mem' (L.extPtr.add (32 * i)) (L.ext i) sp.base) :
    Quiet env s mem' := by
  have hcT := hm.owned_canon _ .table
  obtain ⟨t1, t2, t3⟩ := hm.owned_sep _ .table
  obtain ⟨u1, u2, u3⟩ := hsp.sep
  unfold HostSpan.canonicalLa48 la48UserLimit at hcT
  unfold HostSpan.disjoint at t1 t2 t3 u1 u2 u3
  unfold HostEnv.ctxSpan at t1 u1
  dsimp only at hcT t1 t2 t3 u1 u2 u3
  have hlen := hsp.len
  have hn : (L.extPtr.add (32 * i)).toNat = L.extPtr.toNat + 32 * i := add_toNat (by omega)
  exact ⟨hmv.same, fun a _ _ => hmv.other a (by omega) (by omega),
    fun a _ _ => hmv.other a (by omega) (by omega),
    fun a _ _ => hmv.other a (by omega) (by omega)⟩

theorem spare_moved {L : HostLayout} {m : GuestMem} {i : Nat} {sp : HostSpan}
    (hm : GuestMapped ver feat env L m s) (henv : EnvOk feat env s) (hi : i < m.extRegions.size)
    (hsp : SpareFor feat env L m s i sp) :
    Moved s.proc.mm.mem (privMem s.proc.mm.mem (L.extPtr.add (32 * i)) (L.ext i) sp.base)
      (L.extPtr.add (32 * i)) (L.ext i) sp.base := by
  have hcT := hm.owned_canon _ .table
  have hcS := hsp.canon
  have hTS := hsp.owned _ .table
  unfold HostSpan.canonicalLa48 la48UserLimit at hcT hcS
  unfold HostSpan.disjoint at hTS
  dsimp only at hcT hTS
  have hlen := hsp.len
  have hn : (L.extPtr.add (32 * i)).toNat = L.extPtr.toNat + 32 * i := add_toNat (by omega)
  refine privMem_moved henv.noalias (by omega) (by omega) (by omega) ?_ ?_
  · intro k hk
    exact x86_mapped_of_check_none (hsp.read k (by omega)).2
  · intro k hk
    rw [addr_add_add]
    exact x86_mapped_of_check_none
      (hm.owned_read _ .table (32 * i + k) (by show 32 * i + k < 32 * m.extRegions.size; omega)).2

/-- A fault the guest semantics accepts, in a layout with spare memory, has a successful return
    that is a correct result for every guest memory mapped at the same state. -/
theorem serve_fault {L : HostLayout} {m : GuestMem} {vaddr : UInt64} {width : Nat} {cu : BitVec 64}
    (he : FaultEntry ver feat env L m vaddr width cu s)
    (hs : L.Servable feat env m s) (hok : GuestExtStoreOk m vaddr width) :
    ∃ t, SysVReturn feat env s t ∧ env.exitCode t.proc.mm.mem = 0 ∧
      ∀ L' m' vaddr' width' cu', FaultEntry ver feat env L' m' vaddr' width' cu' s →
        FaultResult ver feat env L' m' vaddr' width' cu' s t := by
  have henv := he.env_ok
  have hm := he.mapped
  obtain ⟨hfix, spare, hs1, hs2⟩ := hs
  obtain ⟨i, hi, hwr, hlo, hhi⟩ := hok
  have hr := hm.ext_rel i hi
  have hlenE := hr.len_eq (hfix i hi)
  have hvE : (L.ext i).vmAddr.toNat = (m.extRegions[i]!).vaddr.toNat := by rw [hr.vaddr_eq]; rfl
  have hargs : ∀ {L' m' vaddr' width' cu'}, FaultEntry ver feat env L' m' vaddr' width' cu' s →
      vaddr' = vaddr ∧ width' = width ∧ cu' = cu := by
    intro L' m' vaddr' width' cu' he'
    refine ⟨UInt64.toBitVec_inj.mp (he'.fvaddr.symm.trans he.fvaddr), ?_, he'.cu.symm.trans he.cu⟩
    have e := congrArg BitVec.toNat (he'.flen.symm.trans he.flen)
    simp only [BitVec.toNat_ofNat] at e
    rw [Nat.mod_eq_of_lt he'.width_lt, Nat.mod_eq_of_lt he.width_lt] at e
    exact e
  rcases hr.writable_iff.mp hwr with h1 | h2
  · have hq : Quiet env s s.proc.mm.mem :=
      ⟨.refl henv.noalias, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩
    refine ⟨doneState env s s.proc.mm.mem, done_sysv henv he.abi hq,
      (done_exitCode henv hq).trans he.exit0, ?_⟩
    intro L' m' vaddr' width' cu' he'
    obtain ⟨rfl, rfl, rfl⟩ := hargs he'
    have ha := agree_of_mapped hm he'.mapped
    refine ⟨(done_field64 henv hq 0x58 (by decide)).trans he'.cu,
      fun i hi => done_field64 henv hq (8 * i) (by omega), L', rfl,
      done_mapped henv hq.same he'.mapped,
      fun h => h.frame rfl (done_same hq.same).check (fun _ => rfl) rfl,
      fun _ => ⟨⟨i, by rw [ha.size]; exact hi, ?_⟩, done_fields henv hq.same⟩⟩
    rw [ha.ext i hi]
    exact ⟨h1, by omega, by omega⟩
  · have hsp := hs1 i hi h2
    have hmv := spare_moved hm henv hi hsp
    have hq := moved_quiet hm hi hsp hmv
    refine ⟨doneState env s _, done_sysv henv he.abi hq,
      (done_exitCode henv hq).trans he.exit0, ?_⟩
    intro L' m' vaddr' width' cu' he'
    obtain ⟨rfl, rfl, rfl⟩ := hargs he'
    have ha := agree_of_mapped hm he'.mapped
    have hi' : i < m'.extRegions.size := by rw [ha.size]; exact hi
    have hsp' : ∀ j, j < m'.extRegions.size → (L'.ext j).flags &&& 3 = 2 →
        SpareFor feat env L' m' s j (spare j) := by
      intro j hj hf
      have hj' : j < m.extRegions.size := by rw [← ha.size]; exact hj
      rw [ha.ext j hj'] at hf
      obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := hs1 j hj' hf
      exact ⟨by rw [ha.ext j hj']; exact a1, a2, a3, a4, a5, a6, fun _ ho => a7 _ (ha.owns ho)⟩
    have hfix' : L'.Fixed m' := fun j hj => by
      have hj' : j < m.extRegions.size := by rw [← ha.size]; exact hj
      rw [ha.ext j hj']; exact hfix j hj'
    have h2' : (L'.ext i).flags &&& 3 = 2 := by rw [ha.ext i hi]; exact h2
    have hmv' : Moved s.proc.mm.mem
        (privMem s.proc.mm.mem (L.extPtr.add (32 * i)) (L.ext i) (spare i).base)
        (L'.extPtr.add (32 * i)) (L'.ext i) (spare i).base := by
      rw [ha.extPtr, ha.ext i hi]; exact hmv
    refine ⟨(done_field64 henv hq 0x58 (by decide)).trans he'.cu,
      fun i hi => done_field64 henv hq (8 * i) (by omega),
      moveEntry L' i (spare i).base, rfl, ?_, fun _ => ?_,
      fun _ => ⟨⟨i, hi', ?_⟩, done_fields henv hq.same⟩⟩
    · exact done_mapped henv hq.same
        (moved_mapped he'.mapped henv hi' h2' (hsp' i hi' h2') hmv')
    · refine moved_servable hi' h2' hfix' hsp' ?_ rfl (done_same hq.same).check
      intro j k hj hk hjk hf hg
      have hj' : j < m.extRegions.size := by rw [← ha.size]; exact hj
      have hk' : k < m.extRegions.size := by rw [← ha.size]; exact hk
      rw [ha.ext j hj'] at hf
      rw [ha.ext k hk'] at hg
      exact hs2 j k hj' hk' hjk hf hg
    · rw [moveEntry_self, ha.ext i hi]
      exact ⟨writableFlags_low _, by dsimp only; omega, by dsimp only; omega⟩

#trjitt_verify_axioms serve_fault

end Serve

/-! ## 6. The host -/

/-- A state with a store fault the guest semantics accepts and spare memory to serve it. -/
def CanServe (ver : Version) (feat : Features) (env : HostEnv) (s : State) : Prop :=
  ∃ L m vaddr width cu, FaultEntry ver feat env L m vaddr width cu s ∧
    L.Servable feat env m s ∧ GuestExtStoreOk m vaddr width

/-- A host for the default syscall handler that serves every store fault it has the memory for.
    It refuses the other faults and aborts every syscall, and returns from every call. -/
def servingHost (ver : Version) (prof : Profile) (env : HostEnv) :
    HostCallContract ver prof env defaultSyscallHandler where
  call := fun s g t g' => specCall ver prof env defaultSyscallHandler s g t g' ∧
    (CanServe ver prof.feat env s → env.exitCode t.proc.mm.mem = 0)
  canServe := CanServe ver prof.feat env
  sysv := fun h => h.1.1
  fault_sound := fun h he => h.1.2.1 _ _ _ _ _ he
  fault_live := fun h _ _ hc => h.2 hc
  sys_sound := fun h he => h.1.2.2 _ _ _ he rfl
  returns := by
    intro s g h
    by_cases hc : CanServe ver prof.feat env s
    · obtain ⟨L, m, vaddr, width, cu, he, hs, hok⟩ := hc
      obtain ⟨t, h1, h2, h3⟩ := serve_fault he hs hok
      refine ⟨t, g, ⟨h1, fun L' m' vaddr' width' cu' he' => ⟨h3 L' m' vaddr' width' cu' he', rfl⟩,
        fun L' vm hash he' _ => ?_⟩, fun _ => h2⟩
      exact absurd (he'.kind.symm.trans he.kind) (by decide)
    · obtain ⟨t, g', ht⟩ := (refusingHost ver prof env).returns h
      exact ⟨t, g', ht, fun h => absurd h hc⟩

theorem servingHost_serves (ver : Version) (prof : Profile) (env : HostEnv) :
    ServesFaults (servingHost ver prof env) :=
  fun he hs hok => ⟨_, _, _, _, _, he, hs, hok⟩

#trjitt_verify_axioms servingHost
#trjitt_verify_axioms servingHost_serves

/-! ## 7. A concrete fault to serve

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
  ⟨fun _ => 0, 0x400000, fun _ => ⟨0x500000000, 8, 0x400040, 2⟩⟩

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
  | ext i hi => exact h2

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
      ext_at := fault_ext (by unfold ExtEntry.At; decide +kernel)
      ext_rel := fault_ext ?_
      ext_sorted := fun i j hij hj => absurd (Nat.lt_one_iff.mp hj) (by omega)
      ext_nowrap := fault_ext (by decide +kernel)
      ext_flat_disj := fault_ext fun rid => by
        unfold guestDisjoint; cases rid <;> decide +kernel
      owned_canon := fault_owns ?_ ?_ ?_
      owned_read := fault_owns ?_ ?_ ?_
      owned_sep := fault_owns ?_ ?_ ?_
      owned_nonnull := fault_owns ?_ ?_ ?_
      apart := ?_ }
  · exact
      { vaddr_eq := by decide +kernel
        writable_iff := by decide +kernel
        len_le := by decide +kernel
        len_eq := by decide +kernel
        synced := by decide +kernel
        tail_zero := fun i h1 h2 => absurd h2 (Nat.not_lt.mpr h1)
        write := fun h => absurd h (by decide +kernel) }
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
  refine ⟨fault_ext (by decide +kernel), fun _ => ⟨0x400080, 8⟩, fault_ext fun _ => ?_, ?_⟩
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
    width_lt := by decide
    exit0 := by decide +kernel
    cu := by decide +kernel
    mapped := fault_mapped }

/-- A callback state with a one-entry table pending copy-on-write, a store the guest accepts, and
    spare memory to serve it. -/
theorem fault_state_exists : ∃ (env : HostEnv) (L : HostLayout) (m : GuestMem) (vaddr : UInt64)
    (width : Nat) (cu : BitVec 64) (s : State),
    FaultEntry .v3 X64Machine.zellicBaseProfile.feat env L m vaddr width cu s ∧
    L.Servable X64Machine.zellicBaseProfile.feat env m s ∧ GuestExtStoreOk m vaddr width ∧
    m.extRegions.size = 1 ∧ (L.ext 0).flags &&& 3 = 2 :=
  ⟨faultEnv, faultLayout, faultGuest, 0x500000000, 8, 0, faultState, fault_entry, fault_servable,
    ⟨0, by decide, rfl, by decide +kernel, by decide +kernel⟩, rfl, by decide⟩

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
#trjitt_verify_axioms writableFlags_grow
#trjitt_verify_axioms privMem_moved
#trjitt_verify_axioms moveEntry_self
#trjitt_verify_axioms moveEntry_ne
#trjitt_verify_axioms moveEntry_owns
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
