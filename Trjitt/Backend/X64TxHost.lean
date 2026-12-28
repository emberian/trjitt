import Trjitt.Backend.X64OracleHost
import Trjitt.Backend.RegionTableSame

/-!
# An x86-64 host for syscalls that write guest memory

`memoryHost` is a `HostCallContract` for every `MemorySyscalls` handler, the built-in Solana syscalls among
them. Before it writes an account that is still copy-on-write, it moves the account's bytes into spare memory
and points the table at the copy, as it does for a store. Then it writes the guest regions, answers in the
context and returns. Store faults are served as `servingHost` serves them (`memoryHost_serves`).
-/

namespace Trjitt.Backend.X64HostOracle

open ZellicX86 Trjitt.Sbpf Trjitt.Ir Trjitt.Tactics.ZellicX86Sim Trjitt.Emit.MemAndCallSim
open Trjitt.Backend.X64ServingHost
open Trjitt.Backend.X64StoreFault (ServesFaults)

/-! ## 1. What a host state says about the guest -/

/-- A host state determines the guest memory up to the access right of empty regions. -/
theorem sameMem_of_mapped {ver : Version} {feat : Features} {env : HostEnv} {L L' : HostLayout} {m m' : GuestMem} {s : State}
    (h : GuestMapped ver feat env L m s) (h' : GuestMapped ver feat env L' m' s) : SameMem m m' := by
  have ag := agree_of_mapped h h'
  have bytes : ∀ {x y : ByteArray}, y.size = x.size → (∀ i, i < x.size → (x.get! i).toBitVec = (y.get! i).toBitVec) → x = y := by
    intro x y hs hb
    refine ByteArray.ext (Array.ext hs.symm fun i h1 h2 => ?_)
    have e := UInt8.toBitVec_inj.mp (hb i h1)
    have e1 : x.get! i = x.data[i] := getElem!_pos x.data i h1
    have e2 : y.get! i = y.data[i] := getElem!_pos y.data i h2
    rw [← e1, ← e2]; exact e
  have data : ∀ rid, (getRegion m rid).data = (getRegion m' rid).data := fun rid =>
    bytes (ag.flat rid) fun i hi => by
      have e := h'.flat_sync rid i (by rw [ag.flat rid]; exact hi)
      rw [ag.flatPtr] at e
      exact (h.flat_sync rid i hi).symm.trans e
  have flat : ∀ rid, rid ≠ .rodata → SameRegion (getRegion m rid) (getRegion m' rid) := by
    intro rid hr
    refine ⟨(h.flat_vaddr rid hr).trans (h'.flat_vaddr rid hr).symm, data rid, fun hz => ?_⟩
    exact (ag.rw rid hr hz).symm
  refine ⟨?_, flat .stack (by decide), flat .heap (by decide), flat .input (by decide), ?_⟩
  · have ev : m.rodata.vaddr = m'.rodata.vaddr := by
      have h1 := h.rodata_vaddr
      have h2 := h'.rodata_vaddr
      by_cases hv : ver.lowerRodataVaddr = true
      · rw [ite_eq_left hv] at h1 h2; rw [h1, h2]
      · rw [ite_eq_right hv] at h1 h2; exact UInt64.toBitVec_inj.mp (h1.symm.trans h2)
    have ed : m.rodata.data = m'.rodata.data := data .rodata
    have ew : m.rodata.writable = m'.rodata.writable := h.rodata_ro.trans h'.rodata_ro.symm
    cases hx : m.rodata; cases hy : m'.rodata
    rw [hx, hy] at ev ed ew
    cases ev; cases ed; cases ew; rfl
  · refine Array.ext ag.size.symm fun i h1 h2 => ?_
    obtain ⟨ev, ez, ew, ep⟩ := ag.acct i h1
    have r := h.ext_sync i h1
    have r' := h'.ext_sync i h2
    rw [ep] at r'
    rw [getElem!_pos m.extRegions i h1] at r ev ez ew
    rw [getElem!_pos m'.extRegions i h2] at r' ev ez ew
    have ed := bytes (x := m.extRegions[i].data) (y := m'.extRegions[i].data) ez
      fun k hk => (r k hk).symm.trans (r' k (by rw [ez]; exact hk))
    cases hx : m.extRegions[i]; cases hy : m'.extRegions[i]
    rw [hx, hy] at ev ed ew
    cases ev; cases ed; cases ew; rfl

/-- The access right of an empty region is not in the host state. -/
theorem GuestMapped.same {ver : Version} {feat : Features} {env : HostEnv} {L : HostLayout} {m n : GuestMem} {s : State}
    (h : GuestMapped ver feat env L m s) (e : SameMem m n) : GuestMapped ver feat env L n s := by
  have hd : ∀ rid, (getRegion n rid).data = (getRegion m rid).data := fun rid => (e.region rid).data.symm
  have hv : ∀ rid, (getRegion n rid).vaddr = (getRegion m rid).vaddr := fun rid => (e.region rid).vaddr.symm
  have hsp : ∀ o, span L n o = span L m o := by
    intro o
    cases o with
    | flat rid => show HostSpan.mk _ _ = HostSpan.mk _ _; rw [hd rid]
    | table => rfl
    | ext i => show HostSpan.mk _ _ = HostSpan.mk _ _; rw [e.ext]
  have ho : ∀ sp, L.Owns n sp → L.Owns m sp := by
    intro sp h
    cases h with
    | flat rid => rw [hd rid]; exact .flat rid
    | table => exact .table
    | ext i hi => rw [← e.ext]; exact .ext i (by rw [e.ext]; exact hi)
  have hval : ∀ o : Owner, o.Valid n → o.Valid m := by
    intro o hv
    cases o with
    | ext i => show i < m.extRegions.size; rw [e.ext]; exact hv
    | flat _ => trivial
    | table => trivial
  exact
    { flat_vaddr := fun rid hr => (hv rid).trans (h.flat_vaddr rid hr)
      flat_size := fun rid hr => by rw [hd rid]; exact h.flat_size rid hr
      rodata_vaddr := by rw [← e.rodata]; exact h.rodata_vaddr
      rodata_ro := by rw [← e.rodata]; exact h.rodata_ro
      rodata_nowrap := by rw [← e.rodata]; exact h.rodata_nowrap
      rodata_low := by rw [← e.rodata]; exact h.rodata_low
      rodata_size := by rw [← e.rodata]; exact h.rodata_size
      leave := h.leave
      flat_ptr := h.flat_ptr
      flat_len := fun rid => by rw [hd rid]; exact h.flat_len rid
      flat_wptr := h.flat_wptr
      flat_wlen := h.flat_wlen
      flat_sync := fun rid => fun i hi => by
        have hi' : i < (getRegion m rid).data.size := by rw [← hd rid]; exact hi
        rw [hd rid]; exact h.flat_sync rid i hi'
      flat_write := fun rid hw => by
        rw [hd rid]
        by_cases hz : (getRegion m rid).data.size = 0
        · rw [hz]; exact fun i hi => absurd hi (Nat.not_lt_zero i)
        · exact h.flat_write rid (((e.region rid).writable hz).trans hw)
      ext_count := h.ext_count
      ext_ptr := h.ext_ptr
      ext_ptr_ne := h.ext_ptr_ne
      ext_at := h.ext_at
      ext_ok := h.ext_ok.same e
      ext_write := h.ext_write
      ext_sync := by rw [← e.ext]; exact h.ext_sync
      ext_sorted := by rw [← e.ext]; exact h.ext_sorted
      ext_nowrap := by rw [← e.ext]; exact h.ext_nowrap
      ext_flat_disj := fun i hi rid => by
        have := h.ext_flat_disj i (by rw [e.ext]; exact hi) rid
        unfold guestDisjoint at this ⊢
        rw [hv rid, hd rid, ← e.ext]; exact this
      owned_canon := fun sp hs => h.owned_canon sp (ho sp hs)
      owned_read := fun sp hs => h.owned_read sp (ho sp hs)
      owned_sep := fun sp hs => h.owned_sep sp (ho sp hs)
      owned_nonnull := fun sp hs => h.owned_nonnull sp (ho sp hs)
      apart := fun o o' h1 h2 hne => by rw [hsp, hsp]; exact h.apart o o' (hval o h1) (hval o' h2) hne }

/-! ## 2. Privatizing accounts -/

section
variable {ver : Version} {feat : Features} {env : HostEnv} {L : HostLayout} {m m' : GuestMem} {s : State}

theorem _root_.Trjitt.Backend.X64ServingHost.Quiet.refl (h : EnvOk feat env s) : Quiet env s s.proc.mm.mem :=
  ⟨.refl h.noalias, fun _ _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩

theorem _root_.Trjitt.Backend.X64ServingHost.SameMap.trans {a b c : ZellicX86.Memory} (h : SameMap a b) (k : SameMap b c) : SameMap a c :=
  ⟨fun f p acc x => (k.check f p acc x).trans (h.check f p acc x), k.map.trans h.map, k.noalias⟩

theorem _root_.Trjitt.Backend.X64ServingHost.Quiet.trans {a b : ZellicX86.Memory} (h : Quiet env s a) (k : Quiet env (s.withMem a) b) :
    Quiet env s b :=
  ⟨h.same.trans k.same, fun x h1 h2 h3 => (k.ctx x h1 h2 h3).trans (h.ctx x h1 h2 h3), fun x h1 h2 => (k.stack x h1 h2).trans (h.stack x h1 h2),
    fun x h1 h2 => (k.code x h1 h2).trans (h.code x h1 h2)⟩

/-- Selected in-range accounts below `k` are no longer pending.
    `Quiet`, the mapping, flat pointers and spare space constrain the result.
    Properties closed under arbitrary `moveAcct` calls survive. Unselected
    accounts may also move or cease to be pending. -/
structure Private (ver : Version) (feat : Features) (env : HostEnv) (L : HostLayout) (m : GuestMem) (s : State) (P : Nat → Prop) (k : Nat)
    (L1 : HostLayout) (mem : ZellicX86.Memory) : Prop where
  quiet  : Quiet env s mem
  mapped : GuestMapped ver feat env L1 m (s.withMem mem)
  flat   : L1.flatPtr = L.flatPtr
  room   : L1.Servable feat env m (s.withMem mem)
  preserve : ∀ {Q : HostLayout → Prop}, Q L → (∀ {K}, Q K → ∀ i a, Q (moveAcct K i a)) → Q L1
  done   : ∀ i, i < k → i < m.extRegions.size → P i → ¬ L1.Pending i

/-- Privatizing a prefix cannot introduce a pending account, even
    outside that prefix. A pending account in the result was pending before. -/
theorem Private.pending_before {P : Nat → Prop} {k i : Nat} {L1 : HostLayout} {mem : ZellicX86.Memory}
    (h : Private ver feat env L m s P k L1 mem) (hp : L1.Pending i) : L.Pending i := by
  refine h.preserve (Q := fun K => K.Pending i → L.Pending i) id ?_ hp
  intro K prev j base pending
  exact prev (moved_pending pending).2

theorem privatize (henv : EnvOk feat env s) (hm : GuestMapped ver feat env L m s) (hs : L.Servable feat env m s) (P : Nat → Prop) :
    ∀ k, ∃ L1 mem, Private ver feat env L m s P k L1 mem := by
  intro k
  induction k with
  | zero => exact ⟨L, s.proc.mm.mem, .refl henv, hm, rfl, hs, fun h _ => h, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | succ k ih =>
    obtain ⟨L1, mem, q, h1, h2, h3, keep, h4⟩ := ih
    by_cases hc : k < m.extRegions.size ∧ L1.Pending k
    · obtain ⟨hi, hf⟩ := hc
      obtain ⟨spare, r1, r2⟩ := h3
      have henv1 : EnvOk feat env (s.withMem mem) := SameMap.envOk henv rfl q.same
      have hwr : (m.extRegions[k]!).writable = true := by
        obtain ⟨x, hx, e, hf⟩ := hf
        have p := h1.ext_ok.piece x hx
        rw [e] at p
        exact p.writable_iff.mpr (.inr hf)
      have mv := spare_moved h1 henv1 (r1 k hi hf)
      refine ⟨moveAcct L1 k (spare k).base, _, q.trans (moved_quiet h1 (r1 k hi hf) mv), moved_mapped h1 henv1 hi hwr (r1 k hi hf) mv,
        h2, moved_servable hi hf r1 r2 rfl mv.same.check,
        fun h f => f (keep h f) _ _, fun i h5 h6 h7 h8 => ?_⟩
      obtain ⟨h8, h9⟩ := moved_pending h8
      exact h4 i (by omega) h6 h7 h9
    · refine ⟨L1, mem, q, h1, h2, h3, keep, fun i h5 h6 h7 => ?_⟩
      by_cases e : i = k
      · subst e; exact fun hf => hc ⟨h6, hf⟩
      · exact h4 i (by omega) h6 h7

/-! ## 3. Writing the guest regions -/

/-- The bytes of a guest region. -/
def regionBytes (d : ByteArray) : List Byte := (List.range d.size).map fun k => (d.get! k).toBitVec

theorem regionBytes_length (d : ByteArray) : (regionBytes d).length = d.size := by simp [regionBytes]
theorem regionBytes_get (d : ByteArray) {k : Nat} (h : k < (regionBytes d).length) : (regionBytes d)[k] = (d.get! k).toBitVec := by
  simp [regionBytes]

/-- What a syscall leaves in memory: the new contents of the writable flat regions and of the private accounts. -/
def newBytes (L : HostLayout) (m : GuestMem) : Owner → Addr × List Byte
  | .flat rid => (L.flatPtr rid, regionBytes (getRegion m rid).data)
  | .ext i => (L.acct i, regionBytes (m.extRegions[i]!).data)
  | .table => (0, [])

open Classical in
noncomputable def writtenOwners (L : HostLayout) (m : GuestMem) : List Owner :=
  (([.stack, .heap, .input].filter fun rid => (getRegion m rid).writable).map Owner.flat) ++
    ((List.range m.extRegions.size).filter fun i => decide ((m.extRegions[i]!).writable = true ∧ ¬ L.Pending i)).map Owner.ext

theorem mem_writtenOwners {o : Owner} : o ∈ writtenOwners L m ↔
    (∃ rid, o = .flat rid ∧ rid ≠ .rodata ∧ (getRegion m rid).writable = true) ∨ ∃ i, o = .ext i ∧ i < m.extRegions.size ∧ (m.extRegions[i]!).writable = true ∧ ¬ L.Pending i := by
  unfold writtenOwners
  simp only [List.mem_append, List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq]
  constructor
  · rintro (⟨rid, ⟨h1, h2⟩, rfl⟩ | ⟨i, ⟨h1, h2⟩, rfl⟩)
    · refine .inl ⟨rid, rfl, fun e => ?_, h2⟩
      subst e; simp at h1
    · exact .inr ⟨i, rfl, h1, h2⟩
  · rintro (⟨rid, rfl, h1, h2⟩ | ⟨i, rfl, h1, h2⟩)
    · exact .inl ⟨rid, ⟨by cases rid <;> first | exact absurd rfl h1 | simp, h2⟩, rfl⟩
    · exact .inr ⟨i, ⟨h1, h2⟩, rfl⟩

theorem writtenOwners_nodup : (writtenOwners L m).Nodup := by
  unfold writtenOwners
  refine List.nodup_append.mpr ⟨?_, ?_, ?_⟩
  · exact List.Pairwise.map _ (fun a b h e => h (Owner.flat.inj e)) (List.Pairwise.filter _ (show List.Nodup _ by decide))
  · exact List.Pairwise.map _ (fun a b h e => h (Owner.ext.inj e)) (List.Pairwise.filter _ List.nodup_range)
  · intro a ha b hb e
    simp only [List.mem_map] at ha hb
    obtain ⟨_, _, rfl⟩ := ha
    obtain ⟨_, _, rfl⟩ := hb
    cases e

/-- Its bytes are where the layout has the owner's span. -/
theorem newBytes_span (hw : MemWrites m m') {o : Owner} (ho : o ∈ writtenOwners L m) :
    o.Valid m ∧ (newBytes L m' o).1 = (span L m o).base ∧ (newBytes L m' o).2.length = (span L m o).len := by
  rcases mem_writtenOwners.mp ho with ⟨rid, rfl, _, _⟩ | ⟨i, rfl, hi, _⟩
  · exact ⟨trivial, rfl, (regionBytes_length _).trans (hw.flat rid).size⟩
  · exact ⟨hi, rfl, (regionBytes_length _).trans (hw.ext i hi).size⟩

/-- **The guest after the syscall is mapped once its regions are written**, if every account that changed is private. -/
theorem written_mapped (henv : EnvOk feat env s) (hm : GuestMapped ver feat env L m s) (hw : MemWrites m m')
    (hp : ∀ i, i < m.extRegions.size → (m'.extRegions[i]!).data ≠ (m.extRegions[i]!).data → ¬ L.Pending i) :
    ∃ mem, Quiet env s mem ∧ GuestMapped ver feat env L m' (s.withMem mem) := by
  let l := (writtenOwners L m).map (newBytes L m')
  have hl : ∀ p ∈ l, ∃ o ∈ writtenOwners L m, p = newBytes L m' o := fun p hp => by
    obtain ⟨o, h1, h2⟩ := List.mem_map.mp hp; exact ⟨o, h1, h2.symm⟩
  have own : ∀ {o : Owner}, o.Valid m → L.Owns m (span L m o) := fun h => owns_of_valid h
  have can : ∀ {o : Owner}, o.Valid m → (span L m o).base.toNat + (span L m o).len ≤ 2 ^ 47 := fun h => by
    have := hm.owned_canon _ (own h)
    unfold HostSpan.canonicalLa48 la48UserLimit at this
    omega
  have fit : ∀ p ∈ l, p.1.toNat + p.2.length ≤ 2 ^ 64 := by
    intro p hp
    obtain ⟨o, h1, rfl⟩ := hl p hp
    obtain ⟨h2, h3, h4⟩ := newBytes_span hw h1
    have := can h2
    rw [h3, h4]; omega
  have apart : l.Pairwise (fun p q => p.1.toNat + p.2.length ≤ q.1.toNat ∨ q.1.toNat + q.2.length ≤ p.1.toNat) := by
    refine List.pairwise_map.mpr (List.Pairwise.imp_of_mem (fun {o o'} h1 h2 hne => ?_) (writtenOwners_nodup (L := L) (m := m)))
    obtain ⟨a1, a2, a3⟩ := newBytes_span hw h1
    obtain ⟨b1, b2, b3⟩ := newBytes_span hw h2
    rw [a2, a3, b2, b3]
    exact hm.apart o o' a1 b1 hne
  have same := putAll_same henv.noalias l
  -- bytes of an owner that is not written, and of everything else off the written spans
  have off : ∀ x : Addr, (∀ o ∈ writtenOwners L m, ¬ ((span L m o).base.toNat ≤ x.toNat ∧ x.toNat < (span L m o).base.toNat + (span L m o).len)) →
      (putAll s.proc.mm.mem l).readByte x = s.proc.mm.mem.readByte x := by
    intro x hx
    refine putAll_other henv.noalias l fun p hp => ⟨fit p hp, ?_⟩
    obtain ⟨o, h1, rfl⟩ := hl p hp
    obtain ⟨h2, h3, h4⟩ := newBytes_span hw h1
    rw [h3, h4]; exact hx o h1
  have sep : ∀ {o : Owner}, o.Valid m → o ∉ writtenOwners L m → ∀ k, k < (span L m o).len →
      (putAll s.proc.mm.mem l).readByte (Addr.add (span L m o).base k) = s.proc.mm.mem.readByte (Addr.add (span L m o).base k) := by
    intro o hv hn k hk
    refine off _ fun o' h1 => ?_
    have hv' := (newBytes_span hw h1).1
    have hd := hm.apart o o' hv hv' (fun e => hn (e ▸ h1))
    have := can hv
    rw [add_toNat (by omega)]
    unfold HostSpan.disjoint at hd
    omega
  have hit : ∀ {o : Owner}, o ∈ writtenOwners L m → ∀ k (hk : k < (newBytes L m' o).2.length),
      (putAll s.proc.mm.mem l).readByte (Addr.add (span L m o).base k) = (newBytes L m' o).2[k] := by
    intro o ho k hk
    obtain ⟨h2, h3, h4⟩ := newBytes_span hw ho
    have := putAll_hit henv.noalias l fit apart _ (List.mem_map_of_mem ho) k hk
      (by rw [h3]; exact x86_mapped_of_check_none (hm.owned_read _ (own h2) k (by omega)).2)
    rw [h3] at this; exact this
  have ctx : ∀ a : Addr, env.ctx.toNat ≤ a.toNat → a.toNat < env.ctx.toNat + 0x918 → (putAll s.proc.mm.mem l).readByte a = s.proc.mm.mem.readByte a := by
    intro a h1 h2
    refine off a fun o ho => ?_
    have := (hm.owned_sep _ (own (newBytes_span hw ho).1)).1
    unfold HostSpan.disjoint HostEnv.ctxSpan at this
    dsimp only at this
    omega
  have quiet : Quiet env s (putAll s.proc.mm.mem l) := by
    refine ⟨same, fun a h1 h2 _ => ctx a h1 h2, fun a h1 h2 => off a fun o ho => ?_, fun a h1 h2 => off a fun o ho => ?_⟩
    · have := (hm.owned_sep _ (own (newBytes_span hw ho).1)).2.1
      unfold HostSpan.disjoint at this
      omega
    · have := (hm.owned_sep _ (own (newBytes_span hw ho).1)).2.2
      unfold HostSpan.disjoint at this
      omega
  refine ⟨_, quiet, ?_⟩
  have ctop := ctx_top henv
  have fld : ∀ o, o + 8 ≤ 0x918 → env.field64 (putAll s.proc.mm.mem l) o = env.field64 s.proc.mm.mem o := by
    intro o ho
    refine rd64_congr fun k hk => ?_
    rw [addr_add_add]
    have e : (env.ctx.add (o + k)).toNat = env.ctx.toNat + (o + k) := add_toNat (by omega)
    exact ctx _ (by omega) (by omega)
  have hpk : (s.withMem (putAll s.proc.mm.mem l)).cpu.pkru = s.cpu.pkru := rfl
  have spans : ∀ o : Owner, span L m' o = span L m o := by
    intro o
    cases o with
    | flat rid => show HostSpan.mk _ _ = HostSpan.mk _ _; rw [(hw.flat rid).size]
    | table => rfl
    | ext i =>
      show HostSpan.mk _ _ = HostSpan.mk _ _
      by_cases hi : i < m.extRegions.size
      · rw [(hw.ext i hi).size]
      · rw [getElem!_neg m.extRegions i hi, getElem!_neg m'.extRegions i (by rw [hw.count]; exact hi)]
  have valid : ∀ o : Owner, o.Valid m' → o.Valid m := by
    intro o h
    cases o with
    | ext i => show i < m.extRegions.size; rw [← hw.count]; exact h
    | flat _ => trivial
    | table => trivial
  have owns : ∀ sp, L.Owns m' sp → L.Owns m sp := by
    intro sp h
    cases h with
    | flat rid => rw [(hw.flat rid).size]; exact .flat rid
    | table => exact .table
    | ext i hi =>
      have hi' : i < m.extRegions.size := by rw [← hw.count]; exact hi
      rw [(hw.ext i hi').size]; exact .ext i hi'
  have tab : ∀ i, i < L.count → ∀ k, k < 32 → (putAll s.proc.mm.mem l).readByte (L.extPtr.add (32 * i + k)) =
      s.proc.mm.mem.readByte (L.extPtr.add (32 * i + k)) := fun i hi k hk =>
    sep (o := .table) trivial (fun h => by rcases mem_writtenOwners.mp h with ⟨_, e, _⟩ | ⟨_, e, _⟩ <;> cases e) _
      (show 32 * i + k < 32 * L.count by omega)
  exact
    { flat_vaddr := fun rid hr => (hw.flat rid).vaddr.trans (hm.flat_vaddr rid hr)
      flat_size := fun rid hr => by rw [(hw.flat rid).size]; exact hm.flat_size rid hr
      rodata_vaddr := by
        have h0 := hm.rodata_vaddr
        rw [hw.rodata]
        by_cases hv : ver.lowerRodataVaddr = true
        · rw [ite_eq_left hv] at h0 ⊢; exact h0
        · rw [ite_eq_right hv] at h0 ⊢; exact (fld _ (by decide)).trans h0
      rodata_ro := by rw [hw.rodata]; exact hm.rodata_ro
      rodata_nowrap := by rw [hw.rodata]; exact hm.rodata_nowrap
      rodata_low := by rw [hw.rodata]; exact hm.rodata_low
      rodata_size := by rw [hw.rodata]; exact hm.rodata_size
      leave := fun e => hm.leave ((fld _ (by decide)).symm.trans e)
      flat_ptr := fun rid => (fld _ (by cases rid <;> decide)).trans (hm.flat_ptr rid)
      flat_len := fun rid => by rw [(hw.flat rid).size]; exact (fld _ (by cases rid <;> decide)).trans (hm.flat_len rid)
      flat_wptr := fun rid hr => (fld _ (by cases rid <;> decide)).trans (hm.flat_wptr rid hr)
      flat_wlen := fun rid hr => (fld _ (by cases rid <;> decide)).trans (hm.flat_wlen rid hr)
      flat_sync := fun rid k hk => by
        have hk' : k < (getRegion m rid).data.size := by rw [← (hw.flat rid).size]; exact hk
        by_cases hin : Owner.flat rid ∈ writtenOwners L m
        · exact (hit hin k (by rw [(newBytes_span hw hin).2.2]; exact hk')).trans (regionBytes_get _ _)
        · have hro : (getRegion m rid).writable = false := by
            cases hx : (getRegion m rid).writable with
            | false => rfl
            | true =>
              refine absurd (mem_writtenOwners.mpr (.inl ⟨rid, rfl, fun e => ?_, hx⟩)) hin
              subst e; exact absurd (hx.symm.trans hm.rodata_ro) (by decide)
          rw [(hw.flat rid).kept hro]
          exact (sep (o := .flat rid) trivial hin k hk').trans (hm.flat_sync rid k hk')
      flat_write := fun rid h => by
        rw [(hw.flat rid).size]
        exact spanPerm_frame hpk same.check (hm.flat_write rid ((hw.flat rid).writable.symm.trans h))
      ext_count := (fld _ (by decide)).trans hm.ext_count
      ext_ptr := (fld _ (by decide)).trans hm.ext_ptr
      ext_ptr_ne := hm.ext_ptr_ne
      ext_at := fun i hi => by
        obtain ⟨h1, h2, h3, h4⟩ := hm.ext_at i hi
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [← h1]; exact rd64_congr fun k hk => by rw [addr_add_add]; exact tab i hi k (by omega)
        · rw [← h2]; exact rd64_congr fun k hk => by rw [addr_add_add, addr_add_add]; exact tab i hi (8 + k) (by omega)
        · rw [← h3]; exact rd64_congr fun k hk => by rw [addr_add_add, addr_add_add]; exact tab i hi (16 + k) (by omega)
        · rw [← h4]; exact rd32_congr fun k hk => by rw [addr_add_add, addr_add_add]; exact tab i hi (24 + k) (by omega)
      ext_ok := hm.ext_ok.congr ⟨fun rid => ⟨(hw.flat rid).vaddr, (hw.flat rid).size, (hw.flat rid).writable⟩, hw.count,
        fun i hi => ⟨(hw.ext i hi).vaddr, (hw.ext i hi).size, (hw.ext i hi).writable⟩⟩
      ext_write := fun k hk h => spanPerm_frame hpk same.check (hm.ext_write k hk h)
      ext_sync := fun i hi k hk => by
        rw [hw.count] at hi
        have w := hw.ext i hi
        have hk' : k < (m.extRegions[i]!).data.size := by rw [← w.size]; exact hk
        by_cases hin : Owner.ext i ∈ writtenOwners L m
        · exact (hit hin k (by rw [(newBytes_span hw hin).2.2]; exact hk')).trans (regionBytes_get _ _)
        · have hd : (m'.extRegions[i]!).data = (m.extRegions[i]!).data := by
            refine Classical.byContradiction fun hne => ?_
            have hwr : (m.extRegions[i]!).writable = true := by
              cases hx : (m.extRegions[i]!).writable with
              | true => rfl
              | false => exact absurd (w.kept hx) hne
            exact hin (mem_writtenOwners.mpr (.inr ⟨i, rfl, hi, hwr, hp i hi hne⟩))
          rw [hd]
          exact (sep (o := .ext i) hi hin k hk').trans (hm.ext_sync i hi k hk')
      ext_sorted := fun i j h1 h2 => by
        rw [hw.count] at h2
        rw [(hw.ext i (by omega)).vaddr, (hw.ext i (by omega)).size, (hw.ext j h2).vaddr]; exact hm.ext_sorted i j h1 h2
      ext_nowrap := fun i hi => by
        rw [hw.count] at hi
        rw [(hw.ext i hi).vaddr, (hw.ext i hi).size]; exact hm.ext_nowrap i hi
      ext_flat_disj := fun i hi rid => by
        rw [hw.count] at hi
        have := hm.ext_flat_disj i hi rid
        unfold guestDisjoint at this ⊢
        rw [(hw.ext i hi).vaddr, (hw.ext i hi).size, (hw.flat rid).vaddr, (hw.flat rid).size]; exact this
      owned_canon := fun sp h => hm.owned_canon sp (owns sp h)
      owned_read := fun sp h => spanPerm_frame hpk same.check (hm.owned_read sp (owns sp h))
      owned_sep := fun sp h => hm.owned_sep sp (owns sp h)
      owned_nonnull := fun sp h => hm.owned_nonnull sp (owns sp h)
      apart := fun o o' h1 h2 hne => by rw [spans, spans]; exact hm.apart o o' (valid o h1) (valid o' h2) hne }

/-! ## 4. The answer -/

/-- A return from memory the host prepared is a return from the call. -/
theorem sysv_of_quiet {mem : ZellicX86.Memory} {t : State} (henv : EnvOk feat env s) (habi : CallAbi env s) (q : Quiet env s mem)
    (h : SysVReturn feat env (s.withMem mem) t) : SysVReturn feat env s t := by
  have hs := habi.ret_slot
  have hst := henv.stack_canon
  have hc := henv.code_canon
  have ht := ctx_top henv
  unfold HostSpan.canonicalLa48 la48UserLimit at hst hc
  exact
    { h with
      rip := h.rip.trans (rd64_congr fun k hk => by
        have e : (s.cpu.gpr.rsp.add k).toNat = s.cpu.gpr.rsp.toNat + k := add_toNat (by omega)
        show mem.readByte (s.cpu.gpr.rsp.add k) = _
        exact q.stack _ (by omega) (by omega))
      code := fun i hi => by
        obtain ⟨h1, h2⟩ := h.code i hi
        have e : (Addr.add env.code.base i).toNat = env.code.base.toNat + i := add_toNat (by omega)
        exact ⟨h1.trans (q.code _ (by omega) (by omega)), fun f p a => (h2 f p a).trans (q.same.check f p a _)⟩
      frames := fun a h1 h2 => (h.frames a h1 h2).trans (q.stack a (by omega) h2)
      env_ok := fun _ => h.env_ok (SameMap.envOk henv rfl q.same)
      tramp := fun hr => h.tramp (by
        have e : env.tramp (s.withMem mem).proc.mm.mem = env.tramp s.proc.mm.mem := rd64_congr fun k hk => by
          rw [addr_add_add]
          have e : (env.ctx.add (0xB0 + k)).toNat = env.ctx.toNat + (0xB0 + k) := add_toNat (by omega)
          exact q.ctx _ (by omega) (by omega) (by omega)
        exact ⟨by rw [e]; exact hr.ne, by rw [e]; exact hr.canon, by rw [e]; exact hr.out⟩) }

/-- **A host answers with any guest the syscall may leave**, for every guest the entry state may stand for. -/
theorem answer_exists_with {Q : HostLayout → Prop} (start : Q L)
    (step : ∀ {K}, Q K → ∀ i a, Q (moveAcct K i a))
    {hash : UInt32} {vm vm' : VmState} (he : SyscallEntry ver feat env L vm hash s) (hw : MemWrites vm.mem vm'.mem) (code : BitVec 32) :
    ∃ t L1, SysVReturn feat env s t ∧ env.exitCode t.proc.mm.mem = code ∧ CtxHolds env vm' t.proc.mm.mem ∧
      env.faultKind t.proc.mm.mem = 0 ∧ L1.flatPtr = L.flatPtr ∧ GuestMapped ver feat env L1 vm'.mem t ∧ L1.Servable feat env vm'.mem t ∧ Q L1 ∧
      t.proc.mm.mem.map = s.proc.mm.mem.map ∧ t.proc.sighand = s.proc.sighand ∧
      t.proc.signal = s.proc.signal ∧ t.thread.pending = s.thread.pending := by
  obtain ⟨L1, mem1, p⟩ := privatize he.env_ok he.mapped he.room
    (fun i => (vm'.mem.extRegions[i]!).data ≠ (vm.mem.extRegions[i]!).data) vm.mem.extRegions.size
  have henv1 : EnvOk feat env (s.withMem mem1) := SameMap.envOk he.env_ok rfl p.quiet.same
  obtain ⟨mem2, q2, hm2⟩ := written_mapped henv1 p.mapped hw fun i hi hne => p.done i hi hi hne
  have q := p.quiet.trans q2
  have henv2 : EnvOk feat env (s.withMem mem2) := SameMap.envOk he.env_ok rfl q.same
  have habi2 : CallAbi env (s.withMem mem2) := ⟨he.abi.rdi, he.abi.align, he.abi.ret_slot, he.abi.df⟩
  have ht := ctx_top he.env_ok
  refine ⟨answerState env vm' code (s.withMem mem2), L1, sysv_of_quiet he.env_ok he.abi q (answerState_sysv henv2 habi2),
    answerState_exitCode henv2, answerState_holds henv2, (answerState_faultKind henv2).trans (Eq.trans (rd32_congr fun k hk => ?_) he.kind), p.flat,
    answerState_mapped henv2 hm2, ?_, p.preserve start step,
    ((SameMap.refl henv2.noalias).write _ _).map.trans q.same.map, rfl, rfl, rfl⟩
  · rw [addr_add_add]
    have e : (env.ctx.add (0x104 + k)).toNat = env.ctx.toNat + (0x104 + k) := add_toNat (by omega)
    exact q.ctx _ (by omega) (by omega) (by omega)
  · refine p.room.frame rfl (fun f pk a x => ?_) (fun rid => (hw.flat rid).size) hw.count (fun i hi => (hw.ext i hi).size)
    exact (answerState_check henv2 f pk a x).trans (q2.same.check f pk a x)

theorem answer_exists {hash : UInt32} {vm vm' : VmState} (he : SyscallEntry ver feat env L vm hash s) (hw : MemWrites vm.mem vm'.mem) (code : BitVec 32) :
    ∃ t L1, SysVReturn feat env s t ∧ env.exitCode t.proc.mm.mem = code ∧ CtxHolds env vm' t.proc.mm.mem ∧
      env.faultKind t.proc.mm.mem = 0 ∧ L1.flatPtr = L.flatPtr ∧ GuestMapped ver feat env L1 vm'.mem t ∧ L1.Servable feat env vm'.mem t := by
  obtain ⟨t, l, a, b, c, d, e, f, g, -, -⟩ := answer_exists_with (Q := fun _ => True) trivial
    (fun _ _ _ => trivial) he (vm' := vm') hw code
  exact ⟨t, l, a, b, c, d, e, f, g⟩

#trjitt_verify_axioms answer_exists_with

/-! ## 5. The host -/

/-- **A host for every handler that writes guest memory.** -/
def memoryHost (ver : Version) (prof : Profile) (env : HostEnv) {sys : SyscallHandler} (hsys : MemorySyscalls sys) :
    HostCallContract ver prof env sys where
  call := fun s g t g' => specCall ver prof env sys s g t g' ∧ (CanServe ver prof.feat env s → env.exitCode t.proc.mm.mem = 0)
  canServe := CanServe ver prof.feat env
  sysv := fun h => h.1.1
  fault_sound := fun h he => h.1.2.1 _ _ _ _ _ he
  load_sound := fun h he => h.1.2.2.1 _ _ _ _ _ he
  load_live := fun _ he ok => (he.missed (he.mapped.ext_ok.loadHit ok)).elim
  fault_live := fun h _ _ hc => h.2 hc
  sys_sound := fun h he => h.1.2.2.2 _ _ _ he rfl
  returns := by
    intro s g h
    have apart : ∀ {L m vaddr width cu L' vm hash} {P : Prop}, FaultEntry ver prof.feat env L m vaddr width cu s →
        SyscallEntry ver prof.feat env L' vm hash s → P := fun h1 h2 => absurd (h1.kind.symm.trans h2.kind) (by decide)
    have apartL : ∀ {L m vaddr width cu L' vm hash} {P : Prop}, LoadFaultEntry ver prof.feat env L m vaddr width cu s →
        SyscallEntry ver prof.feat env L' vm hash s → P := fun h1 h2 => absurd (h1.kind.symm.trans h2.kind) (by decide)
    rcases h with hf0 | ⟨L0, vm0, hash0, he0, hg⟩
    · -- a store or load fault goes to the serving host
      obtain ⟨t, g', h1, h2⟩ := (servingHost ver prof env).returns (s := s) (g := g) (.inl hf0)
      refine ⟨t, g', ⟨h1.1, h1.2.1, h1.2.2.1, fun _ _ _ he _ => ?_⟩, h2⟩
      rcases hf0 with ⟨_, _, _, _, _, he0⟩ | ⟨_, _, _, _, _, he0⟩
      · exact apart he0 he
      · exact apartL he0 he
    · have nofault : ¬ CanServe ver prof.feat env s := fun ⟨_, _, _, _, _, he, _⟩ => apart he he0
      -- every guest this state may stand for gets the same answer
      have same : ∀ {L vm hash}, SyscallEntry ver prof.feat env L vm hash s → g = .of vm →
          SameReply (sys hash0 vm0) (sys hash vm) ∧ SameMem vm0.mem vm.mem ∧ L.flatPtr = L0.flatPtr := fun he hg' => by
        obtain ⟨hr, hc⟩ := he0.holds.agree he.holds
        rw [← UInt32.toBitVec_inj.mp (he0.id.symm.trans he.id)]
        have hm := sameMem_of_mapped he0.mapped he.mapped
        have hs := hg.symm.trans hg'
        exact ⟨hsys.visible hash0 vm0 _ he0.regs he.regs ⟨hr, hc, hm⟩ (congrArg HostSide.returnData hs) (congrArg HostSide.returnProgramId hs),
          hm, (agree_of_mapped he0.mapped he.mapped).flatPtr⟩
      have w0 := hsys.writes hash0 vm0 he0.regs
      cases ho : sys hash0 vm0 with
      | cont vm' =>
        rw [ho] at w0
        obtain ⟨t, L1, h1, h2, h3, h4, h5, h6, h7⟩ := answer_exists he0 (vm' := vm') w0 0
        refine ⟨t, .of vm', ⟨h1, fun _ _ _ _ _ he => apart he he0, fun _ _ _ _ _ he => apartL he he0,
          fun L vm hash he hg' => ?_⟩, fun h => absurd h nofault⟩
        obtain ⟨hs, -, hp⟩ := same he hg'
        rw [ho] at hs
        cases hv : sys hash vm with
        | halt c vm2 => rw [hv] at hs; exact hs.elim
        | cont vm2 =>
          rw [hv] at hs
          obtain ⟨⟨r1, r2, r3⟩, r4, r5⟩ := hs
          refine ⟨?_, fun vm3 h3' => ?_⟩
          · unfold SyscallResult
            rw [hv]
            refine ⟨h2, h3.of_agree r1 r2, .inl h4, L1, h6.same r3, fun _ => ?_, by rw [h5, hp], fun hk => ?_⟩
            · exact h7.frame rfl (fun _ _ _ _ => rfl) (fun rid => congrArg ByteArray.size (r3.region rid).data.symm)
                (congrArg Array.size r3.ext.symm) (fun i _ => by rw [r3.ext])
            · rw [h4] at hk; exact absurd hk (by decide)
          · rw [hv] at h3'
            cases h3'
            unfold HostSide.of
            rw [r4, r5]
      | halt c vm' =>
        rw [ho] at w0
        obtain ⟨hne, w0⟩ := w0
        obtain ⟨t, L1, h1, h2, h3, h4, h5, h6, -⟩ := answer_exists he0 (vm' := vm') w0 c.toUInt32.toBitVec
        refine ⟨t, g, ⟨h1, fun _ _ _ _ _ he => apart he he0, fun _ _ _ _ _ he => apartL he he0,
          fun L vm hash he hg' => ?_⟩, fun h => absurd h nofault⟩
        obtain ⟨hs, -, -⟩ := same he hg'
        rw [ho] at hs
        cases hv : sys hash vm with
        | cont vm2 => rw [hv] at hs; exact hs.elim
        | halt c2 vm2 =>
          rw [hv] at hs
          obtain ⟨rfl, r1, r2, r3⟩ := hs
          refine ⟨?_, fun vm3 h3' => by rw [hv] at h3'; cases h3'⟩
          unfold SyscallResult
          rw [hv]
          exact ⟨by rw [h2]; exact exitCode_toUInt32_ne_zero hne, fun _ => h2, h3.of_agree r1 r2, L1, h6.same r3⟩

theorem memoryHost_serves (ver : Version) (prof : Profile) (env : HostEnv) {sys : SyscallHandler} (hsys : MemorySyscalls sys) :
    ServesFaults (memoryHost ver prof env hsys) :=
  fun he hs hok => ⟨_, _, _, _, _, he, hs, hok⟩

end

#trjitt_verify_axioms sameMem_of_mapped
#trjitt_verify_axioms Private.pending_before
#trjitt_verify_axioms privatize
#trjitt_verify_axioms written_mapped
#trjitt_verify_axioms answer_exists
#trjitt_verify_axioms memoryHost
#trjitt_verify_axioms memoryHost_serves

end Trjitt.Backend.X64HostOracle
