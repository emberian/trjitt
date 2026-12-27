import Trjitt.Backend.TxPlacement
import Trjitt.Backend.X64AbiCall
import Trjitt.Backend.X64TxHost

/-!
# A C call on a transaction's memory

`txEntry` is the state in which the C caller enters the image for guest memory with contents in all four
regions and with further accounts (`GuestMem.extRegions`). The region table shows the accounts, whole or in pieces, each piece
read-only, writable, or writable and still copy-on-write. Every account that is copy-on-write
has spare memory. A `TxPlacement` says where everything lies, and `TxPlacement.Wf` asks little of it: spans in user space that do not
overlap, an aligned image and stack. `txEntry_call`: it is an `AbiCall`, so the whole-program theorems apply to it.
`txPlacement` is one such placement, for every transaction.
-/

namespace Trjitt.Backend.X64EntryLive

open ZellicX86
open Trjitt.Sbpf Trjitt.Ir
open Trjitt.Tactics Trjitt.Tactics.ZellicX86Sim Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Encoder Trjitt.Emit.X64Stepper Trjitt.Emit.MemAndCallSim
open Trjitt.Backend Trjitt.Backend.X64IsaLemmas Trjitt.Backend.TargetCfgSim
open Trjitt.Backend.X64HostOracle Trjitt.Backend.X64Adequacy Trjitt.Backend.X64Rel
open Trjitt.Backend.X64OpSimCall Trjitt.Backend.X64MemBetween

/-! ## 1. Placements -/

/-- **Where the host has everything**: the image, the context, the native stack, the flat regions and the table of accounts (`X64Abi`), each
    account, and for each account that is still copy-on-write the memory its private copy will take. -/
structure TxPlacement extends X64Abi where
  account : Nat → Addr
  /-- The entries of the region table. There are `extCount`. -/
  shows   : Nat → Show
  spare   : Nat → Addr

def TxPlacement.places (P : TxPlacement) : TxPlaces where
  flat := fun rid => match rid with
    | .rodata => P.rodataPtr | .stack => P.stackPtr | .heap => P.heapPtr | .input => P.inputPtr
  opened := P.opened
  table := P.extPtr
  account := P.account
  count := P.extCount
  shows := P.shows

def TxPlacement.spareSpan (P : TxPlacement) (m : GuestMem) (i : Nat) : HostSpan := ⟨P.spare i, (m.extRegions[i]!).data.size⟩

/-- Spare memory, for the accounts that need it. -/
def TxPlacement.spares (P : TxPlacement) (m : GuestMem) : List HostSpan :=
  ((List.range m.extRegions.size).filter P.places.pendingB).map (P.spareSpan m)

/-- Image, context and native stack. -/
def TxPlacement.own (P : TxPlacement) : List HostSpan := [P.codeSpan, P.ctxSpan, P.stackSpan]

/-- All the memory of the call. -/
def TxPlacement.spans (P : TxPlacement) (m : GuestMem) : List HostSpan :=
  P.own ++ ((owners m).map (P.places.span m) ++ P.spares m)

/-- Where the memory of the call lies, whatever the region table shows. -/
structure TxPlacement.Lies (P : TxPlacement) (cfg : AgaveConfig) (m : GuestMem) : Prop where
  /-- Everything is in user space, and nothing overlaps. -/
  canon        : ∀ sp ∈ P.spans m, sp.canonicalLa48
  apart        : (P.spans m).Pairwise HostSpan.disjoint
  /-- Whole pages for the image, and every branch reaches. -/
  codeAligned  : P.codeBase.toNat % 4096 = 0
  codePages    : P.codeLen % 4096 = 0
  codeReach    : P.codeLen < 2 ^ 31
  /-- The stack is aligned as at a C call, and has room for every nested call. -/
  stackAligned : (P.stackBase.toNat + P.stackDepth) % 16 = 8
  room         : StackRoom P.toX64Abi cfg
  retCanon     : P.retAddr.toNat < 2 ^ 47
  /-- The entry point for system calls is outside the image. -/
  tramp        : P.syscallTramp ≠ 0 ∧ P.syscallTramp.toNat + 1 < 2 ^ 47 ∧
    ¬ (P.codeBase.toNat ≤ P.syscallTramp.toNat ∧ P.syscallTramp.toNat < P.codeBase.toNat + P.codeLen)
  /-- What is not empty is not at address 0. -/
  nonnull      : ∀ o ∈ owners m, (P.places.span m o).len ≠ 0 → (P.places.span m o).base ≠ 0
  spareNe      : ∀ i, i < m.extRegions.size → P.places.pendingB i = true → P.spare i ≠ 0

/-- **A placement a host may choose** for guest memory `m` under the configuration `cfg`. -/
structure TxPlacement.Wf (P : TxPlacement) (cfg : AgaveConfig) (m : GuestMem) : Prop extends P.Lies cfg m where
  /-- The region table shows the accounts, whole or in pieces, and what is not open of the flat regions. -/
  table        : TableOk (P.places.layout m) m

section
variable {P : TxPlacement} {cfg : AgaveConfig} {m : GuestMem}

/-- The seven spans of `X64Abi` come first. -/
theorem TxPlacement.spans_eq : P.spans m = P.toX64Abi.spans (.ofMem m) ++
    (⟨P.extPtr, 32 * P.extCount⟩ :: ((List.range m.extRegions.size).map .ext).map (P.places.span m) ++ P.spares m) := by
  unfold TxPlacement.spans owners
  simp only [List.map_cons, List.cons_append]
  rfl

theorem TxPlacement.Wf.pair (h : P.Wf cfg m) : (P.own.Pairwise HostSpan.disjoint) ∧ (((owners m).map (P.places.span m)).Pairwise HostSpan.disjoint) ∧
    ((P.spares m).Pairwise HostSpan.disjoint) ∧ (∀ a ∈ (owners m).map (P.places.span m), ∀ b ∈ P.spares m, a.disjoint b) ∧
    ∀ a ∈ P.own, ∀ b, b ∈ (owners m).map (P.places.span m) ∨ b ∈ P.spares m → a.disjoint b := by
  obtain ⟨h1, h2, h3⟩ := List.pairwise_append.mp h.apart
  obtain ⟨h4, h5, h6⟩ := List.pairwise_append.mp h2
  exact ⟨h1, h4, h5, h6, fun a ha b hb => h3 a ha b (List.mem_append.mpr hb)⟩

theorem TxPlacement.Wf.placed (h : P.Wf cfg m) : Placed P.toX64Abi (.ofMem m) := by
  have hc := h.canon
  have ha := h.apart
  rw [TxPlacement.spans_eq] at hc ha
  have hp := List.pairwise_iff_getElem.mp (List.pairwise_append.mp ha).1
  refine ⟨fun i hi => hc _ (List.mem_append_left _ (List.getElem_mem hi)), fun i j hi hj hne => ?_⟩
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · exact hp i j hi hj hlt
  · exact (hp j i hj hi hgt).symm

/-- A placement that holds regions holds empty ones. -/
theorem placed_zero {a : X64Abi} {l : RegionLens} (h : Placed a l) : Placed a .zero := by
  have key : ∀ i (hi : i < 7), ((a.spans .zero)[i]'(by simpa using hi)).base = ((a.spans l)[i]'(by simpa using hi)).base ∧
      ((a.spans .zero)[i]'(by simpa using hi)).len ≤ ((a.spans l)[i]'(by simpa using hi)).len := by
    intro i hi
    have hc : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨rfl, ?_⟩ <;> first | exact Nat.le_refl _ | exact Nat.zero_le _
  refine ⟨fun i hi => ?_, fun i j hi hj hne => ?_⟩
  · have hi' : i < 7 := by simpa using hi
    have h1 := h.1 i (by simpa using hi')
    obtain ⟨k1, k2⟩ := key i hi'
    unfold HostSpan.canonicalLa48 at h1 ⊢
    rw [k1]; omega
  · have hi' : i < 7 := by simpa using hi
    have hj' : j < 7 := by simpa using hj
    have h1 := h.2 i j (by simpa using hi') (by simpa using hj') hne
    obtain ⟨k1, k2⟩ := key i hi'
    obtain ⟨k3, k4⟩ := key j hj'
    unfold HostSpan.disjoint at h1 ⊢
    rw [k1, k3]; omega

theorem TxPlacement.Wf.abi (h : P.Wf cfg m) : AbiWf P.toX64Abi :=
  ⟨h.codeAligned, h.codePages, h.codeReach, h.stackAligned, by have := h.room; unfold StackRoom at this; omega, h.retCanon, placed_zero h.placed⟩

end

/-! ## 2. The host's memory -/

/-- Every span with what it holds. Spare memory holds zeros. -/
def TxPlacement.contents (P : TxPlacement) (img : ByteArray) (vm : VmState) : List (HostSpan × (Nat → Byte)) :=
  [(P.codeSpan, fun i => (img.get! i).toBitVec), (P.ctxSpan, ctxByte P.toX64Abi vm), (P.stackSpan, stackByte P.toX64Abi)] ++
    (P.places.contents vm.mem ++ (P.spares vm.mem).map fun sp => (sp, fun _ => 0))

theorem TxPlacement.contents_spans (P : TxPlacement) (img : ByteArray) (vm : VmState) :
    (P.contents img vm).map Prod.fst = P.spans vm.mem := by
  simp [TxPlacement.contents, TxPlacement.spans, TxPlacement.own, TxPlaces.contents, Function.comp_def]

def txMem (P : TxPlacement) (img : ByteArray) (vm : VmState) : ZellicX86.Memory where
  map := mapOn ((P.spans vm.mem).map pageRun) fun p =>
    some (entryMapping (inPages (P.codeBase.toNat / 4096) (P.codeLen / 4096) p) p.toNat)
  backings := fun i => .priv fun off => lookupByte (P.contents img vm) (BitVec.ofNat 64 (i * 4096 + off.toNat))
  files := { page := fun _ _ => 0#8, size := fun _ => 0, denyWrite := fun _ => false, regular := fun _ => false }
  growsDown := []
  fresh := 2 ^ 52
  cover := (P.spans vm.mem).map pageRun
  covers := mapOn_covers

theorem txMem_noAlias (P : TxPlacement) (img : ByteArray) (vm : VmState) : X86PrivNoAlias (txMem P img vm) := by
  refine ⟨fun p m _ => ⟨_, rfl⟩, fun p1 p2 m1 m2 h1 h2 hb => ?_⟩
  simp only [txMem, mapOn] at h1 h2
  split at h1
  · split at h2
    · injection h1 with h1
      injection h2 with h2
      subst h1; subst h2
      exact BitVec.eq_of_toNat_eq hb
    · cases h2
  · cases h1

/-- **The state in which the C caller enters the image.** -/
def txEntry (P : TxPlacement) (img : ByteArray) (vm : VmState) : ZellicX86.State :=
  (abiEntry P.toX64Abi img 0 vm).withMem (txMem P img vm)

/-! ## 3. The call -/

section
variable {P : TxPlacement} {cfg : AgaveConfig} {img : ByteArray} {vm : VmState} {ver : Version}

theorem tx_map (hP : P.Wf cfg vm.mem) {sp : HostSpan} (hmem : sp ∈ P.spans vm.mem) {i : Nat} (hi : i < sp.len) :
    (txMem P img vm).map (pageOf (Addr.add sp.base i)) =
      some (entryMapping (inPages (P.codeBase.toNat / 4096) (P.codeLen / 4096) (pageOf (Addr.add sp.base i))) (pageOf (Addr.add sp.base i)).toNat) := by
  have hcan := hP.canon sp hmem
  unfold HostSpan.canonicalLa48 la48UserLimit at hcan
  simp only [txMem]
  unfold mapOn
  rw [ite_eq_left]
  refine inRuns_of_mem (List.mem_map_of_mem hmem) ?_
  rw [pageOf_toNat, addr_add_toNat _ _ (by omega)]
  have hne : sp.len ≠ 0 := by omega
  simp only [pageRun, hne, ↓reduceIte]
  omega

/-- Every span holds its contents. -/
theorem tx_byte (hP : P.Wf cfg vm.mem) {sp : HostSpan} {f : Nat → Byte} (h : (sp, f) ∈ P.contents img vm) {i : Nat} (hi : i < sp.len) :
    (txMem P img vm).readByte (Addr.add sp.base i) = f i := by
  have e := P.contents_spans img vm
  have hm : sp ∈ P.spans vm.mem := e ▸ List.mem_map_of_mem (f := Prod.fst) h
  unfold Memory.readByte
  rw [tx_map hP hm hi]
  show lookupByte (P.contents img vm) (BitVec.ofNat 64 ((pageOf (Addr.add sp.base i)).toNat * 4096 + (pageOffset (Addr.add sp.base i)).toNat)) = _
  rw [addr_of_page]
  exact lookupByte_of_mem (e ▸ hP.apart) h (hP.canon sp hm) hi

/-- On the seven spans of `abiEntry` nothing changed. -/
theorem tx_old (hP : P.Wf cfg vm.mem) {k : Nat} (hk : k < 7) {i : Nat} (hi : i < ((P.toX64Abi.spans (.ofMem vm.mem))[k]'(by simpa using hk)).len) :
    (∀ feat pk acc, (txMem P img vm).check feat pk acc (Addr.add ((P.toX64Abi.spans (.ofMem vm.mem))[k]'(by simpa using hk)).base i) =
        (entryMem P.toX64Abi img vm).check feat pk acc (Addr.add ((P.toX64Abi.spans (.ofMem vm.mem))[k]'(by simpa using hk)).base i)) ∧
      (txMem P img vm).readByte (Addr.add ((P.toX64Abi.spans (.ofMem vm.mem))[k]'(by simpa using hk)).base i) =
        (entryMem P.toX64Abi img vm).readByte (Addr.add ((P.toX64Abi.spans (.ofMem vm.mem))[k]'(by simpa using hk)).base i) := by
  have hmem : (P.toX64Abi.spans (.ofMem vm.mem))[k]'(by simpa using hk) ∈ P.toX64Abi.spans (.ofMem vm.mem) := List.getElem_mem _
  have h1 := tx_map (img := img) hP (P.spans_eq ▸ List.mem_append_left _ hmem) hi
  have h2 := entryMem_map P.toX64Abi img vm _ hmem (hP.placed.1 k (by simpa using hk)) i hi
  refine ⟨fun feat pk acc => by unfold Memory.check; rw [h1, h2]; rfl, ?_⟩
  rw [entryMem_readByte P.toX64Abi img vm _ _ h2, entryByte_span P.toX64Abi img vm hP.placed k hk i hi]
  refine tx_byte hP ?_ hi
  have e : ((P.toX64Abi.spans (.ofMem vm.mem))[k]'(by simpa using hk), ((entryContents P.toX64Abi img vm)[k]'(by rw [entryContents_length]; exact hk)).2) =
      (entryContents P.toX64Abi img vm)[k]'(by rw [entryContents_length]; exact hk) := by
    have hc : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  rw [e]
  have key : ∃ rest, P.contents img vm = entryContents P.toX64Abi img vm ++ rest := ⟨_, rfl⟩
  obtain ⟨rest, hr⟩ := key
  exact hr ▸ List.mem_append_left _ (List.getElem_mem _)

theorem TxPlacement.own_mem (P : TxPlacement) : (oracleEnv P.toX64Abi).ctxSpan ∈ P.own ∧ (oracleEnv P.toX64Abi).stack ∈ P.own ∧ (oracleEnv P.toX64Abi).code ∈ P.own :=
  ⟨.tail _ (.head _), .tail _ (.tail _ (.head _)), .head _⟩

/-- An access to guest data or to spare memory. -/
theorem tx_data (hP : P.Wf cfg vm.mem) {sp : HostSpan} (h : sp ∈ (owners vm.mem).map (P.places.span vm.mem) ∨ sp ∈ P.spares vm.mem)
    (feat : Features) {acc : Access} (hacc : acc ≠ .fetch) : X86SpanPerm feat (txEntry P img vm) sp acc := by
  intro i hi
  have hm : sp ∈ P.spans vm.mem := List.mem_append_right _ (List.mem_append.mpr h)
  have hcan := hP.canon sp hm
  have h1 := tx_map (img := img) hP hm hi
  rw [inPages_data P.toX64Abi hP.codeAligned hP.codePages sp (hP.pair.2.2.2.2 _ (by simp [TxPlacement.own]) sp h) hcan i hi] at h1
  refine ⟨HostSpan.canonicalLa48_implies_x86_canonical hcan feat.la57 hi, ?_⟩
  have hallow : (entryMapping false (pageOf (Addr.add sp.base i)).toNat).allows feat acc = true := by
    cases acc <;> first | exact absurd rfl hacc | simp [Mapping.allows, entryMapping]
  show (txMem P img vm).check feat 0#32 acc _ = none
  unfold Memory.check
  rw [h1]
  show (if feat.pku && pkeyDenies 0#32 0#4 acc then some AccessFault.pkey
        else if !(entryMapping false _).allows feat acc then some AccessFault.protection else none) = none
  rw [pkeyDenies_zero, hallow]
  simp

/-- An access of `abiEntry` to one of its spans works in `txEntry`. -/
theorem tx_perm (hP : P.Wf cfg vm.mem) {k : Nat} (hk : k < 7) {feat : Features} {acc : Access}
    (hp : X86SpanPerm feat (abiEntry P.toX64Abi img 0 vm) ((P.toX64Abi.spans (.ofMem vm.mem))[k]'(by simpa using hk)) acc) :
    X86SpanPerm feat (txEntry P img vm) ((P.toX64Abi.spans (.ofMem vm.mem))[k]'(by simpa using hk)) acc := by
  intro i hi
  obtain ⟨h3, h4⟩ := hp i hi
  exact ⟨h3, ((tx_old hP hk hi).1 _ _ _).trans h4⟩

theorem tx_pre (prof : Profile) (hP : P.Wf cfg vm.mem) (hs : img.size < P.codeLen) :
    AbiEntryPre prof P.toX64Abi img 0 vm (txEntry P img vm) := by
  have h := abiEntry_pre prof P.toX64Abi img 0 vm hP.abi hP.placed hs
  refine
    { env := ⟨h.env.imgFits, fun i hi => ?_, txMem_noAlias _ _ _, tx_perm hP (k := 1) (by decide) h.env.ctxR, tx_perm hP (k := 1) (by decide) h.env.ctxW,
        tx_perm hP (k := 2) (by decide) h.env.stackR, tx_perm hP (k := 2) (by decide) h.env.stackW, rfl, rfl, rfl⟩
      rip := rfl, rdi := rfl, rsp := rfl, ret := ?_, rbx := rfl, rbp := rfl, r12 := rfl, r13 := rfl, r14 := rfl, r15 := rfl
      ctx := ⟨fun k hk => ?_⟩ }
  · obtain ⟨h1, h2, h3⟩ := h.env.loaded i hi
    obtain ⟨c1, c2⟩ := tx_old (img := img) hP (k := 0) (by decide) (Nat.lt_trans hi hs)
    exact ⟨h1, (congrArg Option.isNone (c1 _ _ _)).trans h2, c2.trans h3⟩
  · refine Eq.trans (load64_congr fun k hk => ?_) h.ret
    show (txMem P img vm).readByte ((P.stackBase.add P.stackDepth).add k) = (entryMem P.toX64Abi img vm).readByte ((P.stackBase.add P.stackDepth).add k)
    rw [addr_add_add]
    exact (tx_old hP (k := 2) (by decide) (show P.stackDepth + k < P.stackDepth + 8 by omega)).2
  · refine Eq.trans (load64_congr fun j hj => ?_) (h.ctx.word k hk)
    show (txMem P img vm).readByte ((P.ctx.add (8 * k)).add j) = (entryMem P.toX64Abi img vm).readByte ((P.ctx.add (8 * k)).add j)
    rw [addr_add_add]
    exact (tx_old hP (k := 1) (by decide) (show 8 * k + j < 2328 by omega)).2

/-- What the owners hold. -/
theorem tx_owner (hP : P.Wf cfg vm.mem) {o : Owner} (ho : o.Valid vm.mem) {i : Nat} (hi : i < (P.places.span vm.mem o).len) :
    (txMem P img vm).readByte (Addr.add (P.places.span vm.mem o).base i) = P.places.byte vm.mem o i :=
  tx_byte hP (List.mem_append_right _ (List.mem_append_left _ (List.mem_map_of_mem (f := fun o => (P.places.span vm.mem o, P.places.byte vm.mem o)) (mem_owners.mpr ho)))) hi

/-- **Guest memory is mapped**, accounts included. -/
theorem tx_mapped (prof : Profile) (hm : TxMem ver vm.mem) (hP : P.Wf cfg vm.mem) :
    GuestMapped ver prof.feat (oracleEnv P.toX64Abi) (P.places.layout vm.mem) vm.mem (txEntry P img vm) := by
  have hctx := abiEntry_ctx P.toX64Abi img 0 vm hP.abi hP.placed
  have w : ∀ {k : Nat}, k < 35 → (oracleEnv P.toX64Abi).field64 (txEntry P img vm).proc.mm.mem (8 * k) = ctxWord P.toX64Abi vm k := by
    intro k hk
    refine Eq.trans (load64_congr fun j hj => ?_) (hctx.word k hk)
    show (txMem P img vm).readByte ((P.ctx.add (8 * k)).add j) = (entryMem P.toX64Abi img vm).readByte ((P.ctx.add (8 * k)).add j)
    rw [addr_add_add]
    exact (tx_old hP (k := 1) (by decide) (show 8 * k + j < 2328 by omega)).2
  have inOwn : ∀ {sp : HostSpan}, (P.places.layout vm.mem).Owns vm.mem sp → sp ∈ (owners vm.mem).map (P.places.span vm.mem) := by
    intro sp h
    obtain ⟨o, ho, rfl⟩ := TxPlaces.owner h
    exact List.mem_map_of_mem ho
  have can : ∀ {sp : HostSpan}, (P.places.layout vm.mem).Owns vm.mem sp → sp.canonicalLa48 := fun h =>
    hP.canon _ (List.mem_append_right _ (List.mem_append_left _ (inOwn h)))
  have tab : ∀ i, i < P.extCount → ∀ k, k < 32 → (txMem P img vm).readByte (Addr.add P.extPtr (32 * i + k)) =
      (entryWord (P.places.entry vm.mem i) (k / 8) >>> (8 * (k % 8))).setWidth 8 := fun i hi k hk =>
    (tx_owner hP (o := .table) trivial (show 32 * i + k < 32 * P.extCount by omega)).trans (TxPlaces.table_byte hk)
  have word : ∀ i, i < P.extCount → ∀ q, q < 4 → load64 (txMem P img vm) ((Addr.add P.extPtr (32 * i)).add (8 * q)) = entryWord (P.places.entry vm.mem i) q := by
    intro i hi q hq
    refine load64_of_bytes _ _ _ fun j hj => ?_
    rw [addr_add_add, addr_add_add, tab i hi (8 * q + j) (by omega)]
    have e1 : (8 * q + j) / 8 = q := by omega
    have e2 : (8 * q + j) % 8 = j := by omega
    rw [e1, e2]
  have hdat : ∀ {o : Owner}, o.Valid vm.mem → ∀ {acc : Access}, acc ≠ .fetch → X86SpanPerm prof.feat (txEntry P img vm) (P.places.span vm.mem o) acc := fun ho _ hacc =>
    tx_data hP (.inl (List.mem_map_of_mem (mem_owners.mpr ho))) _ hacc
  refine
    { flat_vaddr := fun rid hr => ?_
      flat_size := fun rid _ => hm.size rid
      rodata_vaddr := ?_
      rodata_ro := hm.ro
      rodata_nowrap := Nat.le_trans hm.low (by decide)
      rodata_low := hm.low
      rodata_size := hm.size .rodata
      flat_ptr := fun rid => ?_
      flat_len := fun rid => ?_
      flat_wptr := fun rid hr => ?_
      flat_wlen := fun rid hr => ?_
      flat_sync := fun rid i hi => tx_owner hP (o := .flat rid) trivial hi
      flat_write := fun rid _ => hdat (o := .flat rid) trivial (by decide)
      ext_count := w (k := 34) (by decide)
      ext_ptr := w (k := 33) (by decide)
      ext_ptr_ne := fun hn => hP.nonnull .table (mem_owners.mpr trivial) (show 32 * P.extCount ≠ 0 from fun h => hn (show P.extCount = 0 by omega))
      ext_at := fun i hi => ?_
      ext_ok := hP.table
      ext_write := fun k hk hf => ?_
      ext_sync := fun i hi k hk => tx_owner hP (o := .ext i) hi hk
      ext_sorted := hm.sorted
      ext_nowrap := hm.nowrap
      ext_flat_disj := hm.apart
      leave := fun e => answers_of_word (vm := vm) ((w (k := 24) (by decide)).symm.trans e)
      owned_canon := fun _ h => can h
      owned_read := fun sp h => tx_data hP (.inl (inOwn h)) _ (by decide)
      owned_sep := fun sp h => ?_
      owned_nonnull := fun sp h => ?_
      apart := TxPlaces.apart_of hP.pair.2.1 }
  · cases rid with
    | rodata => exact absurd rfl hr
    | stack => exact hm.stack
    | heap => exact hm.heap
    | input => exact hm.input
  · by_cases hv : ver.lowerRodataVaddr = true
    · rw [ite_eq_left hv]; exact hm.rodata hv
    · rw [ite_eq_right hv]; exact w (k := 21) (by decide)
  · cases rid with
    | rodata => exact w (k := 13) (by decide)
    | stack => exact w (k := 15) (by decide)
    | heap => exact w (k := 17) (by decide)
    | input => exact w (k := 19) (by decide)
  · cases rid with
    | rodata => exact w (k := 14) (by decide)
    | stack => exact w (k := 16) (by decide)
    | heap => exact w (k := 18) (by decide)
    | input => exact w (k := 20) (by decide)
  · cases rid with
    | rodata => exact absurd rfl hr
    | stack => exact w (k := 25) (by decide)
    | heap => exact w (k := 27) (by decide)
    | input => exact w (k := 29) (by decide)
  · cases rid with
    | rodata => exact absurd rfl hr
    | stack => exact w (k := 26) (by decide)
    | heap => exact w (k := 28) (by decide)
    | input => exact w (k := 30) (by decide)
  · have w0 := word i hi 0 (by decide)
    rw [show ∀ x : Addr, x.add (8 * 0) = x from fun x => BitVec.add_zero x] at w0
    refine ⟨w0, word i hi 1 (by decide), word i hi 2 (by decide), ?_⟩
    show ofBytesLE 32 (readBytes (txMem P img vm) ((Addr.add P.extPtr (32 * i)).add 24) 4) = _
    have hb : readBytes (txMem P img vm) ((Addr.add P.extPtr (32 * i)).add 24) 4 = toBytesLE (P.places.entry vm.mem i).flags 4 := by
      apply List.ext_getElem
      · simp [readBytes, byteAddrs, toBytesLE]
      · intro j h1 h2
        have hj : j < 4 := by simpa [readBytes, byteAddrs] using h1
        simp only [readBytes, byteAddrs, toBytesLE, List.getElem_map, List.getElem_range]
        rw [addr_add_add, addr_add_add, tab i hi (24 + j) (by omega)]
        have e1 : (24 + j) / 8 = 3 := by omega
        have e2 : (24 + j) % 8 = j := by omega
        rw [e1, e2]
        show (((P.places.entry vm.mem i).flags.setWidth 64) >>> (8 * j)).setWidth 8 = _
        apply BitVec.eq_of_getLsbD_eq
        intro b hb
        simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]
        have : 8 * j + b < 64 := by omega
        simp [this, hb]
    rw [hb]
    exact ofBytesLE_toBytesLE_32 _
  · -- a direct entry lies in the span of the region it shows
    have hh := hP.table.home k hk
    have p := hP.table.piece k hk
    have hle := p.lo
    have hhi := p.hi
    have hs := hdat (o := (P.places.layout vm.mem).home k) hh.1 (acc := .write) (by decide)
    rw [← TxPlaces.span_eq, span_of_ne hh.2.1] at hs
    rw [p.host]
    intro i hi
    have hi : i < ((P.places.layout vm.mem).ext k).len.toNat := hi
    have := hs (((P.places.layout vm.mem).ext k).vmAddr.toNat - (regionOf vm.mem ((P.places.layout vm.mem).home k)).vaddr.toNat + i) (by dsimp only; omega)
    dsimp only at this ⊢
    rw [addr_add_add]; exact this
  · have sep := fun a (ha : a ∈ P.own) => (hP.pair.2.2.2.2 a ha sp (.inl (inOwn h))).symm
    exact ⟨sep _ P.own_mem.1, sep _ P.own_mem.2.1, sep _ P.own_mem.2.2⟩
  · obtain ⟨o, ho, rfl⟩ := TxPlaces.owner h
    exact hP.nonnull o ho

/-- Every account that is copy-on-write has memory to move to. -/
theorem tx_room (prof : Profile) (hP : P.Wf cfg vm.mem) :
    (P.places.layout vm.mem).Servable prof.feat (oracleEnv P.toX64Abi) vm.mem (txEntry P img vm) := by
  have sm : ∀ i, i < vm.mem.extRegions.size → (P.places.layout vm.mem).Pending i → P.spareSpan vm.mem i ∈ P.spares vm.mem := fun i hi hf =>
    List.mem_map_of_mem (List.mem_filter.mpr ⟨List.mem_range.mpr hi, TxPlaces.pendingB_iff.mpr hf⟩)
  obtain ⟨-, -, p3, p4, p5⟩ := hP.pair
  refine ⟨P.spareSpan vm.mem, fun i hi hf => ?_, fun i j hi hj hne h1 h2 => ?_⟩
  · have hs := sm i hi hf
    have sep := fun a (ha : a ∈ P.own) => (p5 a ha _ (.inr hs)).symm
    refine ⟨rfl, hP.canon _ (List.mem_append_right _ (List.mem_append_right _ hs)),
      hP.spareNe i hi (TxPlaces.pendingB_iff.mpr hf), tx_data hP (.inr hs) _ (by decide), tx_data hP (.inr hs) _ (by decide),
      ⟨sep _ P.own_mem.1, sep _ P.own_mem.2.1, sep _ P.own_mem.2.2⟩, fun sp' h => ?_⟩
    obtain ⟨o, ho, rfl⟩ := TxPlaces.owner h
    exact (p4 _ (List.mem_map_of_mem ho) _ hs).symm
  · exact pairwise_apart (R := fun a b => (P.spareSpan vm.mem a).disjoint (P.spareSpan vm.mem b)) (fun _ _ h => h.symm) (List.pairwise_map.mp p3)
      (List.mem_filter.mpr ⟨List.mem_range.mpr hi, TxPlaces.pendingB_iff.mpr h1⟩) (List.mem_filter.mpr ⟨List.mem_range.mpr hj, TxPlaces.pendingB_iff.mpr h2⟩) hne

/-- **`txEntry` is a C call**, in every placement, for every image shorter than the room for it. -/
theorem txEntry_call {prof : Profile} (hm : TxMem ver vm.mem) (hP : P.Wf cfg vm.mem) (hs : img.size < P.codeLen) :
    AbiCall prof P.toX64Abi img ver cfg vm (txEntry P img vm) where
  wf := hP.abi
  room := hP.room
  pre := tx_pre prof hP hs
  df := rfl
  codeR := tx_perm hP (k := 0) (by decide) (abiEntry_codeR prof.feat _ img 0 vm hP.abi)
  placed := hP.placed
  memory := ⟨P.places.layout vm.mem, ⟨rfl, rfl, rfl, rfl⟩, tx_mapped prof hm hP, tx_room prof hP⟩
  tramp := by
    have e : (oracleEnv P.toX64Abi).tramp (txEntry P img vm).proc.mm.mem = P.syscallTramp := (tx_pre prof hP hs).ctx.word 22 (by decide)
    obtain ⟨h1, h2, h3⟩ := hP.tramp
    refine ⟨by rw [e]; exact h1, ?_, by rw [e]; exact h3⟩
    rw [e]
    have := HostSpan.canonicalLa48_implies_x86_canonical (sp := ⟨P.syscallTramp, 1⟩) h2 prof.feat.la57 (i := 0) Nat.zero_lt_one
    rwa [show Addr.add P.syscallTramp 0 = P.syscallTramp from BitVec.add_zero _] at this

end

/-! ## 4. A placement for every transaction -/

/-- `callAbi` with room for every region, the table at `2^43` with an entry for each account, and the accounts and their spare memory above.
    `cow` says which writable accounts are still copy-on-write when the image is called. -/
def txPlacement (D : Nat) (m : GuestMem) (cow : Nat → Bool) : TxPlacement :=
  { callAbi D with
    heapPtr := BitVec.ofNat 64 (2 ^ 41), inputPtr := BitVec.ofNat 64 (2 ^ 42), extPtr := BitVec.ofNat 64 (2 ^ 43), extCount := m.extRegions.size, shows := wholeShow m cow
    account := fun i => BitVec.ofNat 64 (2 ^ 44 + i * 2 ^ 33), spare := fun i => BitVec.ofNat 64 (2 ^ 45 + i * 2 ^ 33) }

theorem txPlacement_wf {cfg : AgaveConfig} {ver : Version} {m : GuestMem} (hD : cfg.maxCallDepth < 2 ^ 31) (hm : TxMem ver m) (cow : Nat → Bool) :
    (txPlacement cfg.maxCallDepth m cow).Wf cfg m := by
  have hn := hm.count
  have s1 : m.rodata.data.size ≤ 2 ^ 32 := hm.size .rodata
  have s2 : m.stack.data.size ≤ 2 ^ 32 := hm.size .stack
  have s3 : m.heap.data.size ≤ 2 ^ 32 := hm.size .heap
  have s4 : m.input.data.size ≤ 2 ^ 32 := hm.size .input
  -- the spans in order: eight below `2^44`, the accounts below `2^45`, spare memory above
  have low : ∀ sp ∈ (txPlacement cfg.maxCallDepth m cow).toX64Abi.spans (.ofMem m) ++ [(⟨BitVec.ofNat 64 (2 ^ 43), 32 * m.extRegions.size⟩ : HostSpan)],
      sp.base.toNat + sp.len ≤ 2 ^ 44 := by
    simp only [X64Abi.spans, X64Abi.codeSpan, X64Abi.ctxSpan, X64Abi.stackSpan, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · show 2 ^ 32 + (2 ^ 31 - 4096) ≤ _; omega
    · show 2 ^ 33 + 2328 ≤ _; omega
    · show 2 ^ 34 + (112 * cfg.maxCallDepth + 4088 + 8) ≤ _; omega
    · show 2 ^ 39 + m.rodata.data.size ≤ _; omega
    · show 2 ^ 40 + m.stack.data.size ≤ _; omega
    · show 2 ^ 41 + m.heap.data.size ≤ _; omega
    · show 2 ^ 42 + m.input.data.size ≤ _; omega
    · show 2 ^ 43 + 32 * m.extRegions.size ≤ _; omega
  have lowp : ((txPlacement cfg.maxCallDepth m cow).toX64Abi.spans (.ofMem m) ++ [(⟨BitVec.ofNat 64 (2 ^ 43), 32 * m.extRegions.size⟩ : HostSpan)]).Pairwise
      fun (p q : HostSpan) => p.base.toNat + p.len ≤ q.base.toNat := by
    have b0 : (txPlacement cfg.maxCallDepth m cow).codeBase.toNat = 2 ^ 32 := rfl
    have b1 : (txPlacement cfg.maxCallDepth m cow).ctx.toNat = 2 ^ 33 := rfl
    have b2 : (txPlacement cfg.maxCallDepth m cow).stackBase.toNat = 2 ^ 34 := rfl
    have b3 : (txPlacement cfg.maxCallDepth m cow).rodataPtr.toNat = 2 ^ 39 := rfl
    have b4 : (txPlacement cfg.maxCallDepth m cow).stackPtr.toNat = 2 ^ 40 := rfl
    have b5 : (txPlacement cfg.maxCallDepth m cow).heapPtr.toNat = 2 ^ 41 := rfl
    have b6 : (txPlacement cfg.maxCallDepth m cow).inputPtr.toNat = 2 ^ 42 := rfl
    have b7 : (BitVec.ofNat 64 (2 ^ 43)).toNat = 2 ^ 43 := rfl
    have l0 : (txPlacement cfg.maxCallDepth m cow).codeLen = 2 ^ 31 - 4096 := rfl
    have l2 : (txPlacement cfg.maxCallDepth m cow).stackDepth = 112 * cfg.maxCallDepth + 4088 := rfl
    simp only [X64Abi.spans, X64Abi.codeSpan, X64Abi.ctxSpan, X64Abi.stackSpan, RegionLens.ofMem, List.cons_append, List.nil_append, List.pairwise_cons, List.mem_cons, List.not_mem_nil,
      or_false, forall_eq_or_imp, forall_eq, List.Pairwise.nil, false_implies, implies_true, and_true, b0, b1, b2, b3, b4, b5, b6, b7, l0, l2]
    omega
  have ext : ∀ i, i < m.extRegions.size → ((txPlacement cfg.maxCallDepth m cow).places.span m (.ext i)).base.toNat = 2 ^ 44 + i * 2 ^ 33 ∧
      ((txPlacement cfg.maxCallDepth m cow).places.span m (.ext i)).len ≤ 2 ^ 32 := fun i hi => ⟨two_pow_toNat (by omega), hm.extLen i hi⟩
  have spr : ∀ i, i < m.extRegions.size → ((txPlacement cfg.maxCallDepth m cow).spareSpan m i).base.toNat = 2 ^ 45 + i * 2 ^ 33 ∧
      ((txPlacement cfg.maxCallDepth m cow).spareSpan m i).len ≤ 2 ^ 32 := fun i hi => ⟨two_pow_toNat (by omega), hm.extLen i hi⟩
  have eqs : (txPlacement cfg.maxCallDepth m cow).spans m =
      ((txPlacement cfg.maxCallDepth m cow).toX64Abi.spans (.ofMem m) ++ [(⟨BitVec.ofNat 64 (2 ^ 43), 32 * m.extRegions.size⟩ : HostSpan)]) ++
        (((List.range m.extRegions.size).map .ext).map ((txPlacement cfg.maxCallDepth m cow).places.span m) ++
          (txPlacement cfg.maxCallDepth m cow).spares m) := by
    rw [TxPlacement.spans_eq]; simp; exact ⟨rfl, rfl⟩
  have hr : (List.range m.extRegions.size).Pairwise (· < ·) := List.pairwise_lt_range
  refine
    { canon := ?_, apart := ?_, codeAligned := show 2 ^ 32 % 4096 = 0 by omega, codePages := show (2 ^ 31 - 4096) % 4096 = 0 by omega
      codeReach := show 2 ^ 31 - 4096 < 2 ^ 31 by omega, stackAligned := show (2 ^ 34 + (112 * cfg.maxCallDepth + 4088)) % 16 = 8 by omega
      room := show 264 + 112 * cfg.maxCallDepth + 304 ≤ 112 * cfg.maxCallDepth + 4088 by omega, retCanon := show 0x500000 < 2 ^ 47 by omega
      tramp := ⟨show (0x500000#64 : BitVec 64) ≠ 0 by decide, show 0x500000 + 1 < 2 ^ 47 by omega, show ¬ (2 ^ 32 ≤ 0x500000 ∧ _) by omega⟩
      nonnull := ?_, spareNe := ?_, table := whole_table hm cow (fun _ => Nat.le_refl _) rfl fun _ _ => rfl }
  · intro sp h
    rw [eqs] at h
    unfold HostSpan.canonicalLa48 la48UserLimit
    rcases List.mem_append.mp h with h | h
    · have := low sp h; omega
    rcases List.mem_append.mp h with h | h
    · obtain ⟨o, ho, rfl⟩ := List.mem_map.mp h
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ho
      have hi := List.mem_range.mp hi
      have := ext i hi; omega
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
      have hi := List.mem_range.mp (List.mem_filter.mp hi).1
      have := spr i hi; omega
  · rw [eqs]
    refine List.pairwise_append.mpr ⟨lowp.imp fun h => .inl h, List.pairwise_append.mpr ⟨?_, ?_, ?_⟩, ?_⟩
    · refine List.pairwise_map.mpr (List.pairwise_map.mpr (hr.imp_of_mem fun {i j} hi hj hij => .inl ?_))
      have := ext i (List.mem_range.mp hi)
      have := ext j (List.mem_range.mp hj)
      omega
    · refine List.pairwise_map.mpr ((hr.filter _).imp_of_mem fun {i j} hi hj hij => .inl ?_)
      have := spr i (List.mem_range.mp (List.mem_filter.mp hi).1)
      have := spr j (List.mem_range.mp (List.mem_filter.mp hj).1)
      omega
    · intro a ha b hb
      obtain ⟨o, ho, rfl⟩ := List.mem_map.mp ha
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ho
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hb
      have := ext i (List.mem_range.mp hi)
      have := spr j (List.mem_range.mp (List.mem_filter.mp hj).1)
      have := List.mem_range.mp hi
      exact .inl (by omega)
    · intro a ha b hb
      have := low a ha
      refine .inl ?_
      rcases List.mem_append.mp hb with hb | hb
      · obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hb
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ho
        have := ext i (List.mem_range.mp hi); omega
      · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hb
        have := spr j (List.mem_range.mp (List.mem_filter.mp hj).1); omega
  · intro o ho _
    cases o with
    | flat rid =>
      cases rid with
      | rodata => show BitVec.ofNat 64 (2 ^ 39) ≠ 0; decide
      | stack => show BitVec.ofNat 64 (2 ^ 40) ≠ 0; decide
      | heap => show BitVec.ofNat 64 (2 ^ 41) ≠ 0; decide
      | input => show BitVec.ofNat 64 (2 ^ 42) ≠ 0; decide
    | table => show BitVec.ofNat 64 (2 ^ 43) ≠ 0; decide
    | ext i =>
      intro e
      have := (ext i (mem_owners.mp ho)).1
      rw [e] at this
      have h0 : (0 : BitVec 64).toNat = 0 := rfl
      omega
  · intro i hi _ e
    have := (spr i hi).1
    rw [show ((txPlacement cfg.maxCallDepth m cow).spareSpan m i).base = 0 from e] at this
    have h0 : (0 : BitVec 64).toNat = 0 := rfl
    omega

/-- Whether the image may answer memory system calls itself changes nothing about a placement. -/
theorem TxPlacement.Wf.answering {P : TxPlacement} {cfg : AgaveConfig} {m : GuestMem} (h : P.Wf cfg m) (b : Bool) :
    TxPlacement.Wf { P with answers := b } cfg m :=
  ⟨⟨h.canon, h.apart, h.codeAligned, h.codePages, h.codeReach, h.stackAligned, h.room, h.retCanon, h.tramp, h.nonnull, h.spareNe⟩, h.table⟩

/-- The default placement disables in-image answers to memory syscalls. -/
theorem txPlacement_answers_eq_false {D : Nat} {m : GuestMem} {cow : Nat → Bool} :
    (txPlacement D m cow).answers = false := rfl

open X64CallKit X64MemRoutine in
/-- From the gate of a mapped call in the default placement, execution reaches the
    trampoline at `F + 1662`. This stops before the host callback. -/
theorem txPlacement_host_dispatch {D : Nat} {m : GuestMem} {cow : Nat → Bool}
    {prof : Profile} {ver : Version} {L : HostLayout} {mem : GuestMem}
    {img : ByteArray} {off : UInt32 → Nat} {q F : Nat} {s0 s : State}
    {g : Gprs} {FF : List Fact} {w : BitVec 64}
    (z : RunIn prof (txPlacement D m cow).toX64Abi img (q + 24) s0)
    (h : CS (txPlacement D m cow).toX64Abi q (q + 24) true s0 F g FF s)
    (hm : GuestMapped ver prof.feat (oracleEnv (txPlacement D m cow).toX64Abi) L mem s)
    (hsp : g.get rsp = (txPlacement D m cow).stackBase.add (q + 16))
    (h1 : Fact.w64 (.stk (q + 32)) (txPlacement D m cow).ctx ∈ FF)
    (h2 : Fact.w64 (.ctx 0xC0) w ∈ FF)
    (hg : ItemsAt img off F (gateItems 1643)) (hF : F + 1662 < img.size) :
    ExecReach prof s (CS (txPlacement D m cow).toX64Abi q (q + 24) true s0 (F + 1662) (g.set rdx (txPlacement D m cow).toX64Abi.ctx) FF) := by
  have hw : (oracleEnv (txPlacement D m cow).toX64Abi).field64 s.proc.mm.mem 0xC0 = w := (h.held _ h2).2
  have hn : w ≠ memLeaveWord := fun e =>
    Bool.noConfusion (txPlacement_answers_eq_false (D := D) (m := m) (cow := cow) |>.symm.trans (hm.leave (hw.trans e)))
  have run := gate_run z h hsp h1 h2 hg hF
  rwa [ite_eq_right hn] at run

/-- A writable one-byte account beyond all four flat regions. -/
theorem one_byte_txMem (ver : Version) :
    ∃ m : GuestMem, TxMem ver m ∧ m.extRegions.size = 1 ∧ (m.extRegions[0]!).data.size = 1 := by
  let m : GuestMem :=
    ⟨⟨0, ⟨#[]⟩, false⟩, ⟨0x200000000, ⟨#[]⟩, true⟩, ⟨0x300000000, ⟨#[]⟩, true⟩,
     ⟨0x400000000, ⟨#[]⟩, true⟩, #[⟨0x400001000, ⟨#[42]⟩, true⟩]⟩
  refine ⟨m, ⟨fun _ => rfl, ?_, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩, rfl, rfl⟩
  · change 0 + 0 ≤ 2 * 2 ^ 32
    decide
  · intro rid
    cases rid <;> exact Nat.zero_le _
  · change 1 ≤ 2048
    decide
  · intro i hi
    change i < 1 at hi
    obtain rfl : i = 0 := by omega
    change 1 ≤ 2 ^ 32
    decide
  · intro i j hij hj
    change j < 1 at hj
    omega
  · intro i hi
    change i < 1 at hi
    obtain rfl : i = 0 := by omega
    change 0x400001000 + 1 ≤ 2 ^ 64
    decide
  · intro i hi rid
    change i < 1 at hi
    obtain rfl : i = 0 := by omega
    right
    cases rid <;> decide +kernel

/-- On a real account both choices of the flag are well formed. The standard
    placement selects the host even when the account is copy-on-write. -/
theorem txPlacement_wf_false (ver : Version) :
    ∃ m : GuestMem, TxMem ver m ∧ m.extRegions.size = 1 ∧ (m.extRegions[0]!).data.size = 1 ∧
      let cfg := AgaveConfig.forVersion ver
      let P := txPlacement cfg.maxCallDepth m (fun _ => true)
      P.Wf cfg m ∧ P.answers = false ∧
      ∃ Q : TxPlacement, Q = { P with answers := true } ∧ Q.Wf cfg m ∧ Q.answers = true := by
  obtain ⟨m, hm, hc, hl⟩ := one_byte_txMem ver
  let cfg := AgaveConfig.forVersion ver
  have h := txPlacement_wf (cfg := cfg) (show 64 < 2 ^ 31 by decide)
    hm (fun _ => true)
  exact ⟨m, hm, hc, hl, h, txPlacement_answers_eq_false (D := cfg.maxCallDepth) (m := m) (cow := fun _ => true), _, rfl, h.answering true, rfl⟩

#trjitt_verify_axioms txPlacement_wf_false
#trjitt_verify_axioms txPlacement_answers_eq_false
#trjitt_verify_axioms txPlacement_host_dispatch
#trjitt_verify_axioms tx_mapped
#trjitt_verify_axioms tx_room
#trjitt_verify_axioms txEntry_call
#trjitt_verify_axioms txPlacement_wf

end Trjitt.Backend.X64EntryLive
