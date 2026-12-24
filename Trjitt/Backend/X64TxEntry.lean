import Trjitt.Backend.X64AbiCall
import Trjitt.Backend.X64TxHost

/-!
# A C call on a transaction's memory

`txEntry` is the state in which the C caller enters the image for guest memory with contents in all four
regions and with further accounts (`GuestMem.extRegions`). Each account has an entry in the region table:
read-only, writable, or writable and still copy-on-write, as `cow` says. Every account that is copy-on-write
has spare memory. `txEntry_call`: it is an `AbiCall`, so the whole-program theorems apply to it.
-/

namespace Trjitt.Backend.X64EntryLive

open ZellicX86
open Trjitt.Sbpf Trjitt.Ir
open Trjitt.Tactics Trjitt.Tactics.ZellicX86Sim Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Encoder Trjitt.Emit.X64Stepper Trjitt.Emit.MemAndCallSim
open Trjitt.Backend Trjitt.Backend.X64IsaLemmas Trjitt.Backend.TargetCfgSim
open Trjitt.Backend.X64HostOracle Trjitt.Backend.X64Adequacy Trjitt.Backend.X64Rel
open Trjitt.Backend.X64OpSimCall Trjitt.Backend.X64MemBetween

/-! ## 1. The memory of a transaction -/

/-- **Guest memory as the C API takes it.** Accounts are sorted, apart from each other and from the flat regions, and
    at most 4 GiB each. -/
structure TxMem (ver : Version) (m : GuestMem) : Prop where
  rodata : ver.lowerRodataVaddr = true → m.rodata.vaddr = 0
  low    : m.rodata.vaddr.toNat + m.rodata.data.size ≤ 2 * 2 ^ 32
  ro     : m.rodata.writable = false
  stack  : m.stack.vaddr = 0x200000000
  heap   : m.heap.vaddr = 0x300000000
  input  : m.input.vaddr = 0x400000000
  size   : ∀ rid, (getRegion m rid).data.size ≤ 2 ^ 32
  count  : m.extRegions.size ≤ 2048
  extLen : ∀ i, i < m.extRegions.size → (m.extRegions[i]!).data.size ≤ 2 ^ 32
  sorted : ∀ i j, i < j → j < m.extRegions.size →
    (m.extRegions[i]!).vaddr.toNat + (m.extRegions[i]!).data.size ≤ (m.extRegions[j]!).vaddr.toNat
  nowrap : ∀ i, i < m.extRegions.size → (m.extRegions[i]!).vaddr.toNat + (m.extRegions[i]!).data.size ≤ 2 ^ 64
  apart  : ∀ i, i < m.extRegions.size → ∀ rid, guestDisjoint (m.extRegions[i]!) (getRegion m rid)

/-- `callAbi` with room for every region, and the region table of `n` accounts at `2^43`. -/
def txAbi (D n : Nat) : X64Abi :=
  { callAbi D with
    heapPtr := BitVec.ofNat 64 (2 ^ 41), inputPtr := BitVec.ofNat 64 (2 ^ 42), extPtr := BitVec.ofNat 64 (2 ^ 43), extCount := n }

theorem txAbi_placed (D n : Nat) (l : RegionLens) (hD : D < 2 ^ 31) (h1 : l.rodata ≤ 2 ^ 32) (h2 : l.stack ≤ 2 ^ 32) (h3 : l.heap ≤ 2 ^ 32)
    (h4 : l.input ≤ 2 ^ 32) : Placed (txAbi D n) l := by
  have b0 : (txAbi D n).codeBase.toNat = 2 ^ 32 := rfl
  have b1 : (txAbi D n).ctx.toNat = 2 ^ 33 := rfl
  have b2 : (txAbi D n).stackBase.toNat = 2 ^ 34 := rfl
  have b3 : (txAbi D n).rodataPtr.toNat = 2 ^ 39 := rfl
  have b4 : (txAbi D n).stackPtr.toNat = 2 ^ 40 := rfl
  have b5 : (txAbi D n).heapPtr.toNat = 2 ^ 41 := rfl
  have b6 : (txAbi D n).inputPtr.toNat = 2 ^ 42 := rfl
  have l0 : (txAbi D n).codeLen = 2 ^ 31 - 4096 := rfl
  have l2 : (txAbi D n).stackDepth = 112 * D + 4088 := rfl
  apply placed_of_ordered
  · simp only [X64Abi.spans, X64Abi.codeSpan, X64Abi.ctxSpan, X64Abi.stackSpan, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, HostSpan.canonicalLa48, la48UserLimit, b0, b1, b2, b3, b4, b5, b6, l0, l2]
    omega
  · simp only [X64Abi.spans, X64Abi.codeSpan, X64Abi.ctxSpan, X64Abi.stackSpan, List.pairwise_cons, List.mem_cons, List.not_mem_nil,
      or_false, forall_eq_or_imp, forall_eq, List.Pairwise.nil, false_implies, implies_true, and_true, b0, b1, b2, b3, b4, b5, b6, l0, l2]
    omega

theorem txAbi_wf (D n : Nat) (hD : D < 2 ^ 31) : AbiWf (txAbi D n) :=
  let h := sizedAbi_wf D hD
  ⟨h.codeAligned, h.codePages, h.codeReach, h.stackAligned, h.stackRoom, h.retCanon,
    txAbi_placed D n .zero hD (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)⟩

/-- The table entry of account `i`. -/
def txEntryOf (m : GuestMem) (cow : Nat → Bool) (i : Nat) : ExtEntry where
  vmAddr := (m.extRegions[i]!).vaddr.toBitVec
  len := BitVec.ofNat 64 (m.extRegions[i]!).data.size
  hostPtr := BitVec.ofNat 64 (2 ^ 44 + i * 2 ^ 33)
  flags := if (m.extRegions[i]!).writable then (if cow i then 2 else 1) else 0

/-- Where the spare memory of account `i` is. -/
def spareOf (m : GuestMem) (i : Nat) : HostSpan := ⟨BitVec.ofNat 64 (2 ^ 45 + i * 2 ^ 33), (m.extRegions[i]!).data.size⟩

def txLayout (D : Nat) (m : GuestMem) (cow : Nat → Bool) : HostLayout where
  flatPtr := fun rid => match rid with
    | .rodata => (txAbi D 0).rodataPtr | .stack => (txAbi D 0).stackPtr | .heap => (txAbi D 0).heapPtr | .input => (txAbi D 0).inputPtr
  extPtr := BitVec.ofNat 64 (2 ^ 43)
  ext := txEntryOf m cow

/-! ## 2. The host's memory -/

def entryWord (e : ExtEntry) (k : Nat) : BitVec 64 :=
  if k = 0 then e.vmAddr else if k = 1 then e.len else if k = 2 then e.hostPtr else e.flags.setWidth 64

/-- The table, the accounts, and zeros in the spare memory. -/
def arenaByte (m : GuestMem) (cow : Nat → Bool) (x : Nat) : Byte :=
  if x < 2 ^ 44 then (entryWord (txEntryOf m cow ((x - 2 ^ 43) / 32)) ((x - 2 ^ 43) % 32 / 8) >>> (8 * ((x - 2 ^ 43) % 8))).setWidth 8
  else if x < 2 ^ 45 then ((m.extRegions[(x - 2 ^ 44) / 2 ^ 33]!).data.get! ((x - 2 ^ 44) % 2 ^ 33)).toBitVec
  else 0

def txByte (a : X64Abi) (img : ByteArray) (vm : VmState) (cow : Nat → Bool) (x : Addr) : Byte :=
  if x.toNat < 2 ^ 43 then entryByte a img vm x else arenaByte vm.mem cow x.toNat

/-- The table, every account and its spare memory. -/
def extSpans (m : GuestMem) : List HostSpan :=
  ⟨BitVec.ofNat 64 (2 ^ 43), 32 * m.extRegions.size⟩ :: ((List.range m.extRegions.size).map fun i => ⟨BitVec.ofNat 64 (2 ^ 44 + i * 2 ^ 33), (m.extRegions[i]!).data.size⟩) ++
    (List.range m.extRegions.size).map (spareOf m)

def txMem (a : X64Abi) (img : ByteArray) (vm : VmState) (cow : Nat → Bool) : ZellicX86.Memory where
  map := mapOn ((a.spans (.ofMem vm.mem) ++ extSpans vm.mem).map pageRun) fun p =>
    some (entryMapping (inPages (a.codeBase.toNat / 4096) (a.codeLen / 4096) p) p.toNat)
  backings := fun i => .priv fun off => txByte a img vm cow (BitVec.ofNat 64 (i * 4096 + off.toNat))
  files := { page := fun _ _ => 0#8, size := fun _ => 0, denyWrite := fun _ => false, regular := fun _ => false }
  growsDown := []
  fresh := 2 ^ 52
  cover := (a.spans (.ofMem vm.mem) ++ extSpans vm.mem).map pageRun
  covers := mapOn_covers

theorem txMem_noAlias (a : X64Abi) (img : ByteArray) (vm : VmState) (cow : Nat → Bool) : X86PrivNoAlias (txMem a img vm cow) := by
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
def txEntry (a : X64Abi) (img : ByteArray) (cow : Nat → Bool) (vm : VmState) : ZellicX86.State :=
  (abiEntry a img 0 vm).withMem (txMem a img vm cow)

section
variable {a : X64Abi} {img : ByteArray} {vm : VmState} {cow : Nat → Bool}

theorem tx_map {sp : HostSpan} (hmem : sp ∈ a.spans (.ofMem vm.mem) ++ extSpans vm.mem) (hcan : sp.canonicalLa48) {i : Nat} (hi : i < sp.len) :
    (txMem a img vm cow).map (pageOf (Addr.add sp.base i)) =
      some (entryMapping (inPages (a.codeBase.toNat / 4096) (a.codeLen / 4096) (pageOf (Addr.add sp.base i))) (pageOf (Addr.add sp.base i)).toNat) := by
  unfold HostSpan.canonicalLa48 la48UserLimit at hcan
  simp only [txMem]
  unfold mapOn
  rw [ite_eq_left]
  refine inRuns_of_mem (List.mem_map_of_mem hmem) ?_
  rw [pageOf_toNat, addr_add_toNat _ _ (by omega)]
  have hne : sp.len ≠ 0 := by omega
  simp only [pageRun, hne, ↓reduceIte]
  omega

theorem tx_read {x : Addr} {e : Bool} (h : (txMem a img vm cow).map (pageOf x) = some (entryMapping e (pageOf x).toNat)) :
    (txMem a img vm cow).readByte x = txByte a img vm cow x := by
  unfold Memory.readByte
  rw [h]
  show txByte a img vm cow (BitVec.ofNat 64 ((pageOf x).toNat * 4096 + (pageOffset x).toNat)) = _
  rw [addr_of_page]

/-- On the seven spans of `abiEntry` nothing changed. -/
theorem tx_old {sp : HostSpan} (hmem : sp ∈ a.spans (.ofMem vm.mem)) (hcan : sp.canonicalLa48) (hlow : sp.base.toNat + sp.len ≤ 2 ^ 43) {i : Nat} (hi : i < sp.len) :
    (∀ feat pk acc, (txMem a img vm cow).check feat pk acc (Addr.add sp.base i) = (entryMem a img vm).check feat pk acc (Addr.add sp.base i)) ∧
      (txMem a img vm cow).readByte (Addr.add sp.base i) = (entryMem a img vm).readByte (Addr.add sp.base i) := by
  have h1 := tx_map (img := img) (cow := cow) (List.mem_append_left _ hmem) hcan hi
  have h2 := entryMem_map a img vm sp hmem hcan i hi
  refine ⟨fun feat pk acc => by unfold Memory.check; rw [h1, h2]; rfl, ?_⟩
  rw [tx_read h1, entryMem_readByte a img vm _ _ h2]
  unfold txByte
  rw [if_pos (by rw [addr_add_toNat _ _ (by omega)]; omega)]

/-- An access to the table, an account or spare memory. -/
theorem tx_new (hwf : AbiWf a) (hc : a.codeBase.toNat + a.codeLen ≤ 2 ^ 43) {sp : HostSpan} (hmem : sp ∈ extSpans vm.mem) (hcan : sp.canonicalLa48)
    (hhigh : 2 ^ 43 ≤ sp.base.toNat) {i : Nat} (hi : i < sp.len) (feat : Features) :
    (∀ acc, acc ≠ .fetch → Addr.canonical feat.la57 (Addr.add sp.base i) = true ∧ (txMem a img vm cow).check feat 0#32 acc (Addr.add sp.base i) = none) ∧
      (txMem a img vm cow).readByte (Addr.add sp.base i) = arenaByte vm.mem cow (sp.base.toNat + i) := by
  have h1 := tx_map (a := a) (img := img) (cow := cow) (List.mem_append_right _ hmem) hcan hi
  have hd := inPages_data a hwf.codeAligned hwf.codePages sp (.inl (by show a.codeBase.toNat + a.codeLen ≤ _; omega)) hcan i hi
  rw [hd] at h1
  have hc' := hcan
  unfold HostSpan.canonicalLa48 la48UserLimit at hc'
  have e : (Addr.add sp.base i).toNat = sp.base.toNat + i := addr_add_toNat _ _ (by omega)
  refine ⟨fun acc hacc => ⟨HostSpan.canonicalLa48_implies_x86_canonical hcan feat.la57 hi, ?_⟩, ?_⟩
  · have hallow : (entryMapping false (pageOf (Addr.add sp.base i)).toNat).allows feat acc = true := by
      cases acc <;> first | exact absurd rfl hacc | simp [Mapping.allows, entryMapping]
    unfold Memory.check
    rw [h1]
    show (if feat.pku && pkeyDenies 0#32 0#4 acc then some AccessFault.pkey
          else if !(entryMapping false _).allows feat acc then some AccessFault.protection else none) = none
    rw [pkeyDenies_zero, hallow]
    simp
  · rw [tx_read h1]
    unfold txByte
    rw [if_neg (by omega), e]

end

/-! ## 3. The call -/

section
variable {D : Nat} {img : ByteArray} {vm : VmState} {cow : Nat → Bool} {ver : Version}

local notation "A" => txAbi D vm.mem.extRegions.size

theorem tx_lens (hm : TxMem ver vm.mem) (hD : D < 2 ^ 31) : Placed A (.ofMem vm.mem) :=
  txAbi_placed D _ _ hD (hm.size .rodata) (hm.size .stack) (hm.size .heap) (hm.size .input)

theorem tx_low (hm : TxMem ver vm.mem) (hD : D < 2 ^ 31) {sp : HostSpan} (h : sp ∈ (A).spans (.ofMem vm.mem)) :
    sp.canonicalLa48 ∧ sp.base.toNat + sp.len ≤ 2 ^ 43 := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h
  refine ⟨(tx_lens hm hD).1 i hi, ?_⟩
  have s1 : vm.mem.rodata.data.size ≤ 2 ^ 32 := hm.size .rodata
  have s2 : vm.mem.stack.data.size ≤ 2 ^ 32 := hm.size .stack
  have s3 : vm.mem.heap.data.size ≤ 2 ^ 32 := hm.size .heap
  have s4 : vm.mem.input.data.size ≤ 2 ^ 32 := hm.size .input
  have hi' : i < 7 := hi
  have hc : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · show 2 ^ 32 + (2 ^ 31 - 4096) ≤ 2 ^ 43; omega
  · show 2 ^ 33 + 2328 ≤ 2 ^ 43; omega
  · show 2 ^ 34 + (112 * D + 4088 + 8) ≤ 2 ^ 43; omega
  · show 2 ^ 39 + vm.mem.rodata.data.size ≤ 2 ^ 43; omega
  · show 2 ^ 40 + vm.mem.stack.data.size ≤ 2 ^ 43; omega
  · show 2 ^ 41 + vm.mem.heap.data.size ≤ 2 ^ 43; omega
  · show 2 ^ 42 + vm.mem.input.data.size ≤ 2 ^ 43; omega

theorem region_mem (a : X64Abi) (m : GuestMem) (rid : MemRegionId) : (a.arena m).regionSpan rid ∈ a.spans (.ofMem m) := by
  cases rid
  · exact .tail _ (.tail _ (.tail _ (.tail _ (.head _))))
  · exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
  · exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
  · exact .tail _ (.tail _ (.tail _ (.head _)))

/-- An access of `abiEntry` to one of its spans works in `txEntry`. -/
theorem tx_perm (hm : TxMem ver vm.mem) (hD : D < 2 ^ 31) {sp : HostSpan} (h : sp ∈ (A).spans (.ofMem vm.mem)) {feat : Features} {acc : Access}
    (hp : X86SpanPerm feat (abiEntry A img 0 vm) sp acc) : X86SpanPerm feat (txEntry A img cow vm) sp acc := by
  intro i hi
  obtain ⟨h1, h2⟩ := tx_low hm hD h
  obtain ⟨h3, h4⟩ := hp i hi
  exact ⟨h3, ((tx_old h h1 h2 hi).1 _ _ _).trans h4⟩

theorem tx_same (hm : TxMem ver vm.mem) (hD : D < 2 ^ 31) {sp : HostSpan} (h : sp ∈ (A).spans (.ofMem vm.mem)) {i : Nat} (hi : i < sp.len) :
    (txMem A img vm cow).readByte (Addr.add sp.base i) = (entryMem A img vm).readByte (Addr.add sp.base i) :=
  (tx_old h (tx_low hm hD h).1 (tx_low hm hD h).2 hi).2

theorem tx_pre (prof : Profile) (hm : TxMem ver vm.mem) (hD : D < 2 ^ 31) (hs : img.size < 2 ^ 31 - 4096) :
    AbiEntryPre prof A img 0 vm (txEntry A img cow vm) := by
  have h := abiEntry_pre prof A img 0 vm (txAbi_wf D _ hD) (tx_lens hm hD) hs
  have m0 : (A).codeSpan ∈ (A).spans (.ofMem vm.mem) := by simp [X64Abi.spans]
  have m1 : (A).ctxSpan ∈ (A).spans (.ofMem vm.mem) := by simp [X64Abi.spans]
  have m2 : (A).stackSpan ∈ (A).spans (.ofMem vm.mem) := by simp [X64Abi.spans]
  refine
    { env := ⟨h.env.imgFits, fun i hi => ?_, txMem_noAlias _ _ _ _, tx_perm hm hD m1 h.env.ctxR, tx_perm hm hD m1 h.env.ctxW,
        tx_perm hm hD m2 h.env.stackR, tx_perm hm hD m2 h.env.stackW, rfl, rfl, rfl⟩
      rip := rfl, rdi := rfl, rsp := rfl, ret := ?_, rbx := rfl, rbp := rfl, r12 := rfl, r13 := rfl, r14 := rfl, r15 := rfl
      ctx := ⟨fun k hk => ?_⟩ }
  · obtain ⟨h1, h2, h3⟩ := h.env.loaded i hi
    have hi' : i < (A).codeSpan.len := Nat.lt_trans hi hs
    obtain ⟨c1, c2⟩ := tx_low hm hD m0
    exact ⟨h1, (congrArg Option.isNone ((tx_old m0 c1 c2 hi').1 _ _ _)).trans h2, (tx_same hm hD m0 hi').trans h3⟩
  · refine Eq.trans (load64_congr fun k hk => ?_) h.ret
    show (txMem A img vm cow).readByte (((A).stackBase.add (A).stackDepth).add k) = (entryMem A img vm).readByte (((A).stackBase.add (A).stackDepth).add k)
    rw [addr_add_add]
    exact tx_same hm hD m2 (show (A).stackDepth + k < (A).stackDepth + 8 by omega)
  · refine Eq.trans (load64_congr fun j hj => ?_) (h.ctx.word k hk)
    show (txMem A img vm cow).readByte (((A).ctx.add (8 * k)).add j) = (entryMem A img vm).readByte (((A).ctx.add (8 * k)).add j)
    rw [addr_add_add]
    exact tx_same hm hD m1 (show 8 * k + j < 2328 by omega)

theorem two_pow_toNat {x : Nat} (h : x < 2 ^ 47) : (BitVec.ofNat 64 x).toNat = x := by
  rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)

/-- The bytes of a table entry. -/
theorem table_byte (hm : TxMem ver vm.mem) {i : Nat} (hi : i < vm.mem.extRegions.size) {k : Nat} (hk : k < 32) :
    arenaByte vm.mem cow (2 ^ 43 + (32 * i + k)) = (entryWord (txEntryOf vm.mem cow i) (k / 8) >>> (8 * (k % 8))).setWidth 8 := by
  have hn := hm.count
  unfold arenaByte
  rw [if_pos (by omega)]
  have e1 : (2 ^ 43 + (32 * i + k) - 2 ^ 43) / 32 = i := by omega
  have e2 : (2 ^ 43 + (32 * i + k) - 2 ^ 43) % 32 = k := by omega
  have e3 : (2 ^ 43 + (32 * i + k) - 2 ^ 43) % 8 = k % 8 := by omega
  rw [e1, e2, e3]

theorem account_byte (hm : TxMem ver vm.mem) {i : Nat} (hi : i < vm.mem.extRegions.size) {k : Nat} (hk : k < (vm.mem.extRegions[i]!).data.size) :
    arenaByte vm.mem cow (2 ^ 44 + i * 2 ^ 33 + k) = ((vm.mem.extRegions[i]!).data.get! k).toBitVec := by
  have hn := hm.count
  have hl := hm.extLen i hi
  unfold arenaByte
  rw [if_neg (by omega), if_pos (by omega)]
  have e1 : (2 ^ 44 + i * 2 ^ 33 + k - 2 ^ 44) / 2 ^ 33 = i := by omega
  have e2 : (2 ^ 44 + i * 2 ^ 33 + k - 2 ^ 44) % 2 ^ 33 = k := by omega
  rw [e1, e2]

/-- The context, the native stack and the image lie below guest memory. -/
theorem env_low {n : Nat} (hD : D < 2 ^ 31) :
    (oracleEnv (txAbi D n)).ctxSpan.base.toNat + (oracleEnv (txAbi D n)).ctxSpan.len ≤ 2 ^ 39 ∧
      (oracleEnv (txAbi D n)).stack.base.toNat + (oracleEnv (txAbi D n)).stack.len ≤ 2 ^ 39 ∧
      (oracleEnv (txAbi D n)).code.base.toNat + (oracleEnv (txAbi D n)).code.len ≤ 2 ^ 39 := by
  refine ⟨?_, ?_, ?_⟩
  · show 2 ^ 33 + 2328 ≤ 2 ^ 39; omega
  · show 2 ^ 34 + (112 * D + 4088 + 8) ≤ 2 ^ 39; omega
  · show 2 ^ 32 + (2 ^ 31 - 4096) ≤ 2 ^ 39; omega

/-- The spans above the seven, in order. -/
theorem ext_span (hm : TxMem ver vm.mem) {sp : HostSpan} (h : sp ∈ extSpans vm.mem) : 2 ^ 43 ≤ sp.base.toNat ∧ sp.base.toNat + sp.len < 2 ^ 47 := by
  have hn := hm.count
  unfold extSpans at h
  simp only [List.cons_append, List.mem_cons, List.mem_append, List.mem_map, List.mem_range] at h
  rcases h with rfl | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
  · dsimp only; rw [two_pow_toNat (by omega)]; omega
  · have := hm.extLen i hi
    dsimp only; rw [two_pow_toNat (by omega)]; omega
  · have := hm.extLen i hi
    unfold spareOf
    dsimp only; rw [two_pow_toNat (by omega)]; omega

/-- **Guest memory is mapped**, accounts included. -/
theorem tx_mapped (prof : Profile) (hm : TxMem ver vm.mem) (hD : D < 2 ^ 31) :
    GuestMapped ver prof.feat (oracleEnv A) (txLayout D vm.mem cow) vm.mem (txEntry A img cow vm) := by
  have hwf := txAbi_wf D vm.mem.extRegions.size hD
  have hpl := tx_lens hm hD
  have hn := hm.count
  have hreg := abiEntry_regions prof A img 0 vm hwf hpl hm.ro
  obtain ⟨_, _, g3, _, _, g6, _, _, g9, _, _, g12⟩ := abiEntry_guestMem A img 0 vm hwf hpl hm.ro
  have hctx := abiEntry_ctx A img 0 vm hwf hpl
  have m1 : (A).ctxSpan ∈ (A).spans (.ofMem vm.mem) := by simp [X64Abi.spans]
  have w : ∀ {k : Nat}, k < 35 → (oracleEnv A).field64 (txEntry A img cow vm).proc.mm.mem (8 * k) = ctxWord A vm k := by
    intro k hk
    refine Eq.trans (load64_congr fun j hj => ?_) (hctx.word k hk)
    show (txMem A img vm cow).readByte (((A).ctx.add (8 * k)).add j) = (entryMem A img vm).readByte (((A).ctx.add (8 * k)).add j)
    rw [addr_add_add]
    exact tx_same hm hD m1 (show 8 * k + j < 2328 by omega)
  have hflat : ∀ rid, (⟨(txLayout D vm.mem cow).flatPtr rid, (getRegion vm.mem rid).data.size⟩ : HostSpan) = ((A).arena vm.mem).regionSpan rid := by
    intro rid; cases rid <;> rfl
  have mflat := region_mem A vm.mem
  have bflat : ∀ rid, 2 ^ 39 ≤ ((txLayout D vm.mem cow).flatPtr rid).toNat ∧ ((txLayout D vm.mem cow).flatPtr rid).toNat + (getRegion vm.mem rid).data.size ≤ 2 ^ 43 := by
    intro rid
    refine ⟨?_, ?_⟩
    · cases rid
      · show 2 ^ 39 ≤ 2 ^ 40; omega
      · show 2 ^ 39 ≤ 2 ^ 42; omega
      · show 2 ^ 39 ≤ 2 ^ 41; omega
      · show 2 ^ 39 ≤ 2 ^ 39; omega
    have := (tx_low hm hD (mflat rid)).2
    rw [← hflat] at this; exact this
  have cc : (A).codeBase.toNat + (A).codeLen ≤ 2 ^ 43 := by show 2 ^ 32 + (2 ^ 31 - 4096) ≤ 2 ^ 43; omega
  -- the table and the accounts
  have ownExt : ∀ sp, (txLayout D vm.mem cow).Owns vm.mem sp → sp ∈ extSpans vm.mem ∨ ∃ rid, sp = ⟨(txLayout D vm.mem cow).flatPtr rid, (getRegion vm.mem rid).data.size⟩ := by
    intro sp h
    unfold extSpans
    simp only [List.cons_append, List.mem_cons, List.mem_append, List.mem_map, List.mem_range]
    cases h with
    | flat rid => exact .inr ⟨rid, rfl⟩
    | table => exact .inl (.inl rfl)
    | ext i hi =>
      refine .inl (.inr (.inl ⟨i, hi, ?_⟩))
      have := hm.extLen i hi
      show _ = (⟨BitVec.ofNat 64 (2 ^ 44 + i * 2 ^ 33), (BitVec.ofNat 64 _).toNat⟩ : HostSpan)
      rw [two_pow_toNat (by omega)]
  have can : ∀ sp, (txLayout D vm.mem cow).Owns vm.mem sp → 2 ^ 39 ≤ sp.base.toNat ∧ sp.base.toNat + sp.len < 2 ^ 47 := by
    intro sp h
    rcases ownExt sp h with h | ⟨rid, rfl⟩
    · have := ext_span hm h; omega
    · have := bflat rid; dsimp only; omega
  have canon : ∀ sp, (txLayout D vm.mem cow).Owns vm.mem sp → sp.canonicalLa48 := by
    intro sp h
    have := can sp h
    unfold HostSpan.canonicalLa48 la48UserLimit; omega
  have elen : ∀ i, i < vm.mem.extRegions.size → ((txLayout D vm.mem cow).ext i).len.toNat = (vm.mem.extRegions[i]!).data.size := fun i hi => by
    have := hm.extLen i hi
    exact two_pow_toNat (by omega)
  have new : ∀ sp, sp ∈ extSpans vm.mem → ∀ i, i < sp.len → (∀ acc, acc ≠ .fetch → Addr.canonical prof.feat.la57 (Addr.add sp.base i) = true ∧
      (txMem A img vm cow).check prof.feat 0#32 acc (Addr.add sp.base i) = none) ∧ (txMem A img vm cow).readByte (Addr.add sp.base i) = arenaByte vm.mem cow (sp.base.toNat + i) := by
    intro sp h i hi
    have b := ext_span hm h
    exact tx_new hwf cc h (by unfold HostSpan.canonicalLa48 la48UserLimit; omega) b.1 hi prof.feat
  have tab : ∀ i, i < vm.mem.extRegions.size → ∀ k, k < 32 → (txMem A img vm cow).readByte (Addr.add (BitVec.ofNat 64 (2 ^ 43)) (32 * i + k)) =
      (entryWord (txEntryOf vm.mem cow i) (k / 8) >>> (8 * (k % 8))).setWidth 8 := by
    intro i hi k hk
    refine ((new ⟨BitVec.ofNat 64 (2 ^ 43), 32 * vm.mem.extRegions.size⟩ (by unfold extSpans; exact List.mem_cons_self) (32 * i + k)
      (by dsimp only; omega)).2).trans ?_
    dsimp only
    rw [two_pow_toNat (by omega)]
    exact table_byte hm hi hk
  have word : ∀ i, i < vm.mem.extRegions.size → ∀ q, q < 4 → load64 (txMem A img vm cow) ((Addr.add (BitVec.ofNat 64 (2 ^ 43)) (32 * i)).add (8 * q)) = entryWord (txEntryOf vm.mem cow i) q := by
    intro i hi q hq
    refine load64_of_bytes _ _ _ fun j hj => ?_
    rw [addr_add_add, addr_add_add, show 32 * i + (8 * q + j) = 32 * i + (8 * q + j) from rfl, tab i hi (8 * q + j) (by omega)]
    have e1 : (8 * q + j) / 8 = q := by omega
    have e2 : (8 * q + j) % 8 = j := by omega
    rw [e1, e2]
  have inExt : ∀ i, i < vm.mem.extRegions.size → (⟨BitVec.ofNat 64 (2 ^ 44 + i * 2 ^ 33), (vm.mem.extRegions[i]!).data.size⟩ : HostSpan) ∈ extSpans vm.mem := by
    intro i hi
    unfold extSpans
    simp only [List.cons_append, List.mem_cons, List.mem_append, List.mem_map, List.mem_range]
    exact .inr (.inl ⟨i, hi, rfl⟩)
  have base : ∀ i, i < vm.mem.extRegions.size → (((txLayout D vm.mem cow).ext i).hostPtr).toNat = 2 ^ 44 + i * 2 ^ 33 := fun i hi => two_pow_toNat (by omega)
  refine
    { flat_vaddr := fun rid hr => ?_
      flat_size := fun rid _ => hm.size rid
      rodata_vaddr := ?_
      rodata_ro := hm.ro
      rodata_nowrap := Nat.le_trans hm.low (by decide)
      rodata_low := hm.low
      rodata_size := hm.size .rodata
      leave := fun e => answers_of_word (vm := vm) ((w (k := 24) (by decide)).symm.trans e)
      flat_ptr := fun rid => ?_
      flat_len := fun rid => ?_
      flat_wptr := fun rid hr => ?_
      flat_wlen := fun rid hr => ?_
      flat_sync := fun rid i hi => ?_
      flat_write := fun rid hw => ?_
      ext_count := w (k := 34) (by decide)
      ext_ptr := w (k := 33) (by decide)
      ext_ptr_ne := fun _ => show (BitVec.ofNat 64 (2 ^ 43)) ≠ 0 by decide
      ext_at := fun i hi => ?_
      ext_rel := fun i hi => ?_
      ext_sorted := hm.sorted
      ext_nowrap := hm.nowrap
      ext_flat_disj := hm.apart
      owned_canon := canon
      owned_read := fun sp h => ?_
      owned_sep := fun sp h => ?_
      owned_nonnull := fun sp h _ e => ?_
      apart := ?_ }
  · cases rid with
    | rodata => exact absurd rfl hr
    | stack => exact hm.stack
    | heap => exact hm.heap
    | input => exact hm.input
  · by_cases hv : ver.lowerRodataVaddr = true
    · rw [if_pos hv]; exact hm.rodata hv
    · rw [if_neg hv]; exact w (k := 21) (by decide)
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
  · have e := mflat rid
    rw [← hflat] at e
    refine (tx_same hm hD e hi).trans ?_
    cases rid with
    | rodata => exact g3 i hi
    | stack => exact g6 i hi
    | heap => exact g9 i hi
    | input => exact g12 i hi
  · rw [hflat]
    refine tx_perm hm hD (mflat rid) (hreg.regionW rid ?_)
    cases rid with
    | rodata => exact absurd (hw.symm.trans hm.ro) (by decide)
    | stack => exact hw
    | heap => exact hw
    | input => exact hw
  · have w0 := word i hi 0 (by decide)
    rw [show ∀ x : Addr, x.add (8 * 0) = x from fun x => BitVec.add_zero x] at w0
    refine ⟨w0, word i hi 1 (by decide), word i hi 2 (by decide), ?_⟩
    show ofBytesLE 32 (readBytes (txMem A img vm cow) ((Addr.add (BitVec.ofNat 64 (2 ^ 43)) (32 * i)).add 24) 4) = _
    have hb : readBytes (txMem A img vm cow) ((Addr.add (BitVec.ofNat 64 (2 ^ 43)) (32 * i)).add 24) 4 = toBytesLE (txEntryOf vm.mem cow i).flags 4 := by
      apply List.ext_getElem
      · simp [readBytes, byteAddrs, toBytesLE]
      · intro j h1 h2
        have hj : j < 4 := by simpa [readBytes, byteAddrs] using h1
        simp only [readBytes, byteAddrs, toBytesLE, List.getElem_map, List.getElem_range]
        rw [addr_add_add, addr_add_add, tab i hi (24 + j) (by omega)]
        have e1 : (24 + j) / 8 = 3 := by omega
        have e2 : (24 + j) % 8 = j := by omega
        rw [e1, e2]
        show (((txEntryOf vm.mem cow i).flags.setWidth 64) >>> (8 * j)).setWidth 8 = _
        apply BitVec.eq_of_getLsbD_eq
        intro b hb
        simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]
        have : 8 * j + b < 64 := by omega
        simp [this, hb]
    rw [hb]
    exact ofBytesLE_toBytesLE_32 _
  · have hf : ((txLayout D vm.mem cow).ext i).flags = if (vm.mem.extRegions[i]!).writable then (if cow i then 2 else 1) else 0 := rfl
    refine ⟨rfl, ?_, Nat.le_of_eq (elen i hi), fun _ => elen i hi, fun k hk => ?_, fun k h1 h2 => ?_, fun _ => ?_⟩
    · rw [hf]
      cases (vm.mem.extRegions[i]!).writable <;> cases cow i <;> decide
    · rw [elen i hi] at hk
      refine ((new _ (inExt i hi) k hk).2).trans ?_
      dsimp only
      rw [two_pow_toNat (by omega)]
      exact account_byte hm hi hk
    · rw [elen i hi] at h1; omega
    · rw [elen i hi]
      exact fun k hk => (new _ (inExt i hi) k hk).1 .write (by decide)
  · rcases ownExt sp h with h | ⟨rid, rfl⟩
    · exact fun k hk => (new sp h k hk).1 .read (by decide)
    · rw [hflat]; exact tx_perm hm hD (mflat rid) (hreg.regionR rid)
  · have b := (can sp h).1
    obtain ⟨b1, b2, b3⟩ := env_low (n := vm.mem.extRegions.size) hD
    exact ⟨.inr (by omega), .inr (by omega), .inr (by omega)⟩
  · have := (can sp h).1
    rw [e] at this
    exact absurd this (by decide)
  · have ht : ((txLayout D vm.mem cow).extPtr).toNat = 2 ^ 43 := two_pow_toNat (by omega)
    have se : ∀ i, i < vm.mem.extRegions.size → (span (txLayout D vm.mem cow) vm.mem (.ext i)).base.toNat = 2 ^ 44 + i * 2 ^ 33 ∧
        (span (txLayout D vm.mem cow) vm.mem (.ext i)).len ≤ 2 ^ 32 := fun i hi => ⟨base i hi, Nat.le_trans (Nat.le_of_eq (elen i hi)) (hm.extLen i hi)⟩
    have st : (span (txLayout D vm.mem cow) vm.mem .table).base.toNat = 2 ^ 43 ∧ (span (txLayout D vm.mem cow) vm.mem .table).len ≤ 2 ^ 16 := ⟨ht, by
      show 32 * vm.mem.extRegions.size ≤ _; omega⟩
    have sf : ∀ rid, (span (txLayout D vm.mem cow) vm.mem (.flat rid)).base.toNat + (span (txLayout D vm.mem cow) vm.mem (.flat rid)).len ≤ 2 ^ 43 := fun rid => (bflat rid).2
    intro o o' h h' hne
    unfold HostSpan.disjoint
    cases o with
    | ext i =>
      have a1 := se i h
      cases o' with
      | ext j =>
        have a2 := se j h'
        have : i ≠ j := fun e => hne (by rw [e])
        omega
      | table => omega
      | flat r => have := sf r; omega
    | table =>
      cases o' with
      | ext j => have a2 := se j h'; omega
      | table => exact absurd rfl hne
      | flat r => have := sf r; omega
    | flat r =>
      have a1 := sf r
      cases o' with
      | ext j => have a2 := se j h'; omega
      | table => omega
      | flat r' =>
        have b1 : vm.mem.rodata.data.size ≤ 2 ^ 32 := hm.size .rodata
        have b2 : vm.mem.stack.data.size ≤ 2 ^ 32 := hm.size .stack
        have b3 : vm.mem.heap.data.size ≤ 2 ^ 32 := hm.size .heap
        have b4 : vm.mem.input.data.size ≤ 2 ^ 32 := hm.size .input
        cases r <;> cases r' <;> first
          | exact absurd rfl hne
          | (show 2 ^ 39 + vm.mem.rodata.data.size ≤ 2 ^ 40 ∨ _; omega)
          | (show 2 ^ 39 + vm.mem.rodata.data.size ≤ 2 ^ 41 ∨ _; omega)
          | (show 2 ^ 39 + vm.mem.rodata.data.size ≤ 2 ^ 42 ∨ _; omega)
          | (show 2 ^ 40 + vm.mem.stack.data.size ≤ 2 ^ 41 ∨ _; omega)
          | (show 2 ^ 40 + vm.mem.stack.data.size ≤ 2 ^ 42 ∨ _; omega)
          | (show 2 ^ 41 + vm.mem.heap.data.size ≤ 2 ^ 42 ∨ _; omega)
          | (show _ ∨ 2 ^ 39 + vm.mem.rodata.data.size ≤ 2 ^ 40; omega)
          | (show _ ∨ 2 ^ 39 + vm.mem.rodata.data.size ≤ 2 ^ 41; omega)
          | (show _ ∨ 2 ^ 39 + vm.mem.rodata.data.size ≤ 2 ^ 42; omega)
          | (show _ ∨ 2 ^ 40 + vm.mem.stack.data.size ≤ 2 ^ 41; omega)
          | (show _ ∨ 2 ^ 40 + vm.mem.stack.data.size ≤ 2 ^ 42; omega)
          | (show _ ∨ 2 ^ 41 + vm.mem.heap.data.size ≤ 2 ^ 42; omega)

/-- Every account that is copy-on-write has memory to move to. -/
theorem tx_room (prof : Profile) (hm : TxMem ver vm.mem) (hD : D < 2 ^ 31) :
    (txLayout D vm.mem cow).Servable prof.feat (oracleEnv A) vm.mem (txEntry A img cow vm) := by
  have hwf := txAbi_wf D vm.mem.extRegions.size hD
  have hn := hm.count
  have cc : (A).codeBase.toNat + (A).codeLen ≤ 2 ^ 43 := by show 2 ^ 32 + (2 ^ 31 - 4096) ≤ 2 ^ 43; omega
  have sb : ∀ i, i < vm.mem.extRegions.size → (spareOf vm.mem i).base.toNat = 2 ^ 45 + i * 2 ^ 33 := fun i hi => two_pow_toNat (by omega)
  have sm : ∀ i, i < vm.mem.extRegions.size → spareOf vm.mem i ∈ extSpans vm.mem := fun i hi => by
    unfold extSpans
    simp only [List.cons_append, List.mem_cons, List.mem_append, List.mem_map, List.mem_range]
    exact .inr (.inr ⟨i, hi, rfl⟩)
  have sl : ∀ i, (spareOf vm.mem i).len = (vm.mem.extRegions[i]!).data.size := fun _ => rfl
  refine ⟨fun i hi => ?_, spareOf vm.mem, fun i hi _ => ?_, fun i j hi hj hne _ _ => ?_⟩
  · show (if (vm.mem.extRegions[i]!).writable then (if cow i then (2 : BitVec 32) else 1) else 0) &&& 4 = 0
    cases (vm.mem.extRegions[i]!).writable <;> cases cow i <;> decide
  · have hl := hm.extLen i hi
    have b := ext_span hm (sm i hi)
    have hb := sb i hi
    have hsl := sl i
    have hcan : (spareOf vm.mem i).canonicalLa48 := by unfold HostSpan.canonicalLa48 la48UserLimit; omega
    have per := fun acc (h : acc ≠ Access.fetch) k (hk : k < (spareOf vm.mem i).len) => (tx_new (img := img) (cow := cow) hwf cc (sm i hi) hcan b.1 hk prof.feat).1 acc h
    obtain ⟨b1, b2, b3⟩ := env_low (n := vm.mem.extRegions.size) hD
    refine ⟨?_, hcan, fun e => ?_, per .read (by decide), per .write (by decide), ⟨.inr (by omega), .inr (by omega), .inr (by omega)⟩, fun sp' ho => .inr ?_⟩
    · show (vm.mem.extRegions[i]!).data.size = (BitVec.ofNat 64 _).toNat
      rw [two_pow_toNat (by omega)]
    · rw [e] at hb
      have : (0 : Addr).toNat = 0 := rfl
      omega
    · rw [hb]
      cases ho with
      | flat rid =>
        have hf : (⟨(txLayout D vm.mem cow).flatPtr rid, (getRegion vm.mem rid).data.size⟩ : HostSpan) ∈ (A).spans (.ofMem vm.mem) := by
          have := region_mem A vm.mem rid
          cases rid <;> exact this
        have := (tx_low hm hD hf).2
        omega
      | table =>
        show (BitVec.ofNat 64 (2 ^ 43)).toNat + 32 * vm.mem.extRegions.size ≤ _
        rw [two_pow_toNat (by omega)]; omega
      | ext j hj =>
        have hl' := hm.extLen j hj
        show (BitVec.ofNat 64 (2 ^ 44 + j * 2 ^ 33)).toNat + (BitVec.ofNat 64 (vm.mem.extRegions[j]!).data.size).toNat ≤ _
        rw [two_pow_toNat (by omega), two_pow_toNat (by omega)]; omega
  · have h1 := sb i hi
    have h2 := sb j hj
    have l1 := hm.extLen i hi
    have l2 := hm.extLen j hj
    have e1 := sl i
    have e2 := sl j
    unfold HostSpan.disjoint
    omega

/-- **`txEntry` is a C call**, for every image shorter than 2 GiB and every configuration. -/
theorem txEntry_call {prof : Profile} {cfg : AgaveConfig} (hD : cfg.maxCallDepth < 2 ^ 31) (hm : TxMem ver vm.mem) (hs : img.size < 2 ^ 31 - 4096) :
    AbiCall prof (txAbi cfg.maxCallDepth vm.mem.extRegions.size) img ver cfg vm (txEntry (txAbi cfg.maxCallDepth vm.mem.extRegions.size) img cow vm) where
  wf := txAbi_wf _ _ hD
  room := by show 264 + 112 * cfg.maxCallDepth + 304 ≤ 112 * cfg.maxCallDepth + 4088; omega
  pre := tx_pre prof hm hD hs
  df := rfl
  codeR := tx_perm hm hD (by simp [X64Abi.spans]) (abiEntry_codeR prof.feat _ img 0 vm (txAbi_wf _ _ hD))
  placed := tx_lens hm hD
  memory := ⟨txLayout cfg.maxCallDepth vm.mem cow, ⟨rfl, rfl, rfl, rfl⟩, tx_mapped prof hm hD, tx_room prof hm hD⟩
  tramp := by
    have e : (oracleEnv (txAbi cfg.maxCallDepth vm.mem.extRegions.size)).tramp (txEntry (txAbi cfg.maxCallDepth vm.mem.extRegions.size) img cow vm).proc.mm.mem = 0x500000#64 :=
      (tx_pre (cow := cow) prof hm hD hs).ctx.word 22 (by decide)
    refine ⟨by rw [e]; decide, by rw [e]; show Addr.canonical _ 0x500000#64 = true; cases prof.feat.la57 <;> decide, ?_⟩
    rw [e]
    show ¬ (2 ^ 32 ≤ 0x500000 ∧ _)
    omega

end

#trjitt_verify_axioms tx_mapped
#trjitt_verify_axioms tx_room
#trjitt_verify_axioms txEntry_call

end Trjitt.Backend.X64EntryLive
