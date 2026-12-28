import Trjitt.Backend.X64VerifiedTarget
import Trjitt.Backend.X64MemCallProofs
import Trjitt.Backend.SlotSimSpec

/-!
# Host-call oracle for the x86-64 backend

The emitted code leaves the JIT image in one way only: `call [ctx.syscall_trampoline]` with
`rdi = ctx` (`include/trjitt_host.h`). The ISA model has no host C function, so this file states
what one such call may do (`HostCallContract`) and extends the ISA machine with that single
transition (`X64Arch.oracleMachine`).

* `GuestMapped` relates a guest `GuestMem` to the host context, the four flat regions, the accounts and the
  `TrjittExtRegion` table that shows them in pieces (`TableOk`). `Piece` constrains the two low
  permission bits. The growable flag and the path to a callback are separate concerns.
* `HostCallContract` covers store faults, load faults and guest system calls.
* `refusingHost` is an instance for the default syscall handler that returns from every call.
-/

namespace Trjitt.Backend.X64HostOracle

open ZellicX86 Trjitt.Sbpf Trjitt.Tactics.ZellicX86Sim Trjitt.Emit.MemAndCallSim

/-! ## 1. Host memory words and spans -/

/-- Little-endian 64-bit word at `a`. -/
def rd64 (mem : ZellicX86.Memory) (a : Addr) : BitVec 64 := ofBytesLE 64 (readBytes mem a 8)

/-- Little-endian 32-bit word at `a`. -/
def rd32 (mem : ZellicX86.Memory) (a : Addr) : BitVec 32 := ofBytesLE 32 (readBytes mem a 4)

theorem readBytes_congr {mem mem' : ZellicX86.Memory} {a : Addr} {n : Nat}
    (h : ∀ i, i < n → mem'.readByte (a.add i) = mem.readByte (a.add i)) :
    readBytes mem' a n = readBytes mem a n := by
  simp only [readBytes, byteAddrs, List.map_map]
  apply List.map_congr_left
  intro i hi
  exact h i (List.mem_range.mp hi)

theorem rd64_congr {mem mem' : ZellicX86.Memory} {a : Addr}
    (h : ∀ i, i < 8 → mem'.readByte (a.add i) = mem.readByte (a.add i)) :
    rd64 mem' a = rd64 mem a := by
  unfold rd64; rw [readBytes_congr h]

theorem rd32_congr {mem mem' : ZellicX86.Memory} {a : Addr}
    (h : ∀ i, i < 4 → mem'.readByte (a.add i) = mem.readByte (a.add i)) :
    rd32 mem' a = rd32 mem a := by
  unfold rd32; rw [readBytes_congr h]

theorem span_add_toNat {sp : HostSpan} (hc : sp.canonicalLa48) {i : Nat} (hi : i ≤ sp.len) :
    (Addr.add sp.base i).toNat = sp.base.toNat + i := by
  unfold HostSpan.canonicalLa48 la48UserLimit at hc
  simp only [Addr.add, BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

/-- `mem'` has the bytes and the access rights of `mem` on `sp`. -/
def SpanKept (sp : HostSpan) (mem mem' : ZellicX86.Memory) : Prop :=
  ∀ i, i < sp.len →
    mem'.readByte (Addr.add sp.base i) = mem.readByte (Addr.add sp.base i) ∧
    ∀ (feat : Features) (pkru : BitVec 32) (acc : Access),
      mem'.check feat pkru acc (Addr.add sp.base i) = mem.check feat pkru acc (Addr.add sp.base i)

theorem readBytes_writeBytes_self (mem : ZellicX86.Memory) (a : Addr) (bs : List Byte) {n : Nat}
    (hlen : bs.length = n) (hna : X86PrivNoAlias mem) (hnowrap : a.toNat + n ≤ 2 ^ 64)
    (hmapped : ∀ k, k < n → (mem.map (pageOf (a.add k))).isSome = true) :
    readBytes (writeBytes mem a bs) a n = bs := by
  subst hlen
  apply List.ext_getElem
  · simp [readBytes, byteAddrs]
  · intro k h1 h2
    simp only [readBytes, byteAddrs, List.getElem_map, List.getElem_range]
    exact x86_readByte_writeBytes_hit mem a bs k h2 hna hnowrap (hmapped k h2)

/-! ## 2. The native context and the static facts of one execution -/

/-- What `ctx.halt_pc` holds at entry when the image may answer memory system calls itself. No pc is that large, and hosts that
    know nothing of it leave zero, the pc of the last halt or `2 ^ 64 - 1` there. -/
abbrev memLeaveWord : BitVec 64 := 0xFFFFFFFFFFFFFFFE#64

/-- What the host and the emitted code agree on for one execution: the `TrjittNativeCtx*` passed
    to every callback, the finalized code image, and the native stack the JIT frames live on. -/
structure HostEnv where
  ctx     : Addr
  code    : HostSpan
  stack   : HostSpan
  /-- The host's callback answers the memory system calls as the built-in handler does, so the image may
      answer them itself. -/
  answers : Bool

/-- `TrjittNativeCtx` is `0x918` bytes. -/
def HostEnv.ctxSpan (env : HostEnv) : HostSpan := ⟨env.ctx, 0x918⟩

def HostEnv.field64 (env : HostEnv) (mem : ZellicX86.Memory) (off : Nat) : BitVec 64 :=
  rd64 mem (env.ctx.add off)

def HostEnv.field32 (env : HostEnv) (mem : ZellicX86.Memory) (off : Nat) : BitVec 32 :=
  rd32 mem (env.ctx.add off)

/-- `ctx.cu` (`+0x58`). -/
abbrev HostEnv.cu (env : HostEnv) (mem : ZellicX86.Memory) : BitVec 64 := env.field64 mem 0x58
/-- `ctx.exit_code` (`+0x60`). -/
abbrev HostEnv.exitCode (env : HostEnv) (mem : ZellicX86.Memory) : BitVec 32 := env.field32 mem 0x60
/-- `ctx.syscall_id` (`+0x64`). -/
abbrev HostEnv.syscallId (env : HostEnv) (mem : ZellicX86.Memory) : BitVec 32 := env.field32 mem 0x64
/-- `ctx.syscall_trampoline` (`+0xB0`). -/
abbrev HostEnv.tramp (env : HostEnv) (mem : ZellicX86.Memory) : BitVec 64 := env.field64 mem 0xB0
/-- `ctx.fault_vaddr` (`+0xF8`). -/
abbrev HostEnv.faultVaddr (env : HostEnv) (mem : ZellicX86.Memory) : BitVec 64 := env.field64 mem 0xF8
/-- `ctx.fault_len` (`+0x100`). -/
abbrev HostEnv.faultLen (env : HostEnv) (mem : ZellicX86.Memory) : BitVec 32 := env.field32 mem 0x100
/-- `ctx.fault_kind` (`+0x104`). -/
abbrev HostEnv.faultKind (env : HostEnv) (mem : ZellicX86.Memory) : BitVec 32 := env.field32 mem 0x104

/-- The context and the native stack are mapped read-write, the three spans are canonical and
    pairwise disjoint, and no two virtual pages share a frame. -/
structure EnvOk (feat : Features) (env : HostEnv) (s : State) : Prop where
  ctx_canon   : env.ctxSpan.canonicalLa48
  stack_canon : env.stack.canonicalLa48
  code_canon  : env.code.canonicalLa48
  ctx_stack   : env.ctxSpan.disjoint env.stack
  ctx_code    : env.ctxSpan.disjoint env.code
  stack_code  : env.stack.disjoint env.code
  ctx_read    : X86SpanPerm feat s env.ctxSpan .read
  ctx_write   : X86SpanPerm feat s env.ctxSpan .write
  stack_read  : X86SpanPerm feat s env.stack .read
  stack_write : X86SpanPerm feat s env.stack .write
  noalias     : X86PrivNoAlias s.proc.mm.mem

/-! ## 3. Guest memory as the host lays it out -/

/-- One 32-byte `TrjittExtRegion`: `vm_addr +0`, `len +8`, `host_ptr +16`, `flags +24`. -/
structure ExtEntry where
  vmAddr  : BitVec 64
  len     : BitVec 64
  hostPtr : Addr
  flags   : BitVec 32

/-- The entry `e` is stored at `a`. -/
def ExtEntry.At (e : ExtEntry) (mem : ZellicX86.Memory) (a : Addr) : Prop :=
  rd64 mem a = e.vmAddr ∧ rd64 mem (a.add 8) = e.len ∧ rd64 mem (a.add 16) = e.hostPtr ∧
  rd32 mem (a.add 24) = e.flags

/-- What host memory is given to: the buffer of a flat region, the ext-region table, and the
    buffer of one further guest region (an account). -/
inductive Owner where
  | flat (rid : MemRegionId)
  | table
  | ext (i : Nat)
deriving DecidableEq

/-- Where the host keeps guest memory: one buffer per flat region and per account, and the ext-region
    table. An entry of the table shows a piece of a region, `home k` says of which. Accounts may be shown in
    several pieces, pieces may overlap, and the table may list a flat region too.

    Stores go straight to the first `opened rid` bytes of a flat region: a host that wants to know how far a
    program wrote opens less than the region, and lists the region in the table. -/
structure HostLayout where
  flatPtr : MemRegionId → Addr
  opened  : MemRegionId → Nat
  acct    : Nat → Addr
  extPtr  : Addr
  count   : Nat
  ext     : Nat → ExtEntry
  home    : Nat → Owner

/-- What `L` shows, `K` shows at the same host address and with at least the same rights: the flat regions are where they were, and
    each row of `L` lies inside a row of `K`. The host may open more of a row, split off or join rows, and renumber them. A pointer
    into guest memory that is good under `L` is good under `K` (`WinPtr.wider`): native code may keep it over a call that leaves the
    layout wider. -/
structure HostLayout.Wider (L K : HostLayout) : Prop where
  flatPtr : K.flatPtr = L.flatPtr
  row     : ∀ k, k < L.count → ∃ j, j < K.count ∧ (K.ext j).vmAddr.toNat ≤ (L.ext k).vmAddr.toNat ∧
              (L.ext k).vmAddr.toNat + (L.ext k).len.toNat ≤ (K.ext j).vmAddr.toNat + (K.ext j).len.toNat ∧
              (L.ext k).hostPtr = Addr.add (K.ext j).hostPtr ((L.ext k).vmAddr.toNat - (K.ext j).vmAddr.toNat) ∧
              ((L.ext k).flags &&& 3 = 1 → (K.ext j).flags &&& 3 = 1)

/-- A layout whose rows keep their numbers and places, and get no shorter, is wider. -/
theorem HostLayout.Wider.of_rows {L K : HostLayout} (flat : K.flatPtr = L.flatPtr) (count : K.count = L.count)
    (row : ∀ k, k < L.count → (K.ext k).vmAddr = (L.ext k).vmAddr ∧ (K.ext k).hostPtr = (L.ext k).hostPtr ∧
      (K.ext k).flags = (L.ext k).flags ∧ (L.ext k).len.toNat ≤ (K.ext k).len.toNat) : L.Wider K :=
  ⟨flat, fun k hk => by
    obtain ⟨a, b, c, d⟩ := row k hk
    refine ⟨k, by rw [count]; exact hk, by rw [a]; exact Nat.le_refl _, by rw [a]; exact Nat.add_le_add_left d _, ?_, by rw [c]; exact id⟩
    rw [a, b, Nat.sub_self]
    exact (BitVec.add_zero _).symm⟩

theorem HostLayout.Wider.refl (L : HostLayout) : L.Wider L :=
  .of_rows rfl rfl fun _ _ => ⟨rfl, rfl, rfl, Nat.le_refl _⟩

theorem HostLayout.Wider.trans {L K M : HostLayout} (h : L.Wider K) (k : K.Wider M) : L.Wider M :=
  ⟨k.flatPtr.trans h.flatPtr, fun i hi => by
    obtain ⟨j, hj, a1, a2, a3, a4⟩ := h.row i hi
    obtain ⟨n, hn, b1, b2, b3, b4⟩ := k.row j hj
    refine ⟨n, hn, Nat.le_trans b1 a1, Nat.le_trans a2 b2, ?_, fun e => b4 (a4 e)⟩
    rw [a3, b3]
    unfold Addr.add
    rw [BitVec.add_assoc, ← BitVec.ofNat_add,
      show (K.ext j).vmAddr.toNat - (M.ext n).vmAddr.toNat + ((L.ext i).vmAddr.toNat - (K.ext j).vmAddr.toNat) =
        (L.ext i).vmAddr.toNat - (M.ext n).vmAddr.toNat by omega]⟩

/-- **Rows may be joined.** Two rows that stand around a hidden span, and the one row a host shows once that span is open: the layout
    is wider, although it has one row less. -/
theorem HostLayout.Wider.of_join {L K : HostLayout} {n gap : Nat} (flat : K.flatPtr = L.flatPtr) (two : L.count = 2) (one : K.count = 1)
    (first : (K.ext 0).vmAddr = (L.ext 0).vmAddr ∧ (K.ext 0).hostPtr = (L.ext 0).hostPtr)
    (rights : ∀ k, k < 2 → (K.ext 0).flags &&& 3 = (L.ext k).flags &&& 3) (len : (L.ext 0).len.toNat = n)
    (next : (L.ext 1).vmAddr.toNat = (L.ext 0).vmAddr.toNat + n + gap ∧ (L.ext 1).hostPtr = Addr.add (L.ext 0).hostPtr (n + gap))
    (whole : (K.ext 0).len.toNat = n + gap + (L.ext 1).len.toNat) : L.Wider K :=
  ⟨flat, fun k hk => by
    refine ⟨0, by omega, ?_⟩
    rw [rights k (by omega), first.1, first.2]
    match k, hk with
    | 0, _ => exact ⟨Nat.le_refl _, by omega, by rw [Nat.sub_self]; exact (BitVec.add_zero _).symm, id⟩
    | 1, _ => exact ⟨by omega, by omega, by rw [next.2, next.1]; congr 1; omega, id⟩
    | k + 2, h => omega⟩

/-- The guest region of an owner. The table is none. -/
def regionOf (m : GuestMem) : Owner → MemRegion
  | .flat rid => getRegion m rid
  | .table => { vaddr := 0, data := ByteArray.empty, writable := false }
  | .ext i => m.extRegions[i]!

/-- Where the owner's bytes start in host memory. -/
def HostLayout.base (L : HostLayout) : Owner → Addr
  | .flat rid => L.flatPtr rid
  | .table => L.extPtr
  | .ext i => L.acct i

/-- The host span of an owner. -/
def span (L : HostLayout) (m : GuestMem) : Owner → HostSpan
  | .flat rid => ⟨L.flatPtr rid, (getRegion m rid).data.size⟩
  | .table => ⟨L.extPtr, 32 * L.count⟩
  | .ext i => ⟨L.acct i, (m.extRegions[i]!).data.size⟩

/-- The owner exists in `m`. -/
def Owner.Valid (m : GuestMem) : Owner → Prop
  | .ext i => i < m.extRegions.size
  | _ => True

/-- Distinct owners occupy disjoint host spans: no two guest regions share host bytes, and none
    overlaps the ext-region table. -/
def Apart (L : HostLayout) (m : GuestMem) : Prop :=
  ∀ o o', o.Valid m → o'.Valid m → o ≠ o' → (span L m o).disjoint (span L m o')

/-- The host spans that hold guest data or the ext-region table. -/
inductive HostLayout.Owns (L : HostLayout) (m : GuestMem) : HostSpan → Prop
  | flat (rid : MemRegionId) : Owns L m ⟨L.flatPtr rid, (getRegion m rid).data.size⟩
  | table : Owns L m ⟨L.extPtr, 32 * L.count⟩
  | ext (i : Nat) (h : i < m.extRegions.size) :
      Owns L m ⟨L.acct i, (m.extRegions[i]!).data.size⟩

/-- `ctx.{rodata,stack,heap,input}_ptr`. -/
def flatPtrOff : MemRegionId → Nat
  | .rodata => 0x68 | .stack => 0x78 | .heap => 0x88 | .input => 0x98

/-- `ctx.{rodata,stack,heap,input}_len`. -/
def flatLenOff : MemRegionId → Nat
  | .rodata => 0x70 | .stack => 0x80 | .heap => 0x90 | .input => 0xA0

/-- `ctx.{stack,heap,input}_wptr` (`rodata` has no store view). -/
def flatWptrOff : MemRegionId → Nat
  | .rodata => 0x68 | .stack => 0xC8 | .heap => 0xD8 | .input => 0xE8

/-- `ctx.{stack,heap,input}_wlen` (`rodata` has no store view). -/
def flatWlenOff : MemRegionId → Nat
  | .rodata => 0x70 | .stack => 0xD0 | .heap => 0xE0 | .input => 0xF0

/-- Guest base of a flat region; the native code recognizes it by `vaddr >>> 32`. -/
def flatBase : MemRegionId → UInt64
  | .rodata => 0 | .stack => 0x200000000 | .heap => 0x300000000 | .input => 0x400000000

/-- Two guest regions occupy disjoint guest address ranges. -/
def guestDisjoint (a b : MemRegion) : Prop :=
  a.vaddr.toNat + a.data.size ≤ b.vaddr.toNat ∨ b.vaddr.toNat + b.data.size ≤ a.vaddr.toNat

/-- An entry lies within the guest region and its host pointer includes the same
    offset. The guest region is writable exactly when the two low flag bits indicate
    direct write (1) or copy-on-write (2). Higher bits, including GROWABLE, are free here.
    No execution or callback follows from this predicate alone. -/
structure Piece (g : MemRegion) (p : Addr) (e : ExtEntry) : Prop where
  lo           : g.vaddr.toNat ≤ e.vmAddr.toNat
  hi           : e.vmAddr.toNat + e.len.toNat ≤ g.vaddr.toNat + g.data.size
  host         : e.hostPtr = p.add (e.vmAddr.toNat - g.vaddr.toNat)
  writable_iff : g.writable = true ↔ (e.flags &&& 3 = 1 ∨ e.flags &&& 3 = 2)

/-- `k` is the last entry that starts at or below the guest address `a`: the one the search of either
    target ends at. -/
structure Candidate (L : HostLayout) (a : UInt64) (k : Nat) : Prop where
  lt   : k < L.count
  le   : (L.ext k).vmAddr.toNat ≤ a.toNat
  last : ∀ j, k < j → j < L.count → a.toNat < (L.ext j).vmAddr.toNat

theorem Candidate.unique {L : HostLayout} {a : UInt64} {c c' : Nat} (h : Candidate L a c) (h' : Candidate L a c') : c = c' := by
  rcases Nat.lt_trichotomy c c' with hlt | heq | hgt
  · have := h.last c' hlt h'.lt; have := h'.le; omega
  · exact heq
  · have := h'.last c hgt h.lt; have := h.le; omega

/-- **What the table owes the guest.** Its entries ascend, each is a piece of a region, and an access of up to 8
    bytes inside an account lies in the last entry that starts at or below it. Nothing is said about longer
    accesses: they may end outside of that entry, and the code then goes by single accesses.

    The last three clauses let the host read the guest's regions off the table: every account is listed, in the
    order of the accounts, and an entry without bytes stands for an account without bytes. Two accounts that
    touch cannot be taken for one in two pieces, since an access across the border lies in an entry only in the
    second case (`TableOk.home_eq`).

    `opened` and `shut` are about the flat regions: nothing is open that the guest may not write, and a region that is
    not open to its end is in the table as an account is, so that a store behind the open part asks the host. -/
structure TableOk (L : HostLayout) (m : GuestMem) : Prop where
  home   : ∀ k, k < L.count → (L.home k).Valid m ∧ L.home k ≠ .table ∧ L.home k ≠ .flat .rodata
  piece  : ∀ k, k < L.count → Piece (regionOf m (L.home k)) (L.base (L.home k)) (L.ext k)
  mono   : ∀ j k, j ≤ k → k < L.count → (L.ext j).vmAddr.toNat ≤ (L.ext k).vmAddr.toNat
  covers : ∀ i, i < m.extRegions.size → ∀ (a : UInt64) (n : Nat), 1 ≤ n → n ≤ 8 →
             (m.extRegions[i]!).vaddr.toNat ≤ a.toNat →
             a.toNat + n ≤ (m.extRegions[i]!).vaddr.toNat + (m.extRegions[i]!).data.size →
             ∃ k, Candidate L a k ∧ L.home k = .ext i ∧ a.toNat + n ≤ (L.ext k).vmAddr.toNat + (L.ext k).len.toNat
  seen   : ∀ i, i < m.extRegions.size → ∃ k, k < L.count ∧ L.home k = .ext i
  order  : ∀ j k i i', j < k → k < L.count → L.home j = .ext i → L.home k = .ext i' →
             i < i' ∨ (i = i' ∧ (m.extRegions[i]!).data.size ≠ 0)
  full   : ∀ k, k < L.count → 0 < (L.ext k).len.toNat ∨
             ∃ i, L.home k = .ext i ∧ (m.extRegions[i]!).data.size = 0
  opened : ∀ rid, L.opened rid ≤ if (getRegion m rid).writable then (getRegion m rid).data.size else 0
  shut   : ∀ rid, rid ≠ .rodata → (getRegion m rid).writable = true → L.opened rid < (getRegion m rid).data.size →
             ∀ (a : UInt64) (n : Nat), 1 ≤ n → n ≤ 8 → (getRegion m rid).vaddr.toNat ≤ a.toNat →
             a.toNat + n ≤ (getRegion m rid).vaddr.toNat + (getRegion m rid).data.size →
             ∃ k, Candidate L a k ∧ L.home k = .flat rid ∧ a.toNat + n ≤ (L.ext k).vmAddr.toNat + (L.ext k).len.toNat

/-- Where the guest's regions lie. -/
structure Regions (m : GuestMem) : Prop where
  flat_vaddr    : ∀ rid, rid ≠ .rodata → (getRegion m rid).vaddr = flatBase rid
  flat_size     : ∀ rid, rid ≠ .rodata → (getRegion m rid).data.size ≤ 2 ^ 32
  ext_sorted    : ∀ i j, i < j → j < m.extRegions.size →
                    (m.extRegions[i]!).vaddr.toNat + (m.extRegions[i]!).data.size ≤ (m.extRegions[j]!).vaddr.toNat
  ext_nowrap    : ∀ i, i < m.extRegions.size →
                    (m.extRegions[i]!).vaddr.toNat + (m.extRegions[i]!).data.size ≤ 2 ^ 64
  ext_flat_disj : ∀ i, i < m.extRegions.size → ∀ rid, guestDisjoint (m.extRegions[i]!) (getRegion m rid)

/-- Two regions at the same place, with the same access right. -/
def SameSpot (g g' : MemRegion) : Prop := g'.vaddr = g.vaddr ∧ g'.data.size = g.data.size ∧ g'.writable = g.writable

/-- Two guests with the same regions, whatever is in them. -/
structure SameShape (m m' : GuestMem) : Prop where
  flat  : ∀ rid, SameSpot (getRegion m rid) (getRegion m' rid)
  count : m'.extRegions.size = m.extRegions.size
  ext   : ∀ i, i < m.extRegions.size → SameSpot (m.extRegions[i]!) (m'.extRegions[i]!)

/-- The guest semantics accepts a `width`-byte store at `vaddr` into one of its ext regions. -/
def GuestExtStoreOk (m : GuestMem) (vaddr : UInt64) (width : Nat) : Prop :=
  ∃ i, i < m.extRegions.size ∧ (m.extRegions[i]!).writable = true ∧
    (m.extRegions[i]!).vaddr.toNat ≤ vaddr.toNat ∧
    vaddr.toNat - (m.extRegions[i]!).vaddr.toNat + width ≤ (m.extRegions[i]!).data.size

/-- The guest semantics accepts a `width`-byte store at `vaddr`. -/
def GuestStoreOk (m : GuestMem) (vaddr : UInt64) (width : Nat) : Prop :=
  (∃ rid, rid ≠ .rodata ∧ (getRegion m rid).writable = true ∧ (getRegion m rid).vaddr.toNat ≤ vaddr.toNat ∧
    vaddr.toNat - (getRegion m rid).vaddr.toNat + width ≤ (getRegion m rid).data.size) ∨
  GuestExtStoreOk m vaddr width

/-- The `width` bytes at `vaddr` lie in the open part of a flat region. -/
def HostLayout.Open (L : HostLayout) (vaddr : UInt64) (width : Nat) : Prop :=
  ∃ rid, rid ≠ .rodata ∧ (flatBase rid).toNat ≤ vaddr.toNat ∧ vaddr.toNat - (flatBase rid).toNat + width ≤ L.opened rid

/-- The physical table facts used by both load helpers, independently of how
a host records the remaining readable extent. -/
class ReadableTable (P : HostLayout → GuestMem → Prop) : Prop where
  home : ∀ {L m}, P L m → ∀ k, k < L.count →
    (L.home k).Valid m ∧ L.home k ≠ .table ∧ L.home k ≠ .flat .rodata
  piece : ∀ {L m}, P L m → ∀ k, k < L.count →
    Piece (regionOf m (L.home k)) (L.base (L.home k)) (L.ext k)
  mono : ∀ {L m}, P L m → ∀ j k, j ≤ k → k < L.count →
    (L.ext j).vmAddr.toNat ≤ (L.ext k).vmAddr.toNat
  covers : ∀ {L m}, P L m → ∀ i, i < m.extRegions.size → ∀ (a : UInt64) (n : Nat), 1 ≤ n → n ≤ 8 →
    (m.extRegions[i]!).vaddr.toNat ≤ a.toNat →
    a.toNat + n ≤ (m.extRegions[i]!).vaddr.toNat + (m.extRegions[i]!).data.size →
    ∃ k, Candidate L a k ∧ L.home k = .ext i ∧
      (a.toNat + n ≤ (L.ext k).vmAddr.toNat + (L.ext k).len.toNat ∨ (L.ext k).flags &&& 8 ≠ 0)

instance : ReadableTable TableOk where
  home h := h.home
  piece h := h.piece
  mono h := h.mono
  covers h i hi a n h1 h8 lo stop :=
    let ⟨k, c, e, b⟩ := h.covers i hi a n h1 h8 lo stop
    ⟨k, c, e, .inl b⟩

/-- **A table policy native code can run under.** Besides what the load helpers use of the rows (`ReadableTable`): nothing is open
    that the guest may not write; a store the guest may do and that is not open finds an entry that takes it, or one that asks the
    host (copy-on-write, or short of the bytes and copy-on-write or growable); and the policy reads the shape of guest memory only.
    `TableOk` is the policy of a table that shows every byte. A table that shows some accounts in part is another
    (`SkewTableOk`). -/
class TablePolicy (P : HostLayout → GuestMem → Prop) : Prop extends ReadableTable P where
  opened : ∀ {L m}, P L m → ∀ rid, L.opened rid ≤ if (getRegion m rid).writable then (getRegion m rid).data.size else 0
  store  : ∀ {L m}, P L m → Regions m → ∀ {a : UInt64} {n : Nat}, 1 ≤ n → n ≤ 8 → GuestStoreOk m a n → ¬ L.Open a n →
    ∃ k, Candidate L a k ∧
      ((a.toNat - (L.ext k).vmAddr.toNat + n ≤ (L.ext k).len.toNat ∧
        ((L.ext k).flags &&& 3 = 1 ∨ (L.ext k).flags &&& 3 = 2)) ∨
       (¬ a.toNat - (L.ext k).vmAddr.toNat + n ≤ (L.ext k).len.toNat ∧ (L.ext k).flags &&& 6 ≠ 0))
  congr  : ∀ {L m m'}, P L m → SameShape m m' → P L m'

open Lean in
/-- The table policy of the place of use: a local `policy`, and `TableOk` where there is none. A file of the simulation that
    declares `variable {policy : HostLayout → GuestMem → Prop}` states its theorems for every table policy; a definition with a
    parameter of that name passes it on. -/
macro "table_policy" : tactic => do
  let p := mkIdent `policy
  `(tactic| first | exact $p | exact Trjitt.Backend.X64HostOracle.TableOk)

/-- The bytes of host memory that `GuestMapped` reads: the owned spans, and the region fields
    (`+0x68 .. +0xF8`) and ext-table fields (`+0x108 .. +0x118`) of the context. -/
def MappedBytes (env : HostEnv) (L : HostLayout) (m : GuestMem) (a : Addr) : Prop :=
  (∃ sp, L.Owns m sp ∧ sp.base.toNat ≤ a.toNat ∧ a.toNat < sp.base.toNat + sp.len) ∨
  (env.ctx.toNat + 0x68 ≤ a.toNat ∧ a.toNat < env.ctx.toNat + 0xF8) ∨
  (env.ctx.toNat + 0x108 ≤ a.toNat ∧ a.toNat < env.ctx.toNat + 0x118)

/-- The guest memory `m` is what the host state `s` holds under layout `L`. The rodata region
    lies below the stack, heap and input regions. -/
structure GuestMapped (ver : Version) (feat : Features) (env : HostEnv) (L : HostLayout)
    (m : GuestMem) (s : State)
    (tables : HostLayout → GuestMem → Prop := by table_policy) : Prop where
  flat_vaddr    : ∀ rid, rid ≠ .rodata → (getRegion m rid).vaddr = flatBase rid
  flat_size     : ∀ rid, rid ≠ .rodata → (getRegion m rid).data.size ≤ 2 ^ 32
  rodata_vaddr  : if ver.lowerRodataVaddr then m.rodata.vaddr = 0
                  else env.field64 s.proc.mm.mem 0xA8 = m.rodata.vaddr.toBitVec
  rodata_ro     : m.rodata.writable = false
  rodata_nowrap : m.rodata.vaddr.toNat + m.rodata.data.size ≤ 2 ^ 64
  rodata_low    : m.rodata.vaddr.toNat + m.rodata.data.size ≤ 2 * 2 ^ 32
  rodata_size   : m.rodata.data.size ≤ 2 ^ 32
  flat_ptr      : ∀ rid, env.field64 s.proc.mm.mem (flatPtrOff rid) = L.flatPtr rid
  flat_len      : ∀ rid, env.field64 s.proc.mm.mem (flatLenOff rid) =
                    BitVec.ofNat 64 (getRegion m rid).data.size
  flat_wptr     : ∀ rid, rid ≠ .rodata →
                    env.field64 s.proc.mm.mem (flatWptrOff rid) = L.flatPtr rid
  flat_wlen     : ∀ rid, rid ≠ .rodata → env.field64 s.proc.mm.mem (flatWlenOff rid) =
                    BitVec.ofNat 64 (L.opened rid)
  /-- `ctx.halt_pc` (`+0xC0`), which emitted code writes only when it halts, asks for such answers only where the host
      would give them. -/
  leave         : env.field64 s.proc.mm.mem 0xC0 = memLeaveWord → env.answers = true
  flat_sync     : ∀ rid, X86RegionBytesSynced (L.flatPtr rid) (getRegion m rid) s.proc.mm.mem
  flat_write    : ∀ rid, (getRegion m rid).writable = true →
                    X86SpanPerm feat s ⟨L.flatPtr rid, (getRegion m rid).data.size⟩ .write
  ext_count     : env.field64 s.proc.mm.mem 0x110 = BitVec.ofNat 64 L.count
  ext_ptr       : env.field64 s.proc.mm.mem 0x108 = L.extPtr
  ext_ptr_ne    : L.count ≠ 0 → L.extPtr ≠ 0
  ext_at        : ∀ k, k < L.count →
                    (L.ext k).At s.proc.mm.mem (L.extPtr.add (32 * k))
  ext_ok        : tables L m
  ext_write     : ∀ k, k < L.count → (L.ext k).flags &&& 3 = 1 →
                    X86SpanPerm feat s ⟨(L.ext k).hostPtr, (L.ext k).len.toNat⟩ .write
  ext_sync      : ∀ i, i < m.extRegions.size →
                    X86RegionBytesSynced (L.acct i) (m.extRegions[i]!) s.proc.mm.mem
  ext_sorted    : ∀ i j, i < j → j < m.extRegions.size →
                    (m.extRegions[i]!).vaddr.toNat + (m.extRegions[i]!).data.size ≤
                      (m.extRegions[j]!).vaddr.toNat
  ext_nowrap    : ∀ i, i < m.extRegions.size →
                    (m.extRegions[i]!).vaddr.toNat + (m.extRegions[i]!).data.size ≤ 2 ^ 64
  ext_flat_disj : ∀ i, i < m.extRegions.size → ∀ rid,
                    guestDisjoint (m.extRegions[i]!) (getRegion m rid)
  owned_canon   : ∀ sp, L.Owns m sp → sp.canonicalLa48
  owned_read    : ∀ sp, L.Owns m sp → X86SpanPerm feat s sp .read
  owned_sep     : ∀ sp, L.Owns m sp →
                    sp.disjoint env.ctxSpan ∧ sp.disjoint env.stack ∧ sp.disjoint env.code
  owned_nonnull : ∀ sp, L.Owns m sp → sp.len ≠ 0 → sp.base ≠ 0
  apart         : Apart L m
  /-- The policy is one native code can run under. A proof about that code takes what it needs of the table from here. -/
  policy_ok     : TablePolicy tables := by infer_instance

theorem spanPerm_frame {feat : Features} {s s' : State} {sp : HostSpan} {acc : Access}
    (hpk : s'.cpu.pkru = s.cpu.pkru)
    (hchk : ∀ (feat : Features) (pkru : BitVec 32) (acc : Access) (a : Addr),
      s'.proc.mm.mem.check feat pkru acc a = s.proc.mm.mem.check feat pkru acc a)
    (h : X86SpanPerm feat s sp acc) : X86SpanPerm feat s' sp acc := by
  intro i hi
  obtain ⟨hcan, hc⟩ := h i hi
  exact ⟨hcan, by rw [hpk, hchk]; exact hc⟩

/-- A context field inside the two ranges `GuestMapped` reads keeps its value when those bytes
    are untouched. -/
theorem field64_frame {feat : Features} {env : HostEnv} {L : HostLayout} {m : GuestMem}
    {s s' : State} (henv : EnvOk feat env s)
    (hrd : ∀ a : Addr, MappedBytes env L m a →
      s'.proc.mm.mem.readByte a = s.proc.mm.mem.readByte a)
    (off : Nat)
    (hoff : (0x68 ≤ off ∧ off + 8 ≤ 0xF8) ∨ (0x108 ≤ off ∧ off + 8 ≤ 0x118)) :
    env.field64 s'.proc.mm.mem off = env.field64 s.proc.mm.mem off := by
  unfold HostEnv.field64
  apply rd64_congr
  intro k hk
  rw [addr_add_add]
  apply hrd
  have hnat : (env.ctx.add (off + k)).toNat = env.ctx.toNat + (off + k) :=
    span_add_toNat (sp := env.ctxSpan) henv.ctx_canon (by
      show off + k ≤ 0x918
      rcases hoff with h | h <;> omega)
  rcases hoff with h | h
  · exact Or.inr (Or.inl (by rw [hnat]; omega))
  · exact Or.inr (Or.inr (by rw [hnat]; omega))

/-- `GuestMapped` depends on the host state only through the access rights, `PKRU`, and the bytes
    in `MappedBytes`. -/
theorem GuestMapped.frame {tables : HostLayout → GuestMem → Prop} {ver : Version} {feat : Features} {env : HostEnv} {L : HostLayout}
    {m : GuestMem} {s s' : State}
    (h : GuestMapped ver feat env L m s tables) (henv : EnvOk feat env s)
    (hpk : s'.cpu.pkru = s.cpu.pkru)
    (hchk : ∀ (feat : Features) (pkru : BitVec 32) (acc : Access) (a : Addr),
      s'.proc.mm.mem.check feat pkru acc a = s.proc.mm.mem.check feat pkru acc a)
    (hrd : ∀ a : Addr, MappedBytes env L m a →
      s'.proc.mm.mem.readByte a = s.proc.mm.mem.readByte a) :
    GuestMapped ver feat env L m s' tables := by
  have hf := field64_frame (L := L) (m := m) henv hrd
  have ho : ∀ sp, L.Owns m sp → ∀ i, i < sp.len →
      s'.proc.mm.mem.readByte (Addr.add sp.base i) = s.proc.mm.mem.readByte (Addr.add sp.base i) := by
    intro sp hsp i hi
    apply hrd
    have hnat := span_add_toNat (h.owned_canon sp hsp) (Nat.le_of_lt hi)
    exact Or.inl ⟨sp, hsp, by rw [hnat]; omega, by rw [hnat]; omega⟩
  have htab : ∀ i, i < L.count → ∀ j, j < 32 →
      s'.proc.mm.mem.readByte (L.extPtr.add (32 * i + j)) =
        s.proc.mm.mem.readByte (L.extPtr.add (32 * i + j)) := by
    intro i hi j hj
    exact ho _ .table (32 * i + j) (by show 32 * i + j < 32 * L.count; omega)
  refine
    { flat_vaddr := h.flat_vaddr
      flat_size := h.flat_size
      rodata_vaddr := ?_
      rodata_ro := h.rodata_ro
      rodata_nowrap := h.rodata_nowrap
      rodata_low := h.rodata_low
      rodata_size := h.rodata_size
      flat_ptr := fun rid => (hf _ (by cases rid <;> decide)).trans (h.flat_ptr rid)
      flat_len := fun rid => (hf _ (by cases rid <;> decide)).trans (h.flat_len rid)
      flat_wptr := fun rid hr => (hf _ (by cases rid <;> decide)).trans (h.flat_wptr rid hr)
      flat_wlen := fun rid hr => (hf _ (by cases rid <;> decide)).trans (h.flat_wlen rid hr)
      leave := fun e => h.leave ((hf _ (by decide)).symm.trans e)
      flat_sync := fun rid i hi => (ho _ (.flat rid) i hi).trans (h.flat_sync rid i hi)
      flat_write := fun rid hw => spanPerm_frame hpk hchk (h.flat_write rid hw)
      ext_count := (hf _ (by decide)).trans h.ext_count
      ext_ptr := (hf _ (by decide)).trans h.ext_ptr
      ext_ptr_ne := h.ext_ptr_ne
      ext_at := ?_
      ext_ok := h.ext_ok
      policy_ok := h.policy_ok
      ext_write := fun k hk hw => spanPerm_frame hpk hchk (h.ext_write k hk hw)
      ext_sync := fun i hi k hk => (ho _ (.ext i hi) k hk).trans (h.ext_sync i hi k hk)
      ext_sorted := h.ext_sorted
      ext_nowrap := h.ext_nowrap
      ext_flat_disj := h.ext_flat_disj
      owned_canon := h.owned_canon
      owned_read := fun sp hsp => spanPerm_frame hpk hchk (h.owned_read sp hsp)
      owned_sep := h.owned_sep
      owned_nonnull := h.owned_nonnull
      apart := h.apart }
  · have h0 := h.rodata_vaddr
    split
    · rename_i hv; simpa [hv] using h0
    · rename_i hv
      rw [hf _ (by decide)]
      simpa [hv] using h0
  · intro i hi
    obtain ⟨h1, h2, h3, h4⟩ := h.ext_at i hi
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [← h1]; apply rd64_congr; intro k hk
      rw [addr_add_add]; exact htab i hi k (by omega)
    · rw [← h2]; apply rd64_congr; intro k hk
      rw [addr_add_add, addr_add_add]; exact htab i hi (8 + k) (by omega)
    · rw [← h3]; apply rd64_congr; intro k hk
      rw [addr_add_add, addr_add_add]; exact htab i hi (16 + k) (by omega)
    · rw [← h4]; apply rd32_congr; intro k hk
      rw [addr_add_add, addr_add_add]; exact htab i hi (24 + k) (by omega)

#trjitt_verify_axioms GuestMapped.frame

/-! ## 4. One call of `ctx.syscall_trampoline(ctx)` -/

/-- System V AMD64 conditions the emitted code establishes at the callee's first instruction:
    `rdi = ctx`, the return address is on the native stack, `rsp + 8` is 16-byte aligned, and the
    direction flag is clear. -/
structure CallAbi (env : HostEnv) (s : State) : Prop where
  rdi      : s.cpu.gpr.rdi = env.ctx
  align    : s.cpu.gpr.rsp.toNat % 16 = 8
  ret_slot : env.stack.base.toNat ≤ s.cpu.gpr.rsp.toNat ∧
             s.cpu.gpr.rsp.toNat + 8 ≤ env.stack.base.toNat + env.stack.len
  df       : s.cpu.rflags.df = false

/-- The context's trampoline is set, canonical and outside the code image, so the emitted
    `call [ctx.syscall_trampoline]` leaves the image for the host. -/
structure TrampOk (feat : Features) (env : HostEnv) (mem : ZellicX86.Memory) : Prop where
  ne    : env.tramp mem ≠ 0
  canon : Addr.canonical feat.la57 (env.tramp mem) = true
  out   : ¬ (env.code.base.toNat ≤ (env.tramp mem).toNat ∧
            (env.tramp mem).toNat < env.code.base.toNat + env.code.len)

/-- What every call preserves. `s` is the state at the callee's first instruction and `t` the
    state after its `ret`.

    The callee returns to the address at `[rsp]` with `rsp + 8`, keeps `rbx`, `rbp`, `r12 .. r15`,
    leaves the code image and every stack byte at or above the caller's `rsp` alone, keeps the
    context and the native stack mapped, leaves a usable trampoline in the context (it may
    install another one), leaves the thread's shadow-stack state alone, and
    returns with `TF`, `AC` and `DF` clear. It may
    change `rax`, `rcx`, `rdx`, `rsi`, `rdi`, `r8 .. r11`, the arithmetic flags and every vector
    register: the emitted code saves the low halves of `xmm5` and `xmm6` itself. -/
structure SysVReturn (feat : Features) (env : HostEnv) (s t : State) : Prop where
  rip    : t.cpu.rip = rd64 s.proc.mm.mem s.cpu.gpr.rsp
  rsp    : t.cpu.gpr.rsp = s.cpu.gpr.rsp + 8
  rbx    : t.cpu.gpr.rbx = s.cpu.gpr.rbx
  rbp    : t.cpu.gpr.rbp = s.cpu.gpr.rbp
  r12    : t.cpu.gpr.r12 = s.cpu.gpr.r12
  r13    : t.cpu.gpr.r13 = s.cpu.gpr.r13
  r14    : t.cpu.gpr.r14 = s.cpu.gpr.r14
  r15    : t.cpu.gpr.r15 = s.cpu.gpr.r15
  tf     : t.cpu.rflags.tf = false
  ac     : t.cpu.rflags.ac = false
  df     : t.cpu.rflags.df = false
  pkru   : t.cpu.pkru = s.cpu.pkru
  shstk  : t.thread.shstk = s.thread.shstk
  code   : SpanKept env.code s.proc.mm.mem t.proc.mm.mem
  frames : ∀ a : Addr, s.cpu.gpr.rsp.toNat + 8 ≤ a.toNat →
             a.toNat < env.stack.base.toNat + env.stack.len →
             t.proc.mm.mem.readByte a = s.proc.mm.mem.readByte a
  env_ok : EnvOk feat env s → EnvOk feat env t
  tramp  : TrampOk feat env s.proc.mm.mem → TrampOk feat env t.proc.mm.mem

/-- The native store path translates the `width` bytes at `vaddr` without asking the host: they are open, or the entry
    the search finds for `vaddr` holds them and is writable and not `COW`. -/
def HostLayout.StoreHit (L : HostLayout) (vaddr : UInt64) (width : Nat) : Prop :=
  L.Open vaddr width ∨ ∃ k, Candidate L vaddr k ∧ (L.ext k).flags &&& 3 = 1 ∧
    vaddr.toNat - (L.ext k).vmAddr.toNat + width ≤ (L.ext k).len.toNat

/-- A store to account `i` may still have to ask the host. -/
def HostLayout.Pending (L : HostLayout) (i : Nat) : Prop :=
  ∃ k, k < L.count ∧ L.home k = .ext i ∧ (L.ext k).flags &&& 3 = 2

/-- `sp` is mapped memory the host can move account `i` into: as long as the account, readable and
    writable, and apart from everything else that is in use. -/
structure SpareFor (feat : Features) (env : HostEnv) (L : HostLayout) (m : GuestMem) (s : State)
    (i : Nat) (sp : HostSpan) : Prop where
  len     : sp.len = (m.extRegions[i]!).data.size
  canon   : sp.canonicalLa48
  nonnull : sp.base ≠ 0
  read    : X86SpanPerm feat s sp .read
  write   : X86SpanPerm feat s sp .write
  sep     : sp.disjoint env.ctxSpan ∧ sp.disjoint env.stack ∧ sp.disjoint env.code
  owned   : ∀ sp', L.Owns m sp' → sp.disjoint sp'

/-- The host can serve every store fault under this layout: each account with a pending copy-on-write has
    spare memory of its own. -/
structure HostLayout.Servable (feat : Features) (env : HostEnv) (L : HostLayout) (m : GuestMem)
    (s : State) : Prop where
  room  : ∃ spare : Nat → HostSpan,
            (∀ i, i < m.extRegions.size → L.Pending i → SpareFor feat env L m s i (spare i)) ∧
            (∀ i j, i < m.extRegions.size → j < m.extRegions.size → i ≠ j →
              L.Pending i → L.Pending j → (spare i).disjoint (spare j))

/-- Spare memory depends on the layout of guest memory and on access rights only. -/
theorem HostLayout.Servable.frame {feat : Features} {env : HostEnv} {L : HostLayout}
    {m m' : GuestMem} {s s' : State} (h : L.Servable feat env m s)
    (hpk : s'.cpu.pkru = s.cpu.pkru)
    (hchk : ∀ (feat : Features) (pkru : BitVec 32) (acc : Access) (a : Addr),
      s'.proc.mm.mem.check feat pkru acc a = s.proc.mm.mem.check feat pkru acc a)
    (hflat : ∀ rid, (getRegion m' rid).data.size = (getRegion m rid).data.size)
    (hext : m'.extRegions.size = m.extRegions.size)
    (hacct : ∀ i, i < m.extRegions.size → (m'.extRegions[i]!).data.size = (m.extRegions[i]!).data.size := by exact fun _ _ => rfl) :
    L.Servable feat env m' s' := by
  obtain ⟨spare, h1, h2⟩ := h
  refine ⟨spare, fun i hi hf => ?_, fun i j hi hj => h2 i j (by omega) (by omega)⟩
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := h1 i (by omega) hf
  refine ⟨a1.trans (hacct i (by omega)).symm, a2, a3, spanPerm_frame hpk hchk a4, spanPerm_frame hpk hchk a5, a6,
    fun sp' ho => ?_⟩
  refine a7 sp' ?_
  cases ho with
  | flat rid => rw [hflat rid]; exact .flat rid
  | table => exact .table
  | ext j hj => rw [hacct j (by omega)]; exact .ext j (by omega)

/-- `ctx.regs[0..10]` are as they were. -/
def RegsKept (env : HostEnv) (mem mem' : ZellicX86.Memory) : Prop :=
  ∀ i, i < 11 → env.field64 mem' (8 * i) = env.field64 mem (8 * i)

theorem RegsKept.trans {env : HostEnv} {m m' m'' : ZellicX86.Memory} (h : RegsKept env m m')
    (h' : RegsKept env m' m'') : RegsKept env m m'' := fun i hi => (h' i hi).trans (h i hi)

/-- Memory that reads the same on `ctx.regs`. -/
theorem regsKept_of_read {feat : Features} {env : HostEnv} {s : State} (henv : EnvOk feat env s)
    {m m' : ZellicX86.Memory} (h : ∀ a : Addr, env.ctx.toNat ≤ a.toNat → a.toNat < env.ctx.toNat + 0x58 →
      m'.readByte a = m.readByte a) : RegsKept env m m' := by
  intro i hi
  refine rd64_congr fun k hk => ?_
  rw [addr_add_add]
  have hn := span_add_toNat (sp := env.ctxSpan) henv.ctx_canon (i := 8 * i + k)
    (by show 8 * i + k ≤ 0x918; omega)
  dsimp only [HostEnv.ctxSpan] at hn
  exact h _ (by omega) (by omega)

/-- Memory that reads the same outside the native stack. -/
theorem regsKept_of_stack {feat : Features} {env : HostEnv} {s : State} (henv : EnvOk feat env s)
    {m m' : ZellicX86.Memory} (h : ∀ a : Addr, ¬ (env.stack.base.toNat ≤ a.toNat ∧
      a.toNat < env.stack.base.toNat + env.stack.len) → m'.readByte a = m.readByte a) : RegsKept env m m' :=
  regsKept_of_read henv fun a h1 h2 => h a (by
    have hd := henv.ctx_stack
    unfold HostSpan.disjoint HostEnv.ctxSpan at hd
    dsimp only at hd
    omega)

/-- The native load path translates the `width` bytes at `vaddr` without asking the host: they lie in a
    flat region (`rodata`, `stack`, `heap`, or `input`), or the entry the search finds for `vaddr`
    holds them. -/
def HostLayout.LoadHit (L : HostLayout) (m : GuestMem) (vaddr : UInt64) (width : Nat) : Prop :=
  (∃ rid, (getRegion m rid).vaddr.toNat ≤ vaddr.toNat ∧
    vaddr.toNat - (getRegion m rid).vaddr.toNat + width ≤ (getRegion m rid).data.size) ∨
  ∃ k, Candidate L vaddr k ∧ vaddr.toNat - (L.ext k).vmAddr.toNat + width ≤ (L.ext k).len.toNat

/-- A guest scalar load. Bulk probes may be wider and use their scalar fallback. -/
def GuestLoadOk (m : GuestMem) (vaddr : UInt64) (width : Nat) : Prop :=
  1 ≤ width ∧ width ≤ 8 ∧
  ((∃ rid, (getRegion m rid).vaddr.toNat ≤ vaddr.toNat ∧
     vaddr.toNat - (getRegion m rid).vaddr.toNat + width ≤ (getRegion m rid).data.size) ∨
   ∃ i, i < m.extRegions.size ∧ (m.extRegions[i]!).vaddr.toNat ≤ vaddr.toNat ∧
     vaddr.toNat - (m.extRegions[i]!).vaddr.toNat + width ≤ (m.extRegions[i]!).data.size)

/-- The eager specialization has no scalar load obligations at a genuine miss. -/
theorem TableOk.loadHit {m : GuestMem} {L : HostLayout} (T : TableOk L m)
    {v : UInt64} {n : Nat} (ok : GuestLoadOk m v n) : L.LoadHit m v n := by
  obtain ⟨h1, h8, h | ⟨i, hi, lo, stop⟩⟩ := ok
  · exact .inl h
  obtain ⟨k, c, _, bound⟩ := T.covers i hi v n h1 h8 lo (by omega)
  exact .inr ⟨k, c, by have := c.le; omega⟩

/-- State at the first instruction of a `FAULT_STORE_AV` callback for a `width`-byte guest store
    at `vaddr`, with `cu` the compute meter the emitted code wrote to `ctx.cu`. -/
structure FaultEntry (ver : Version) (feat : Features) (env : HostEnv) (L : HostLayout)
    (m : GuestMem) (vaddr : UInt64) (width : Nat) (cu : BitVec 64) (s : State)
    (tables : HostLayout → GuestMem → Prop := by table_policy) : Prop where
  abi    : CallAbi env s
  env_ok : EnvOk feat env s
  kind   : env.faultKind s.proc.mm.mem = 2
  fvaddr : env.faultVaddr s.proc.mm.mem = vaddr.toBitVec
  flen   : env.faultLen s.proc.mm.mem = BitVec.ofNat 32 width
  width_pos : 1 ≤ width
  width_le : width ≤ 8
  exit0  : env.exitCode s.proc.mm.mem = 0
  cu     : env.cu s.proc.mm.mem = cu
  mapped : GuestMapped ver feat env L m s tables

/-- State `t` after a `FAULT_STORE_AV` callback entered in state `s` returned.

    `ctx.regs` and `ctx.cu` are unchanged (the cold stepper keeps the guest registers in the
    context while it calls the store helper) and the same guest memory is still mapped, with the flat regions where
    they were. If the callback reports success (`ctx.exit_code = 0`) the faulting bytes now lie in the open part of a
    flat region, or in the entry the search finds for them, which is writable and not `COW` (accounts and the table may have
    moved, and the table may show other pieces), and `fault_vaddr`, `fault_len`, `fault_kind` are zero again. Success therefore makes
    the retried store hit. Failure preserves the opened lengths of flat regions. Account
    entries may change their COW status. Spare memory for every pending entry before the call leaves spare
    memory for every entry still pending after it. -/
structure FaultResult (ver : Version) (feat : Features) (env : HostEnv) (L : HostLayout)
    (m : GuestMem) (vaddr : UInt64) (width : Nat) (cu : BitVec 64) (s t : State)
    (tables : HostLayout → GuestMem → Prop := by table_policy) : Prop where
  cu    : env.cu t.proc.mm.mem = cu
  regs  : RegsKept env s.proc.mm.mem t.proc.mm.mem
  remap : ∃ L' : HostLayout, L'.flatPtr = L.flatPtr ∧ GuestMapped ver feat env L' m t tables ∧
            (L.Servable feat env m s → L'.Servable feat env m t) ∧
            (env.exitCode t.proc.mm.mem = 0 →
              L'.StoreHit vaddr width ∧ env.faultVaddr t.proc.mm.mem = 0 ∧
              env.faultLen t.proc.mm.mem = 0 ∧ env.faultKind t.proc.mm.mem = 0) ∧
            (env.exitCode t.proc.mm.mem ≠ 0 → L'.opened = L.opened)

/-- The load-fault callback ABI, environment, descriptor, meter and guest mapping at
    entry, together with the absence of a current load hit. The candidate and lazy-read bit
    belong to the separate dispatch condition `LoadNeedsHost`. -/
structure LoadFaultEntry (ver : Version) (feat : Features) (env : HostEnv) (L : HostLayout)
    (m : GuestMem) (vaddr : UInt64) (width : Nat) (cu : BitVec 64) (s : State)
    (tables : HostLayout → GuestMem → Prop := by table_policy) : Prop where
  abi       : CallAbi env s
  env_ok    : EnvOk feat env s
  kind      : env.faultKind s.proc.mm.mem = 1
  fvaddr    : env.faultVaddr s.proc.mm.mem = vaddr.toBitVec
  flen      : env.faultLen s.proc.mm.mem = BitVec.ofNat 32 width
  width_pos : 1 ≤ width
  width_lt  : width < 2 ^ 32
  exit0     : env.exitCode s.proc.mm.mem = 0
  cu        : env.cu s.proc.mm.mem = cu
  mapped    : GuestMapped ver feat env L m s tables
  missed    : ¬ L.LoadHit m vaddr width

/-- State `t` after a `FAULT_LOAD_AV` (`1`) callback entered in state `s` returned.

    `ctx.regs` and `ctx.cu` are unchanged and the same guest memory is still mapped, with the flat
    regions where they were. If the callback reports success (`ctx.exit_code = 0`), it has opened the bytes:
    the retried load hits (`L'.LoadHit m vaddr width`), and `fault_vaddr`, `fault_len`, `fault_kind` are zero. A host that took
    `TRJITT_EXT_REGION_LAZY_READ` off the entry without opening it would make a load fail that the guest may do. -/
structure LoadFaultResult (ver : Version) (feat : Features) (env : HostEnv) (L : HostLayout)
    (m : GuestMem) (vaddr : UInt64) (width : Nat) (cu : BitVec 64) (s t : State)
    (tables : HostLayout → GuestMem → Prop := by table_policy) : Prop where
  cu    : env.cu t.proc.mm.mem = cu
  regs  : RegsKept env s.proc.mm.mem t.proc.mm.mem
  remap : ∃ L' : HostLayout, L'.flatPtr = L.flatPtr ∧ GuestMapped ver feat env L' m t tables ∧
            (L.Servable feat env m s → L'.Servable feat env m t) ∧
            (env.exitCode t.proc.mm.mem = 0 →
              L'.LoadHit m vaddr width ∧ L.Wider L' ∧
              env.faultVaddr t.proc.mm.mem = 0 ∧
              env.faultLen t.proc.mm.mem = 0 ∧ env.faultKind t.proc.mm.mem = 0) ∧
            (env.exitCode t.proc.mm.mem ≠ 0 →
              L'.opened = L.opened ∧ L'.count = L.count ∧ L'.ext = L.ext)

/-- `ctx.regs[0..10]` and `ctx.cu` hold the registers and meter of `vm`. -/
def CtxHolds (env : HostEnv) (vm : VmState) (mem : ZellicX86.Memory) : Prop :=
  (∀ i, i < 11 → env.field64 mem (8 * i) = (vm.regs[i]!).toBitVec) ∧
  env.cu mem = vm.cu.toBitVec

/-- State at the first instruction of the callback for guest syscall `hash` in guest state `vm`:
    the emitted trampoline stored `syscall_id`, cleared `exit_code` and `fault_kind`, and synced
    the registers and the meter.

    `room` gives the host the spare memory to privatize an account it writes. -/
structure SyscallEntry (ver : Version) (feat : Features) (env : HostEnv) (L : HostLayout)
    (vm : VmState) (hash : UInt32) (s : State)
    (tables : HostLayout → GuestMem → Prop := by table_policy) : Prop where
  abi    : CallAbi env s
  env_ok : EnvOk feat env s
  kind   : env.faultKind s.proc.mm.mem = 0
  id     : env.syscallId s.proc.mm.mem = hash.toBitVec
  exit0  : env.exitCode s.proc.mm.mem = 0
  regs   : RegsWf vm
  holds  : CtxHolds env vm s.proc.mm.mem
  mapped : GuestMapped ver feat env L vm.mem s tables
  room   : L.Servable feat env vm.mem s

/-- State after the callback for guest syscall `hash` returned: the context holds the image of
    `sys hash vm`.

    `.cont vm'` leaves `exit_code = 0`. `fault_kind` is then `0`, or the hint
    `TRJITT_HOST_REGIONS_UNCHANGED` (`0x80000000`), which promises that the flat regions did not move and are
    open as far as before.
    `.halt code vm'` is signalled by a non-zero `exit_code`, equal to `code` unless
    `code = .syscallAbort`. No `exit_code` can signal `.halt .ok`.

    A host with spare memory for every pending entry has it again after a syscall that continues.
    The guest stack stays where it is: the call records of outer frames hold host addresses into
    it. -/
def SyscallResult (ver : Version) (feat : Features) (env : HostEnv) (sys : SyscallHandler)
    (L : HostLayout) (vm : VmState) (hash : UInt32) (s t : State)
    (tables : HostLayout → GuestMem → Prop := by table_policy) : Prop :=
  match sys hash vm with
  | .cont vm' =>
    env.exitCode t.proc.mm.mem = 0 ∧ CtxHolds env vm' t.proc.mm.mem ∧
    (env.faultKind t.proc.mm.mem = 0 ∨ env.faultKind t.proc.mm.mem = 0x80000000) ∧
    ∃ L' : HostLayout, GuestMapped ver feat env L' vm'.mem t tables ∧
      (L.Servable feat env vm.mem s → L'.Servable feat env vm'.mem t) ∧
      L'.flatPtr .stack = L.flatPtr .stack ∧
      (env.faultKind t.proc.mm.mem = 0x80000000 →
        L'.flatPtr = L.flatPtr ∧ L'.opened = L.opened ∧
        ∀ rid, (getRegion vm'.mem rid).data.size = (getRegion vm.mem rid).data.size ∧
               (getRegion vm'.mem rid).writable = (getRegion vm.mem rid).writable)
  | .halt code vm' =>
    env.exitCode t.proc.mm.mem ≠ 0 ∧
    (code ≠ .syscallAbort → env.exitCode t.proc.mm.mem = code.toUInt32.toBitVec) ∧
    CtxHolds env vm' t.proc.mm.mem ∧
    ∃ L' : HostLayout, GuestMapped ver feat env L' vm'.mem t tables

/-- Guest state the host keeps for itself: the context and the mapped regions do not show it, and
    compiled code never touches it. Without it a contract would have to answer two guests that
    differ only in return data from the same machine state. -/
structure HostSide where
  returnData      : ByteArray
  returnProgramId : ByteArray

/-- The host-side part of a guest state. -/
def HostSide.of (vm : VmState) : HostSide := ⟨vm.returnData, vm.returnProgramId⟩

/-- The host side after guest syscall `hash`: that of the continuing guest state. -/
def SideResult (sys : SyscallHandler) (vm : VmState) (hash : UInt32) (g' : HostSide) : Prop :=
  ∀ vm', sys hash vm = .cont vm' → g' = .of vm'

/-- What one call of `ctx.syscall_trampoline(ctx)` may do: `call s g t g'` relates the machine
    state and host side at the callee's first instruction to those after its `ret`. -/
structure HostCallContract (ver : Version) (prof : Profile) (env : HostEnv)
    (sys : SyscallHandler)
    (tables : HostLayout → GuestMem → Prop := by table_policy) where
  /-- The call relation. -/
  call : State → HostSide → State → HostSide → Prop
  /-- Fault states the host promises to serve (it has the memory to privatize or grow). -/
  canServe : State → Prop
  sysv : ∀ {s g t g'}, call s g t g' → SysVReturn prof.feat env s t
  fault_sound : ∀ {s g t g' L m vaddr width cu}, call s g t g' →
    FaultEntry ver prof.feat env L m vaddr width cu s tables →
    FaultResult ver prof.feat env L m vaddr width cu s t tables ∧ g' = g
  /-- The host must open a missing scalar access the guest accepts. -/
  load_live : ∀ {s g t g' L m vaddr width cu}, call s g t g' →
    LoadFaultEntry ver prof.feat env L m vaddr width cu s tables →
    GuestLoadOk m vaddr width → env.exitCode t.proc.mm.mem = 0
  load_sound : ∀ {s g t g' L m vaddr width cu}, call s g t g' →
    LoadFaultEntry ver prof.feat env L m vaddr width cu s tables →
    LoadFaultResult ver prof.feat env L m vaddr width cu s t tables ∧ g' = g
  /-- Given `canServe s`, a store-fault call for a guest-accepted store succeeds.
      The contract allows a host with no such states. -/
  fault_live : ∀ {s g t g' L m vaddr width cu}, call s g t g' →
    FaultEntry ver prof.feat env L m vaddr width cu s tables →
    GuestStoreOk m vaddr width → canServe s →
    env.exitCode t.proc.mm.mem = 0
  sys_sound : ∀ {s t g' L vm hash}, call s (.of vm) t g' →
    SyscallEntry ver prof.feat env L vm hash s tables →
    SyscallResult ver prof.feat env sys L vm hash s t tables ∧ SideResult sys vm hash g'
  /-- The callee returns. -/
  returns : ∀ {s g},
    (((∃ L m vaddr width cu, FaultEntry ver prof.feat env L m vaddr width cu s tables) ∨
      (∃ L m vaddr width cu, LoadFaultEntry ver prof.feat env L m vaddr width cu s tables)) ∨
     (∃ L vm hash, SyscallEntry ver prof.feat env L vm hash s tables ∧ g = .of vm)) →
    ∃ t g', call s g t g'

/-- On a successful load-fault callback (`ctx.exit_code = 0`), the table shows at least what it showed
    (`L.Wider L'`: the same bytes at the same host addresses with at least the same rights, in rows that may be longer, joined or
    renumbered) and the retried load hits in the returned layout `L'`. -/
theorem HostCallContract.load_open {ver : Version} {prof : Profile} {env : HostEnv}
    {sys : SyscallHandler} {tables : HostLayout → GuestMem → Prop}
    (H : HostCallContract ver prof env sys tables)
    {s g t g' L m v n cu} (hc : H.call s g t g')
    (he : LoadFaultEntry ver prof.feat env L m v n cu s tables) (ok : GuestLoadOk m v n) :
    g' = g ∧ env.exitCode t.proc.mm.mem = 0 ∧ ∃ L' : HostLayout, L'.flatPtr = L.flatPtr ∧
      GuestMapped ver prof.feat env L' m t tables ∧ L'.LoadHit m v n ∧ L.Wider L' := by
  obtain ⟨hr, hg⟩ := H.load_sound hc he
  obtain ⟨L', hf, hm, _, served, _⟩ := hr.remap
  have live := H.load_live hc he ok
  exact ⟨hg, live, L', hf, hm, (served live).1, (served live).2.1⟩

#trjitt_verify_axioms HostCallContract.load_open
#trjitt_verify_axioms HostLayout.Wider.trans
#trjitt_verify_axioms HostLayout.Wider.of_join

/-! ## 5. A host that returns from every call -/

/-- `GuestMapped` reads neither the scratch fields of the context (`regs`, `cu`, `exit_code`,
    `syscall_id` at `+0x00 .. +0x68`, the fault fields at `+0xF8 .. +0x108`) nor the native
    stack. -/
theorem mappedBytes_not_scratch {P : HostLayout → GuestMem → Prop} {ver : Version} {feat : Features} {env : HostEnv}
    {L : HostLayout} {m : GuestMem} {s : State}
    (hm : GuestMapped ver feat env L m s P) (henv : EnvOk feat env s) {a : Addr}
    (ha : MappedBytes env L m a) :
    ¬ (env.ctx.toNat ≤ a.toNat ∧ a.toNat < env.ctx.toNat + 0x68) ∧
    ¬ (env.ctx.toNat + 0xF8 ≤ a.toNat ∧ a.toNat < env.ctx.toNat + 0x108) ∧
    ¬ (env.stack.base.toNat ≤ a.toNat ∧ a.toNat < env.stack.base.toNat + env.stack.len) := by
  have hcs := henv.ctx_stack
  unfold HostSpan.disjoint HostEnv.ctxSpan at hcs
  dsimp only at hcs
  rcases ha with ⟨sp, hsp, h1, h2⟩ | h | h
  · obtain ⟨hc, hst, _⟩ := hm.owned_sep sp hsp
    unfold HostSpan.disjoint HostEnv.ctxSpan at hc
    unfold HostSpan.disjoint at hst
    dsimp only at hc
    refine ⟨?_, ?_, ?_⟩ <;> omega
  · refine ⟨?_, ?_, ?_⟩ <;> omega
  · refine ⟨?_, ?_, ?_⟩ <;> omega

/-- The state after a callback that writes `exit_code := 7` and returns. -/
def refuseState (env : HostEnv) (s : State) : State :=
  (s.withMem (writeBytes s.proc.mm.mem (env.ctx.add 0x60) (toBytesLE (7 : BitVec 32) 4))).modCpu
    fun c => { c with
      rip := rd64 s.proc.mm.mem s.cpu.gpr.rsp
      gpr := { c.gpr with rsp := c.gpr.rsp + 8 }
      rflags := { c.rflags with tf := false, ac := false, df := false } }

theorem refuseState_mem (env : HostEnv) (s : State) :
    (refuseState env s).proc.mm.mem =
      writeBytes s.proc.mm.mem (env.ctx.add 0x60) (toBytesLE (7 : BitVec 32) 4) := rfl

theorem refuseState_check {feat : Features} {env : HostEnv} {s : State}
    (henv : EnvOk feat env s) (feat' : Features) (pkru : BitVec 32) (acc : Access) (a : Addr) :
    (refuseState env s).proc.mm.mem.check feat' pkru acc a =
      s.proc.mm.mem.check feat' pkru acc a := by
  rw [refuseState_mem]
  exact x86_writeBytes_preserves_check _ _ _ _ _ _ _ henv.noalias

theorem refuseState_readByte {feat : Features} {env : HostEnv} {s : State}
    (henv : EnvOk feat env s) (a : Addr)
    (ha : ¬ (env.ctx.toNat + 0x60 ≤ a.toNat ∧ a.toNat < env.ctx.toNat + 0x64)) :
    (refuseState env s).proc.mm.mem.readByte a = s.proc.mm.mem.readByte a := by
  rw [refuseState_mem]
  apply x86_readByte_writeBytes_other _ _ _ _ henv.noalias
  intro i hi heq
  rw [zellicX86_toBytesLE_length] at hi
  rw [addr_add_add] at heq
  have hnat : (env.ctx.add (0x60 + i)).toNat = env.ctx.toNat + (0x60 + i) :=
    span_add_toNat (sp := env.ctxSpan) henv.ctx_canon (by show 0x60 + i ≤ 0x918; omega)
  rw [heq, hnat] at ha
  omega

theorem refuseState_exitCode {feat : Features} {env : HostEnv} {s : State}
    (henv : EnvOk feat env s) : env.exitCode (refuseState env s).proc.mm.mem = 7 := by
  have hcan := henv.ctx_canon
  unfold HostSpan.canonicalLa48 la48UserLimit HostEnv.ctxSpan at hcan
  dsimp only at hcan
  have hnat : (env.ctx.add 0x60).toNat = env.ctx.toNat + 0x60 :=
    span_add_toNat (sp := env.ctxSpan) henv.ctx_canon (by show 0x60 ≤ 0x918; omega)
  show ofBytesLE 32 (readBytes (refuseState env s).proc.mm.mem (env.ctx.add 0x60) 4) = 7
  rw [refuseState_mem,
    readBytes_writeBytes_self _ _ _ (zellicX86_toBytesLE_length _ _) henv.noalias
      (by rw [hnat]; omega)
      (fun k hk => by
        rw [addr_add_add]
        exact x86_mapped_of_check_none (henv.ctx_write (0x60 + k) (by show 0x60 + k < 0x918; omega)).2)]
  decide

theorem refuseState_field64 {feat : Features} {env : HostEnv} {s : State}
    (henv : EnvOk feat env s) (off : Nat) (hoff : off + 8 ≤ 0x60 ∨ (0x64 ≤ off ∧ off + 8 ≤ 0x918)) :
    env.field64 (refuseState env s).proc.mm.mem off = env.field64 s.proc.mm.mem off := by
  unfold HostEnv.field64
  apply rd64_congr
  intro k hk
  rw [addr_add_add]
  apply refuseState_readByte henv
  have hnat : (env.ctx.add (off + k)).toNat = env.ctx.toNat + (off + k) :=
    span_add_toNat (sp := env.ctxSpan) henv.ctx_canon (by
      show off + k ≤ 0x918
      rcases hoff with h | h <;> omega)
  rw [hnat]
  rcases hoff with h | h <;> omega

theorem refuseState_envOk {feat : Features} {env : HostEnv} {s : State}
    (henv : EnvOk feat env s) : EnvOk feat env (refuseState env s) :=
  { ctx_canon := henv.ctx_canon
    stack_canon := henv.stack_canon
    code_canon := henv.code_canon
    ctx_stack := henv.ctx_stack
    ctx_code := henv.ctx_code
    stack_code := henv.stack_code
    ctx_read := spanPerm_frame (s := s) (s' := refuseState env s) rfl (refuseState_check henv) henv.ctx_read
    ctx_write := spanPerm_frame (s := s) (s' := refuseState env s) rfl (refuseState_check henv) henv.ctx_write
    stack_read := spanPerm_frame (s := s) (s' := refuseState env s) rfl (refuseState_check henv) henv.stack_read
    stack_write := spanPerm_frame (s := s) (s' := refuseState env s) rfl (refuseState_check henv) henv.stack_write
    noalias := by
      rw [refuseState_mem]
      exact x86_writeBytes_preserves_noAlias _ _ _ henv.noalias }

theorem refuseState_sysv {feat : Features} {env : HostEnv} {s : State}
    (henv : EnvOk feat env s) (habi : CallAbi env s) :
    SysVReturn feat env s (refuseState env s) := by
  have hcc := henv.ctx_code
  have hcs := henv.ctx_stack
  unfold HostSpan.disjoint HostEnv.ctxSpan at hcc hcs
  dsimp only at hcc hcs
  refine
    { rip := rfl, rsp := rfl, rbx := rfl, rbp := rfl, r12 := rfl, r13 := rfl, r14 := rfl,
      r15 := rfl, tf := rfl, ac := rfl, df := rfl, pkru := rfl, shstk := rfl
      code := ?_
      frames := ?_
      env_ok := fun _ => refuseState_envOk henv
      tramp := fun h => by
        have e : env.tramp (refuseState env s).proc.mm.mem = env.tramp s.proc.mm.mem :=
          refuseState_field64 henv 0xB0 (by decide)
        exact ⟨by rw [e]; exact h.ne, by rw [e]; exact h.canon, by rw [e]; exact h.out⟩ }
  · intro i hi
    have hnat := span_add_toNat henv.code_canon (Nat.le_of_lt hi)
    exact ⟨refuseState_readByte henv _ (by rw [hnat]; omega),
      fun feat' pkru acc => refuseState_check henv feat' pkru acc _⟩
  · intro a h1 h2
    have := habi.ret_slot
    exact refuseState_readByte henv a (by omega)

theorem refuseState_mapped {ver : Version} {feat : Features} {env : HostEnv} {L : HostLayout}
    {m : GuestMem} {s : State} (henv : EnvOk feat env s) (hm : GuestMapped ver feat env L m s) :
    GuestMapped ver feat env L m (refuseState env s) :=
  hm.frame henv rfl (refuseState_check henv) (fun a ha => by
    have h := (mappedBytes_not_scratch hm henv ha).1
    exact refuseState_readByte henv a (by omega))

theorem refuseState_loadResult {ver : Version} {feat : Features} {env : HostEnv} {L : HostLayout}
    {m : GuestMem} {vaddr : UInt64} {width : Nat} {cu : BitVec 64} {s : State}
    (he : LoadFaultEntry ver feat env L m vaddr width cu s) :
    LoadFaultResult ver feat env L m vaddr width cu s (refuseState env s) := by
  have henv := he.env_ok
  have hexit := refuseState_exitCode henv
  refine ⟨(refuseState_field64 henv 0x58 (by decide)).trans he.cu,
    fun i hi => refuseState_field64 henv (8 * i) (by omega), L, rfl,
    refuseState_mapped henv he.mapped,
    fun h => h.frame rfl (refuseState_check henv) (fun _ => rfl) rfl,
    fun h0 => ?_, fun _ => ⟨rfl, rfl, rfl⟩⟩
  rw [hexit] at h0
  exact absurd h0 (by decide)

/-- The largest call relation of a host that serves no fault. -/
def specCall (ver : Version) (prof : Profile) (env : HostEnv) (sys : SyscallHandler)
    (s : State) (g : HostSide) (t : State) (g' : HostSide) : Prop :=
  SysVReturn prof.feat env s t ∧
  (∀ L m vaddr width cu, FaultEntry ver prof.feat env L m vaddr width cu s →
    FaultResult ver prof.feat env L m vaddr width cu s t ∧ g' = g) ∧
  (∀ L m vaddr width cu, LoadFaultEntry ver prof.feat env L m vaddr width cu s →
    LoadFaultResult ver prof.feat env L m vaddr width cu s t ∧ g' = g) ∧
  (∀ L vm hash, SyscallEntry ver prof.feat env L vm hash s → g = .of vm →
    SyscallResult ver prof.feat env sys L vm hash s t ∧ SideResult sys vm hash g')

/-- A host for the default syscall handler. It promises to serve no fault, reports failure from
    every fault callback and aborts every syscall, and returns from every call. -/
def refusingHost (ver : Version) (prof : Profile) (env : HostEnv) :
    HostCallContract ver prof env defaultSyscallHandler where
  call := specCall ver prof env defaultSyscallHandler
  canServe := fun _ => False
  sysv := fun h => h.1
  fault_sound := fun h he => h.2.1 _ _ _ _ _ he
  load_sound := fun h he => h.2.2.1 _ _ _ _ _ he
  load_live := fun _ he ok => (he.missed (he.mapped.ext_ok.loadHit ok)).elim
  fault_live := fun _ _ _ hf => hf.elim
  sys_sound := fun h he => h.2.2.2 _ _ _ he rfl
  returns := by
    intro s g h
    have hpre : EnvOk prof.feat env s ∧ CallAbi env s := by
      rcases h with (⟨_, _, _, _, _, he⟩ | ⟨_, _, _, _, _, he⟩) | ⟨_, _, _, he, _⟩
      · exact ⟨he.env_ok, he.abi⟩
      · exact ⟨he.env_ok, he.abi⟩
      · exact ⟨he.env_ok, he.abi⟩
    obtain ⟨henv, habi⟩ := hpre
    have hexit := refuseState_exitCode henv
    refine ⟨refuseState env s, g, refuseState_sysv henv habi, ?_,
      fun _ _ _ _ _ he => ⟨refuseState_loadResult he, rfl⟩, ?_⟩
    · intro L m vaddr width cu he
      refine ⟨⟨?_, fun i hi => refuseState_field64 henv (8 * i) (by omega), L, rfl, refuseState_mapped henv he.mapped,
        fun h => h.frame rfl (refuseState_check henv) (fun _ => rfl) rfl, ?_, ?_⟩, rfl⟩
      · exact (refuseState_field64 henv 0x58 (by decide)).trans he.cu
      · intro h0
        rw [hexit] at h0
        exact absurd h0 (by decide)
      · exact fun _ => rfl
    · intro L vm hash he _
      refine ⟨?_, fun _ h => nomatch h⟩
      show SyscallResult ver prof.feat env defaultSyscallHandler L vm hash s (refuseState env s)
      unfold SyscallResult defaultSyscallHandler
      refine ⟨?_, fun hne => absurd rfl hne, ⟨?_, ?_⟩, L, refuseState_mapped henv he.mapped⟩
      · rw [hexit]; decide
      · intro i hi
        exact (refuseState_field64 henv (8 * i) (by omega)).trans (he.holds.1 i hi)
      · exact (refuseState_field64 henv 0x58 (by decide)).trans he.holds.2

#trjitt_verify_axioms refusingHost

/-! ## 6. The oracle-extended machine -/

/-- The processor is at the first instruction of the callback: `rdi = ctx`, `rip` is the
    trampoline address the context holds, and that address is outside the code image. -/
def AtCallback (env : HostEnv) (s : State) : Prop :=
  s.cpu.gpr.rdi = env.ctx ∧ s.cpu.rip = env.tramp s.proc.mm.mem ∧
  ¬ (env.code.base.toNat ≤ s.cpu.rip.toNat ∧ s.cpu.rip.toNat < env.code.base.toNat + env.code.len)

end Trjitt.Backend.X64HostOracle

namespace Trjitt.Backend.X64Arch

open ZellicX86 Trjitt.Sbpf Trjitt.Tactics.ZellicX86Sim Trjitt.Backend.X64HostOracle

/-- A machine state together with the host's private guest state. -/
abbrev HostedState := MachineState × HostSide

variable {tables : HostLayout → GuestMem → Prop}

/-- The ISA machine, plus one contract transition whenever the processor is at the callback. ISA
    steps leave the host side alone. -/
def oracleMachine (a : X64Arch) {ver : Version} {env : HostEnv} {sys : SyscallHandler}
    (H : HostCallContract ver a.profile env sys tables) : HostMachine HostedState where
  step s t := (a.machine.step s.1 t.1 ∧ t.2 = s.2) ∨
    (AtCallback env s.1.1 ∧ H.call s.1.1 s.2 t.1.1 t.2 ∧ t.1.2 = s.1.2)

theorem machine_le_oracle (a : X64Arch) {ver : Version} {env : HostEnv} {sys : SyscallHandler}
    (H : HostCallContract ver a.profile env sys tables) (s t : MachineState) (g : HostSide)
    (h : a.machine.step s t) : (a.oracleMachine H).step (s, g) (t, g) :=
  Or.inl ⟨h, rfl⟩

/-- Every pure-ISA run is a run of the oracle machine. -/
theorem stepN_oracle_of_machine (a : X64Arch) {ver : Version} {env : HostEnv}
    {sys : SyscallHandler} (H : HostCallContract ver a.profile env sys tables)
    {k : Nat} {s t : MachineState} (g : HostSide) (h : StepN a.machine k s t) :
    StepN (a.oracleMachine H) k (s, g) (t, g) := by
  induction h with
  | zero => exact .zero _
  | succ hs _ ih => exact .succ (machine_le_oracle a H _ _ g hs) ih

/-- Inside the code image the oracle machine is the ISA machine. -/
theorem oracle_step_in_image (a : X64Arch) {ver : Version} {env : HostEnv} {sys : SyscallHandler}
    (H : HostCallContract ver a.profile env sys tables) (s t : HostedState)
    (hin : env.code.base.toNat ≤ s.1.1.cpu.rip.toNat ∧
           s.1.1.cpu.rip.toNat < env.code.base.toNat + env.code.len) :
    (a.oracleMachine H).step s t ↔ a.machine.step s.1 t.1 ∧ t.2 = s.2 := by
  constructor
  · rintro (h | ⟨⟨_, _, hout⟩, _⟩)
    · exact h
    · exact absurd hin hout
  · exact Or.inl

/-- From `s` with host side `g`, the oracle machine reaches a state and host side satisfying `P`,
    whatever the oracle cursor. -/
def OReachSide (a : X64Arch) {ver : Version} {env : HostEnv} {sys : SyscallHandler}
    (H : HostCallContract ver a.profile env sys tables) (s : State) (g : HostSide)
    (P : State → HostSide → Prop) : Prop :=
  ∀ pos : Nat, ∃ k t, StepN (a.oracleMachine H) k ((s, pos), g) t ∧ P t.1.1 t.2

/-- From `s`, the oracle machine reaches a state satisfying `P` with the host side it started
    with, whatever that is and whatever the oracle cursor. -/
def OReach (a : X64Arch) {ver : Version} {env : HostEnv} {sys : SyscallHandler}
    (H : HostCallContract ver a.profile env sys tables) (s : State) (P : State → Prop) : Prop :=
  ∀ g : HostSide, OReachSide a H s g (fun t g' => P t ∧ g' = g)

theorem OReachSide.refl {a : X64Arch} {ver : Version} {env : HostEnv} {sys : SyscallHandler}
    {H : HostCallContract ver a.profile env sys tables} {s : State} {g : HostSide}
    {P : State → HostSide → Prop} (h : P s g) : OReachSide a H s g P :=
  fun pos => ⟨0, ((s, pos), g), .zero _, h⟩

theorem OReachSide.mono {a : X64Arch} {ver : Version} {env : HostEnv} {sys : SyscallHandler}
    {H : HostCallContract ver a.profile env sys tables} {s : State} {g : HostSide}
    {P Q : State → HostSide → Prop} (h : OReachSide a H s g P) (hpq : ∀ t g', P t g' → Q t g') :
    OReachSide a H s g Q := by
  intro pos
  obtain ⟨k, t, hs, hp⟩ := h pos
  exact ⟨k, t, hs, hpq _ _ hp⟩

theorem OReachSide.trans {a : X64Arch} {ver : Version} {env : HostEnv} {sys : SyscallHandler}
    {H : HostCallContract ver a.profile env sys tables} {s : State} {g : HostSide}
    {P Q : State → HostSide → Prop} (h1 : OReachSide a H s g P)
    (h2 : ∀ t g', P t g' → OReachSide a H t g' Q) : OReachSide a H s g Q := by
  intro pos
  obtain ⟨k1, ⟨⟨t1, p1⟩, g1⟩, hs1, hp⟩ := h1 pos
  obtain ⟨k2, t2, hs2, hq⟩ := h2 t1 g1 hp p1
  exact ⟨k1 + k2, t2, hs1.trans hs2, hq⟩

/-- One contract transition. -/
theorem OReachSide.call {a : X64Arch} {ver : Version} {env : HostEnv} {sys : SyscallHandler}
    {H : HostCallContract ver a.profile env sys tables} {s t : State} {g g' : HostSide}
    (hat : AtCallback env s) (hc : H.call s g t g') :
    OReachSide a H s g (fun u gu => u = t ∧ gu = g') :=
  fun pos => ⟨1, ((t, pos), g'), .succ (ms₁ := ((t, pos), g')) (Or.inr ⟨hat, hc, rfl⟩) (.zero _),
    rfl, rfl⟩

/-- A run that keeps the host side, as a run from a given one. -/
theorem OReach.side {a : X64Arch} {ver : Version} {env : HostEnv} {sys : SyscallHandler}
    {H : HostCallContract ver a.profile env sys tables} {s : State} {P : State → Prop}
    (h : OReach a H s P) (g : HostSide) : OReachSide a H s g (fun t g' => P t ∧ g' = g) := h g

theorem OReach.of_execSteps {a : X64Arch} {ver : Version} {env : HostEnv} {sys : SyscallHandler}
    {H : HostCallContract ver a.profile env sys tables} {s : State} {n : Nat} {P : State → Prop}
    (h : ExecSteps a.profile n s P) : OReach a H s P := by
  intro g pos
  obtain ⟨t, ht, hp⟩ := a.of_execSteps h pos
  exact ⟨n, (t, g), stepN_oracle_of_machine a H g ht, hp, rfl⟩

theorem OReach.refl {a : X64Arch} {ver : Version} {env : HostEnv} {sys : SyscallHandler}
    {H : HostCallContract ver a.profile env sys tables} {s : State} {P : State → Prop} (h : P s) :
    OReach a H s P :=
  fun _ => .refl ⟨h, rfl⟩

theorem OReach.mono {a : X64Arch} {ver : Version} {env : HostEnv} {sys : SyscallHandler}
    {H : HostCallContract ver a.profile env sys tables} {s : State} {P Q : State → Prop}
    (h : OReach a H s P) (hpq : ∀ t, P t → Q t) : OReach a H s Q :=
  fun g => (h g).mono fun t _ ⟨hp, hg⟩ => ⟨hpq t hp, hg⟩

theorem OReach.trans {a : X64Arch} {ver : Version} {env : HostEnv} {sys : SyscallHandler}
    {H : HostCallContract ver a.profile env sys tables} {s : State} {P Q : State → Prop}
    (h1 : OReach a H s P) (h2 : ∀ t, P t → OReach a H t Q) : OReach a H s Q :=
  fun g => (h1 g).trans fun t g' ⟨hp, hg⟩ => by subst hg; exact h2 t hp g'

/-- One contract transition of a call that keeps the host side, such as a store-fault callback. -/
theorem OReach.call {a : X64Arch} {ver : Version} {env : HostEnv} {sys : SyscallHandler}
    {H : HostCallContract ver a.profile env sys tables} {s : State} {P : State → Prop}
    (hat : AtCallback env s) (hc : ∀ g, ∃ t, H.call s g t g ∧ P t) : OReach a H s P := by
  intro g
  obtain ⟨t, h, hp⟩ := hc g
  exact (OReachSide.call hat h).mono fun u g' ⟨hu, hg⟩ => ⟨hu ▸ hp, hg⟩

#trjitt_verify_axioms machine_le_oracle
#trjitt_verify_axioms stepN_oracle_of_machine
#trjitt_verify_axioms oracle_step_in_image
#trjitt_verify_axioms OReach.of_execSteps
#trjitt_verify_axioms OReach.trans
#trjitt_verify_axioms OReach.call
#trjitt_verify_axioms OReachSide.trans
#trjitt_verify_axioms OReachSide.call

end Trjitt.Backend.X64Arch
