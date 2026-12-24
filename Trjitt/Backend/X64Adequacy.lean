import Trjitt.Backend.X64VerifiedTarget
import Trjitt.Backend.X64MemCallProofs

/-!
# x86-64 ABI boundary for arbitrary code, context and guest state

`X64Target.initial` fixes the code, context and stack addresses and one guest state. The entry
state below is built for every placement `X64Abi`, every image shorter than its code span and
every `VmState`, and the halt relation is read back through the context exactly as the C caller
reads it.

All memory facts are stated with the model's own little-endian loads `load64` and `load32`
(`ofBytesLE` of `readBytes`), which is what the single-step lemmas produce.
-/

namespace Trjitt.Backend.X64Adequacy

open ZellicX86
open Trjitt.Sbpf
open Trjitt.Tactics.ZellicX86Sim
open Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Encoder
open Trjitt.Emit.MemAndCallSim
open Trjitt.Backend.X64IsaLemmas

/-! ## Loads and stores in `ZellicX86.Memory` -/

/-- The 8-byte little-endian load at `a`. -/
def load64 (m : ZellicX86.Memory) (a : Addr) : BitVec 64 := ofBytesLE 64 (readBytes m a 8)

/-- The 4-byte little-endian load at `a`. -/
def load32 (m : ZellicX86.Memory) (a : Addr) : BitVec 32 := ofBytesLE 32 (readBytes m a 4)

theorem addr_add_toNat (a : Addr) (k : Nat) (h : a.toNat + k < 2 ^ 64) :
    (a.add k).toNat = a.toNat + k := by
  simp only [Addr.add, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem pageOf_toNat (x : Addr) : (pageOf x).toNat = x.toNat / 4096 := by
  unfold pageOf
  rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  have := x.isLt
  omega

theorem pageOffset_toNat (x : Addr) : (pageOffset x).toNat = x.toNat % 4096 := by
  unfold pageOffset
  rw [BitVec.extractLsb'_toNat, Nat.shiftRight_zero]

/-- An address is its page number and its offset in the page. -/
theorem addr_of_page (x : Addr) :
    BitVec.ofNat 64 ((pageOf x).toNat * 4096 + (pageOffset x).toNat) = x := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, pageOf_toNat, pageOffset_toNat]
  have := x.isLt
  omega

theorem readBytes_congr {m m' : ZellicX86.Memory} {a : Addr} {n : Nat}
    (h : ∀ k, k < n → m'.readByte (a.add k) = m.readByte (a.add k)) :
    readBytes m' a n = readBytes m a n := by
  unfold readBytes byteAddrs
  rw [List.map_map, List.map_map]
  apply List.map_congr_left
  intro k hk
  exact h k (List.mem_range.mp hk)

/-- A store leaves a load from a disjoint byte range unchanged. -/
theorem readBytes_writeBytes_disjoint (m : ZellicX86.Memory) (a b : Addr) (n : Nat)
    (bs : List Byte) (hna : X86PrivNoAlias m)
    (ha : a.toNat + n ≤ 2 ^ 64) (hb : b.toNat + bs.length ≤ 2 ^ 64)
    (hd : a.toNat + n ≤ b.toNat ∨ b.toNat + bs.length ≤ a.toNat) :
    readBytes (writeBytes m b bs) a n = readBytes m a n := by
  apply readBytes_congr
  intro k hk
  apply x86_readByte_writeBytes_other m b (a.add k) bs hna
  intro i hi heq
  have h := congrArg BitVec.toNat heq
  rw [addr_add_toNat a k (by omega), addr_add_toNat b i (by omega)] at h
  omega

/-- A store to mapped bytes is read back. -/
theorem readBytes_writeBytes_same (m : ZellicX86.Memory) (a : Addr) (bs : List Byte)
    (hna : X86PrivNoAlias m) (hfit : a.toNat + bs.length ≤ 2 ^ 64)
    (hmap : ∀ k, k < bs.length → (m.map (pageOf (a.add k))).isSome = true) :
    readBytes (writeBytes m a bs) a bs.length = bs := by
  apply List.ext_getElem
  · simp [readBytes, byteAddrs]
  · intro k hk1 hk2
    simp only [readBytes, byteAddrs, List.getElem_map, List.getElem_range]
    exact x86_readByte_writeBytes_hit m a bs k hk2 hna hfit (hmap k hk2)

theorem ofBytesLE_toBytesLE_32 (x : BitVec 32) : ofBytesLE 32 (toBytesLE x 4) = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [zellicX86_ofBytesLE_getLsbD 32 _ i hi]
  have hlen : (toBytesLE x 4).length = 4 := by simp [toBytesLE]
  have hlt : i / 8 < (toBytesLE x 4).length := by omega
  simp only [hlt, ↓reduceDIte]
  have hget : (toBytesLE x 4)[i / 8] = (x >>> (8 * (i / 8))).setWidth 8 := by
    simp [toBytesLE]
  rw [hget, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]
  have hmod8 : i % 8 < 8 := Nat.mod_lt i (by decide)
  have hrec : 8 * (i / 8) + i % 8 = i := by omega
  simp [hmod8, hrec]

theorem load64_write64_same (m : ZellicX86.Memory) (a : Addr) (v : BitVec 64)
    (hna : X86PrivNoAlias m) (hfit : a.toNat + 8 ≤ 2 ^ 64)
    (hmap : ∀ k, k < 8 → (m.map (pageOf (a.add k))).isSome = true) :
    load64 (writeBytes m a (toBytesLE v 8)) a = v := by
  have h := readBytes_writeBytes_same m a (toBytesLE v 8) hna
    (by rw [zellicX86_toBytesLE_length]; exact hfit)
    (by rw [zellicX86_toBytesLE_length]; exact hmap)
  rw [zellicX86_toBytesLE_length] at h
  rw [load64, h, zellicX86_ofBytesLE_toBytesLE_64]

theorem load32_write32_same (m : ZellicX86.Memory) (a : Addr) (v : BitVec 32)
    (hna : X86PrivNoAlias m) (hfit : a.toNat + 4 ≤ 2 ^ 64)
    (hmap : ∀ k, k < 4 → (m.map (pageOf (a.add k))).isSome = true) :
    load32 (writeBytes m a (toBytesLE v 4)) a = v := by
  have h := readBytes_writeBytes_same m a (toBytesLE v 4) hna
    (by rw [zellicX86_toBytesLE_length]; exact hfit)
    (by rw [zellicX86_toBytesLE_length]; exact hmap)
  rw [zellicX86_toBytesLE_length] at h
  rw [load32, h, ofBytesLE_toBytesLE_32]

theorem load64_writeBytes_disjoint (m : ZellicX86.Memory) (a b : Addr) (bs : List Byte)
    (hna : X86PrivNoAlias m)
    (ha : a.toNat + 8 ≤ 2 ^ 64) (hb : b.toNat + bs.length ≤ 2 ^ 64)
    (hd : a.toNat + 8 ≤ b.toNat ∨ b.toNat + bs.length ≤ a.toNat) :
    load64 (writeBytes m b bs) a = load64 m a := by
  rw [load64, load64, readBytes_writeBytes_disjoint m a b 8 bs hna ha hb hd]

theorem load32_writeBytes_disjoint (m : ZellicX86.Memory) (a b : Addr) (bs : List Byte)
    (hna : X86PrivNoAlias m)
    (ha : a.toNat + 4 ≤ 2 ^ 64) (hb : b.toNat + bs.length ≤ 2 ^ 64)
    (hd : a.toNat + 4 ≤ b.toNat ∨ b.toNat + bs.length ≤ a.toNat) :
    load32 (writeBytes m b bs) a = load32 m a := by
  rw [load32, load32, readBytes_writeBytes_disjoint m a b 4 bs hna ha hb hd]

/-- Loads see only the bytes they cover. -/
theorem load64_congr {m m' : ZellicX86.Memory} {a : Addr}
    (h : ∀ k, k < 8 → m'.readByte (a.add k) = m.readByte (a.add k)) :
    load64 m' a = load64 m a := by
  rw [load64, load64, readBytes_congr h]

/-! ## Placement of one activation -/

/-- The six registers the SysV ABI requires a callee to preserve. -/
structure CalleeSaved where
  rbx : BitVec 64
  rbp : BitVec 64
  r12 : BitVec 64
  r13 : BitVec 64
  r14 : BitVec 64
  r15 : BitVec 64

/-- Where one activation of the compiled code lives: the image, the `TrjittNativeCtx`, the host
    stack below the caller's `call`, the caller's return address and callee-saved registers,
    the host addresses of the four guest regions, and the two host words the context carries
    for syscalls. -/
structure X64Abi where
  codeBase     : Addr
  /-- Bytes of address space reserved for the image from `codeBase`. -/
  codeLen      : Nat
  ctx          : Addr
  /-- Lowest host stack byte the activation may write. -/
  stackBase    : Addr
  /-- Writable bytes between `stackBase` and the return address slot. -/
  stackDepth   : Nat
  retAddr      : Addr
  saved        : CalleeSaved
  rodataPtr    : Addr
  stackPtr     : Addr
  heapPtr      : Addr
  inputPtr     : Addr
  syscallTramp : BitVec 64
  userData     : BitVec 64
  /-- The `TrjittExtRegion` table and its number of entries. -/
  extPtr       : Addr := 0
  extCount     : Nat := 0
  /-- The host leaves the memory system calls to the image: `HostEnv.answers`. -/
  answers      : Bool := false
  /-- How far stores to a flat region go straight to it when the image is entered. A limit past the region opens all of it. -/
  opened       : MemRegionId → Nat := fun _ => 2 ^ 32

namespace X64Abi

/-- `rsp` when the image is entered: it points at the return address. -/
def callerRsp (a : X64Abi) : Addr := a.stackBase.add a.stackDepth

/-- `rsp` after the prologue: six saved registers and the 216-byte frame below `callerRsp`. -/
def frameBase (a : X64Abi) : Addr := a.stackBase.add (a.stackDepth - 264)

/-- The address space given to the image. -/
def codeSpan (a : X64Abi) : HostSpan := ⟨a.codeBase, a.codeLen⟩

/-- The whole `TrjittNativeCtx` (`0x918` bytes). -/
def ctxSpan (a : X64Abi) : HostSpan := ⟨a.ctx, 2328⟩

/-- The host stack through the return address slot. -/
def stackSpan (a : X64Abi) : HostSpan := ⟨a.stackBase, a.stackDepth + 8⟩

end X64Abi

/-- Byte lengths of the four guest regions. -/
structure RegionLens where
  rodata : Nat
  stack  : Nat
  heap   : Nat
  input  : Nat

def RegionLens.ofMem (m : GuestMem) : RegionLens :=
  ⟨m.rodata.data.size, m.stack.data.size, m.heap.data.size, m.input.data.size⟩

def RegionLens.zero : RegionLens := ⟨0, 0, 0, 0⟩

/-- Code, context, host stack and the four guest regions, in that order. -/
def X64Abi.spans (a : X64Abi) (l : RegionLens) : List HostSpan :=
  [a.codeSpan, a.ctxSpan, a.stackSpan, ⟨a.rodataPtr, l.rodata⟩, ⟨a.stackPtr, l.stack⟩,
   ⟨a.heapPtr, l.heap⟩, ⟨a.inputPtr, l.input⟩]

@[simp] theorem X64Abi.spans_length (a : X64Abi) (l : RegionLens) : (a.spans l).length = 7 := rfl

/-- The seven spans lie in canonical user space and are pairwise disjoint. -/
def Placed (a : X64Abi) (l : RegionLens) : Prop :=
  (∀ i (hi : i < (a.spans l).length), (a.spans l)[i].canonicalLa48) ∧
  (∀ i j (hi : i < (a.spans l).length) (hj : j < (a.spans l).length),
    i ≠ j → (a.spans l)[i].disjoint (a.spans l)[j])

/-- Well-formed placement: page-aligned image, SysV stack alignment at entry, room for the six
    pushes, the 216-byte frame and one helper return address, a canonical return address, and
    code, context and stack disjoint from each other and from the guest region pointers. -/
structure AbiWf (a : X64Abi) : Prop where
  codeAligned  : a.codeBase.toNat % 4096 = 0
  codePages    : a.codeLen % 4096 = 0
  /-- Every `rel32` displacement inside the image is exact. -/
  codeReach    : a.codeLen < 2 ^ 31
  stackAligned : (a.stackBase.toNat + a.stackDepth) % 16 = 8
  stackRoom    : 272 ≤ a.stackDepth
  retCanon     : a.retAddr.toNat < 2 ^ 47
  placed       : Placed a .zero

/-- The same placement as a `NativeArena`, with region lengths and write permissions from `m`. -/
def X64Abi.arena (a : X64Abi) (m : GuestMem) : NativeArena where
  codeBase  := a.codeBase
  codeBytes := a.codeLen
  ctxBase   := a.ctx
  spBase    := a.stackBase
  spSize    := a.stackDepth + 8
  rodataPtr := a.rodataPtr
  rodataLen := m.rodata.data.size
  stackPtr  := a.stackPtr
  stackLen  := m.stack.data.size
  heapPtr   := a.heapPtr
  heapLen   := m.heap.data.size
  inputPtr  := a.inputPtr
  inputLen  := m.input.data.size
  stackWritable := m.stack.writable
  heapWritable  := m.heap.writable
  inputWritable := m.input.writable

theorem Placed.canon {a : X64Abi} {l : RegionLens} (h : Placed a l) (i : Fin 7) :
    ((a.spans l)[i.val]'(by simp)).canonicalLa48 := h.1 i.val (by simp)

theorem Placed.disj {a : X64Abi} {l : RegionLens} (h : Placed a l) (i j : Fin 7) (hne : i ≠ j) :
    ((a.spans l)[i.val]'(by simp)).disjoint ((a.spans l)[j.val]'(by simp)) :=
  h.2 i.val j.val (by simp) (by simp) (fun e => hne (Fin.ext e))

theorem X64Abi.arena_subspan (a : X64Abi) (m : GuestMem) (i : Nat)
    (h1 : i < (a.arena m).allSpans.length) (h2 : i < (a.spans (.ofMem m)).length) :
    ((a.arena m).allSpans[i]'h1).base = ((a.spans (.ofMem m))[i]'h2).base ∧
    ((a.arena m).allSpans[i]'h1).len ≤ ((a.spans (.ofMem m))[i]'h2).len := by
  have hi : i < 7 := by simpa using h2
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, Nat.le_refl _⟩

/-- `NativeArenaDisjoint` for the arena view. -/
theorem Placed.arenaDisjoint {a : X64Abi} {m : GuestMem} (h : Placed a (.ofMem m)) :
    NativeArenaDisjoint (a.arena m) := by
  constructor
  · intro i hi
    have hi' : i < (a.spans (.ofMem m)).length := by simpa using hi
    obtain ⟨hb, hl⟩ := a.arena_subspan m i hi hi'
    have hc := h.1 i hi'
    have hbn := congrArg BitVec.toNat hb
    unfold HostSpan.canonicalLa48 at hc ⊢
    omega
  · intro i j hi hj hne
    have hi' : i < (a.spans (.ofMem m)).length := by simpa using hi
    have hj' : j < (a.spans (.ofMem m)).length := by simpa using hj
    obtain ⟨hbi, hli⟩ := a.arena_subspan m i hi hi'
    obtain ⟨hbj, hlj⟩ := a.arena_subspan m j hj hj'
    have hd := h.2 i j hi' hj' hne
    have hbin := congrArg BitVec.toNat hbi
    have hbjn := congrArg BitVec.toNat hbj
    unfold HostSpan.disjoint at hd ⊢
    omega

/-! ## Entry memory -/

/-- The part of a region below `limit` that is open to stores: nothing of a region that may not be written. -/
def openLen (g : MemRegion) (limit : Nat) : Nat := if g.writable then min limit g.data.size else 0

theorem openLen_le (g : MemRegion) (limit : Nat) : openLen g limit ≤ if g.writable then g.data.size else 0 := by
  unfold openLen; split <;> omega

/-- A limit past the region opens all that may be written. -/
theorem openLen_all {g : MemRegion} {limit : Nat} (h : g.data.size ≤ limit) : openLen g limit = if g.writable then g.data.size else 0 := by
  unfold openLen; rw [Nat.min_eq_right h]

/-- The 35 little-endian words of `TrjittNativeCtx` as the host fills them before the call:
    guest registers, meter, region pointers and lengths, the rodata address, the two syscall
    words, the store views and the account table. The word of the halt pc says whether the image may
    answer memory system calls; exit code and fault fields are zero. -/
def ctxWord (a : X64Abi) (vm : VmState) (k : Nat) : BitVec 64 :=
  if k < 11 then (vm.getReg k.toUInt8).toBitVec
  else if k = 11 then vm.cu.toBitVec
  else if k = 13 then a.rodataPtr
  else if k = 14 then BitVec.ofNat 64 vm.mem.rodata.data.size
  else if k = 15 then a.stackPtr
  else if k = 16 then BitVec.ofNat 64 vm.mem.stack.data.size
  else if k = 17 then a.heapPtr
  else if k = 18 then BitVec.ofNat 64 vm.mem.heap.data.size
  else if k = 19 then a.inputPtr
  else if k = 20 then BitVec.ofNat 64 vm.mem.input.data.size
  else if k = 21 then vm.mem.rodata.vaddr.toBitVec
  else if k = 22 then a.syscallTramp
  else if k = 23 then a.userData
  else if k = 24 then (if a.answers then 0xFFFFFFFFFFFFFFFE#64 else 0)
  else if k = 25 then a.stackPtr
  else if k = 26 then BitVec.ofNat 64 (openLen vm.mem.stack (a.opened .stack))
  else if k = 27 then a.heapPtr
  else if k = 28 then BitVec.ofNat 64 (openLen vm.mem.heap (a.opened .heap))
  else if k = 29 then a.inputPtr
  else if k = 30 then BitVec.ofNat 64 (openLen vm.mem.input (a.opened .input))
  else if k = 33 then a.extPtr
  else if k = 34 then BitVec.ofNat 64 a.extCount
  else 0

theorem answers_of_word {a : X64Abi} {vm : VmState} (h : ctxWord a vm 24 = 0xFFFFFFFFFFFFFFFE#64) : a.answers = true := by
  cases ha : a.answers with
  | true => rfl
  | false =>
    have : ctxWord a vm 24 = 0 := by simp [ctxWord, ha]
    rw [this] at h
    exact absurd h (by decide)

def ctxByte (a : X64Abi) (vm : VmState) (i : Nat) : Byte :=
  (ctxWord a vm (i / 8) >>> (8 * (i % 8))).setWidth 8

/-- The host stack at entry: zeros below the return address. -/
def stackByte (a : X64Abi) (i : Nat) : Byte :=
  if a.stackDepth ≤ i then (a.retAddr >>> (8 * (i - a.stackDepth))).setWidth 8 else 0

/-- The byte of the first listed span containing `x`. -/
def lookupByte : List (HostSpan × (Nat → Byte)) → Addr → Byte
  | [], _ => 0
  | (sp, f) :: rest, x =>
    if sp.base.toNat ≤ x.toNat ∧ x.toNat < sp.base.toNat + sp.len then f (x.toNat - sp.base.toNat)
    else lookupByte rest x

theorem lookupByte_cons_ne {sp : HostSpan} {f : Nat → Byte} {rest : List (HostSpan × (Nat → Byte))}
    {x : Addr} (h : ¬ (sp.base.toNat ≤ x.toNat ∧ x.toNat < sp.base.toNat + sp.len)) :
    lookupByte ((sp, f) :: rest) x = lookupByte rest x := ite_eq_right h

theorem lookupByte_cons_eq {sp : HostSpan} {f : Nat → Byte} {rest : List (HostSpan × (Nat → Byte))}
    {x : Addr} (h : sp.base.toNat ≤ x.toNat ∧ x.toNat < sp.base.toNat + sp.len) :
    lookupByte ((sp, f) :: rest) x = f (x.toNat - sp.base.toNat) := ite_eq_left h

def entryContents (a : X64Abi) (img : ByteArray) (vm : VmState) : List (HostSpan × (Nat → Byte)) :=
  [ (a.codeSpan, fun i => (img.get! i).toBitVec),
    (a.ctxSpan, ctxByte a vm),
    (a.stackSpan, stackByte a),
    (⟨a.rodataPtr, vm.mem.rodata.data.size⟩, fun i => (vm.mem.rodata.data.get! i).toBitVec),
    (⟨a.stackPtr, vm.mem.stack.data.size⟩, fun i => (vm.mem.stack.data.get! i).toBitVec),
    (⟨a.heapPtr, vm.mem.heap.data.size⟩, fun i => (vm.mem.heap.data.get! i).toBitVec),
    (⟨a.inputPtr, vm.mem.input.data.size⟩, fun i => (vm.mem.input.data.get! i).toBitVec) ]

def entryByte (a : X64Abi) (img : ByteArray) (vm : VmState) (x : Addr) : Byte :=
  lookupByte (entryContents a img vm) x

theorem not_in_span_of_disjoint {s t : HostSpan} {i : Nat} (hd : s.disjoint t) (hi : i < t.len)
    (ht : t.canonicalLa48) :
    ¬ (s.base.toNat ≤ (Addr.add t.base i).toNat ∧ (Addr.add t.base i).toNat < s.base.toNat + s.len) := by
  unfold HostSpan.canonicalLa48 la48UserLimit at ht
  rw [addr_add_toNat _ _ (by omega)]
  unfold HostSpan.disjoint at hd
  omega

theorem in_span_self {t : HostSpan} {i : Nat} (hi : i < t.len) (ht : t.canonicalLa48) :
    t.base.toNat ≤ (Addr.add t.base i).toNat ∧ (Addr.add t.base i).toNat < t.base.toNat + t.len := by
  unfold HostSpan.canonicalLa48 la48UserLimit at ht
  rw [addr_add_toNat _ _ (by omega)]
  omega

theorem span_add_sub {t : HostSpan} {i : Nat} (hi : i < t.len) (ht : t.canonicalLa48) :
    (Addr.add t.base i).toNat - t.base.toNat = i := by
  unfold HostSpan.canonicalLa48 la48UserLimit at ht
  rw [addr_add_toNat _ _ (by omega)]
  omega

theorem entryContents_length (a : X64Abi) (img : ByteArray) (vm : VmState) :
    (entryContents a img vm).length = 7 := rfl

/-- Each span holds its own contents at entry. -/
theorem entryByte_span (a : X64Abi) (img : ByteArray) (vm : VmState)
    (hpl : Placed a (.ofMem vm.mem)) (k : Nat) (hk : k < 7) (i : Nat)
    (hi : i < ((a.spans (.ofMem vm.mem))[k]'(by simpa using hk)).len) :
    entryByte a img vm (Addr.add ((a.spans (.ofMem vm.mem))[k]'(by simpa using hk)).base i) =
      ((entryContents a img vm)[k]'(by rw [entryContents_length]; exact hk)).2 i := by
  have hc := hpl.canon ⟨k, hk⟩
  have hd : ∀ (j : Nat) (hj : j < 7), j ≠ k →
      ¬ (((a.spans (.ofMem vm.mem))[j]'(by simpa using hj)).base.toNat ≤
          (Addr.add ((a.spans (.ofMem vm.mem))[k]'(by simpa using hk)).base i).toNat ∧
         (Addr.add ((a.spans (.ofMem vm.mem))[k]'(by simpa using hk)).base i).toNat <
          ((a.spans (.ofMem vm.mem))[j]'(by simpa using hj)).base.toNat +
          ((a.spans (.ofMem vm.mem))[j]'(by simpa using hj)).len) :=
    fun j hj hne => not_in_span_of_disjoint
      (hpl.disj ⟨j, hj⟩ ⟨k, hk⟩ (fun e => hne (congrArg Fin.val e))) hi hc
  have hin := in_span_self hi hc
  have hsub := span_add_sub hi hc
  have hcases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (lookupByte_cons_eq hin).trans (congrArg (entryContents a img vm)[0].2 hsub)
  · exact (lookupByte_cons_ne (hd 0 (by omega) (by omega))).trans
      ((lookupByte_cons_eq hin).trans (congrArg (entryContents a img vm)[1].2 hsub))
  · exact (lookupByte_cons_ne (hd 0 (by omega) (by omega))).trans <|
      (lookupByte_cons_ne (hd 1 (by omega) (by omega))).trans
      ((lookupByte_cons_eq hin).trans (congrArg (entryContents a img vm)[2].2 hsub))
  · exact (lookupByte_cons_ne (hd 0 (by omega) (by omega))).trans <|
      (lookupByte_cons_ne (hd 1 (by omega) (by omega))).trans <|
      (lookupByte_cons_ne (hd 2 (by omega) (by omega))).trans
      ((lookupByte_cons_eq hin).trans (congrArg (entryContents a img vm)[3].2 hsub))
  · exact (lookupByte_cons_ne (hd 0 (by omega) (by omega))).trans <|
      (lookupByte_cons_ne (hd 1 (by omega) (by omega))).trans <|
      (lookupByte_cons_ne (hd 2 (by omega) (by omega))).trans <|
      (lookupByte_cons_ne (hd 3 (by omega) (by omega))).trans
      ((lookupByte_cons_eq hin).trans (congrArg (entryContents a img vm)[4].2 hsub))
  · exact (lookupByte_cons_ne (hd 0 (by omega) (by omega))).trans <|
      (lookupByte_cons_ne (hd 1 (by omega) (by omega))).trans <|
      (lookupByte_cons_ne (hd 2 (by omega) (by omega))).trans <|
      (lookupByte_cons_ne (hd 3 (by omega) (by omega))).trans <|
      (lookupByte_cons_ne (hd 4 (by omega) (by omega))).trans
      ((lookupByte_cons_eq hin).trans (congrArg (entryContents a img vm)[5].2 hsub))
  · exact (lookupByte_cons_ne (hd 0 (by omega) (by omega))).trans <|
      (lookupByte_cons_ne (hd 1 (by omega) (by omega))).trans <|
      (lookupByte_cons_ne (hd 2 (by omega) (by omega))).trans <|
      (lookupByte_cons_ne (hd 3 (by omega) (by omega))).trans <|
      (lookupByte_cons_ne (hd 4 (by omega) (by omega))).trans <|
      (lookupByte_cons_ne (hd 5 (by omega) (by omega))).trans
      ((lookupByte_cons_eq hin).trans (congrArg (entryContents a img vm)[6].2 hsub))

/-- The pages `(first, count)` meeting the bytes of `sp`. -/
def pageRun (sp : HostSpan) : Nat × Nat :=
  if sp.len = 0 then (0, 0)
  else (sp.base.toNat / 4096, (sp.base.toNat + sp.len - 1) / 4096 - sp.base.toNat / 4096 + 1)

theorem inRuns_of_mem {rs : List (Nat × Nat)} {r : Nat × Nat} (hr : r ∈ rs) {p : Nat}
    (h : r.1 ≤ p ∧ p < r.1 + r.2) : inRuns rs p = true := by
  obtain ⟨f, n⟩ := r
  unfold inRuns
  rw [List.any_eq_true]
  exact ⟨(f, n), hr, decide_eq_true h⟩

/-- Image pages are read-execute; every other mapped page is read-write. The backing of a
    page is numbered by the page, so distinct pages never share one. -/
def entryMapping (exec : Bool) (backing : Nat) : Mapping where
  prot := { read := true, write := !exec, exec := exec }
  backing := backing
  pkey := 0
  special := false
  origin := none
  area := backing
  maxProt := { read := true, write := true, exec := true }
  growsDown := false

/-- Memory at entry: every page meeting one of the seven spans is mapped and holds
    `entryByte`. -/
def entryMem (a : X64Abi) (img : ByteArray) (vm : VmState) : ZellicX86.Memory where
  map := mapOn ((a.spans (.ofMem vm.mem)).map pageRun) fun p =>
    some (entryMapping (inPages (a.codeBase.toNat / 4096) (a.codeLen / 4096) p) p.toNat)
  backings := fun i => .priv fun off => entryByte a img vm (BitVec.ofNat 64 (i * 4096 + off.toNat))
  files := { page := fun _ _ => 0#8, size := fun _ => 0, denyWrite := fun _ => false,
             regular := fun _ => false }
  growsDown := []
  fresh := 2 ^ 52
  cover := (a.spans (.ofMem vm.mem)).map pageRun
  covers := mapOn_covers

theorem entryMem_noAlias (a : X64Abi) (img : ByteArray) (vm : VmState) :
    X86PrivNoAlias (entryMem a img vm) := by
  refine ⟨fun p m _ => ⟨_, rfl⟩, fun p1 p2 m1 m2 h1 h2 hb => ?_⟩
  simp only [entryMem, mapOn] at h1 h2
  split at h1
  · split at h2
    · injection h1 with h1
      injection h2 with h2
      subst h1; subst h2
      exact BitVec.eq_of_toNat_eq hb
    · cases h2
  · cases h1

theorem entryMem_map (a : X64Abi) (img : ByteArray) (vm : VmState) (sp : HostSpan)
    (hmem : sp ∈ a.spans (.ofMem vm.mem)) (hcan : sp.canonicalLa48) (i : Nat) (hi : i < sp.len) :
    (entryMem a img vm).map (pageOf (Addr.add sp.base i)) =
      some (entryMapping (inPages (a.codeBase.toNat / 4096) (a.codeLen / 4096) (pageOf (Addr.add sp.base i)))
        (pageOf (Addr.add sp.base i)).toNat) := by
  unfold HostSpan.canonicalLa48 la48UserLimit at hcan
  simp only [entryMem]
  unfold mapOn
  rw [ite_eq_left]
  refine inRuns_of_mem (List.mem_map_of_mem hmem) ?_
  rw [pageOf_toNat, addr_add_toNat _ _ (by omega)]
  have hne : sp.len ≠ 0 := by omega
  simp only [pageRun, hne, ↓reduceIte]
  omega

theorem entryMem_readByte (a : X64Abi) (img : ByteArray) (vm : VmState) (x : Addr) (e : Bool)
    (hmap : (entryMem a img vm).map (pageOf x) = some (entryMapping e (pageOf x).toNat)) :
    (entryMem a img vm).readByte x = entryByte a img vm x := by
  unfold Memory.readByte
  rw [hmap]
  show entryByte a img vm (BitVec.ofNat 64 ((pageOf x).toNat * 4096 + (pageOffset x).toNat)) = _
  rw [addr_of_page]

theorem pkeyDenies_zero (acc : Access) : pkeyDenies 0#32 0#4 acc = false := by
  cases acc <;> rfl

theorem entryMem_check (feat : Features) (a : X64Abi) (img : ByteArray) (vm : VmState) (x : Addr)
    (e : Bool) (n : Nat) (acc : Access)
    (hmap : (entryMem a img vm).map (pageOf x) = some (entryMapping e n))
    (hfetch : acc = .fetch → e = true) (hwrite : acc = .write → e = false) :
    (entryMem a img vm).check feat 0#32 acc x = none := by
  have hallow : (entryMapping e n).allows feat acc = true := by
    cases acc <;> cases e <;> simp_all [Mapping.allows, entryMapping]
  unfold Memory.check
  rw [hmap]
  show (if feat.pku && pkeyDenies 0#32 0#4 acc then some AccessFault.pkey
        else if !(entryMapping e n).allows feat acc then some AccessFault.protection else none) = none
  rw [pkeyDenies_zero, hallow]
  simp

theorem inPages_code (a : X64Abi) (hal : a.codeBase.toNat % 4096 = 0)
    (hpg : a.codeLen % 4096 = 0)
    (hcan : a.codeSpan.canonicalLa48) (i : Nat) (hi : i < a.codeLen) :
    inPages (a.codeBase.toNat / 4096) (a.codeLen / 4096) (pageOf (a.codeBase.add i)) = true := by
  unfold HostSpan.canonicalLa48 la48UserLimit at hcan
  have hlen : a.codeSpan.len = a.codeLen := rfl
  have hbase : a.codeSpan.base = a.codeBase := rfl
  rw [hlen, hbase] at hcan
  unfold inPages
  rw [pageOf_toNat, addr_add_toNat _ _ (by omega)]
  exact decide_eq_true (by omega)

theorem inPages_data (a : X64Abi) (hal : a.codeBase.toNat % 4096 = 0)
    (hpg : a.codeLen % 4096 = 0) (sp : HostSpan)
    (hd : a.codeSpan.disjoint sp) (hcan : sp.canonicalLa48) (i : Nat) (hi : i < sp.len) :
    inPages (a.codeBase.toNat / 4096) (a.codeLen / 4096) (pageOf (Addr.add sp.base i)) = false := by
  unfold HostSpan.canonicalLa48 la48UserLimit at hcan
  unfold HostSpan.disjoint at hd
  have hlen : a.codeSpan.len = a.codeLen := rfl
  have hbase : a.codeSpan.base = a.codeBase := rfl
  rw [hlen, hbase] at hd
  unfold inPages
  rw [pageOf_toNat, addr_add_toNat _ _ (by omega)]
  exact decide_eq_false (by omega)

theorem load64_of_bytes (m : ZellicX86.Memory) (x : Addr) (v : BitVec 64)
    (h : ∀ j, j < 8 → m.readByte (x.add j) = (v >>> (8 * j)).setWidth 8) : load64 m x = v := by
  have hb : readBytes m x 8 = toBytesLE v 8 := by
    apply List.ext_getElem
    · simp [readBytes, byteAddrs, toBytesLE]
    · intro j h1 h2
      have hj : j < 8 := by simpa [readBytes, byteAddrs] using h1
      simp only [readBytes, byteAddrs, toBytesLE, List.getElem_map, List.getElem_range]
      exact h j hj
  rw [load64, hb, zellicX86_ofBytesLE_toBytesLE_64]

/-- Every image byte is mapped read-execute and holds the image. Needs only `AbiWf`. -/
theorem entry_code_byte (feat : Features) (a : X64Abi) (img : ByteArray) (vm : VmState)
    (hwf : AbiWf a) (i : Nat) (hi : i < a.codeLen) :
    Addr.canonical feat.la57 (a.codeBase.add i) = true ∧
    (entryMem a img vm).check feat 0#32 .fetch (a.codeBase.add i) = none ∧
    (entryMem a img vm).readByte (a.codeBase.add i) = (img.get! i).toBitVec := by
  have hc : a.codeSpan.canonicalLa48 := hwf.placed.canon 0
  have hi' : i < a.codeSpan.len := hi
  have hmap := entryMem_map a img vm a.codeSpan (List.mem_cons_self ..) hc i hi'
  have he : inPages (a.codeBase.toNat / 4096) (a.codeLen / 4096) (pageOf (Addr.add a.codeSpan.base i)) = true :=
    inPages_code a hwf.codeAligned hwf.codePages hc i hi
  rw [he] at hmap
  refine ⟨HostSpan.canonicalLa48_implies_x86_canonical hc feat.la57 hi', ?_, ?_⟩
  · exact entryMem_check feat a img vm _ true _ .fetch hmap (fun _ => rfl) (fun h => by cases h)
  · have hr := entryMem_readByte a img vm _ true hmap
    exact hr.trans ((lookupByte_cons_eq (in_span_self hi' hc)).trans
      (congrArg (fun n => (img.get! n).toBitVec) (span_add_sub hi' hc)))

theorem entry_data_map (a : X64Abi) (img : ByteArray) (vm : VmState)
    (hwf : AbiWf a) (hpl : Placed a (.ofMem vm.mem)) (k : Nat) (hk : k < 7) (hk0 : k ≠ 0) (i : Nat)
    (hi : i < ((a.spans (.ofMem vm.mem))[k]'(by simpa using hk)).len) :
    (entryMem a img vm).map (pageOf (Addr.add ((a.spans (.ofMem vm.mem))[k]'(by simpa using hk)).base i)) =
      some (entryMapping false
        (pageOf (Addr.add ((a.spans (.ofMem vm.mem))[k]'(by simpa using hk)).base i)).toNat) := by
  have hc := hpl.canon ⟨k, hk⟩
  have hmap := entryMem_map a img vm ((a.spans (.ofMem vm.mem))[k]'(by simpa using hk))
    (List.getElem_mem _) hc i hi
  have he := inPages_data a hwf.codeAligned hwf.codePages ((a.spans (.ofMem vm.mem))[k]'(by simpa using hk))
    (hpl.disj ⟨0, by omega⟩ ⟨k, hk⟩ (fun e => hk0 (congrArg Fin.val e).symm)) hc i hi
  rw [he] at hmap
  exact hmap

/-- Every byte of the context, the host stack and the guest regions is mapped and holds its
    entry contents. -/
theorem entry_data_read (a : X64Abi) (img : ByteArray) (vm : VmState)
    (hwf : AbiWf a) (hpl : Placed a (.ofMem vm.mem)) (k : Nat) (hk : k < 7) (hk0 : k ≠ 0) (i : Nat)
    (hi : i < ((a.spans (.ofMem vm.mem))[k]'(by simpa using hk)).len) :
    (entryMem a img vm).readByte (Addr.add ((a.spans (.ofMem vm.mem))[k]'(by simpa using hk)).base i) =
      ((entryContents a img vm)[k]'(by rw [entryContents_length]; exact hk)).2 i := by
  rw [entryMem_readByte a img vm _ false (entry_data_map a img vm hwf hpl k hk hk0 i hi)]
  exact entryByte_span a img vm hpl k hk i hi

/-- Every byte of the context, the host stack and the guest regions is canonical, readable and
    writable. -/
theorem entry_data_perm (feat : Features) (a : X64Abi) (img : ByteArray) (vm : VmState)
    (hwf : AbiWf a) (hpl : Placed a (.ofMem vm.mem)) (k : Nat) (hk : k < 7) (hk0 : k ≠ 0) (i : Nat)
    (hi : i < ((a.spans (.ofMem vm.mem))[k]'(by simpa using hk)).len) (acc : Access)
    (hacc : acc ≠ .fetch) :
    Addr.canonical feat.la57
      (Addr.add ((a.spans (.ofMem vm.mem))[k]'(by simpa using hk)).base i) = true ∧
    (entryMem a img vm).check feat 0#32 acc
      (Addr.add ((a.spans (.ofMem vm.mem))[k]'(by simpa using hk)).base i) = none :=
  ⟨HostSpan.canonicalLa48_implies_x86_canonical (hpl.canon ⟨k, hk⟩) feat.la57 hi,
   entryMem_check feat a img vm _ false _ acc (entry_data_map a img vm hwf hpl k hk hk0 i hi)
     (fun h => absurd h hacc) (fun _ => rfl)⟩

/-! ## Entry state -/

/-- The state a C caller hands over: image, context, host stack and guest regions in memory,
    `rdi = ctx`, `rsp` at the return address, the caller's callee-saved registers, and `rip`
    at offset `entryOff` of the image. -/
def abiEntry (a : X64Abi) (img : ByteArray) (entryOff : Nat) (vm : VmState) : ZellicX86.State where
  proc := {
    mm := { mem := entryMem a img vm, brkMin := 0, brk := 0, startBrk := 0, startData := 0,
            endData := 0 }
    files := fun _ => none
    opens := { pos := fun _ => { offset := 0, append := false, flags := 0 }, next := 0 }
    sighand := fun _ => ZellicX86.SigAction.dfl
    signal := { pending := [],
                rlimits := fun _ => { cur := ZellicX86.RLIM_INFINITY, max := ZellicX86.RLIM_INFINITY },
                unkillable := false }
    fdMax := 64 }
  cpu := {
    gpr := { rax := 0, rcx := 0, rdx := 0, rbx := a.saved.rbx,
             rsp := a.callerRsp, rbp := a.saved.rbp, rsi := 0, rdi := a.ctx,
             r8 := 0, r9 := 0, r10 := 0, r11 := 0,
             r12 := a.saved.r12, r13 := a.saved.r13, r14 := a.saved.r14, r15 := a.saved.r15 }
    rip := a.codeBase.add entryOff
    rflags := { cf := false, pf := false, af := false, zf := false, sf := false,
                tf := false, if_ := true, df := false, of := false, iopl := 0,
                nt := false, rf := false, vm := false, ac := false, vif := false,
                vip := false, id := false }
    seg := { cs := 0x33, ss := 0x2B, ds := 0, es := 0, fs := 0, gs := 0, fsBase := 0, gsBase := 0 }
    x87 := { st := fun _ => 0, fcw := 0x037F, fsw := 0, full := 0, fop := 0, fip := 0, fdp := 0 }
    vec := { zmm := fun _ => 0, k := fun _ => 0, mxcsr := 0x1F80 }
    pkru := 0 }
  thread := {
    tid := 1, sigmask := 0, pending := [], altStack := ZellicX86.AltStack.disabled,
    rseq := none, clearChildTid := 0, robustList := 0, cpuidFaults := false,
    tscFaults := false, shstk := none, uid := 1000 }

/-- The image is loaded at `a.codeBase` in the entry state, for every image shorter than
    `codeLen` bytes, every guest state and every feature set. -/
theorem abiEntry_loaded (feat : Features) (a : X64Abi) (img : ByteArray) (entryOff : Nat)
    (vm : VmState) (hwf : AbiWf a) (hsz : img.size < a.codeLen) :
    CodeBuf.LoadedX64 feat (abiEntry a img entryOff vm) a.codeBase img := by
  intro i hi
  obtain ⟨hcan, hchk, hrd⟩ := entry_code_byte feat a img vm hwf i (by omega)
  refine ⟨hcan, ?_, hrd⟩
  show ((entryMem a img vm).check feat 0#32 .fetch (a.codeBase.add i)).isNone = true
  rw [hchk]
  rfl

/-- What holds of every state inside one activation: the image is loaded and fits its span,
    mappings are private and unaliased, context and host stack are readable and writable, and
    the single-step preconditions of the model hold. -/
structure HostEnv (prof : Profile) (a : X64Abi) (img : ByteArray) (s : ZellicX86.State) : Prop where
  imgFits : img.size ≤ a.codeLen
  loaded  : CodeBuf.LoadedX64 prof.feat s a.codeBase img
  noAlias : X86PrivNoAlias s.proc.mm.mem
  ctxR    : X86SpanPerm prof.feat s a.ctxSpan .read
  ctxW    : X86SpanPerm prof.feat s a.ctxSpan .write
  stackR  : X86SpanPerm prof.feat s a.stackSpan .read
  stackW  : X86SpanPerm prof.feat s a.stackSpan .write
  tf      : s.cpu.rflags.tf = false
  ac      : s.cpu.rflags.ac = false
  shstk   : s.thread.shstk = none

/-- The context holds the guest registers, the meter and the region metadata of `vm`. -/
structure EntryCtx (a : X64Abi) (vm : VmState) (m : ZellicX86.Memory) : Prop where
  word : ∀ k, k < 35 → load64 m (a.ctx.add (8 * k)) = ctxWord a vm k

/-- The SysV entry contract of the image for guest state `vm`. -/
structure AbiEntryPre (prof : Profile) (a : X64Abi) (img : ByteArray) (entryOff : Nat)
    (vm : VmState) (s : ZellicX86.State) : Prop where
  env : HostEnv prof a img s
  rip : s.cpu.rip = a.codeBase.add entryOff
  rdi : s.cpu.gpr.get rdi = a.ctx
  rsp : s.cpu.gpr.get rsp = a.callerRsp
  ret : load64 s.proc.mm.mem a.callerRsp = a.retAddr
  rbx : s.cpu.gpr.get rbx = a.saved.rbx
  rbp : s.cpu.gpr.get rbp = a.saved.rbp
  r12 : s.cpu.gpr.get r12 = a.saved.r12
  r13 : s.cpu.gpr.get r13 = a.saved.r13
  r14 : s.cpu.gpr.get r14 = a.saved.r14
  r15 : s.cpu.gpr.get r15 = a.saved.r15
  ctx : EntryCtx a vm s.proc.mm.mem

theorem abiEntry_ctx (a : X64Abi) (img : ByteArray) (entryOff : Nat) (vm : VmState)
    (hwf : AbiWf a) (hpl : Placed a (.ofMem vm.mem)) :
    EntryCtx a vm (abiEntry a img entryOff vm).proc.mm.mem := by
  refine ⟨fun k hk => ?_⟩
  apply load64_of_bytes
  intro j hj
  rw [addr_add_add]
  have h := entry_data_read a img vm hwf hpl 1 (by decide) (by decide) (8 * k + j)
    (show 8 * k + j < 2328 by omega)
  have hd : (8 * k + j) / 8 = k := by omega
  have hm : (8 * k + j) % 8 = j := by omega
  refine h.trans ?_
  show ctxByte a vm (8 * k + j) = _
  rw [ctxByte, hd, hm]

theorem abiEntry_ret (a : X64Abi) (img : ByteArray) (entryOff : Nat) (vm : VmState)
    (hwf : AbiWf a) (hpl : Placed a (.ofMem vm.mem)) :
    load64 (abiEntry a img entryOff vm).proc.mm.mem a.callerRsp = a.retAddr := by
  apply load64_of_bytes
  intro j hj
  rw [X64Abi.callerRsp, addr_add_add]
  have h := entry_data_read a img vm hwf hpl 2 (by decide) (by decide) (a.stackDepth + j)
    (show a.stackDepth + j < a.stackDepth + 8 by omega)
  refine h.trans ?_
  show stackByte a (a.stackDepth + j) = _
  rw [stackByte, ite_eq_left (Nat.le_add_right _ _), Nat.add_sub_cancel_left]

/-- The entry state satisfies the entry contract, for every well-formed placement, every image
    shorter than its code span and every guest state whose regions fit the placement. -/
theorem abiEntry_pre (prof : Profile) (a : X64Abi) (img : ByteArray) (entryOff : Nat)
    (vm : VmState) (hwf : AbiWf a) (hpl : Placed a (.ofMem vm.mem)) (hsz : img.size < a.codeLen) :
    AbiEntryPre prof a img entryOff vm (abiEntry a img entryOff vm) where
  env := {
    imgFits := by omega
    loaded := abiEntry_loaded prof.feat a img entryOff vm hwf hsz
    noAlias := entryMem_noAlias a img vm
    ctxR := fun i hi => entry_data_perm prof.feat a img vm hwf hpl 1 (by decide) (by decide) i hi
      .read (by decide)
    ctxW := fun i hi => entry_data_perm prof.feat a img vm hwf hpl 1 (by decide) (by decide) i hi
      .write (by decide)
    stackR := fun i hi => entry_data_perm prof.feat a img vm hwf hpl 2 (by decide) (by decide) i hi
      .read (by decide)
    stackW := fun i hi => entry_data_perm prof.feat a img vm hwf hpl 2 (by decide) (by decide) i hi
      .write (by decide)
    tf := rfl
    ac := rfl
    shstk := rfl }
  rip := rfl
  rdi := rfl
  rsp := rfl
  ret := abiEntry_ret a img entryOff vm hwf hpl
  rbx := rfl
  rbp := rfl
  r12 := rfl
  r13 := rfl
  r14 := rfl
  r15 := rfl
  ctx := abiEntry_ctx a img entryOff vm hwf hpl

/-- The four guest regions of `vm` are mapped at the placement's host pointers. -/
theorem abiEntry_guestMem (a : X64Abi) (img : ByteArray) (entryOff : Nat) (vm : VmState)
    (hwf : AbiWf a) (hpl : Placed a (.ofMem vm.mem)) (hro : vm.mem.rodata.writable = false) :
    X86GuestMemMapped (a.arena vm.mem) vm.mem (abiEntry a img entryOff vm).proc.mm.mem :=
  ⟨rfl, hro, fun i hi => entry_data_read a img vm hwf hpl 3 (by decide) (by decide) i hi,
   rfl, rfl, fun i hi => entry_data_read a img vm hwf hpl 4 (by decide) (by decide) i hi,
   rfl, rfl, fun i hi => entry_data_read a img vm hwf hpl 5 (by decide) (by decide) i hi,
   rfl, rfl, fun i hi => entry_data_read a img vm hwf hpl 6 (by decide) (by decide) i hi⟩

/-- Guest regions of length zero fit every well-formed placement. -/
theorem placed_of_empty {a : X64Abi} (hwf : AbiWf a) {m : GuestMem}
    (h : RegionLens.ofMem m = .zero) : Placed a (.ofMem m) := h ▸ hwf.placed

/-! ## Return -/

/-- The 32-bit exit code the context holds for `ec`. A syscall abort leaves whatever nonzero
    code the host syscall stored, so only "nonzero" is fixed in that case. -/
def ExitWord (ec : ExitCode) (w : BitVec 32) : Prop :=
  (ec ≠ .syscallAbort → w = ec.toUInt32.toBitVec) ∧ (ec = .syscallAbort → w ≠ 0#32)

/-- The image returned to its C caller with exit code `ec` and final guest state `vm`: `rip` is
    the return address, `rsp` is popped past it, the six callee-saved registers have their
    entry values, and the context holds `r0..r10`, the meter, the exit code and the halt pc. -/
structure HaltRel (a : X64Abi) (ec : ExitCode) (vm : VmState) (s : ZellicX86.State) : Prop where
  rip    : s.cpu.rip = a.retAddr
  rsp    : s.cpu.gpr.get rsp = a.callerRsp.add 8
  rbx    : s.cpu.gpr.get rbx = a.saved.rbx
  rbp    : s.cpu.gpr.get rbp = a.saved.rbp
  r12    : s.cpu.gpr.get r12 = a.saved.r12
  r13    : s.cpu.gpr.get r13 = a.saved.r13
  r14    : s.cpu.gpr.get r14 = a.saved.r14
  r15    : s.cpu.gpr.get r15 = a.saved.r15
  regs   : ∀ k, k < 11 → load64 s.proc.mm.mem (a.ctx.add (8 * k)) = (vm.getReg k.toUInt8).toBitVec
  cu     : load64 s.proc.mm.mem (a.ctx.add 0x58) = vm.cu.toBitVec
  exit   : ExitWord ec (load32 s.proc.mm.mem (a.ctx.add 0x60))
  haltPc : load64 s.proc.mm.mem (a.ctx.add 0xC0) = BitVec.ofNat 64 vm.pc

/-- The caller is resumed at its return address with its stack pointer and callee-saved
    registers. -/
def atCleanReturn (a : X64Abi) (s : ZellicX86.State) : Prop :=
  s.cpu.rip = a.retAddr ∧ s.cpu.gpr.get rsp = a.callerRsp.add 8 ∧
  s.cpu.gpr.get rbx = a.saved.rbx ∧ s.cpu.gpr.get rbp = a.saved.rbp ∧
  s.cpu.gpr.get r12 = a.saved.r12 ∧ s.cpu.gpr.get r13 = a.saved.r13 ∧
  s.cpu.gpr.get r14 = a.saved.r14 ∧ s.cpu.gpr.get r15 = a.saved.r15

def readExitCode (a : X64Abi) (s : ZellicX86.State) : UInt32 :=
  UInt32.ofBitVec (load32 s.proc.mm.mem (a.ctx.add 0x60))

def readRemCu (a : X64Abi) (s : ZellicX86.State) : Int64 :=
  Int64.ofBitVec (load64 s.proc.mm.mem (a.ctx.add 0x58))

def readHaltPc (a : X64Abi) (s : ZellicX86.State) : UInt64 :=
  UInt64.ofBitVec (load64 s.proc.mm.mem (a.ctx.add 0xC0))

def readRetR0 (a : X64Abi) (s : ZellicX86.State) : UInt64 :=
  UInt64.ofBitVec (load64 s.proc.mm.mem (a.ctx.add 0))

/-- What the C caller observes at any state satisfying the halt relation: the conclusion
    `TargetAdequacyBundle.sim_observes_halt` demands, for every exit code and guest state. -/
theorem haltRel_observes (a : X64Abi) (code : ExitCode) (vm : VmState) (s : ZellicX86.State)
    (h : HaltRel a code vm s) :
    atCleanReturn a s ∧
    (code ≠ .syscallAbort → readExitCode a s = code.toUInt32) ∧
    (code = .syscallAbort → readExitCode a s ≠ 0) ∧
    readRemCu a s = vm.cu ∧
    readHaltPc a s = vm.pc.toUInt64 ∧
    (code = .ok → readRetR0 a s = vm.getReg 0) := by
  refine ⟨⟨h.rip, h.rsp, h.rbx, h.rbp, h.r12, h.r13, h.r14, h.r15⟩, fun hne => ?_, fun he => ?_,
    ?_, ?_, fun _ => ?_⟩
  · unfold readExitCode
    rw [h.exit.1 hne]
  · intro h0
    exact h.exit.2 he (congrArg UInt32.toBitVec h0)
  · unfold readRemCu
    rw [h.cu]
    rfl
  · unfold readHaltPc
    rw [h.haltPc]
    rfl
  · unfold readRetR0
    have h0 := h.regs 0 (by decide)
    rw [h0]
    rfl

#trjitt_verify_axioms readBytes_writeBytes_disjoint
#trjitt_verify_axioms readBytes_writeBytes_same
#trjitt_verify_axioms load64_write64_same
#trjitt_verify_axioms load32_write32_same
#trjitt_verify_axioms Placed.arenaDisjoint
#trjitt_verify_axioms entryByte_span
#trjitt_verify_axioms entryMem_noAlias
#trjitt_verify_axioms abiEntry_loaded
#trjitt_verify_axioms abiEntry_ctx
#trjitt_verify_axioms abiEntry_ret
#trjitt_verify_axioms abiEntry_pre
#trjitt_verify_axioms abiEntry_guestMem
#trjitt_verify_axioms haltRel_observes

end Trjitt.Backend.X64Adequacy
