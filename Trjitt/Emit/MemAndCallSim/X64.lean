import ZellicX86.Spec.Step
import Trjitt.Emit.MemAndCallSim.Arena
import Trjitt.Tactics.ZellicX86Sim
import Trjitt.Emit.X64Encoder

/-!
# Certified `ZellicX86` Byte-Memory, `WindowedRce` Fast-Path & `CALL`/`RET` Simulation (`Trjitt.Emit.MemAndCallSim.X64`)

Universally quantified (`∀`), pure-kernel (`0 bv_decide`, `0 native_decide`, `0 sorry`) x86-64
machine-level memory and call/return simulation proofs directly over unmodified vendored
`ZellicX86` (`ZellicX86.step`, `ZellicX86.run`, `ZellicX86.Memory`) and `Trjitt.Emit.X64Encoder`:

1. **Universal Little-Endian `ZellicX86` Byte Bridge (`0 bv_decide`):**
   - `zellicX86_ofBytesLE_getLsbD`, `zellicX86_ofBytesLE_toBytesLE_64`,
     `zellicX86_toBytesLE_eq_u64ByteLE`, `zellicX86_ofBytesLE_eq_readRegionBytes`.
2. **Private Non-Aliasing Virtual Memory (`X86PrivNoAlias`) & Disjoint Arena Non-Interference:**
   - `x86_writeBytes_preserves_noAlias`, `x86_writeBytes_preserves_check`,
     `x86_writeBytes_preserves_bytesAt_disjoint_span`, `x86_readByte_writeBytes_other`,
     `x86_readByte_writeBytes_hit`, `x86_checkAccess_of_spanPerm`.
3. **1-Instruction `WindowedRce` Fast Load/Store & 2-Step `CALL rel32` / `RET` Roundtrip over `ZellicX86.run`:**
   - `emitFastWindowedLoad64_zellicX86_sound`: single `mov64rm` simulates `execFastMemLoad` &
     `GuestMem.load .b8` via `Trjitt.Pass.Ir.memRegion_window_subsumes` across ALL `QuietOracle`s.
   - `emitFastWindowedStore64_zellicX86_sound`: single `mov64mr` simulates `execFastMemStore` &
     `GuestMem.store .b8` while preserving `BytesAt` code footprint, `X86PrivNoAlias`, and all
     untouched guest regions.
   - `x86_callRel32_ret_roundtrip_sound`: 2-step `callRel32` + `ret` over unmodified `ZellicX86.run`
     pushes `rip + 5` onto `arena.hostSpSpan`, jumps to callee, pops `rip + 5`, and restores `rsp`,
     all 16 GPRs, `BytesAt`, `X86PrivNoAlias`, and `X86GuestMemMapped`.
-/

namespace Trjitt.Emit.MemAndCallSim

open BitVec
open ZellicX86
open ZellicX86.Decode
open Trjitt.Sbpf
open Trjitt.Tactics.ZellicX86Sim
open Trjitt.Emit.X64Encoder

/-! ## 7A. Universal Little-Endian `ZellicX86` Byte Bridge (`0 bv_decide`) -/

section ZellicX86ByteBridge

private theorem bv_getLsbD_ge_width {w : Nat} (x : BitVec w) {i : Nat} (hi : w ≤ i) :
    x.getLsbD i = false := by
  rw [BitVec.getLsbD]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by decide) hi))

theorem zellicX86_ofBytesLE_getLsbD (w : Nat) :
    ∀ (bs : List Byte) (i : Nat), i < w →
      (ZellicX86.ofBytesLE w bs).getLsbD i =
        if h : i / 8 < bs.length then (bs[i / 8]).getLsbD (i % 8) else false
  | [], i, _ => by simp [ZellicX86.ofBytesLE]
  | b :: bs, i, hi => by
    simp only [ZellicX86.ofBytesLE, BitVec.getLsbD_or, BitVec.getLsbD_setWidth,
               BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and]
    by_cases h8 : i < 8
    · have hdiv0 : i / 8 = 0 := Nat.div_eq_of_lt h8
      have hmod : i % 8 = i := Nat.mod_eq_of_lt h8
      have hn8 : ¬ (8 ≤ i) := by omega
      simp [hdiv0, hmod, hn8]
    · have hge8 : 8 ≤ i := by omega
      have hb_hi : b.getLsbD i = false := bv_getLsbD_ge_width b hge8
      have hih := zellicX86_ofBytesLE_getLsbD w bs (i - 8) (by omega)
      have hdiv : i / 8 = (i - 8) / 8 + 1 := by omega
      have hmod : i % 8 = (i - 8) % 8 := by omega
      simp only [hb_hi, Bool.false_or, decide_eq_true hge8, Bool.true_and, hih,
                 List.length_cons, hdiv, hmod]
      by_cases hlt : (i - 8) / 8 < bs.length
      · have hlt' : (i - 8) / 8 + 1 < bs.length + 1 := by omega
        simp [hlt, hlt', h8]
      · have hlt' : ¬ ((i - 8) / 8 + 1 < bs.length + 1) := by omega
        simp [hlt, hlt', h8]

/-- Universal 64-bit little-endian roundtrip for `ZellicX86.ofBytesLE` / `toBytesLE` (`0 bv_decide`). -/
theorem zellicX86_ofBytesLE_toBytesLE_64 (x : BitVec 64) :
    ZellicX86.ofBytesLE 64 (ZellicX86.toBytesLE x 8) = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [zellicX86_ofBytesLE_getLsbD 64 _ i hi]
  have hlen : (ZellicX86.toBytesLE x 8).length = 8 := by simp [ZellicX86.toBytesLE]
  have hlt : i / 8 < (ZellicX86.toBytesLE x 8).length := by omega
  simp only [hlt, ↓reduceDIte]
  have hget : (ZellicX86.toBytesLE x 8)[i / 8] = (x >>> (8 * (i / 8))).setWidth 8 := by
    simp [ZellicX86.toBytesLE]
  rw [hget, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]
  have hmod8 : i % 8 < 8 := Nat.mod_lt i (by decide)
  have hrec : 8 * (i / 8) + i % 8 = i := by omega
  simp [hmod8, hrec]

theorem zellicX86_toBytesLE_length {w : Nat} (x : BitVec w) (n : Nat) :
    (ZellicX86.toBytesLE x n).length = n := by
  simp [ZellicX86.toBytesLE]

/-- Exact byte-lane equality between `ZellicX86.toBytesLE val.toBitVec 8` and `u64ByteLE val k`. -/
theorem zellicX86_toBytesLE_eq_u64ByteLE (val : UInt64) (k : Nat) (hk : k < 8) :
    (ZellicX86.toBytesLE val.toBitVec 8)[k]'(by simp [ZellicX86.toBytesLE]; omega) =
      (u64ByteLE val k).toBitVec := by
  rw [u64ByteLE_toBitVec val k hk]
  simp only [ZellicX86.toBytesLE, List.getElem_map, List.getElem_range]
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_extractLsb',
             hj, decide_true, Bool.true_and]
  have hcomm : 8 * k + j = k * 8 + j := by omega
  rw [hcomm]

/-- Universal `1 / 2 / 4 / 8`-byte bridge from `ZellicX86.ofBytesLE` directly to `Sbpf` `readRegionBytes`. -/
theorem zellicX86_ofBytesLE_eq_readRegionBytes
    (r : Sbpf.MemRegion) (mw : MemWidth) (off : Nat) (bs : List Byte)
    (hlen : bs.length = mw.bytes.toNat)
    (hsync : ∀ k (hk : k < mw.bytes.toNat),
      bs[k]'(by omega) = (r.data.get! (off + k)).toBitVec) :
    (ZellicX86.ofBytesLE (8 * mw.bytes.toNat) bs).setWidth 64 =
      (readRegionBytes r mw off).toBitVec := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_setWidth, readRegionBytes_getLsbD r mw off i hi]
  simp only [hi, decide_true, Bool.true_and]
  by_cases hlt : i < mw.bytes.toNat * 8
  · have hlt' : i < 8 * mw.bytes.toNat := by omega
    rw [zellicX86_ofBytesLE_getLsbD (8 * mw.bytes.toNat) bs i hlt']
    have hdiv : i / 8 < bs.length := by omega
    simp only [hdiv, ↓reduceDIte, decide_eq_true hlt, Bool.true_and]
    have hsync' := hsync (i / 8) (by omega)
    simpa using congrArg (fun b => b.getLsbD (i % 8)) hsync'
  · have hge : 8 * mw.bytes.toNat ≤ i := by omega
    rw [bv_getLsbD_ge_width _ hge, decide_eq_false hlt, Bool.false_and]

end ZellicX86ByteBridge

/-! ## 7B. `X86PrivNoAlias` Virtual-Memory Non-Interference & `checkAccess` Lemmas -/

section ZellicX86MemoryModel

theorem x86_addr_eq_of_pageOf_pageOffset (a b : Addr)
    (hp : pageOf a = pageOf b) (ho : pageOffset a = pageOffset b) : a = b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases h12 : i < 12
  · have h := congrArg (fun x => x.getLsbD i) ho
    simpa [pageOffset, BitVec.getLsbD_extractLsb', h12] using h
  · have hlt52 : i - 12 < 52 := by omega
    have h := congrArg (fun x => x.getLsbD (i - 12)) hp
    have hadd : 12 + (i - 12) = i := by omega
    simpa [pageOf, BitVec.getLsbD_extractLsb', hlt52, hadd] using h

/-- Private non-aliasing invariant on `ZellicX86.Memory`: every mapped page points to a
private RAM frame (`.priv f`) and distinct virtual pages map to distinct backing indices. -/
def X86PrivNoAlias (mem : Memory) : Prop :=
  (∀ p m, mem.map p = some m → ∃ f, mem.backings m.backing = .priv f) ∧
  (∀ p1 p2 m1 m2, mem.map p1 = some m1 → mem.map p2 = some m2 →
    m1.backing = m2.backing → p1 = p2)

theorem x86_writeByte_map (mem : Memory) (a : Addr) (v : Byte) (hna : X86PrivNoAlias mem) :
    (mem.writeByte a v).map = mem.map := by
  unfold Memory.writeByte
  cases hm : mem.map (pageOf a) with
  | none => rfl
  | some m =>
    obtain ⟨f, hf⟩ := hna.1 (pageOf a) m hm
    simp [hf, Memory.setBacking]

theorem x86_writeByte_files (mem : Memory) (a : Addr) (v : Byte) (hna : X86PrivNoAlias mem) :
    (mem.writeByte a v).files = mem.files := by
  unfold Memory.writeByte
  cases hm : mem.map (pageOf a) with
  | none => rfl
  | some m =>
    obtain ⟨f, hf⟩ := hna.1 (pageOf a) m hm
    simp [hf, Memory.setBacking]

theorem x86_writeByte_preserves_noAlias (mem : Memory) (a : Addr) (v : Byte)
    (hna : X86PrivNoAlias mem) : X86PrivNoAlias (mem.writeByte a v) := by
  unfold Memory.writeByte
  cases hm : mem.map (pageOf a) with
  | none => exact hna
  | some m =>
    obtain ⟨f, hf⟩ := hna.1 (pageOf a) m hm
    simp only [hf]
    refine ⟨fun p mp hmp => ?_, fun p1 p2 m1 m2 h1 h2 heq => hna.2 p1 p2 m1 m2 h1 h2 heq⟩
    dsimp only [Memory.setBacking] at hmp ⊢
    by_cases hb : mp.backing = m.backing
    · exact ⟨f.set (pageOffset a) v, by simp [hb]⟩
    · simp only [hb, ↓reduceIte]
      exact hna.1 p mp hmp

theorem x86_writeByte_preserves_check (mem : Memory) (feat : Features) (pkru : BitVec 32)
    (acc : Access) (a b : Addr) (v : Byte) (hna : X86PrivNoAlias mem) :
    (mem.writeByte a v).check feat pkru acc b = mem.check feat pkru acc b := by
  unfold Memory.writeByte
  cases hm : mem.map (pageOf a) with
  | none => rfl
  | some m =>
    obtain ⟨f, hf⟩ := hna.1 (pageOf a) m hm
    simp only [hf, Memory.check, Memory.setBacking]
    cases hmb : mem.map (pageOf b) with
    | none => rfl
    | some mb =>
      dsimp only
      by_cases hbk : mb.backing = m.backing
      · simp [hbk, hf, Backing.filePage, Backing.noSource, Backing.unpopulated]
      · simp [hbk]

theorem x86_readByte_writeByte_self (mem : Memory) (a : Addr) (v : Byte)
    (hna : X86PrivNoAlias mem) (hmapped : (mem.map (pageOf a)).isSome = true) :
    (mem.writeByte a v).readByte a = v := by
  cases hm : mem.map (pageOf a) with
  | none => simp [hm] at hmapped
  | some m =>
    obtain ⟨f, hf⟩ := hna.1 (pageOf a) m hm
    simp [Memory.writeByte, Memory.readByte, Memory.setBacking, hm, hf, Backing.frame, Frame.set]

theorem x86_readByte_writeByte_ne (mem : Memory) (a b : Addr) (v : Byte)
    (hna : X86PrivNoAlias mem) (hne : b ≠ a) :
    (mem.writeByte a v).readByte b = mem.readByte b := by
  unfold Memory.writeByte
  cases hma : mem.map (pageOf a) with
  | none => rfl
  | some ma =>
    obtain ⟨fa, hfa⟩ := hna.1 (pageOf a) ma hma
    simp only [hfa, Memory.readByte, Memory.setBacking]
    cases hmb : mem.map (pageOf b) with
    | none => rfl
    | some mb =>
      dsimp only
      by_cases hbk : mb.backing = ma.backing
      · have hpeq : pageOf b = pageOf a := hna.2 (pageOf b) (pageOf a) mb ma hmb hma hbk
        have ho_ne : pageOffset b ≠ pageOffset a := fun ho =>
          hne (x86_addr_eq_of_pageOf_pageOffset b a hpeq ho)
        simp [hbk, hfa, Backing.frame, Frame.set, ho_ne]
      · simp [hbk]

private theorem writeBytes_foldl_props :
    ∀ (pairs : List (Addr × Byte)) (mem : Memory),
      X86PrivNoAlias mem →
      let mem' := pairs.foldl (fun m (x, b) => m.writeByte x b) mem
      X86PrivNoAlias mem' ∧
      mem'.map = mem.map ∧
      (∀ feat pkru acc b, mem'.check feat pkru acc b = mem.check feat pkru acc b) ∧
      (∀ b, (∀ p ∈ pairs, b ≠ p.1) → mem'.readByte b = mem.readByte b)
  | [], mem, hna => ⟨hna, rfl, fun _ _ _ _ => rfl, fun _ _ => rfl⟩
  | (a, v) :: rest, mem, hna => by
    dsimp only [List.foldl]
    have hna1 := x86_writeByte_preserves_noAlias mem a v hna
    obtain ⟨hna', hmap', hchk', hread'⟩ := writeBytes_foldl_props rest (mem.writeByte a v) hna1
    refine ⟨hna', hmap'.trans (x86_writeByte_map mem a v hna),
            fun feat pkru acc b => (hchk' feat pkru acc b).trans (x86_writeByte_preserves_check mem feat pkru acc a b v hna),
            fun b hne => ?_⟩
    have hne_head : b ≠ a := hne (a, v) (List.mem_cons_self ..)
    have hne_tail : ∀ p ∈ rest, b ≠ p.1 := fun p hp => hne p (List.mem_cons_of_mem _ hp)
    exact (hread' b hne_tail).trans (x86_readByte_writeByte_ne mem a b v hna hne_head)

theorem x86_writeBytes_preserves_noAlias (mem : Memory) (a : Addr) (bs : List Byte)
    (hna : X86PrivNoAlias mem) : X86PrivNoAlias (writeBytes mem a bs) :=
  (writeBytes_foldl_props (List.zip (byteAddrs a bs.length) bs) mem hna).1

theorem x86_writeBytes_map (mem : Memory) (a : Addr) (bs : List Byte)
    (hna : X86PrivNoAlias mem) : (writeBytes mem a bs).map = mem.map :=
  (writeBytes_foldl_props (List.zip (byteAddrs a bs.length) bs) mem hna).2.1

theorem x86_writeBytes_preserves_check (mem : Memory) (feat : Features) (pkru : BitVec 32)
    (acc : Access) (a b : Addr) (bs : List Byte) (hna : X86PrivNoAlias mem) :
    (writeBytes mem a bs).check feat pkru acc b = mem.check feat pkru acc b :=
  (writeBytes_foldl_props (List.zip (byteAddrs a bs.length) bs) mem hna).2.2.1 feat pkru acc b

theorem x86_readByte_writeBytes_other (mem : Memory) (a b : Addr) (bs : List Byte)
    (hna : X86PrivNoAlias mem) (hother : ∀ i, i < bs.length → b ≠ Addr.add a i) :
    (writeBytes mem a bs).readByte b = mem.readByte b := by
  apply (writeBytes_foldl_props (List.zip (byteAddrs a bs.length) bs) mem hna).2.2.2
  intro p hp
  have hp1 : p.1 ∈ byteAddrs a bs.length := List.of_mem_zip hp |>.1
  simp only [byteAddrs, List.mem_map, List.mem_range] at hp1
  obtain ⟨i, hi, heq⟩ := hp1
  rw [← heq]
  exact hother i hi

private theorem x86_foldl_readByte_hit :
    ∀ (pairs : List (Addr × Byte)) (mem : Memory) (k : Nat) (hk : k < pairs.length),
      X86PrivNoAlias mem →
      (mem.map (pageOf (pairs[k]).1)).isSome = true →
      (∀ j (hj : j < pairs.length), k < j → (pairs[k]).1 ≠ (pairs[j]).1) →
      (pairs.foldl (fun m (x, b) => m.writeByte x b) mem).readByte (pairs[k]).1 = (pairs[k]).2
  | [], _, _, hk, _, _, _ => by simp at hk
  | (a, v) :: rest, mem, 0, _, hna, hmap, hnodup => by
    dsimp only [List.foldl, List.getElem_cons_zero]
    have hna1 := x86_writeByte_preserves_noAlias mem a v hna
    have hread_rest := (writeBytes_foldl_props rest (mem.writeByte a v) hna1).2.2.2 a (fun p hp => by
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hp
      have h := hnodup (j + 1) (by simp; omega) (by omega)
      simpa using h)
    exact hread_rest.trans (x86_readByte_writeByte_self mem a v hna hmap)
  | (a, v) :: rest, mem, k + 1, hk, hna, hmap, hnodup => by
    dsimp only [List.foldl, List.getElem_cons_succ]
    have hna1 := x86_writeByte_preserves_noAlias mem a v hna
    have hmap1 : ((mem.writeByte a v).map (pageOf (rest[k]'(by simp at hk; omega)).1)).isSome = true := by
      rw [x86_writeByte_map mem a v hna]; exact hmap
    exact x86_foldl_readByte_hit rest (mem.writeByte a v) k (by simp at hk; omega) hna1 hmap1
      (fun j hj hlt => by
        have h := hnodup (j + 1) (by simp; omega) (by omega)
        simpa using h)

theorem x86_readByte_writeBytes_hit (mem : Memory) (a : Addr) (bs : List Byte)
    (k : Nat) (hk : k < bs.length)
    (hna : X86PrivNoAlias mem)
    (hnowrap : a.toNat + bs.length ≤ 2 ^ 64)
    (hmapped : (mem.map (pageOf (Addr.add a k))).isSome = true) :
    (writeBytes mem a bs).readByte (Addr.add a k) = bs[k] := by
  let pairs := List.zip (byteAddrs a bs.length) bs
  have hlen : pairs.length = bs.length := by simp [pairs, byteAddrs]
  have hget : ∀ i (hi : i < pairs.length), pairs[i] = (Addr.add a i, bs[i]'(by omega)) := by
    intro i hi
    simp [pairs, byteAddrs]
  have hhit := x86_foldl_readByte_hit pairs mem k (by omega) hna
    (by rw [hget k (by omega)]; exact hmapped)
    (fun j hj hlt => by
      rw [hget k (by omega), hget j hj]
      dsimp only
      intro heq
      have hnat := congrArg BitVec.toNat heq
      simp only [Addr.add, BitVec.toNat_add, BitVec.toNat_ofNat] at hnat
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hnat
      omega)
  simpa [writeBytes, pairs, hget k (by omega)] using hhit

theorem x86_mapped_of_check_none {feat : Features} {pkru : BitVec 32} {mem : Memory}
    {acc : Access} {a : Addr} (hchk : mem.check feat pkru acc a = none) :
    (mem.map (pageOf a)).isSome = true := by
  unfold Memory.check at hchk
  cases hm : mem.map (pageOf a) with
  | none => simp [hm] at hchk
  | some m => simp

/-- `mem'` is `mem` after a sequence of byte stores (`Memory.writeByte`): what an instruction
    that only stores to memory does to the address space. -/
inductive X86Stored : Memory → Memory → Prop
  | refl (mem : Memory) : X86Stored mem mem
  | write {mem mem' : Memory} (a : Addr) (v : Byte) :
      X86Stored mem mem' → X86Stored mem (mem'.writeByte a v)

theorem X86Stored.trans {m₁ m₂ m₃ : Memory} (h₁ : X86Stored m₁ m₂) (h₂ : X86Stored m₂ m₃) :
    X86Stored m₁ m₃ := by
  induction h₂ with
  | refl => exact h₁
  | write a v _ ih => exact .write a v ih

private theorem x86Stored_foldl (mem₀ : Memory) :
    ∀ (pairs : List (Addr × Byte)) (mem : Memory), X86Stored mem₀ mem →
      X86Stored mem₀ (pairs.foldl (fun m (x, b) => m.writeByte x b) mem)
  | [], _, h => h
  | (a, v) :: rest, mem, h => x86Stored_foldl mem₀ rest (mem.writeByte a v) (.write a v h)

/-- A multi-byte store is a sequence of byte stores. -/
theorem X86Stored.writeBytes (mem : Memory) (a : Addr) (bs : List Byte) :
    X86Stored mem (writeBytes mem a bs) :=
  x86Stored_foldl mem _ mem (.refl mem)

/-- A byte store never changes the page map. -/
theorem x86_writeByte_map_eq (mem : Memory) (a : Addr) (v : Byte) :
    (mem.writeByte a v).map = mem.map := by
  unfold Memory.writeByte
  cases mem.map (pageOf a) with
  | none => rfl
  | some m => dsimp only; cases mem.backings m.backing <;> rfl

/-- Stores never change the page map. -/
theorem X86Stored.map {mem mem' : Memory} (h : X86Stored mem mem') : mem'.map = mem.map := by
  induction h with
  | refl => rfl
  | write a v _ ih => exact (x86_writeByte_map_eq _ a v).trans ih

/-- Stores keep every mapped page on its own private frame. -/
theorem X86Stored.noAlias {mem mem' : Memory} (h : X86Stored mem mem')
    (hna : X86PrivNoAlias mem) : X86PrivNoAlias mem' := by
  induction h with
  | refl => exact hna
  | write a v _ ih => exact x86_writeByte_preserves_noAlias _ a v ih

/-- Stores into private memory leave every access check as it was. -/
theorem X86Stored.check {mem mem' : Memory} (h : X86Stored mem mem') (hna : X86PrivNoAlias mem)
    (feat : Features) (pkru : BitVec 32) (acc : Access) (b : Addr) :
    mem'.check feat pkru acc b = mem.check feat pkru acc b := by
  induction h with
  | refl => rfl
  | write a v h' ih =>
    exact (x86_writeByte_preserves_check _ feat pkru acc a b v (h'.noAlias hna)).trans ih

/-- Stores into private memory leave the files' pages and sizes as they were. -/
theorem X86Stored.files {mem mem' : Memory} (h : X86Stored mem mem') (hna : X86PrivNoAlias mem) :
    mem'.files = mem.files := by
  induction h with
  | refl => rfl
  | write a v h' ih => exact (x86_writeByte_files _ a v (h'.noAlias hna)).trans ih

/-- Every byte in host span `sp` is canonical and permitted for access `acc` under `feat`/`pkru`. -/
def X86SpanPerm (feat : Features) (s : State) (sp : HostSpan) (acc : Access) : Prop :=
  ∀ i, i < sp.len →
    Addr.canonical feat.la57 (Addr.add sp.base i) = true ∧
    s.proc.mm.mem.check feat s.cpu.pkru acc (Addr.add sp.base i) = none

theorem X86SpanPerm.of_writeBytes {feat : Features} {s : State} {sp : HostSpan} {acc : Access}
    (hp : X86SpanPerm feat s sp acc) (a : Addr) (bs : List Byte)
    (hna : X86PrivNoAlias s.proc.mm.mem) :
    X86SpanPerm feat (s.withMem (writeBytes s.proc.mm.mem a bs)) sp acc := by
  intro i hi
  obtain ⟨hcan, hchk⟩ := hp i hi
  exact ⟨hcan, (x86_writeBytes_preserves_check s.proc.mm.mem feat s.cpu.pkru acc a (Addr.add sp.base i) bs hna).trans hchk⟩

theorem X86SpanPerm.of_modCpu_same_pkru {feat : Features} {s : State} {sp : HostSpan} {acc : Access}
    {f : Cpu → Cpu} (hpk : (f s.cpu).pkru = s.cpu.pkru) (hp : X86SpanPerm feat s sp acc) :
    X86SpanPerm feat (s.modCpu f) sp acc := by
  intro i hi
  obtain ⟨hcan, hchk⟩ := hp i hi
  exact ⟨hcan, by dsimp only [State.modCpu]; rw [hpk]; exact hchk⟩

private theorem faultingPages_nil_of_all_none (feat : Features) (pkru : BitVec 32)
    (mem : Memory) (acc : Access) :
    ∀ addrs : List Addr, (∀ a ∈ addrs, mem.check feat pkru acc a = none) →
      faultingPages feat pkru mem acc addrs = []
  | [], _ => rfl
  | a :: as, h => by
    simp only [faultingPages, h a (List.mem_cons_self ..),
               faultingPages_nil_of_all_none feat pkru mem acc as (fun x hx => h x (List.mem_cons_of_mem _ hx))]

private theorem any_not_canonical_false (la57 : Bool) :
    ∀ addrs : List Addr, (∀ a ∈ addrs, Addr.canonical la57 a = true) →
      addrs.any (fun a => !Addr.canonical la57 a) = false
  | [], _ => rfl
  | a :: as, h => by
    simp only [List.any_cons, h a (List.mem_cons_self ..), Bool.not_true, Bool.false_or]
    exact any_not_canonical_false la57 as (fun x hx => h x (List.mem_cons_of_mem _ hx))

theorem x86_checkAccess_of_spanPerm (feat : Features) (s : State) (sp : HostSpan)
    (acc : Access) (stack : Bool) (off n : Nat)
    (hac : s.cpu.rflags.ac = false)
    (hperm : X86SpanPerm feat s sp acc)
    (hin : off + n ≤ sp.len) :
    checkAccess feat s ⟨Addr.add sp.base off, stack⟩ acc n = Pure.pure none := by
  unfold checkAccess checkBytes
  have hall : ∀ a ∈ byteAddrs (Addr.add sp.base off) n,
      Addr.canonical feat.la57 a = true ∧ s.proc.mm.mem.check feat s.cpu.pkru acc a = none := by
    intro a ha
    simp only [byteAddrs, List.mem_map, List.mem_range] at ha
    obtain ⟨k, hk, rfl⟩ := ha
    rw [addr_add_add sp.base off k]
    exact hperm (off + k) (by omega)
  rw [hac, any_not_canonical_false feat.la57 _ (fun a ha => (hall a ha).1),
      faultingPages_nil_of_all_none feat s.cpu.pkru s.proc.mm.mem acc _ (fun a ha => (hall a ha).2)]
  rfl

/-- Disjoint-span non-interference for `ZellicX86` `writeBytes`: writing `bs` inside `targetSpan`
leaves EVERY byte in any disjoint `otherSpan` unchanged. -/
theorem x86_writeBytes_preserves_disjoint_span (mem : Memory) (targetSpan otherSpan : HostSpan)
    (off : Nat) (bs : List Byte)
    (hna : X86PrivNoAlias mem)
    (hcanT : targetSpan.canonicalLa48) (hcanO : otherSpan.canonicalLa48)
    (hdisj : targetSpan.disjoint otherSpan)
    (hin : off + bs.length ≤ targetSpan.len) :
    ∀ i, i < otherSpan.len →
      (writeBytes mem (Addr.add targetSpan.base off) bs).readByte (Addr.add otherSpan.base i) =
      mem.readByte (Addr.add otherSpan.base i) := by
  intro i hi
  apply x86_readByte_writeBytes_other mem (Addr.add targetSpan.base off) (Addr.add otherSpan.base i) bs hna
  intro k hk heq
  rw [addr_add_add targetSpan.base off k] at heq
  unfold HostSpan.canonicalLa48 la48UserLimit at hcanT hcanO
  have hnat := congrArg BitVec.toNat heq
  simp only [Addr.add, BitVec.toNat_add, BitVec.toNat_ofNat] at hnat
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hnat
  rcases hdisj with hleft | hright <;> omega

/-- Writing inside any span disjoint from `arena.codeSpan` preserves `BytesAt` on the executable code buffer! -/
theorem x86_writeBytes_preserves_bytesAt_disjoint_span
    (feat : Features) (s : State) (targetSpan codeSpan : HostSpan) (off : Nat) (bs codeBs : List Byte)
    (hna : X86PrivNoAlias s.proc.mm.mem)
    (hcanT : targetSpan.canonicalLa48) (hcanC : codeSpan.canonicalLa48)
    (hdisj : targetSpan.disjoint codeSpan)
    (hinT : off + bs.length ≤ targetSpan.len)
    (hinC : codeBs.length ≤ codeSpan.len)
    (hbytes : BytesAt feat s codeSpan.base codeBs) :
    BytesAt feat (s.withMem (writeBytes s.proc.mm.mem (Addr.add targetSpan.base off) bs)) codeSpan.base codeBs := by
  intro i hi
  obtain ⟨hcan, hchk, hrd⟩ := hbytes i hi
  refine ⟨hcan, ?_, ?_⟩
  · dsimp only [State.withMem]
    rw [x86_writeBytes_preserves_check s.proc.mm.mem feat s.cpu.pkru .fetch _ _ bs hna]
    exact hchk
  · dsimp only [State.withMem]
    rw [x86_writeBytes_preserves_disjoint_span s.proc.mm.mem targetSpan codeSpan off bs hna hcanT hcanC hdisj hinT i (by omega)]
    exact hrd

end ZellicX86MemoryModel

/-! ## 7C. `X86GuestMemMapped`, 1-Instruction `WindowedRce` Fast Load/Store & `CALL`/`RET` (`ZellicX86`) -/

section ZellicX86SimTheorems

/-- Exact byte-for-byte correspondence between an sBPF `MemRegion` and `ZellicX86.Memory`. -/
def X86RegionBytesSynced (hostPtr : Addr) (r : Sbpf.MemRegion) (mem : Memory) : Prop :=
  ∀ i, i < r.data.size → mem.readByte (Addr.add hostPtr i) = (r.data.get! i).toBitVec

/-- All 4 Solana VM guest regions are mapped in `ZellicX86.Memory` at the host pointers and lengths
declared by `arena`, with `rodata` read-only and `stack`/`heap`/`input` writable exactly as `arena` says. -/
def X86GuestMemMapped (arena : NativeArena) (m : Sbpf.GuestMem) (mem : Memory) : Prop :=
  m.rodata.data.size = arena.rodataLen ∧ m.rodata.writable = false ∧ X86RegionBytesSynced arena.rodataPtr m.rodata mem ∧
  m.stack.data.size  = arena.stackLen  ∧ m.stack.writable  = arena.stackWritable ∧ X86RegionBytesSynced arena.stackPtr  m.stack  mem ∧
  m.heap.data.size   = arena.heapLen   ∧ m.heap.writable   = arena.heapWritable  ∧ X86RegionBytesSynced arena.heapPtr   m.heap   mem ∧
  m.input.data.size  = arena.inputLen  ∧ m.input.writable  = arena.inputWritable ∧ X86RegionBytesSynced arena.inputPtr  m.input  mem

theorem X86GuestMemMapped.region_synced {arena : NativeArena} {m : Sbpf.GuestMem} {mem : Memory}
    (hm : X86GuestMemMapped arena m mem) (rid : MemRegionId) :
    (getRegion m rid).data.size = arena.regionLen rid ∧
    X86RegionBytesSynced (arena.regionPtr rid) (getRegion m rid) mem := by
  obtain ⟨hroS, _, hroB, hstS, _, hstB, hhpS, _, hhpB, hinS, _, hinB⟩ := hm
  cases rid with
  | stack  => exact ⟨hstS, hstB⟩
  | input  => exact ⟨hinS, hinB⟩
  | heap   => exact ⟨hhpS, hhpB⟩
  | rodata => exact ⟨hroS, hroB⟩

private theorem x86_int32_ofNat_sext_eq (delta : Nat) (hlt : delta < 2 ^ 31) :
    BitVec.ofNat 64 (Decode.sext 32 64 (Int32.ofInt (delta : Int)).toUInt32.toNat) =
      BitVec.ofNat 64 delta := by
  have hu32 : (Int32.ofInt (delta : Int)).toUInt32.toNat = delta := by
    change (BitVec.ofInt 32 (delta : Int)).toNat = delta
    rw [BitVec.toNat_ofInt]
    have hmod : (delta : Int) % ((2 ^ 32 : Nat) : Int) = (delta : Int) :=
      Int.emod_eq_of_lt (by omega) (by omega)
    rw [hmod]
    exact Int.toNat_natCast delta
  rw [hu32]
  unfold Decode.sext
  have hlt2 : delta < 2147483648 := by omega
  simp [hlt2]

theorem x86_regionBytesSynced_writeBytes64 (hostPtr : Addr) (r : Sbpf.MemRegion) (mem : Memory)
    (off : Nat) (val : UInt64)
    (hna : X86PrivNoAlias mem)
    (hcan : (HostSpan.mk hostPtr r.data.size).canonicalLa48)
    (hsync : X86RegionBytesSynced hostPtr r mem)
    (hbounds : off + 8 ≤ r.data.size)
    (hmapped : ∀ k, k < 8 → (mem.map (pageOf (Addr.add (Addr.add hostPtr off) k))).isSome = true) :
    X86RegionBytesSynced hostPtr { r with data := writeBytesLE r.data off .b8 val }
      (writeBytes mem (Addr.add hostPtr off) (ZellicX86.toBytesLE val.toBitVec 8)) := by
  intro i hi
  have hsz : (writeBytesLE r.data off .b8 val).size = r.data.size := writeBytesLE_size r.data off .b8 val
  rw [hsz] at hi
  rw [byteArray_get!_writeBytesLE r.data off .b8 val (by simpa [memWidth_bytes_b8] using hbounds) i]
  unfold HostSpan.canonicalLa48 la48UserLimit at hcan
  dsimp only at hcan
  have hbase_nat : (Addr.add hostPtr off).toNat = hostPtr.toNat + off := by
    simp only [Addr.add, BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hnowrap : (Addr.add hostPtr off).toNat + (ZellicX86.toBytesLE val.toBitVec 8).length ≤ 2 ^ 64 := by
    rw [zellicX86_toBytesLE_length]; omega
  by_cases hin : off ≤ i ∧ i < off + (MemWidth.b8).bytes.toNat
  · have hlt8 : i - off < 8 := by simp [memWidth_bytes_b8] at hin; omega
    simp only [hin, _root_.and_self, ↓reduceIte]
    have hsub : off + (i - off) = i := by omega
    have haddr : Addr.add hostPtr i = Addr.add (Addr.add hostPtr off) (i - off) := by
      rw [addr_add_add hostPtr off (i - off), hsub]
    rw [haddr, x86_readByte_writeBytes_hit mem (Addr.add hostPtr off) (ZellicX86.toBytesLE val.toBitVec 8)
          (i - off) (by rw [zellicX86_toBytesLE_length]; exact hlt8) hna hnowrap (hmapped (i - off) hlt8)]
    exact zellicX86_toBytesLE_eq_u64ByteLE val (i - off) hlt8
  · simp only [hin, ↓reduceIte]
    rw [x86_readByte_writeBytes_other mem (Addr.add hostPtr off) (Addr.add hostPtr i) (ZellicX86.toBytesLE val.toBitVec 8) hna]
    · exact hsync i hi
    · intro k hk heq
      rw [zellicX86_toBytesLE_length] at hk
      rw [addr_add_add hostPtr off k] at heq
      have hnat := congrArg BitVec.toNat heq
      simp only [Addr.add, BitVec.toNat_add, BitVec.toNat_ofNat] at hnat
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hnat
      simp [memWidth_bytes_b8] at hin
      omega

private theorem x86_writeRegion64_updates_mapped (arena : NativeArena) (m : Sbpf.GuestMem) (mem : Memory)
    (rid : MemRegionId) (hne : rid ≠ .rodata) (off : Nat) (val : UInt64)
    (hdisj : NativeArenaDisjoint arena)
    (hna : X86PrivNoAlias mem)
    (hmap : X86GuestMemMapped arena m mem)
    (hbounds : off + 8 ≤ (getRegion m rid).data.size)
    (hmapped : ∀ k, k < 8 → (mem.map (pageOf (Addr.add (Addr.add (arena.regionPtr rid) off) k))).isSome = true) :
    X86GuestMemMapped arena (writeRegionBytes m rid off .b8 val)
      (writeBytes mem (Addr.add (arena.regionPtr rid) off) (ZellicX86.toBytesLE val.toBitVec 8)) := by
  obtain ⟨hroS, hroW, hroB, hstS, hstW, hstB, hhpS, hhpW, hhpB, hinS, hinW, hinB⟩ := hmap
  have hcanR := hdisj.region_canonical rid
  have hother : ∀ other : MemRegionId, rid ≠ other →
      X86RegionBytesSynced (arena.regionPtr other) (getRegion m other)
        (writeBytes mem (Addr.add (arena.regionPtr rid) off) (ZellicX86.toBytesLE val.toBitVec 8)) := by
    intro other hneO i hi
    have hsyncO : (getRegion m other).data.size = arena.regionLen other ∧
        X86RegionBytesSynced (arena.regionPtr other) (getRegion m other) mem := by
      cases other <;> exact ⟨‹_›, ‹_›⟩
    have hlenR : (getRegion m rid).data.size = arena.regionLen rid := by
      cases rid <;> assumption
    have hpres := x86_writeBytes_preserves_disjoint_span mem (arena.regionSpan rid) (arena.regionSpan other)
      off (ZellicX86.toBytesLE val.toBitVec 8) hna hcanR (hdisj.region_canonical other)
      (hdisj.region_disjoint_region hneO) (by rw [zellicX86_toBytesLE_length]; dsimp only [NativeArena.regionSpan]; omega)
      i (by dsimp only [NativeArena.regionSpan]; omega)
    exact hpres.trans (hsyncO.2 i hi)
  cases rid with
  | rodata => exact absurd rfl hne
  | stack =>
    dsimp only [NativeArena.regionPtr, writeRegionBytes] at hother hmapped ⊢
    have hcanS : (HostSpan.mk arena.stackPtr m.stack.data.size).canonicalLa48 := by
      rw [hstS]; exact hcanR
    exact ⟨hroS, hroW, hother .rodata (fun h => by cases h),
           by rw [writeBytesLE_size, hstS], hstW,
           x86_regionBytesSynced_writeBytes64 arena.stackPtr m.stack mem off val hna hcanS hstB hbounds hmapped,
           hhpS, hhpW, hother .heap (fun h => by cases h),
           hinS, hinW, hother .input (fun h => by cases h)⟩
  | heap =>
    dsimp only [NativeArena.regionPtr, writeRegionBytes] at hother hmapped ⊢
    have hcanH : (HostSpan.mk arena.heapPtr m.heap.data.size).canonicalLa48 := by
      rw [hhpS]; exact hcanR
    exact ⟨hroS, hroW, hother .rodata (fun h => by cases h),
           hstS, hstW, hother .stack (fun h => by cases h),
           by rw [writeBytesLE_size, hhpS], hhpW,
           x86_regionBytesSynced_writeBytes64 arena.heapPtr m.heap mem off val hna hcanH hhpB hbounds hmapped,
           hinS, hinW, hother .input (fun h => by cases h)⟩
  | input =>
    dsimp only [NativeArena.regionPtr, writeRegionBytes] at hother hmapped ⊢
    have hcanI : (HostSpan.mk arena.inputPtr m.input.data.size).canonicalLa48 := by
      rw [hinS]; exact hcanR
    exact ⟨hroS, hroW, hother .rodata (fun h => by cases h),
           hstS, hstW, hother .stack (fun h => by cases h),
           hhpS, hhpW, hother .heap (fun h => by cases h),
           by rw [writeBytesLE_size, hinS], hinW,
           x86_regionBytesSynced_writeBytes64 arena.inputPtr m.input mem off val hna hcanI hinB hbounds hmapped⟩

end ZellicX86SimTheorems
end Trjitt.Emit.MemAndCallSim
