import ZellicX86.Spec.Step
import Trjitt.Emit.MemAndCallSim.Arena
import Trjitt.Pass.WindowedRce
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
open Trjitt.Pass.Ir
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

/-- **1-Instruction x86-64 `WindowedRce` Fast Load Theorem (`emitFastWindowedLoad64_zellicX86_sound`):**
Composes `Trjitt.Pass.Ir.memRegion_window_subsumes` and `fastMemLoad_eq_slow` directly with a
SINGLE x86-64 `MOV dstReg, [winReg + disp]` (`X64Encoder.mov64rm`) under **100% unmodified
`ZellicX86.run`** across ALL `QuietOracle`s!
With zero runtime bounds checks, 1 single x86-64 load instruction loads the exact 64-bit value
returned by both `execFastMemLoad` and `vm.mem.load .b8 (vm.getReg lw.baseReg + sextInt64 off.toInt)`! -/
theorem emitFastWindowedLoad64_zellicX86_sound
    (prof : Profile) (arena : NativeArena) (vm : Sbpf.VmState) (lw : LiveWindow) (s : State)
    (dstReg winReg : X64Reg) (off : Int16)
    (hwin : WinValid vm lw)
    (hlo : lw.minOff ≤ off.toInt)
    (hhi : off.toInt + 8 ≤ lw.minOff + (lw.span : Int))
    (hdelta31 : (off.toInt - lw.minOff).toNat < 2 ^ 31)
    (hmap : X86GuestMemMapped arena vm.mem s.proc.mm.mem)
    (hperm : X86SpanPerm prof.feat s (arena.regionSpan lw.region) .read)
    (htf : s.cpu.rflags.tf = false)
    (hac : s.cpu.rflags.ac = false)
    (hwinReg : s.cpu.gpr.get winReg = Addr.add (arena.regionPtr lw.region) lw.hostOff)
    (hcode : BytesAt prof.feat s s.cpu.rip (mov64rm dstReg winReg (Int32.ofInt ((off.toInt - lw.minOff).toNat : Int)))) :
    let delta := (off.toInt - lw.minOff).toNat
    let disp := Int32.ofInt (delta : Int)
    ∃ v : UInt64,
      execFastMemLoad vm (some lw) .b8 lw.baseReg off = some v ∧
      vm.mem.load .b8 (vm.getReg lw.baseReg + sextInt64 off.toInt) = some v ∧
      ExecSteps prof 1 s (fun s' =>
        s'.proc = s.proc ∧
        s'.cpu.pkru = s.cpu.pkru ∧
        s'.cpu.rip = Addr.add s.cpu.rip (mov64rm dstReg winReg disp).length ∧
        s'.cpu.rflags.tf = false ∧
        s'.cpu.rflags.ac = false ∧
        s'.cpu.gpr = s.cpu.gpr.set dstReg v.toBitVec ∧
        X86GuestMemMapped arena vm.mem s'.proc.mm.mem) := by
  intro delta disp
  have hsub := Trjitt.Pass.Ir.memRegion_window_subsumes (getRegion vm.mem lw.region)
    lw.baseVal lw.minOff off.toInt lw.span .b8 lw.hostOff hwin.2.1 hwin.2.2.1 hwin.2.2.2.1 hlo
    (by simpa [memWidth_bytes_b8] using hhi)
  have hbounds := memRegion_offsetOf_bounds hsub
  have hv_fast : execFastMemLoad vm (some lw) .b8 lw.baseReg off =
      some (readRegionBytes (getRegion vm.mem lw.region) .b8 (lw.hostOff + delta)) := by
    simp [execFastMemLoad, memWidth_bytes_b8, hlo, hhi, delta]
  have hv_slow : vm.mem.load .b8 (vm.getReg lw.baseReg + sextInt64 off.toInt) =
      some (readRegionBytes (getRegion vm.mem lw.region) .b8 (lw.hostOff + delta)) := by
    rw [← fastMemLoad_eq_slow vm (some lw) (fun _ h => by injection h with h; subst h; exact hwin) .b8 lw.baseReg off]
    exact hv_fast
  refine ⟨readRegionBytes (getRegion vm.mem lw.region) .b8 (lw.hostOff + delta), hv_fast, hv_slow, ?_⟩
  refine ExecSteps.one_of_bytesAt htf hcode (fun f => decode_mov64rm prof.feat f dstReg winReg disp) ?_
  have hsext : BitVec.ofNat 64 (Decode.sext 32 64 disp.toUInt32.toNat) = BitVec.ofNat 64 delta :=
    x86_int32_ofNat_sext_eq delta hdelta31
  have hea : s.cpu.gpr.get winReg + 0#64 * 1#64 + BitVec.ofNat 64 (Decode.sext 32 64 disp.toUInt32.toNat) =
      Addr.add (arena.regionPtr lw.region) (lw.hostOff + delta) := by
    rw [hwinReg, hsext]
    simp only [BitVec.zero_mul, BitVec.add_zero]
    exact addr_add_add (arena.regionPtr lw.region) lw.hostOff delta
  have hlenR := (hmap.region_synced lw.region).1
  let sMid := s.modCpu fun c => { c with rip := Addr.add c.rip (mov64rm dstReg winReg disp).length,
                                         rflags := { c.rflags with rf := false } }
  have hchk : ∀ stack,
      checkAccess prof.feat sMid
        ⟨Addr.add (arena.regionPtr lw.region) (lw.hostOff + delta), stack⟩ .read 8 = Pure.pure none := by
    intro stack
    exact x86_checkAccess_of_spanPerm prof.feat sMid (arena.regionSpan lw.region) .read stack (lw.hostOff + delta) 8
      (by simpa [sMid, State.modCpu] using hac)
      (hperm.of_modCpu_same_pkru rfl)
      (by dsimp only [NativeArena.regionSpan]; simp [memWidth_bytes_b8] at hbounds; omega)
  have hread_eq :
      ZellicX86.ofBytesLE 64 (readBytes s.proc.mm.mem (Addr.add (arena.regionPtr lw.region) (lw.hostOff + delta)) 8) =
        (readRegionBytes (getRegion vm.mem lw.region) .b8 (lw.hostOff + delta)).toBitVec := by
    have h8 := zellicX86_ofBytesLE_eq_readRegionBytes (getRegion vm.mem lw.region) .b8 (lw.hostOff + delta)
      (readBytes s.proc.mm.mem (Addr.add (arena.regionPtr lw.region) (lw.hostOff + delta)) 8)
      (by simp [readBytes, byteAddrs, memWidth_bytes_b8])
      (fun k hk => by
        simp only [readBytes, byteAddrs, List.getElem_map, List.getElem_range]
        rw [addr_add_add (arena.regionPtr lw.region) (lw.hostOff + delta) k]
        exact (hmap.region_synced lw.region).2 (lw.hostOff + delta + k) (by simp [memWidth_bytes_b8] at hbounds hk; omega))
    have hsw : ∀ x : BitVec 64, x.setWidth 64 = x := fun x => by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_setWidth, Nat.mod_eq_of_lt x.isLt]
    simpa [memWidth_bytes_b8, hsw] using h8
  have hsw64 : ∀ x : BitVec 64, x.setWidth 64 = x := fun x => by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_setWidth, Nat.mod_eq_of_lt x.isLt]
  have hrun :
      (ZellicX86.exec prof
        ⟨.mov, 64,
         [.reg ⟨64, dstReg.val, false⟩,
          .mem ⟨none, some winReg.val, none, 1, Decode.sext 32 64 disp.toUInt32.toNat, false, false, 64⟩],
         (mov64rm dstReg winReg disp).length, none, false, none, false, 0⟩).run prof.feat prof.linux.splitLock sMid =
      .pure (.ok .next (sMid.modCpu fun c =>
        { c with gpr := c.gpr.set dstReg (readRegionBytes (getRegion vm.mem lw.region) .b8 (lw.hostOff + delta)).toBitVec })) := by
    dsimp only [ZellicX86.exec, Sem.mov, readOp, writeOp, memRef, effOffset,
                Prog.readReg, Prog.read, Prog.writeReg, ZellicX86.done,
                Prog.bind, Bind.bind, Pure.pure, Monad.toBind, Prog.run]
    have hm_gpr : sMid.cpu.gpr.get winReg = s.cpu.gpr.get winReg := rfl
    have hm_mem : sMid.proc.mm.mem = s.proc.mm.mem := rfl
    simp only [Bool.false_eq_true, ↓reduceIte, Prog.bind, Prog.run,
               regOf_val, BitVec.ofNat_eq_ofNat, Nat.reduceDiv, eq_self, true_or,
               hm_gpr, hm_mem, hea, hchk, Bind.bind, Pure.pure, Monad.toBind, Req.bind,
               hread_eq, hsw64, State.modCpu]
  change ReqAll _ ((ZellicX86.exec prof _).run prof.feat prof.linux.splitLock sMid)
  rw [hrun]
  exact ReqAll.pure ⟨_, rfl, rfl, rfl, rfl, htf, hac, rfl, hmap⟩

/-- **1-Instruction x86-64 `WindowedRce` Fast Store Theorem (`emitFastWindowedStore64_zellicX86_sound`):**
Composes `Trjitt.Pass.Ir.memRegion_window_subsumes` and `fastMemStore_eq_slow` directly with a
SINGLE x86-64 `MOV [winReg + disp], srcReg` (`X64Encoder.mov64mr`) under **100% unmodified
`ZellicX86.run`** across ALL `QuietOracle`s!
Updates the exact 8 little-endian bytes of the target writable guest region while preserving
`X86PrivNoAlias`, `BytesAt` executable code bytes on `arena.codeSpan`, `X86SpanPerm`, all 16 GPRs,
and every untouched guest region! -/
theorem emitFastWindowedStore64_zellicX86_sound
    (prof : Profile) (arena : NativeArena) (vm : Sbpf.VmState) (lw : LiveWindow) (s : State)
    (winReg srcReg : X64Reg) (off : Int16) (val : UInt64) (codeBs : List Byte)
    (hdisj : NativeArenaDisjoint arena)
    (hna : X86PrivNoAlias s.proc.mm.mem)
    (hwin : WinValid vm lw)
    (hlwWr : lw.writable = true)
    (hwr : lw.region ≠ .rodata)
    (hlo : lw.minOff ≤ off.toInt)
    (hhi : off.toInt + 8 ≤ lw.minOff + (lw.span : Int))
    (hdelta31 : (off.toInt - lw.minOff).toNat < 2 ^ 31)
    (hmap : X86GuestMemMapped arena vm.mem s.proc.mm.mem)
    (hperm : X86SpanPerm prof.feat s (arena.regionSpan lw.region) .write)
    (hcodeLen : codeBs.length ≤ arena.codeBytes)
    (hcodeAll : BytesAt prof.feat s arena.codeBase codeBs)
    (htf : s.cpu.rflags.tf = false)
    (hac : s.cpu.rflags.ac = false)
    (hwinReg : s.cpu.gpr.get winReg = Addr.add (arena.regionPtr lw.region) lw.hostOff)
    (hsrcReg : s.cpu.gpr.get srcReg = val.toBitVec)
    (hcode : BytesAt prof.feat s s.cpu.rip (mov64mr winReg (Int32.ofInt ((off.toInt - lw.minOff).toNat : Int)) srcReg)) :
    let delta := (off.toInt - lw.minOff).toNat
    let disp := Int32.ofInt (delta : Int)
    ∃ m' : Sbpf.GuestMem,
      execFastMemStore vm (some lw) .b8 lw.baseReg off val = some m' ∧
      vm.mem.store .b8 (vm.getReg lw.baseReg + sextInt64 off.toInt) val = some m' ∧
      ExecSteps prof 1 s (fun s' =>
        X86PrivNoAlias s'.proc.mm.mem ∧
        s'.cpu.pkru = s.cpu.pkru ∧
        s'.cpu.rip = Addr.add s.cpu.rip (mov64mr winReg disp srcReg).length ∧
        s'.cpu.rflags.tf = false ∧
        s'.cpu.rflags.ac = false ∧
        s'.cpu.gpr = s.cpu.gpr ∧
        X86GuestMemMapped arena m' s'.proc.mm.mem ∧
        X86SpanPerm prof.feat s' (arena.regionSpan lw.region) .write ∧
        BytesAt prof.feat s' arena.codeBase codeBs) := by
  intro delta disp
  have hsub := Trjitt.Pass.Ir.memRegion_window_subsumes (getRegion vm.mem lw.region)
    lw.baseVal lw.minOff off.toInt lw.span .b8 lw.hostOff hwin.2.1 hwin.2.2.1 hwin.2.2.2.1 hlo
    (by simpa [memWidth_bytes_b8] using hhi)
  have hbounds := memRegion_offsetOf_bounds hsub
  let m' := writeRegionBytes vm.mem lw.region (lw.hostOff + delta) .b8 val
  have hm_fast : execFastMemStore vm (some lw) .b8 lw.baseReg off val = some m' := by
    simp [execFastMemStore, memWidth_bytes_b8, hlo, hhi, hlwWr, delta, m']
  have hm_slow : vm.mem.store .b8 (vm.getReg lw.baseReg + sextInt64 off.toInt) val = some m' := by
    rw [← fastMemStore_eq_slow vm (some lw) (fun _ h => by injection h with h; subst h; exact hwin) .b8 lw.baseReg off val]
    exact hm_fast
  refine ⟨m', hm_fast, hm_slow, ?_⟩
  refine ExecSteps.one_of_bytesAt htf hcode (fun f => decode_mov64mr prof.feat f winReg disp srcReg) ?_
  have hsext : BitVec.ofNat 64 (Decode.sext 32 64 disp.toUInt32.toNat) = BitVec.ofNat 64 delta :=
    x86_int32_ofNat_sext_eq delta hdelta31
  have hea : s.cpu.gpr.get winReg + 0#64 * 1#64 + BitVec.ofNat 64 (Decode.sext 32 64 disp.toUInt32.toNat) =
      Addr.add (arena.regionPtr lw.region) (lw.hostOff + delta) := by
    rw [hwinReg, hsext]
    simp only [BitVec.zero_mul, BitVec.add_zero]
    exact addr_add_add (arena.regionPtr lw.region) lw.hostOff delta
  have hlenR := (hmap.region_synced lw.region).1
  have hbounds8 : lw.hostOff + delta + 8 ≤ (getRegion vm.mem lw.region).data.size := by
    simpa [memWidth_bytes_b8] using hbounds
  let sMid := s.modCpu fun c => { c with rip := Addr.add c.rip (mov64mr winReg disp srcReg).length,
                                         rflags := { c.rflags with rf := false } }
  have hchk : ∀ stack,
      checkAccess prof.feat sMid
        ⟨Addr.add (arena.regionPtr lw.region) (lw.hostOff + delta), stack⟩ .write 8 = Pure.pure none := by
    intro stack
    exact x86_checkAccess_of_spanPerm prof.feat sMid (arena.regionSpan lw.region) .write stack (lw.hostOff + delta) 8
      (by simpa [sMid, State.modCpu] using hac)
      (hperm.of_modCpu_same_pkru rfl)
      (by dsimp only [NativeArena.regionSpan]; omega)
  have hmapped8 : ∀ k, k < 8 →
      (s.proc.mm.mem.map (pageOf (Addr.add (Addr.add (arena.regionPtr lw.region) (lw.hostOff + delta)) k))).isSome = true := by
    intro k hk
    rw [addr_add_add (arena.regionPtr lw.region) (lw.hostOff + delta) k]
    exact x86_mapped_of_check_none (hperm (lw.hostOff + delta + k) (by dsimp only [NativeArena.regionSpan]; omega)).2
  have hna' := x86_writeBytes_preserves_noAlias s.proc.mm.mem (Addr.add (arena.regionPtr lw.region) (lw.hostOff + delta))
    (ZellicX86.toBytesLE val.toBitVec 8) hna
  have hmap' := x86_writeRegion64_updates_mapped arena vm.mem s.proc.mm.mem lw.region hwr (lw.hostOff + delta) val
    hdisj hna hmap hbounds8 hmapped8
  have hperm' := (hperm.of_modCpu_same_pkru (f := fun c => { c with rip := Addr.add c.rip (mov64mr winReg disp srcReg).length, rflags := { c.rflags with rf := false } }) rfl).of_writeBytes
    (Addr.add (arena.regionPtr lw.region) (lw.hostOff + delta)) (ZellicX86.toBytesLE val.toBitVec 8) hna
  have hcode' := x86_writeBytes_preserves_bytesAt_disjoint_span prof.feat sMid
    (arena.regionSpan lw.region) arena.codeSpan (lw.hostOff + delta)
    (ZellicX86.toBytesLE val.toBitVec 8) codeBs hna
    (hdisj.region_canonical lw.region) hdisj.code_canonical (hdisj.region_disjoint_code lw.region)
    (by rw [zellicX86_toBytesLE_length]; dsimp only [NativeArena.regionSpan]; omega)
    (by dsimp only [NativeArena.codeSpan]; exact hcodeLen)
    (hcodeAll.modCpu_same_pkru (f := fun c => { c with rip := Addr.add c.rip (mov64mr winReg disp srcReg).length, rflags := { c.rflags with rf := false } }) rfl)
  have hsw64 : ∀ x : BitVec 64, x.setWidth 64 = x := fun x => by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_setWidth, Nat.mod_eq_of_lt x.isLt]
  have hrun :
      (ZellicX86.exec prof
        ⟨.mov, 64,
         [.mem ⟨none, some winReg.val, none, 1, Decode.sext 32 64 disp.toUInt32.toNat, false, false, 64⟩,
          .reg ⟨64, srcReg.val, false⟩],
         (mov64mr winReg disp srcReg).length, none, false, none, false, 0⟩).run prof.feat prof.linux.splitLock sMid =
      .pure (.ok .next (sMid.withMem (writeBytes s.proc.mm.mem
        (Addr.add (arena.regionPtr lw.region) (lw.hostOff + delta)) (ZellicX86.toBytesLE val.toBitVec 8)))) := by
    dsimp only [ZellicX86.exec, Sem.mov, readOp, writeOp, memRef, effOffset,
                Prog.readReg, Prog.write, ZellicX86.done,
                Prog.bind, Bind.bind, Pure.pure, Monad.toBind, Prog.run]
    have hm_gpr : ∀ r, sMid.cpu.gpr.get r = s.cpu.gpr.get r := fun _ => rfl
    have hm_mem : sMid.proc.mm.mem = s.proc.mm.mem := rfl
    simp only [Bool.false_eq_true, ↓reduceIte, Prog.bind, Prog.run,
               regOf_val, hsw64, BitVec.ofNat_eq_ofNat, Nat.reduceDiv,
               hm_gpr, hm_mem, hea, hsrcReg, hchk, Bind.bind, Pure.pure, Monad.toBind, Req.bind,
               State.modCpu, State.withMem]
  change ReqAll _ ((ZellicX86.exec prof _).run prof.feat prof.linux.splitLock sMid)
  rw [hrun]
  exact ReqAll.pure ⟨_, rfl, hna', rfl, rfl, htf, hac, rfl, hmap', hperm', hcode'⟩

/-- **2-Step x86-64 `CALL rel32` + `RET` Roundtrip Theorem (`x86_callRel32_ret_roundtrip_sound`):**
Universally (`∀ prof arena vm s rel32 spOff ...`) proves over **100% unmodified `ZellicX86.run`**
across ALL `QuietOracle`s that:
1. `CALL rel32` (`E8 cd`) pushes `rip + 5` (8 LE bytes) onto `[rsp - 8]` in `arena.hostSpSpan`,
   decrements `rsp := rsp - 8`, jumps to `calleeRip = (rip + 5) + sext32 rel32`, and preserves
   `X86PrivNoAlias`, `BytesAt` on `arena.codeSpan`, `X86GuestMemMapped`, and all other 15 GPRs;
2. `RET` (`C3`) at `calleeRip` pops `rip + 5` from `[rsp]`, restores `rsp` and ALL 16 GPRs to
   their exact pre-call values, returns to `rip + 5`, and preserves `X86PrivNoAlias`, `BytesAt`,
   and `X86GuestMemMapped`! -/
theorem x86_callRel32_ret_roundtrip_sound
    (prof : Profile) (arena : NativeArena) (vm : Sbpf.VmState) (s : State)
    (rel32 : Int32) (spOff : Nat) (codeBs : List Byte)
    (hdisj : NativeArenaDisjoint arena)
    (hna : X86PrivNoAlias s.proc.mm.mem)
    (hmap : X86GuestMemMapped arena vm.mem s.proc.mm.mem)
    (hshstk : s.thread.shstk = none)
    (htf : s.cpu.rflags.tf = false)
    (hac : s.cpu.rflags.ac = false)
    (hsp_ge : 8 ≤ spOff)
    (hsp_le : spOff ≤ arena.spSize)
    (hsp_reg : s.cpu.gpr.get ⟨4, by decide⟩ = Addr.add arena.spBase spOff)
    (hsp_wr : X86SpanPerm prof.feat s arena.hostSpSpan .write)
    (hsp_rd : X86SpanPerm prof.feat s arena.hostSpSpan .read)
    (hcodeLen : codeBs.length ≤ arena.codeBytes)
    (hcodeAll : BytesAt prof.feat s arena.codeBase codeBs)
    (hcall_bytes : BytesAt prof.feat s s.cpu.rip (callRel32 rel32))
    (hret_can : Addr.canonical prof.feat.la57 (Addr.add s.cpu.rip 5) = true)
    (hcallee_can : Addr.canonical prof.feat.la57 (Addr.add s.cpu.rip 5 + rel32.toBitVec.signExtend 64) = true)
    (hret_in_code : ∃ (calleeCodeOff : Nat) (hLt : calleeCodeOff + 1 ≤ codeBs.length),
      Addr.add arena.codeBase calleeCodeOff = Addr.add s.cpu.rip 5 + rel32.toBitVec.signExtend 64 ∧
      codeBs[calleeCodeOff]'(by omega) = (0xC3#8 : Byte)) :
    let retRip := Addr.add s.cpu.rip 5
    ExecSteps prof 2 s (fun s' =>
      X86PrivNoAlias s'.proc.mm.mem ∧
      s'.cpu.pkru = s.cpu.pkru ∧
      s'.cpu.rip = retRip ∧
      s'.cpu.rflags.tf = false ∧
      s'.cpu.rflags.ac = false ∧
      s'.cpu.gpr = s.cpu.gpr ∧
      X86GuestMemMapped arena vm.mem s'.proc.mm.mem ∧
      BytesAt prof.feat s' arena.codeBase codeBs) := by
  intro retRip
  let calleeRip := retRip + rel32.toBitVec.signExtend 64
  have hcanSp : arena.spBase.toNat + arena.spSize < la48UserLimit := hdisj.hostSp_canonical
  unfold la48UserLimit at hcanSp
  have hsp_sub8 : Addr.add arena.spBase spOff - 8 = Addr.add arena.spBase (spOff - 8) := by
    apply BitVec.eq_of_toNat_eq
    have h8n : (8 : BitVec 64).toNat = 8 := rfl
    have h8le : (8 : BitVec 64) ≤ Addr.add arena.spBase spOff := BitVec.le_def.mpr (by
      simp only [Addr.add, BitVec.toNat_add, BitVec.toNat_ofNat, h8n]
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega)
    rw [BitVec.toNat_sub_of_le h8le]
    simp only [Addr.add, BitVec.toNat_add, BitVec.toNat_ofNat, h8n]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  have hsp_add8 : Addr.add arena.spBase (spOff - 8) + 8 = Addr.add arena.spBase spOff := by
    change Addr.add (Addr.add arena.spBase (spOff - 8)) 8 = Addr.add arena.spBase spOff
    rw [addr_add_add arena.spBase (spOff - 8) 8]
    congr 1; omega
  have hsext : BitVec.ofNat 64 (Decode.sext 32 64 rel32.toUInt32.toNat) = rel32.toBitVec.signExtend 64 := by
    simpa using decode_sext32_64_toNat rel32.toUInt32
  -- Step 1: CALL rel32
  have hstep1 : ExecSteps prof 1 s (fun s1 =>
      s1.proc.mm.mem = writeBytes s.proc.mm.mem (Addr.add arena.spBase (spOff - 8)) (ZellicX86.toBytesLE retRip 8) ∧
      s1.thread = s.thread ∧
      s1.cpu.pkru = s.cpu.pkru ∧
      s1.cpu.rip = calleeRip ∧
      s1.cpu.rflags.tf = false ∧
      s1.cpu.rflags.ac = false ∧
      s1.cpu.gpr = s.cpu.gpr.set ⟨4, by decide⟩ (Addr.add arena.spBase (spOff - 8))) := by
    refine ExecSteps.one_of_bytesAt htf hcall_bytes (fun f => decode_callRel32 prof.feat f rel32) ?_
    let sMid := s.modCpu fun c => { c with rip := retRip, rflags := { c.rflags with rf := false } }
    have hchkW :
        checkAccess prof.feat sMid ⟨Addr.add arena.spBase (spOff - 8), true⟩ .write 8 = Pure.pure none :=
      x86_checkAccess_of_spanPerm prof.feat sMid arena.hostSpSpan .write true (spOff - 8) 8
        (by simpa [sMid, State.modCpu] using hac) (hsp_wr.of_modCpu_same_pkru rfl)
        (by dsimp only [NativeArena.hostSpSpan]; omega)
    have hrun1 :
        (ZellicX86.exec prof
          ⟨.call, 64, [.rel (Decode.sext 32 64 rel32.toUInt32.toNat)], 5, none, false, none, false, 0⟩).run
          prof.feat prof.linux.splitLock sMid =
        .pure (.ok .next
          ((sMid.withMem (writeBytes s.proc.mm.mem (Addr.add arena.spBase (spOff - 8)) (ZellicX86.toBytesLE retRip 8))).modCpu
            fun c => { c with gpr := c.gpr.set ⟨4, by decide⟩ (Addr.add arena.spBase (spOff - 8)), rip := calleeRip })) := by
      dsimp only [ZellicX86.exec, Sem.call, ZellicX86.push64,
                  Prog.readThread, Prog.readRip, Prog.readReg, Prog.write, Prog.writeReg, Prog.writeRip, ZellicX86.done,
                  Prog.bind, Bind.bind, Pure.pure, Monad.toBind, Prog.run]
      have hmid_thr : sMid.thread.shstk = none := hshstk
      have hmid_rip : sMid.cpu.rip = retRip := rfl
      have hmid_sp  : sMid.cpu.gpr.get 4 = Addr.add arena.spBase spOff := hsp_reg
      have hmid_mem : sMid.proc.mm.mem = s.proc.mm.mem := rfl
      have hcallee_can' : Addr.canonical prof.feat.la57 (retRip + rel32.toBitVec.signExtend 64) = true := hcallee_can
      simp only [hmid_thr, ↓reduceIte, Prog.run, hmid_rip, hsext, hcallee_can', Bool.not_true, Bool.false_eq_true,
                 hmid_sp, hmid_mem, hsp_sub8, Nat.reduceDiv, hchkW,
                 Bind.bind, Pure.pure, Monad.toBind, Req.bind, State.modCpu, State.withMem]
      rfl
    change ReqAll _ ((ZellicX86.exec prof _).run prof.feat prof.linux.splitLock sMid)
    rw [hrun1]
    exact ReqAll.pure ⟨_, rfl, rfl, rfl, rfl, rfl, htf, hac, rfl⟩
  -- Step 2: RET at calleeRip
  have h12 : 1 + 1 = 2 := rfl
  rw [← h12]
  refine hstep1.trans ?_
  intro s1 ⟨h1_mem, h1_thr, h1_pkru, h1_rip, h1_tf, h1_ac, h1_gpr⟩
  have h1_na : X86PrivNoAlias s1.proc.mm.mem := by
    rw [h1_mem]; exact x86_writeBytes_preserves_noAlias s.proc.mm.mem _ _ hna
  have h1_codeAll : BytesAt prof.feat s1 arena.codeBase codeBs := by
    have hbase := x86_writeBytes_preserves_bytesAt_disjoint_span prof.feat s arena.hostSpSpan arena.codeSpan
      (spOff - 8) (ZellicX86.toBytesLE retRip 8) codeBs hna hdisj.hostSp_canonical hdisj.code_canonical
      hdisj.hostSp_disjoint_code (by rw [zellicX86_toBytesLE_length]; dsimp only [NativeArena.hostSpSpan]; omega)
      (by dsimp only [NativeArena.codeSpan]; exact hcodeLen) hcodeAll
    exact hbase.of_same_mem_pkru h1_mem h1_pkru
  have h1_retBytes : BytesAt prof.feat s1 s1.cpu.rip ret := by
    obtain ⟨cOff, hcLt, hcAddr, hcByte⟩ := hret_in_code
    intro i hi
    have hi0 : i = 0 := by simp [ret] at hi; omega
    subst hi0
    rw [h1_rip, addr_add_zero]
    dsimp only [calleeRip, retRip]
    rw [← hcAddr]
    have h := h1_codeAll cOff (by omega)
    simpa [ret, hcByte] using h
  have h1_spRd : X86SpanPerm prof.feat s1 arena.hostSpSpan .read := by
    have hbase := hsp_rd.of_writeBytes (Addr.add arena.spBase (spOff - 8)) (ZellicX86.toBytesLE retRip 8) hna
    intro i hi
    obtain ⟨hcan, hchk⟩ := hbase i hi
    exact ⟨hcan, by rw [h1_mem, h1_pkru]; exact hchk⟩
  have h1_map : X86GuestMemMapped arena vm.mem s1.proc.mm.mem := by
    obtain ⟨hroS, hroW, hroB, hstS, hstW, hstB, hhpS, hhpW, hhpB, hinS, hinW, hinB⟩ := hmap
    have hpresR : ∀ rid : MemRegionId,
        X86RegionBytesSynced (arena.regionPtr rid) (getRegion vm.mem rid) s1.proc.mm.mem := by
      intro rid i hi
      have hsyncR : (getRegion vm.mem rid).data.size = arena.regionLen rid ∧
          X86RegionBytesSynced (arena.regionPtr rid) (getRegion vm.mem rid) s.proc.mm.mem := by
        cases rid <;> exact ⟨‹_›, ‹_›⟩
      rw [h1_mem]
      exact (x86_writeBytes_preserves_disjoint_span s.proc.mm.mem arena.hostSpSpan (arena.regionSpan rid)
        (spOff - 8) (ZellicX86.toBytesLE retRip 8) hna hdisj.hostSp_canonical (hdisj.region_canonical rid)
        (hdisj.hostSp_disjoint_region rid) (by rw [zellicX86_toBytesLE_length]; dsimp only [NativeArena.hostSpSpan]; omega)
        i (by dsimp only [NativeArena.regionSpan]; omega)).trans (hsyncR.2 i hi)
    exact ⟨hroS, hroW, hpresR .rodata, hstS, hstW, hpresR .stack,
           hhpS, hhpW, hpresR .heap, hinS, hinW, hpresR .input⟩
  have h1_readRet :
      ZellicX86.ofBytesLE 64 (readBytes s1.proc.mm.mem (Addr.add arena.spBase (spOff - 8)) 8) = retRip := by
    have hbytes_eq : readBytes s1.proc.mm.mem (Addr.add arena.spBase (spOff - 8)) 8 = ZellicX86.toBytesLE retRip 8 := by
      apply List.ext_getElem
      · simp [readBytes, byteAddrs, ZellicX86.toBytesLE]
      · intro k h1 h2
        simp only [readBytes, byteAddrs, List.getElem_map, List.getElem_range]
        rw [h1_mem]
        have hnw : (Addr.add arena.spBase (spOff - 8)).toNat + (ZellicX86.toBytesLE retRip 8).length ≤ 2 ^ 64 := by
          rw [zellicX86_toBytesLE_length]
          simp only [Addr.add, BitVec.toNat_add, BitVec.toNat_ofNat]
          rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
        have hmp : (s.proc.mm.mem.map (pageOf (Addr.add (Addr.add arena.spBase (spOff - 8)) k))).isSome = true := by
          rw [addr_add_add arena.spBase (spOff - 8) k]
          exact x86_mapped_of_check_none (hsp_wr (spOff - 8 + k) (by simp [ZellicX86.toBytesLE] at h2; dsimp only [NativeArena.hostSpSpan]; omega)).2
        exact x86_readByte_writeBytes_hit s.proc.mm.mem (Addr.add arena.spBase (spOff - 8))
          (ZellicX86.toBytesLE retRip 8) k h2 hna hnw hmp
    rw [hbytes_eq]
    exact zellicX86_ofBytesLE_toBytesLE_64 retRip
  have h1_spVal : s1.cpu.gpr.get ⟨4, by decide⟩ = Addr.add arena.spBase (spOff - 8) := by
    rw [h1_gpr, gprs_get_set_self]
  have h1_gpr_restore : s1.cpu.gpr.set ⟨4, by decide⟩ (Addr.add arena.spBase spOff) = s.cpu.gpr := by
    rw [h1_gpr, gprs_set_set_self]
    apply gprs_ext
    intro r
    by_cases hr : r = ⟨4, by decide⟩
    · subst hr; rw [gprs_get_set_self, hsp_reg]
    · rw [gprs_get_set_ne _ (Ne.symm hr)]
  refine ExecSteps.one_of_bytesAt h1_tf h1_retBytes (fun f => decode_ret prof.feat f) ?_
  let s1Mid := s1.modCpu fun c => { c with rip := Addr.add c.rip 1, rflags := { c.rflags with rf := false } }
  have hchkR :
      checkAccess prof.feat s1Mid ⟨Addr.add arena.spBase (spOff - 8), true⟩ .read 8 = Pure.pure none :=
    x86_checkAccess_of_spanPerm prof.feat s1Mid arena.hostSpSpan .read true (spOff - 8) 8
      (by simpa [s1Mid, State.modCpu] using h1_ac) (h1_spRd.of_modCpu_same_pkru rfl)
      (by dsimp only [NativeArena.hostSpSpan]; omega)
  have hrun2 :
      (ZellicX86.exec prof ⟨.ret, 64, [], 1, none, false, none, false, 0⟩).run prof.feat prof.linux.splitLock s1Mid =
      .pure (.ok .next (s1Mid.modCpu fun c =>
        { c with gpr := c.gpr.set ⟨4, by decide⟩ (Addr.add arena.spBase spOff), rip := retRip })) := by
    dsimp only [ZellicX86.exec, Sem.ret,
                Prog.readThread, Prog.readReg, Prog.read, Prog.writeReg, Prog.writeRip, ZellicX86.done,
                Prog.bind, Bind.bind, Pure.pure, Monad.toBind, Prog.run]
    have hmid_thr : s1Mid.thread.shstk = none := by rw [show s1Mid.thread = s1.thread from rfl, h1_thr]; exact hshstk
    have hmid_sp  : s1Mid.cpu.gpr.get 4 = Addr.add arena.spBase (spOff - 8) := h1_spVal
    have hmid_mem : s1Mid.proc.mm.mem = s1.proc.mm.mem := rfl
    have hret_can' : Addr.canonical prof.feat.la57 retRip = true := hret_can
    simp only [hmid_thr, ↓reduceIte, Prog.run, hmid_sp, hmid_mem, Nat.reduceDiv, hchkR,
               Bind.bind, Pure.pure, Monad.toBind, Req.bind, h1_readRet, hret_can',
               Bool.not_true, Bool.false_eq_true, hsp_add8, State.modCpu]
    rfl
  change ReqAll _ ((ZellicX86.exec prof _).run prof.feat prof.linux.splitLock s1Mid)
  rw [hrun2]
  exact ReqAll.pure ⟨_, rfl, h1_na, h1_pkru, rfl, h1_tf, h1_ac, h1_gpr_restore, h1_map, h1_codeAll⟩

/-! ### Concrete `ZellicX86` Non-Vacuity Witness -/

private def witnessX86Features : Features := default

private def witnessX86Profile : Profile :=
  { vendor := .intel
    feat := witnessX86Features
    aux := ⟨0, 0, 0⟩
    cpus := 1
    cpuid := fun _ _ _ => ⟨0, 0, 0, 0⟩
    xcr0 := none
    mxcsrMask := 0
    tscAux := fun _ => 0
    fdpExcptnOnly := false
    fcsDeprecated := false
    amdErrPtrs := false
    linux := { vdsoData := fun _ => false, vdsoText := [], compatBrk := false } }

private def witnessCodeBytes : List Byte :=
  mov64rm ⟨0, by decide⟩ ⟨12, by decide⟩ 0 ++
  mov64mr ⟨12, by decide⟩ 0 ⟨0, by decide⟩ ++
  callRel32 0 ++
  ret

private def witnessCodeFrame : Frame :=
  fun o => witnessCodeBytes.getD o.toNat 0

private def witnessX86Mem : Memory :=
  { map := fun p =>
      some { prot := ⟨true, true, true⟩, backing := p.toNat, pkey := 0,
             special := false, origin := none, area := p.toNat,
             maxProt := ⟨true, true, true⟩, growsDown := false }
    backings := fun i =>
      if i = 0x100 then .priv witnessCodeFrame else .priv zeroFrame
    files := { page := fun _ => zeroFrame, size := fun _ => 0, denyWrite := fun _ => false, regular := fun _ => false }
    growsDown := []
    fresh := 0
    cover := [(0, 2 ^ 52)]
    covers := fun p _ => by
      simp only [inRuns, List.any_cons, List.any_nil, Bool.or_false, decide_eq_true_eq]
      exact ⟨Nat.zero_le _, by simpa using p.isLt⟩ }

private def witnessX86State : State :=
  { proc :=
      { mm := { mem := witnessX86Mem, brkMin := 0, brk := 0, startBrk := 0, startData := 0, endData := 0 }
        files := fun _ => none
        opens := { pos := fun _ => ⟨0, false, 0⟩, next := 0 }
        sighand := fun _ => { disp := .default, flags := 0, restorer := 0, mask := 0 }
        signal := { pending := [], rlimits := fun _ => ⟨0, 0⟩, unkillable := false }
        fdMax := 64 }
    cpu :=
      { gpr := { rax := 0, rcx := 0, rdx := 0, rbx := 0,
                 rsp := Addr.add witnessArena.spBase witnessArena.spSize,
                 rbp := 0, rsi := 0, rdi := 0,
                 r8 := 0, r9 := 0, r10 := 0, r11 := 0,
                 r12 := witnessArena.stackPtr, r13 := 0, r14 := 0, r15 := 0 }
        rip := witnessArena.codeBase
        rflags := { cf := false, pf := false, af := false, zf := false, sf := false,
                    tf := false, if_ := true, df := false, of := false, iopl := 0,
                    nt := false, rf := false, vm := false, ac := false, vif := false,
                    vip := false, id := false }
        seg := ⟨0, 0, 0, 0, 0, 0, 0, 0⟩
        x87 := ⟨fun _ => 0, 0, 0, 0, 0, 0, 0⟩
        vec := ⟨fun _ => 0, fun _ => 0, 0⟩
        pkru := 0 }
    thread :=
      { tid := 1, sigmask := 0, pending := [], altStack := AltStack.disabled,
        rseq := none, clearChildTid := 0, robustList := 0,
        cpuidFaults := false, tscFaults := false, shstk := none, uid := 0 } }

/-- **Concrete `ZellicX86` Non-Vacuity Witness (`memAndCallSim_zellicX86_nonVacuous_witness`):**
Proves that ALL hypotheses of `emitFastWindowedLoad64_zellicX86_sound`,
`emitFastWindowedStore64_zellicX86_sound`, and `x86_callRel32_ret_roundtrip_sound` are jointly
satisfiable over unmodified `ZellicX86.State` and `witnessArena`! -/
theorem memAndCallSim_zellicX86_nonVacuous_witness :
    ∃ (prof : Profile) (arena : NativeArena) (vm : Sbpf.VmState) (lw : LiveWindow) (s : State) (codeBs : List Byte),
      NativeArenaDisjoint arena ∧
      WinValid vm lw ∧
      X86PrivNoAlias s.proc.mm.mem ∧
      X86GuestMemMapped arena vm.mem s.proc.mm.mem ∧
      X86SpanPerm prof.feat s (arena.regionSpan lw.region) .read ∧
      X86SpanPerm prof.feat s (arena.regionSpan lw.region) .write ∧
      X86SpanPerm prof.feat s arena.hostSpSpan .write ∧
      X86SpanPerm prof.feat s arena.hostSpSpan .read ∧
      s.thread.shstk = none ∧
      s.cpu.rflags.tf = false ∧
      s.cpu.rflags.ac = false ∧
      codeBs.length ≤ arena.codeBytes ∧
      BytesAt prof.feat s arena.codeBase codeBs := by
  have hna : X86PrivNoAlias witnessX86Mem := by
    refine ⟨fun p m hm => ?_, fun p1 p2 m1 m2 h1 h2 heq => ?_⟩
    · simp only [witnessX86Mem, Option.some.injEq] at hm
      subst hm
      dsimp only [witnessX86Mem]
      split
      · exact ⟨witnessCodeFrame, rfl⟩
      · exact ⟨zeroFrame, rfl⟩
    · simp only [witnessX86Mem, Option.some.injEq] at h1 h2
      subst h1; subst h2
      exact BitVec.eq_of_toNat_eq heq
  have hchk_none : ∀ acc a, witnessX86Mem.check witnessX86Features 0 acc a = none := by
    intro acc a
    unfold Memory.check Memory.check.rest Mapping.allows
    dsimp only [witnessX86Mem, witnessX86Features]
    by_cases h100 : (pageOf a).toNat = 0x100
    · simp only [h100, ↓reduceIte, Backing.filePage, Backing.noSource, Backing.unpopulated,
                 Bool.false_and, Bool.false_or, Bool.true_or, Bool.or_true, Bool.not_true]
      cases acc <;> rfl
    · simp only [h100, ↓reduceIte, Backing.filePage, Backing.noSource, Backing.unpopulated,
                 Bool.false_and, Bool.false_or, Bool.true_or, Bool.or_true, Bool.not_true]
      cases acc <;> rfl
  have hperm_span : ∀ (sp : HostSpan) (acc : Access), sp.canonicalLa48 →
      X86SpanPerm witnessX86Profile.feat witnessX86State sp acc := by
    intro sp acc hcan i hi
    exact ⟨HostSpan.canonicalLa48_implies_x86_canonical hcan witnessX86Profile.feat.la57 hi, hchk_none acc _⟩
  have hzero_sync : ∀ (ptr : BitVec 64) (v : UInt64) (len : Nat) (wr : Bool),
      ptr.toNat + len < la48UserLimit → ptr.toNat / 4096 ≠ 0x100 → len ≤ 4096 → ptr.toNat % 4096 = 0 →
      X86RegionBytesSynced ptr ⟨v, ByteArray.mk (Array.replicate len 0), wr⟩ witnessX86Mem := by
    intro ptr v len wr hcan hne hle hmod i hi
    have hsz : (ByteArray.mk (Array.replicate len 0)).size = len := by simp [ByteArray.size]
    rw [hsz] at hi
    have hbyte0 : ((ByteArray.mk (Array.replicate len 0)).get! i).toBitVec = 0#8 := by
      simp [ByteArray.get!, Array.getElem!_eq_getD, hi]
    rw [hbyte0]
    have hpg : (pageOf (Addr.add ptr i)).toNat = ptr.toNat / 4096 := by
      unfold la48UserLimit at hcan
      unfold pageOf Addr.add
      simp only [BitVec.extractLsb', BitVec.toNat_ofNat, BitVec.toNat_add, Nat.shiftRight_eq_div_pow]
      omega
    unfold Memory.readByte
    dsimp only [witnessX86Mem]
    rw [hpg]
    simp [hne, Backing.frame, zeroFrame]
  have hmap : X86GuestMemMapped witnessArena witnessVm.mem witnessX86State.proc.mm.mem := by
    have hro := hzero_sync witnessArena.rodataPtr 0x100000000 64 false (by decide) (by decide) (by decide) (by decide)
    have hst := hzero_sync witnessArena.stackPtr 0x200000000 4096 true (by decide) (by decide) (by decide) (by decide)
    have hhp := hzero_sync witnessArena.heapPtr 0x300000000 4096 true (by decide) (by decide) (by decide) (by decide)
    have hin := hzero_sync witnessArena.inputPtr 0x400000000 4096 true (by decide) (by decide) (by decide) (by decide)
    exact ⟨by simp [witnessVm, witnessArena, ByteArray.size], rfl, hro,
           by simp [witnessVm, witnessArena, ByteArray.size], rfl, hst,
           by simp [witnessVm, witnessArena, ByteArray.size], rfl, hhp,
           by simp [witnessVm, witnessArena, ByteArray.size], rfl, hin⟩
  have hcodeLen : witnessCodeBytes.length ≤ witnessArena.codeBytes := by decide
  have hcodeAt : BytesAt witnessX86Profile.feat witnessX86State witnessArena.codeBase witnessCodeBytes := by
    intro i hi
    have hlt4096 : i < 4096 := Nat.lt_of_lt_of_le hi hcodeLen
    have hcan := HostSpan.canonicalLa48_implies_x86_canonical witnessArena_disjoint.code_canonical witnessX86Profile.feat.la57 hlt4096
    refine ⟨hcan, by change (witnessX86Mem.check witnessX86Features 0 .fetch _).isNone = true; rw [hchk_none]; rfl, ?_⟩
    have hpg : (pageOf (Addr.add witnessArena.codeBase i)).toNat = 0x100 := by
      unfold pageOf Addr.add witnessArena
      simp only [BitVec.extractLsb', BitVec.toNat_ofNat, BitVec.toNat_add, Nat.shiftRight_eq_div_pow]
      omega
    have hoff : (pageOffset (Addr.add witnessArena.codeBase i)).toNat = i := by
      unfold pageOffset Addr.add witnessArena
      simp only [BitVec.extractLsb', BitVec.toNat_ofNat, BitVec.toNat_add, Nat.shiftRight_eq_div_pow]
      omega
    unfold Memory.readByte
    dsimp only [witnessX86State, witnessX86Mem]
    rw [hpg]
    simp only [↓reduceIte, Backing.frame, witnessCodeFrame, hoff, List.getD_eq_getElem?_getD,
               List.getElem?_eq_getElem hi, Option.getD_some]
  exact ⟨witnessX86Profile, witnessArena, witnessVm, witnessWin, witnessX86State, witnessCodeBytes,
         witnessArena_disjoint, witnessWin_valid, hna, hmap,
         hperm_span _ .read (witnessArena_disjoint.region_canonical .stack),
         hperm_span _ .write (witnessArena_disjoint.region_canonical .stack),
         hperm_span _ .write witnessArena_disjoint.hostSp_canonical,
         hperm_span _ .read witnessArena_disjoint.hostSp_canonical,
         rfl, rfl, rfl, hcodeLen, hcodeAt⟩

end ZellicX86SimTheorems

end Trjitt.Emit.MemAndCallSim
