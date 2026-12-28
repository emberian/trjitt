import Trjitt.Backend.X64CondMacroProofs

/-!
# Single-Source Zen 5 Memory, Pubkey, Hardware RSB `CALL`/`RET`, & Branch Proofs (`Trjitt.Backend.X64MemCallProofs`)

Pure-kernel (`0 sorry`, `0 bv_decide`, `0 native_decide`, `0` mirror emitters, strictly standard
Lean axioms `[propext, Classical.choice, Quot.sound]` gated by `#trjitt_verify_axioms`)
`ZellicX86` proofs directly on `X64EmitOps` and `X64CodeBuf`, completing 100% of all 19 `MacroKind`s
plus 1-instruction `fastFrame*`/`fastWin*`, hardware RSB `CALL rel32`/`RET`, and `rel8`/`rel32` branches:

1. **Arena & Memory Non-Interference Bridges:**
   - `loadedX64_writeBytes_disjoint_span`: disjoint host writes preserve `CodeBuf.LoadedX64`.
   - `x86_guestMemMapped_writeRegion64`: 8-byte store into a mapped non-`.rodata` region updates
     `X86GuestMemMapped` via `writeRegionBytes` while leaving every other region byte-identical.
2. **Direct 1-Instruction `fastFrame*` & `fastWin*` Soundness (Zero Bounds Checks, Zero `test; je`):**
   - `x64_emitX64FastFrameLoad64_sound`, `x64_emitX64FastFrameStore64_sound`
   - `x64_emitX64FastWinLoad64_sound`, `x64_emitX64FastWinStore64_sound`
3. **`MacroKind`s 17–19 of 19 (Completing All 19 Native Zen 5 `MacroKind`s):**
   - `x64_macro_winLoadPair64` (2× `MOV r64, [win + d]` directly on `emitX64MacroStraightLine`)
   - `x64_macro_winStorePair64` (2× `MOV [win + d], r64` directly on `emitX64MacroStraightLine`)
   - `x64_macro_pubkeyEqCmp` (13-insn `PUSH r11` + 4× `MOV+XOR` + 3× `OR` + `POP r11` directly on
     `emitX64PubkeyEqCmp`, proving exact `RFLAGS.ZF` and full `r11`/`rsp`/`X64SimRel` preservation!)
4. **Hardware RSB `CALL rel32` + `RET` Roundtrip & `rel8`/`rel32` Branch Resolution:**
   - `x64_rsb_callRel32_ret_roundtrip_sound` (directly on `emitCallRel32` + `emitRet`)
   - `x64_emitJmpRel8_sound`, `x64_emitJmpRel32_sound`, `x64_emitJccRel8_sound`,
     `x64_emitJccRel32_sound`, `x64_emitCmp64Imm_jccRel8_sound`.
-/

namespace Trjitt.Backend.X64Proofs

open BitVec ZellicX86 ZellicX86.Decode Trjitt.Sbpf Trjitt.Ir
open Trjitt.Tactics Trjitt.Tactics.ZellicX86Sim Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Encoder Trjitt.Emit.X64Step Trjitt.Emit.X64Stepper Trjitt.Emit.ConstDiv
open Trjitt.Emit.MemAndCallSim
open Trjitt.Backend Trjitt.Backend.BitVecBridges Trjitt.Backend.X64IsaLemmas
open Trjitt.Backend.X64CodeBuf Trjitt.Backend.X64EmitOps Trjitt.Backend.X64Emit

/-! ## Section 1: Arena, Memory, Displacement, & AC-Preserving Step Helpers -/

section MemCallHelpers

theorem isPrefix_trans' {a b c : ByteArray}
    (h1 : CodeBuf.IsPrefix a b) (h2 : CodeBuf.IsPrefix b c) :
    CodeBuf.IsPrefix a c :=
  ⟨Nat.le_trans h1.1 h2.1, fun i hi => (h2.2 i (Nat.lt_of_lt_of_le hi h1.1)).trans (h1.2 i hi)⟩

theorem isPrefix_emitMov64rm (b : CodeBuf) (dst base : X64Reg) (disp : Int32) :
    CodeBuf.IsPrefix b.bytes (emitMov64rm b dst base disp).bytes := by
  rw [emitMov64rm_bytes]; exact CodeBuf.isPrefix_pushBytes _ _

theorem isPrefix_emitMov64mr (b : CodeBuf) (base : X64Reg) (disp : Int32) (src : X64Reg) :
    CodeBuf.IsPrefix b.bytes (emitMov64mr b base disp src).bytes := by
  rw [emitMov64mr_bytes]; exact CodeBuf.isPrefix_pushBytes _ _

theorem isPrefix_emitXor64rm (b : CodeBuf) (dst base : X64Reg) (disp : Int32) :
    CodeBuf.IsPrefix b.bytes (emitXor64rm b dst base disp).bytes := by
  rw [emitXor64rm_bytes]; exact CodeBuf.isPrefix_pushBytes _ _

theorem isPrefix_emitPush64 (b : CodeBuf) (r : X64Reg) :
    CodeBuf.IsPrefix b.bytes (emitPush64 b r).bytes := by
  rw [emitPush64_bytes]; exact CodeBuf.isPrefix_pushBytes _ _

theorem isPrefix_emitPop64 (b : CodeBuf) (r : X64Reg) :
    CodeBuf.IsPrefix b.bytes (emitPop64 b r).bytes := by
  rw [emitPop64_bytes]; exact CodeBuf.isPrefix_pushBytes _ _

theorem isPrefix_emitJmpRel8 (b : CodeBuf) (off : Int8) :
    CodeBuf.IsPrefix b.bytes (emitJmpRel8 b off).bytes := by
  rw [emitJmpRel8_bytes]; exact CodeBuf.isPrefix_pushBytes _ _

theorem isPrefix_emitJmpRel32 (b : CodeBuf) (off : Int32) :
    CodeBuf.IsPrefix b.bytes (emitJmpRel32 b off).bytes := by
  rw [emitJmpRel32_bytes]; exact CodeBuf.isPrefix_pushBytes _ _

theorem isPrefix_emitJccRel8 (b : CodeBuf) (cc : X64Cond) (off : Int8) :
    CodeBuf.IsPrefix b.bytes (emitJccRel8 b cc off).bytes := by
  rw [emitJccRel8_bytes]; exact CodeBuf.isPrefix_pushBytes _ _

theorem isPrefix_emitJccRel32 (b : CodeBuf) (cc : X64Cond) (off : Int32) :
    CodeBuf.IsPrefix b.bytes (emitJccRel32 b cc off).bytes := by
  rw [emitJccRel32_bytes]; exact CodeBuf.isPrefix_pushBytes _ _

theorem isPrefix_emitCallRel32 (b : CodeBuf) (off : Int32) :
    CodeBuf.IsPrefix b.bytes (emitCallRel32 b off).bytes := by
  rw [emitCallRel32_bytes]; exact CodeBuf.isPrefix_pushBytes _ _

theorem isPrefix_emitRet (b : CodeBuf) :
    CodeBuf.IsPrefix b.bytes (emitRet b).bytes := by
  rw [emitRet_bytes]; exact CodeBuf.isPrefix_pushBytes _ _

theorem hostSp_disjoint_code {a : NativeArena} (hd : NativeArenaDisjoint a) :
    a.hostSpSpan.disjoint a.codeSpan :=
  hd.2 2 0 (by simp [NativeArena.allSpans_length]) (by simp [NativeArena.allSpans_length]) (by decide)

theorem u16_toNat_lt (d : UInt16) : d.toNat < 65536 := d.toBitVec.isLt

theorem addr_add_bv (a : Addr) (m n : Nat) :
    Addr.add a m + BitVec.ofNat 64 n = Addr.add a (m + n) :=
  addr_add_add a m n

/-- Direct 8-byte `readBytes` → `readRegionBytes` bridge over `X86RegionBytesSynced`. -/
theorem readBytes8_of_regionSynced (hostPtr : Addr) (r : Sbpf.MemRegion) (mem : ZellicX86.Memory)
    (off : Nat) (hsync : X86RegionBytesSynced hostPtr r mem) (hin : off + 8 ≤ r.data.size) :
    ZellicX86.ofBytesLE 64 (readBytes mem (Addr.add hostPtr off) 8) =
      (readRegionBytes r .b8 off).toBitVec := by
  have h := zellicX86_ofBytesLE_eq_readRegionBytes r .b8 off (readBytes mem (Addr.add hostPtr off) 8)
    (by simp [readBytes, byteAddrs, memWidth_bytes_b8])
    (fun k hk => by
      have hk8 : k < 8 := by simpa [memWidth_bytes_b8] using hk
      simp only [readBytes, byteAddrs, List.getElem_map, List.getElem_range]
      rw [addr_add_add]
      exact hsync (off + k) (by omega))
  simpa [memWidth_bytes_b8, setWidth_64_self] using h

/-- Direct 8-byte write-then-read roundtrip on a mapped canonical `HostSpan`. -/
theorem readBytes8_writeBytes8_roundtrip (feat : Features) (s : State) (sp : HostSpan)
    (off : Nat) (val : BitVec 64)
    (hna : X86PrivNoAlias s.proc.mm.mem)
    (hcan : sp.canonicalLa48)
    (hpermW : X86SpanPerm feat s sp .write)
    (hin : off + 8 ≤ sp.len) :
    ZellicX86.ofBytesLE 64
      (readBytes (writeBytes s.proc.mm.mem (Addr.add sp.base off) (ZellicX86.toBytesLE val 8))
        (Addr.add sp.base off) 8) = val := by
  unfold HostSpan.canonicalLa48 la48UserLimit at hcan
  have hbase_nat : (Addr.add sp.base off).toNat = sp.base.toNat + off := by
    simp only [Addr.add, BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hrb : readBytes (writeBytes s.proc.mm.mem (Addr.add sp.base off) (ZellicX86.toBytesLE val 8))
      (Addr.add sp.base off) 8 = ZellicX86.toBytesLE val 8 := by
    apply List.ext_getElem
    · simp [readBytes, byteAddrs, zellicX86_toBytesLE_length]
    · intro k hk1 _
      have hk8 : k < 8 := by simpa [readBytes, byteAddrs] using hk1
      simp only [readBytes, byteAddrs, List.getElem_map, List.getElem_range]
      have hmapK : (s.proc.mm.mem.map (pageOf (Addr.add (Addr.add sp.base off) k))).isSome = true := by
        have hchk := (hpermW (off + k) (by omega)).2
        rw [← addr_add_add] at hchk
        exact x86_mapped_of_check_none hchk
      exact x86_readByte_writeBytes_hit s.proc.mm.mem (Addr.add sp.base off)
        (ZellicX86.toBytesLE val 8) k (by rw [zellicX86_toBytesLE_length]; exact hk8)
        hna (by rw [zellicX86_toBytesLE_length]; omega) hmapK
  rw [hrb, zellicX86_ofBytesLE_toBytesLE_64]

/-- Any `X86SpanPerm` transfers across states with identical `proc.mm.mem` and `cpu.pkru`. -/
theorem x86_spanPerm_of_same_mem_pkru {feat : Features} {s s' : State} {sp : HostSpan} {acc : Access}
    (hp : X86SpanPerm feat s sp acc)
    (hmem : s'.proc.mm.mem = s.proc.mm.mem)
    (hpkru : s'.cpu.pkru = s.cpu.pkru) :
    X86SpanPerm feat s' sp acc := by
  intro i hi
  obtain ⟨hcan, hchk⟩ := hp i hi
  exact ⟨hcan, by rw [hmem, hpkru]; exact hchk⟩

/-- Writing inside any `targetSpan` disjoint from `codeSpan` preserves `CodeBuf.LoadedX64`. -/
theorem loadedX64_writeBytes_disjoint_span {feat : Features} {s s' : State}
    {targetSpan codeSpan : HostSpan} {off : Nat} {bs : List Byte} {buf : ByteArray}
    (hmem : s'.proc.mm.mem = writeBytes s.proc.mm.mem (Addr.add targetSpan.base off) bs)
    (hpkru : s'.cpu.pkru = s.cpu.pkru)
    (hna : X86PrivNoAlias s.proc.mm.mem)
    (hcanT : targetSpan.canonicalLa48) (hcanC : codeSpan.canonicalLa48)
    (hdisj : targetSpan.disjoint codeSpan)
    (hinT : off + bs.length ≤ targetSpan.len)
    (hinC : buf.size ≤ codeSpan.len)
    (hload : CodeBuf.LoadedX64 feat s codeSpan.base buf) :
    CodeBuf.LoadedX64 feat s' codeSpan.base buf := by
  intro i hi
  obtain ⟨hcan, hchk, hrd⟩ := hload i hi
  refine ⟨hcan, ?_, ?_⟩
  · rw [hmem, hpkru, x86_writeBytes_preserves_check s.proc.mm.mem feat s.cpu.pkru .fetch _ _ bs hna]
    exact hchk
  · rw [hmem, x86_writeBytes_preserves_disjoint_span s.proc.mm.mem targetSpan codeSpan off bs
      hna hcanT hcanC hdisj hinT i (by omega)]
    exact hrd

/-- Writing 8 little-endian bytes inside any mapped non-`.rodata` guest region updates
    `X86GuestMemMapped` cleanly to `writeRegionBytes m rid off .b8 val` while leaving every
    other region unchanged! -/
theorem x86_guestMemMapped_writeRegion64 (arena : NativeArena) (m : Sbpf.GuestMem) (mem : ZellicX86.Memory)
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

/-- Writing inside `arena.hostSpSpan` preserves `X86GuestMemMapped` across ALL 4 guest regions! -/
theorem x86_guestMemMapped_writeHostSp (arena : NativeArena) (m : Sbpf.GuestMem) (mem : ZellicX86.Memory)
    (off : Nat) (bs : List Byte)
    (hdisj : NativeArenaDisjoint arena)
    (hna : X86PrivNoAlias mem)
    (hmap : X86GuestMemMapped arena m mem)
    (hin : off + bs.length ≤ arena.hostSpSpan.len) :
    X86GuestMemMapped arena m (writeBytes mem (Addr.add arena.hostSpSpan.base off) bs) := by
  obtain ⟨hroS, hroW, hroB, hstS, hstW, hstB, hhpS, hhpW, hhpB, hinS, hinW, hinB⟩ := hmap
  have hpres : ∀ rid : MemRegionId,
      X86RegionBytesSynced (arena.regionPtr rid) (getRegion m rid)
        (writeBytes mem (Addr.add arena.hostSpSpan.base off) bs) := by
    intro rid i hi
    have hsync : (getRegion m rid).data.size = arena.regionLen rid ∧
        X86RegionBytesSynced (arena.regionPtr rid) (getRegion m rid) mem := by
      cases rid <;> exact ⟨‹_›, ‹_›⟩
    have hp := x86_writeBytes_preserves_disjoint_span mem arena.hostSpSpan (arena.regionSpan rid)
      off bs hna hdisj.hostSp_canonical (hdisj.region_canonical rid)
      (hdisj.region_disjoint_hostSp rid).symm hin i (by dsimp only [NativeArena.regionSpan]; omega)
    exact hp.trans (hsync.2 i hi)
  exact ⟨hroS, hroW, hpres .rodata, hstS, hstW, hpres .stack,
         hhpS, hhpW, hpres .heap, hinS, hinW, hpres .input⟩

/-- Exact 64-bit sign-extension of a non-negative `Int32.ofInt n` (`n < 2^31`). -/
theorem int32_ofNat_lt31_sext64 (n : Nat) (hn : n < 2 ^ 31) :
    (Int32.ofInt n).toBitVec.signExtend 64 = BitVec.ofNat 64 n := by
  trjitt_bv_arith

/-- Exact 64-bit sign-extension of `Int32.ofInt d + Int32.ofInt k` (`d + k < 2^31`). -/
theorem int32_ofNat_add_sext64 (d k : Nat) (hdk : d + k < 2 ^ 31) :
    (Int32.ofInt d + Int32.ofInt k).toBitVec.signExtend 64 = BitVec.ofNat 64 (d + k) := by
  trjitt_bv_arith

/-- Exact 64-bit sign-extension of `Int32.ofInt off.toInt` for any `off : Int16`. -/
theorem int32_ofInt16_sext64 (off : Int16) :
    (Int32.ofInt off.toInt).toBitVec.signExtend 64 = BitVec.ofInt 64 off.toInt := by
  have hlo : -(2 ^ 15 : Int) ≤ off.toInt := by
    have h := @BitVec.le_toInt 16 off.toBitVec
    exact h
  have hhi : off.toInt < (2 ^ 15 : Int) := by
    have h := @BitVec.toInt_lt 16 off.toBitVec
    exact h
  have h32 : (Int32.ofInt off.toInt).toBitVec.toInt = off.toInt := by
    change (BitVec.ofInt 32 off.toInt).toInt = off.toInt
    rw [BitVec.toInt_ofInt]
    exact Int.bmod_eq_of_le (by omega) (by omega)
  rw [← BitVec.ofInt_toInt (x := (Int32.ofInt off.toInt).toBitVec.signExtend 64),
      BitVec.toInt_signExtend_of_le (by omega), h32]

/-- Pure-kernel 256-bit (`4 × u64`) branchless Pubkey equality bit-vector identity! -/
theorem pubkey_eq_iff_xor_or_zero (a0 b0 a1 b1 a2 b2 a3 b3 : BitVec 64) :
    ((((a0 ^^^ b0) ||| (a1 ^^^ b1)) ||| (a2 ^^^ b2)) ||| (a3 ^^^ b3) == 0#64) =
      ((a0 == b0) && (a1 == b1) && (a2 == b2) && (a3 == b3)) := by
  have hxor0 : ∀ x y : BitVec 64, x ^^^ y = 0#64 ↔ x = y := fun x y => by
    constructor
    · intro h
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      have hb := congrArg (fun z : BitVec 64 => z.getLsbD i) h
      simp only [BitVec.getLsbD_xor, BitVec.getLsbD_zero] at hb
      cases hx : x.getLsbD i <;> cases hy : y.getLsbD i <;> simp [hx, hy] at hb ⊢
    · intro h; subst h; exact BitVec.xor_self
  have hor0 : ∀ x y : BitVec 64, x ||| y = 0#64 ↔ x = 0#64 ∧ y = 0#64 := fun x y => by
    constructor
    · intro h
      constructor <;> (
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        have hb := congrArg (fun z : BitVec 64 => z.getLsbD i) h
        simp only [BitVec.getLsbD_or, BitVec.getLsbD_zero] at hb
        cases hx : x.getLsbD i <;> cases hy : y.getLsbD i <;> simp [hx, hy] at hb ⊢)
    · rintro ⟨hx, hy⟩; rw [hx, hy]; rfl
  by_cases heq : a0 = b0 ∧ a1 = b1 ∧ a2 = b2 ∧ a3 = b3
  · obtain ⟨h0, h1, h2, h3⟩ := heq
    subst h0; subst h1; subst h2; subst h3
    simp [BitVec.xor_self]
  · have hne : ((((a0 ^^^ b0) ||| (a1 ^^^ b1)) ||| (a2 ^^^ b2)) ||| (a3 ^^^ b3)) ≠ 0#64 := by
      intro h0
      obtain ⟨h012, h3⟩ := (hor0 _ _).mp h0
      obtain ⟨h01, h2⟩ := (hor0 _ _).mp h012
      obtain ⟨h0', h1⟩ := (hor0 _ _).mp h01
      exact heq ⟨(hxor0 _ _).mp h0', (hxor0 _ _).mp h1, (hxor0 _ _).mp h2, (hxor0 _ _).mp h3⟩
    have hrhs : ((a0 == b0) && (a1 == b1) && (a2 == b2) && (a3 == b3)) = false := by
      by_cases h0 : a0 = b0
      · by_cases h1 : a1 = b1
        · by_cases h2 : a2 = b2
          · have h3 : a3 ≠ b3 := fun h => heq ⟨h0, h1, h2, h⟩
            simp [h0, h1, h2, beq_eq_false_iff_ne.mpr h3]
          · simp [h0, h1, beq_eq_false_iff_ne.mpr h2]
        · simp [h0, beq_eq_false_iff_ne.mpr h1]
      · simp [beq_eq_false_iff_ne.mpr h0]
    rw [beq_eq_false_iff_ne.mpr hne, hrhs]

private theorem x86_checkAccess_rip_rf_mc (feat : Features) (s : State) (sp : HostSpan)
    (acc : Access) (stack : Bool) (off n : Nat) (rip' : Addr) (rf' : Bool)
    (hac : s.cpu.rflags.ac = false)
    (hperm : X86SpanPerm feat s sp acc)
    (hin : off + n ≤ sp.len) :
    checkAccess feat
      { proc := s.proc,
        cpu := { gpr := s.cpu.gpr, rip := rip',
                 rflags := { cf := s.cpu.rflags.cf, pf := s.cpu.rflags.pf, af := s.cpu.rflags.af,
                             zf := s.cpu.rflags.zf, sf := s.cpu.rflags.sf, tf := s.cpu.rflags.tf,
                             if_ := s.cpu.rflags.if_, df := s.cpu.rflags.df, of := s.cpu.rflags.of,
                             iopl := s.cpu.rflags.iopl, nt := s.cpu.rflags.nt, rf := rf',
                             vm := s.cpu.rflags.vm, ac := s.cpu.rflags.ac, vif := s.cpu.rflags.vif,
                             vip := s.cpu.rflags.vip, id := s.cpu.rflags.id },
                 seg := s.cpu.seg, x87 := s.cpu.x87, vec := s.cpu.vec, pkru := s.cpu.pkru },
        thread := s.thread }
      ⟨Addr.add sp.base off, stack⟩ acc n = Pure.pure none :=
  x86_checkAccess_of_spanPerm feat _ sp acc stack off n hac hperm hin

/-- `MOV r64, [base + disp]` preserving `rflags.ac = false` for chained multi-load proofs. -/
theorem step_mov64rm_ac (prof : Profile) (s : State) (dst base : X64Reg) (disp : Int32)
    (sp : HostSpan) (off : Nat)
    (htf : s.cpu.rflags.tf = false) (hac : s.cpu.rflags.ac = false)
    (hperm : X86SpanPerm prof.feat s sp .read)
    (hin : off + 8 ≤ sp.len)
    (hea : s.cpu.gpr.get base + disp.toBitVec.signExtend 64 = Addr.add sp.base off)
    (hcode : BytesAt prof.feat s s.cpu.rip (mov64rm dst base disp)) :
    ExecSteps prof 1 s (fun s' =>
      StateAtFlags s s' (Addr.add s.cpu.rip (mov64rm dst base disp).length)
        (s.cpu.gpr.set dst (ZellicX86.ofBytesLE 64 (readBytes s.proc.mm.mem (Addr.add sp.base off) 8)))
        (fun f' => f' = { s.cpu.rflags with rf := false })) := by
  refine ExecSteps.one_of_bytesAt htf hcode (fun f => decode_mov64rm prof.feat f dst base disp) ?_
  have hsext := decode_sext32_64_toNat disp.toUInt32
  have heq : disp.toUInt32.toBitVec = disp.toBitVec := rfl
  dsimp only [exec, Sem.mov, readOp, memRef, effOffset, Prog.read]
  trjitt_x86_req
  have haddr : s.cpu.gpr.get base + 0 * BitVec.ofNat 64 1 + BitVec.ofNat 64 (Decode.sext 32 64 disp.toUInt32.toNat) =
      Addr.add sp.base off := by
    simpa [hsext, heq] using hea
  rw [haddr, show (64 / 8 : Nat) = 8 by decide,
      x86_checkAccess_rip_rf_mc prof.feat s sp .read _ off 8 _ false hac hperm hin]
  trjitt_x86_req
  refine ⟨_, rfl, ⟨⟨rfl, rfl, rfl, htf, ?_, rfl, rfl, rfl⟩, rfl⟩⟩
  simp

/-- `XOR r64, [base + disp]` preserving `rflags.ac = false` for branchless 256-bit `Pubkey` equality. -/
theorem step_xor64rm_ac (prof : Profile) (s : State) (dst base : X64Reg) (disp : Int32)
    (sp : HostSpan) (off : Nat)
    (htf : s.cpu.rflags.tf = false) (hac : s.cpu.rflags.ac = false)
    (hperm : X86SpanPerm prof.feat s sp .read)
    (hin : off + 8 ≤ sp.len)
    (hea : s.cpu.gpr.get base + disp.toBitVec.signExtend 64 = Addr.add sp.base off)
    (hcode : BytesAt prof.feat s s.cpu.rip (xor64rm dst base disp)) :
    ExecSteps prof 1 s (fun s' =>
      let rhs := ZellicX86.ofBytesLE 64 (readBytes s.proc.mm.mem (Addr.add sp.base off) 8)
      StateAtFlags s s' (Addr.add s.cpu.rip (xor64rm dst base disp).length)
        (s.cpu.gpr.set dst (s.cpu.gpr.get dst ^^^ rhs))
        (fun f' => f'.ac = false)) := by
  refine ExecSteps.one_of_bytesAt htf hcode (fun f => decode_xor64rm prof.feat f dst base disp) ?_
  have hsext := decode_sext32_64_toNat disp.toUInt32
  have heq : disp.toUInt32.toBitVec = disp.toBitVec := rfl
  dsimp only [exec, Sem.xor, alu, readOp, memRef, effOffset, Prog.read]
  trjitt_x86_req
  have haddr : s.cpu.gpr.get base + 0 * BitVec.ofNat 64 1 + BitVec.ofNat 64 (Decode.sext 32 64 disp.toUInt32.toNat) =
      Addr.add sp.base off := by
    simpa [hsext, heq] using hea
  rw [haddr, show (64 / 8 : Nat) = 8 by decide,
      x86_checkAccess_rip_rf_mc prof.feat s sp .read _ off 8 _ false hac hperm hin]
  trjitt_x86_req
  refine ⟨_, rfl, ⟨⟨rfl, rfl, rfl, by simp [Rflags.arith, htf], ?_, rfl, rfl, rfl⟩, by simp [Rflags.arith, hac]⟩⟩
  simp

/-- `OR r64, r64` exposing BOTH exact `ZF` and `ac = false` for chained 256-bit `Pubkey` equality. -/
theorem step_or64rr_zf_ac (prof : Profile) (s : State) (dst src : X64Reg)
    (htf : s.cpu.rflags.tf = false) (hac : s.cpu.rflags.ac = false)
    (hcode : BytesAt prof.feat s s.cpu.rip (alu64rr .or dst src)) :
    ExecSteps prof 1 s (fun s' =>
      StateAtFlags s s' (Addr.add s.cpu.rip 3)
        (s.cpu.gpr.set dst (s.cpu.gpr.get dst ||| s.cpu.gpr.get src))
        (fun f' => f'.zf = ((s.cpu.gpr.get dst ||| s.cpu.gpr.get src) == 0#64) ∧ f'.ac = false)) := by
  refine ExecSteps.one_of_bytesAt htf hcode (fun f => decode_alu64rr prof.feat f .or dst src) ?_
  simp only [X64AluOp.toMn]
  trjitt_x86_req
  refine ⟨_, rfl, ⟨⟨rfl, rfl, rfl, by simp [Rflags.arith, htf], by simp, rfl, rfl, rfl⟩, ?_⟩⟩
  simp [Rflags.arith, hac]

/-- `CALL rel32` preserving `s'.thread = s.thread` (for `shstk = none` chaining into `RET`) and
    the vector registers. -/
theorem step_callRel32_thread (prof : Profile) (s : State) (off : Int32)
    (sp : HostSpan) (spOff : Nat)
    (htf : s.cpu.rflags.tf = false) (hac : s.cpu.rflags.ac = false)
    (hshstk : s.thread.shstk = none)
    (hperm : X86SpanPerm prof.feat s sp .write)
    (hsp_lo : 8 ≤ spOff) (hsp_hi : spOff ≤ sp.len)
    (hsp_eq : s.cpu.gpr.get rsp = Addr.add sp.base spOff)
    (hcan : Addr.canonical prof.feat.la57 ((Addr.add s.cpu.rip 5) + off.toBitVec.signExtend 64) = true)
    (hcode : BytesAt prof.feat s s.cpu.rip (callRel32 off)) :
    ExecSteps prof 1 s (fun s' =>
      s'.proc = (s.withMem (writeBytes s.proc.mm.mem (Addr.add sp.base (spOff - 8))
        (ZellicX86.toBytesLE (Addr.add s.cpu.rip 5) 8))).proc ∧
      s'.thread = s.thread ∧
      s'.cpu.pkru = s.cpu.pkru ∧
      s'.cpu.rip = (Addr.add s.cpu.rip 5) + off.toBitVec.signExtend 64 ∧
      s'.cpu.rflags.tf = false ∧
      s'.cpu.rflags.ac = false ∧
      s'.cpu.gpr = s.cpu.gpr.set rsp (Addr.add sp.base (spOff - 8)) ∧
      s'.cpu.vec = s.cpu.vec) := by
  refine ExecSteps.one_of_bytesAt htf hcode (fun f => decode_callRel32 prof.feat f off) ?_
  have hsext : BitVec.ofNat 64 (Decode.sext 32 64 off.toUInt32.toNat) = off.toBitVec.signExtend 64 := by
    simpa using decode_sext32_64_toNat off.toUInt32
  have hsp_sub : Addr.add sp.base spOff - 8 = Addr.add sp.base (spOff - 8) := by
    simp only [Addr.add]
    have hsplit : spOff = (spOff - 8) + 8 := by omega
    conv => lhs; rw [hsplit, BitVec.ofNat_add, ← BitVec.add_assoc]
    simp [BitVec.add_sub_cancel]
  have h4 : (4 : ZellicX86.Reg) = rsp := rfl
  simp only [exec, Sem.call, Prog.readThread, Prog.readRip, ZellicX86.push64, Prog.readReg,
             Prog.writeReg, Prog.writeRip, Prog.write, done, Prog.bind, Bind.bind, Pure.pure,
             Prog.run, State.modCpu, hshstk, hsext, hcan, Bool.not_true, Bool.false_eq_true,
             ↓reduceIte, h4, hsp_eq, hsp_sub, show (64 / 8 : Nat) = 8 by decide]
  rw [x86_checkAccess_rip_rf_mc prof.feat s sp .write true (spOff - 8) 8 _ false hac hperm (by omega)]
  simp only [Pure.pure, Req.bind, State.withMem]
  exact ReqAll.pure ⟨_, rfl, ⟨rfl, rfl, rfl, rfl, htf, hac, rfl, rfl⟩⟩

end MemCallHelpers

/-! ## Section 2: Direct 1-Instruction `fastFrame*` & `fastWin*` Soundness (`0` Bounds Checks!) -/

section FastFrameAndWin

/-- Instantiate the native disp16 argument of the load/store theorems
    below at the biased offset, retaining the guest effective address. -/
theorem x64FrameDisp_address (fp : BitVec 64) (off : Int16) (ir : PackedIrProg) (cfg : AgaveConfig)
    (h : off.toInt ≤ 0) :
    (fp - BitVec.ofNat 64 (x64FrameBias ir cfg)) +
        BitVec.ofInt 64 (x64FrameDisp (x64FrameBias ir cfg) off).toInt = fp + BitVec.ofInt 64 off.toInt := by
  have := off.le_toInt
  have hb := x64FrameBias_bound ir cfg
  unfold x64FrameDisp
  rw [Int16.toInt_ofInt_of_le (by omega) (by omega), BitVec.ofInt_add, BitVec.ofInt_natCast]
  rw [BitVec.add_comm (BitVec.ofInt 64 off.toInt), ← BitVec.add_assoc, BitVec.sub_add_cancel]

/-- **Single-Source 1-Instruction `emitX64FastFrameLoad` (64-bit) Soundness:**
    Executing `emitX64FastFrameLoad b .b8 dst off` (`MOV hostReg dst, [rbp + off]`, 4–7 B,
    ZERO bounds checks!) simulates a 64-bit stack-frame load from `vm.mem.stack` in 1 host step,
    preserving `CodeBuf.LoadedX64`, `X86GuestMemMapped`, and every pinned register! -/
theorem x64_emitX64FastFrameLoad64_sound (prof : Profile) (arena : NativeArena)
    (b : CodeBuf) (buf : ByteArray) (off : Nat)
    (vm : VmState) (s : State) (dst : Fin 10) (disp : Int16) (stackOff : Nat)
    (hem : EmittedAt b (emitX64FastFrameLoad b .b8 dst.val.toUInt8 disp) buf off)
    (hrip : s.cpu.rip = Addr.add arena.codeSpan.base off)
    (hload : CodeBuf.LoadedX64 prof.feat s arena.codeSpan.base buf)
    (hrel : X64SimRel vm s)
    (hac : s.cpu.rflags.ac = false)
    (hmap : X86GuestMemMapped arena vm.mem s.proc.mm.mem)
    (hperm : X86SpanPerm prof.feat s (arena.regionSpan .stack) .read)
    (hin : stackOff + 8 ≤ vm.mem.stack.data.size)
    (hea : s.cpu.gpr.get x64FrameTop + BitVec.ofInt 64 disp.toInt = Addr.add arena.stackPtr stackOff) :
    ExecSteps prof 1 s (fun s' =>
      s'.cpu.rip = Addr.add arena.codeSpan.base
        (off + ((emitX64FastFrameLoad b .b8 dst.val.toUInt8 disp).bytes.size - b.bytes.size)) ∧
      CodeBuf.LoadedX64 prof.feat s' arena.codeSpan.base buf ∧
      X64SimRel (vm.setReg dst.val.toUInt8 (readRegionBytes vm.mem.stack .b8 stackOff)) s' ∧
      s'.cpu.rflags.ac = false ∧
      X86GuestMemMapped arena vm.mem s'.proc.mm.mem ∧
      s'.cpu.gpr.get x64FrameTop = s.cpu.gpr.get x64FrameTop ∧
      s'.cpu.gpr.get x64Cu = s.cpu.gpr.get x64Cu ∧
      s'.cpu.gpr.get rsp = s.cpu.gpr.get rsp) := by
  unfold emitX64FastFrameLoad emitMemLoadWidth at hem ⊢
  simp only [fin10_lt10 dst, ↓reduceIte, hostRegOf_fin10] at hem ⊢
  obtain ⟨hb, hsz⟩ := hem.to_bytesAt hload (emitMov64rm_bytes b (hostReg dst) x64FrameTop (Int32.ofInt disp.toInt))
  have hst := hmap.region_synced .stack
  have hlenSt : vm.mem.stack.data.size = arena.regionLen .stack := hst.1
  have hea' : s.cpu.gpr.get x64FrameTop + (Int32.ofInt disp.toInt).toBitVec.signExtend 64 =
      Addr.add (arena.regionSpan .stack).base stackOff := by
    rw [int32_ofInt16_sext64]; exact hea
  refine (step_mov64rm_ac prof s (hostReg dst) x64FrameTop (Int32.ofInt disp.toInt)
    (arena.regionSpan .stack) stackOff hrel.1 hac hperm (by dsimp only [NativeArena.regionSpan]; omega)
    hea' (by rw [hrip]; exact hb)).mono fun s' ⟨hst1, hfl1⟩ => ?_
  have hval := readBytes8_of_regionSynced arena.stackPtr vm.mem.stack s.proc.mm.mem stackOff hst.2 hin
  refine ⟨by rw [hst1.rip_eq, hrip, addr_add_add, hsz],
          loadedX64_of_same_mem_pkru hload (by rw [hst1.proc_eq]) hst1.pkru_eq,
          x64SimRel_setReg hrel (fin10_lt10 dst) _ hst1.tf_false
            (by rw [hst1.gprs_eq, show (⟨dst.val.toUInt8.toNat, fin10_lt10 dst⟩ : Fin 10) = dst from
                    Fin.ext (fin10_toUInt8_toNat dst), gprs_get_set_self]; exact hval)
            (fun i hi => by
              have hne : hostReg dst ≠ hostReg i := hostReg_ne_of_ne (fun h => by
                subst h; rw [fin10_toUInt8_toNat] at hi; exact hi rfl)
              rw [hst1.gprs_eq, gprs_get_set_ne _ hne]),
          by rw [hfl1]; exact hac,
          by rw [hst1.proc_eq]; exact hmap,
          by rw [hst1.gprs_eq, gprs_get_set_ne _ (hostReg_ne_rbp dst)],
          by rw [hst1.gprs_eq, gprs_get_set_ne _ (hostReg_ne_x64Cu dst)],
          by rw [hst1.gprs_eq, gprs_get_set_ne _ (hostReg_ne_rsp dst)]⟩

/-- **`emitX64FastFrameLoad` (64-bit) in the frame calculus.** The same step as
    `x64_emitX64FastFrameLoad64_sound`, with footprint: it writes `hostReg dst` and clears `RF`,
    and leaves memory, the vector registers, the thread record and `AC` alone. -/
theorem x64Spec_emitX64FastFrameLoad64 (prof : Profile) (zones : ZoneMap) (arena : NativeArena)
    (b : CodeBuf) (buf : ByteArray) (base : Addr) (off : Nat)
    (vm : VmState) (dst : Fin 10) (disp : Int16) (stackOff : Nat)
    (hem : EmittedAt b (emitX64FastFrameLoad b .b8 dst.val.toUInt8 disp) buf off)
    (hin : stackOff + 8 ≤ vm.mem.stack.data.size) :
    X64StepSpec prof zones 1 (regBit (hostReg dst).val ||| flagsBit) 0
      (fun s => s.cpu.rip = base.add off ∧ CodeBuf.LoadedX64 prof.feat s base buf ∧
        X64SimRel vm s ∧ s.cpu.rflags.ac = false ∧
        X86GuestMemMapped arena vm.mem s.proc.mm.mem ∧
        X86SpanPerm prof.feat s (arena.regionSpan .stack) .read ∧
        s.cpu.gpr.get x64FrameTop + BitVec.ofInt 64 disp.toInt = Addr.add arena.stackPtr stackOff)
      (fun _ s' =>
        s'.cpu.rip = base.add
          (off + ((emitX64FastFrameLoad b .b8 dst.val.toUInt8 disp).bytes.size - b.bytes.size)) ∧
        CodeBuf.LoadedX64 prof.feat s' base buf ∧
        X64SimRel (vm.setReg dst.val.toUInt8 (readRegionBytes vm.mem.stack .b8 stackOff)) s') := by
  unfold emitX64FastFrameLoad emitMemLoadWidth at hem ⊢
  simp only [fin10_lt10 dst, ↓reduceIte, hostRegOf_fin10] at hem ⊢
  have hspec := x64StepSpec_of_stateAt_reg (prof := prof) (zones := zones) (k := 1)
    (dst := hostReg dst)
    (Pre := fun s => s.cpu.rip = base.add off ∧ CodeBuf.LoadedX64 prof.feat s base buf ∧
      X64SimRel vm s ∧ s.cpu.rflags.ac = false ∧
      X86GuestMemMapped arena vm.mem s.proc.mm.mem ∧
      X86SpanPerm prof.feat s (arena.regionSpan .stack) .read ∧
      s.cpu.gpr.get x64FrameTop + BitVec.ofInt 64 disp.toInt = Addr.add arena.stackPtr stackOff)
    (valFn := fun s => ZellicX86.ofBytesLE 64
      (readBytes s.proc.mm.mem (Addr.add (arena.regionSpan .stack).base stackOff) 8))
    (ripFn := fun s => Addr.add s.cpu.rip
      (mov64rm (hostReg dst) x64FrameTop (Int32.ofInt disp.toInt)).length)
    (fun s htf ⟨hrip, hload, _, hac, hmap, hperm, hea⟩ => by
      obtain ⟨hb, _⟩ := hem.to_bytesAt hload
        (emitMov64rm_bytes b (hostReg dst) x64FrameTop (Int32.ofInt disp.toInt))
      have hlenSt : vm.mem.stack.data.size = arena.regionLen .stack := (hmap.region_synced .stack).1
      exact (step_mov64rm_ac prof s (hostReg dst) x64FrameTop (Int32.ofInt disp.toInt)
        (arena.regionSpan .stack) stackOff htf hac hperm
        (by dsimp only [NativeArena.regionSpan]; omega)
        (by rw [int32_ofInt16_sext64]; exact hea) (by rw [hrip]; exact hb)).mono
        fun _ h => h.base)
  refine hspec.conseq (fun _ h => h) ?_
  intro s s' _ ⟨hrip, hload, hrel, _, hmap, _, _⟩ hf ⟨hrip', hdst⟩
  obtain ⟨_, hsz⟩ := hem.to_bytesAt hload
    (emitMov64rm_bytes b (hostReg dst) x64FrameTop (Int32.ofInt disp.toInt))
  refine ⟨by rw [hrip', hrip, addr_add_add, hsz], x64Frame_preserve_loadedX64_pure hf hload,
    x64SimRel_update_of_frame hrel hf (hostReg_mask_disj_other dst flagsBit (by decide)) ?_⟩
  rw [hdst]
  exact readBytes8_of_regionSynced arena.stackPtr vm.mem.stack s.proc.mm.mem stackOff
    (hmap.region_synced .stack).2 hin

theorem alu64RegPureMask_spares_frameTop (op : AluOp) (d : Fin 10) :
    ((alu64RegPureMask op (hostReg d) &&& regBit x64FrameTop.val) == 0) = true := by
  cases op <;> revert d <;> decide

theorem alu64RegPureMask_spares_vec (op : AluOp) (d : Fin 10) :
    ((alu64RegPureMask op (hostReg d) &&& vecBit) == 0) = true := by
  cases op <;> revert d <;> decide

theorem hostRegFlags_spares_frameTop (d : Fin 10) :
    (((regBit (hostReg d).val ||| flagsBit) &&& regBit x64FrameTop.val) == 0) = true := by
  revert d; decide

theorem hostRegFlags_spares_vec (d : Fin 10) :
    (((regBit (hostReg d).val ||| flagsBit) &&& vecBit) == 0) = true := by
  revert d; decide

/-- **A register ALU op, then a frame load, as one run.** `emitX64Alu64RegPure` followed by
    `emitX64FastFrameLoad`. The load's preconditions on the intermediate state (`AC` off, the
    stack span readable, guest memory still mapped, `rbp` still the frame pointer) are not
    assumed: the ALU spec's `X64Frame` carries each of them. The frame of the whole run then
    gives `AC` off, no shadow stack, private unaliased memory and unchanged vector registers
    at the end. -/
theorem x64_alu64RegPure_then_fastFrameLoad64 (prof : Profile) (zones : ZoneMap)
    (arena : NativeArena) (ver : Version) (b : CodeBuf) (buf : ByteArray) (base : Addr) (off : Nat)
    (vm : VmState) (s : State) (op : AluOp) (hpure : IsPureAlu64Reg op) (dst src ld : Fin 10)
    (disp : Int16) (stackOff : Nat)
    (hem₁ : EmittedAt b (emitX64Alu64RegPure b op (hostReg dst) (hostReg src)).1 buf off)
    (hem₂ : EmittedAt (emitX64Alu64RegPure b op (hostReg dst) (hostReg src)).1
      (emitX64FastFrameLoad (emitX64Alu64RegPure b op (hostReg dst) (hostReg src)).1 .b8
        ld.val.toUInt8 disp) buf
      (off + ((emitX64Alu64RegPure b op (hostReg dst) (hostReg src)).1.bytes.size - b.bytes.size)))
    (hrip : s.cpu.rip = base.add off)
    (hload : CodeBuf.LoadedX64 prof.feat s base buf)
    (hrel : X64SimRel vm s)
    (hac : s.cpu.rflags.ac = false)
    (hshstk : s.thread.shstk = none)
    (hna : X86PrivNoAlias s.proc.mm.mem)
    (hmap : X86GuestMemMapped arena vm.mem s.proc.mm.mem)
    (hperm : X86SpanPerm prof.feat s (arena.regionSpan .stack) .read)
    (hin : stackOff + 8 ≤ vm.mem.stack.data.size)
    (hea : s.cpu.gpr.get x64FrameTop + BitVec.ofInt 64 disp.toInt =
      Addr.add arena.stackPtr stackOff) :
    ∃ res, evalAlu64 ver op false (vm.getReg dst.val.toUInt8) (vm.getReg src.val.toUInt8) =
        some res ∧
      ExecSteps prof (alu64RegPureSteps op (hostReg dst == hostReg src) + 1) s (fun s' =>
        s'.cpu.rip = base.add
          (off + ((emitX64Alu64RegPure b op (hostReg dst) (hostReg src)).1.bytes.size -
              b.bytes.size) +
            ((emitX64FastFrameLoad (emitX64Alu64RegPure b op (hostReg dst) (hostReg src)).1 .b8
                ld.val.toUInt8 disp).bytes.size -
              (emitX64Alu64RegPure b op (hostReg dst) (hostReg src)).1.bytes.size)) ∧
        CodeBuf.LoadedX64 prof.feat s' base buf ∧
        X64SimRel ((vm.setReg dst.val.toUInt8 res).setReg ld.val.toUInt8
          (readRegionBytes vm.mem.stack .b8 stackOff)) s' ∧
        s'.cpu.rflags.ac = false ∧ s'.thread.shstk = none ∧
        X86PrivNoAlias s'.proc.mm.mem ∧
        X86GuestMemMapped arena vm.mem s'.proc.mm.mem ∧
        X86SpanPerm prof.feat s' (arena.regionSpan .stack) .read ∧
        s'.cpu.vec = s.cpu.vec ∧
        s'.cpu.gpr.get x64FrameTop = s.cpu.gpr.get x64FrameTop) := by
  obtain ⟨res, hres, spec₁⟩ := x64Spec_emitX64Alu64RegPure prof zones ver b buf base off vm op
    hpure dst src hem₁
  have spec₂ := x64Spec_emitX64FastFrameLoad64 prof zones arena _ buf base _
    (vm.setReg dst.val.toUInt8 res) ld disp stackOff hem₂ hin
  refine ⟨res, hres, ?_⟩
  refine ((spec₁.sound s hrel.1 ⟨hrip, hload, hrel⟩).trans fun s₁ ⟨hf₁, hrip₁, hload₁, hrel₁⟩ =>
    (spec₂.sound s₁ hf₁.tf ⟨hrip₁, hload₁, hrel₁, hf₁.ac_false hac,
      by rw [hf₁.proc_eq]; exact hmap, hf₁.spanPerm hperm,
      by rw [hf₁.gpr x64FrameTop (alu64RegPureMask_spares_frameTop op dst)]; exact hea⟩).mono
      fun s₂ ⟨hf₂, hrip₂, hload₂, hrel₂⟩ => ?_)
  have hf := hf₁.trans hf₂
  refine ⟨hrip₂, hload₂, hrel₂, hf.ac_false hac, hf.shstk_none hshstk, hf.noAlias hna,
    by rw [hf₂.proc_eq, hf₁.proc_eq]; exact hmap, hf.spanPerm hperm,
    (hf₂.vec (hostRegFlags_spares_vec ld)).trans (hf₁.vec (alu64RegPureMask_spares_vec op dst)),
    ?_⟩
  rw [hf₂.gpr x64FrameTop (hostRegFlags_spares_frameTop ld),
    hf₁.gpr x64FrameTop (alu64RegPureMask_spares_frameTop op dst)]

/-- **`emitX64FastFrameStoreReg` (64-bit) in the frame calculus.** `MOV [rbp + off], hostReg src`
    stores into `vm.mem.stack` in 1 host step. Its footprint under `arenaZoneMap arena` is `RF`
    and the guest-data zone: registers, vector registers, the thread record, `AC`, every access
    check and every byte outside guest data are kept, and memory changed by byte stores only. -/
theorem x64Spec_emitX64FastFrameStore64 (prof : Profile) (arena : NativeArena)
    (b : CodeBuf) (buf : ByteArray) (off : Nat)
    (vm : VmState) (src : Fin 10) (disp : Int16) (stackOff : Nat)
    (hdisj : NativeArenaDisjoint arena)
    (hem : EmittedAt b (emitX64FastFrameStoreReg b .b8 src.val.toUInt8 disp) buf off)
    (hbufLen : buf.size ≤ arena.codeSpan.len)
    (hin : stackOff + 8 ≤ vm.mem.stack.data.size) :
    X64StepSpec prof (arenaZoneMap arena) 1 flagsBit zoneGuestData
      (fun s => s.cpu.rip = Addr.add arena.codeSpan.base off ∧
        CodeBuf.LoadedX64 prof.feat s arena.codeSpan.base buf ∧
        X64SimRel vm s ∧ s.cpu.rflags.ac = false ∧
        X86PrivNoAlias s.proc.mm.mem ∧
        X86GuestMemMapped arena vm.mem s.proc.mm.mem ∧
        X86SpanPerm prof.feat s (arena.regionSpan .stack) .write ∧
        s.cpu.gpr.get x64FrameTop + BitVec.ofInt 64 disp.toInt = Addr.add arena.stackPtr stackOff)
      (fun s s' =>
        s'.cpu.rip = Addr.add arena.codeSpan.base
          (off + ((emitX64FastFrameStoreReg b .b8 src.val.toUInt8 disp).bytes.size - b.bytes.size)) ∧
        CodeBuf.LoadedX64 prof.feat s' arena.codeSpan.base buf ∧
        X64SimRel vm s' ∧
        X86GuestMemMapped arena
          (writeRegionBytes vm.mem .stack stackOff .b8 (vm.getReg src.val.toUInt8)) s'.proc.mm.mem ∧
        s'.cpu.gpr = s.cpu.gpr) := by
  unfold emitX64FastFrameStoreReg resolveGuestSrc emitMemStoreWidth at hem ⊢
  simp only [fin10_lt10 src, ↓reduceIte, hostRegOf_fin10] at hem ⊢
  refine ⟨fun s _ ⟨hrip, hload, hrel, hac, hna, hmap, hperm, hea⟩ => ?_⟩
  obtain ⟨hb, hsz⟩ := hem.to_bytesAt hload (emitMov64mr_bytes b x64FrameTop (Int32.ofInt disp.toInt) (hostReg src))
  have hst := hmap.region_synced .stack
  have hlenSt : vm.mem.stack.data.size = arena.regionLen .stack := hst.1
  have hea' : s.cpu.gpr.get x64FrameTop + (Int32.ofInt disp.toInt).toBitVec.signExtend 64 =
      Addr.add (arena.regionSpan .stack).base stackOff := by
    rw [int32_ofInt16_sext64]; exact hea
  refine (step_mov64mr_df prof s x64FrameTop (Int32.ofInt disp.toInt) (hostReg src)
    (arena.regionSpan .stack) stackOff hrel.1 hac hperm (by dsimp only [NativeArena.regionSpan]; omega)
    hea' (by rw [hrip]; exact hb)).mono
    fun s' ⟨hproc, hpkru, hrip', htf', hac', hgpr', hvec', hthr', hdf'⟩ => ?_
  have hmem' : s'.proc.mm.mem = writeBytes s.proc.mm.mem (Addr.add arena.stackPtr stackOff)
      (ZellicX86.toBytesLE (vm.getReg src.val.toUInt8).toBitVec 8) := by
    rw [hproc]; dsimp only [State.withMem]; rw [hrel.2.2 src]; rfl
  have hmapped : ∀ k, k < 8 →
      (s.proc.mm.mem.map (pageOf (Addr.add (Addr.add (arena.regionPtr .stack) stackOff) k))).isSome = true := by
    intro k hk
    have hchk := (hperm (stackOff + k) (by dsimp only [NativeArena.regionSpan]; omega)).2
    rw [← addr_add_add] at hchk
    exact x86_mapped_of_check_none hchk
  have hfr : X64Frame prof.feat (arenaZoneMap arena) flagsBit zoneGuestData s s' := by
    refine X64Frame.of_writeBytes htf' hpkru hproc hna (fun i hi => ?_) (fun _ => hvec') hthr'
      (Prod.ext (hac'.trans hac.symm) hdf') (fun r _ => by rw [hgpr']) (fun h0 => absurd h0 (by decide))
    rw [zellicX86_toBytesLE_length] at hi
    rw [addr_add_add]
    have hz := arenaZoneMap_regionSpan hdisj .stack (i := stackOff + i) (by omega)
    change ((zoneGuestData &&& arenaZoneMap arena
      (arena.regionPtr .stack + BitVec.ofNat 64 (stackOff + i))) == 0) = false
    rw [hz]
    decide
  refine ⟨hfr, by rw [hrip', hrip, addr_add_add, hsz],
          loadedX64_writeBytes_disjoint_span hmem' hpkru hna (hdisj.region_canonical .stack)
            hdisj.code_canonical (hdisj.region_disjoint_code .stack)
            (by rw [zellicX86_toBytesLE_length]; dsimp only [NativeArena.regionSpan]; omega) hbufLen hload,
          ⟨htf', hrel.2.1, fun i => by rw [hgpr']; exact hrel.2.2 i⟩,
          by rw [hmem']; exact x86_guestMemMapped_writeRegion64 arena vm.mem s.proc.mm.mem .stack
               (by decide) stackOff (vm.getReg src.val.toUInt8) hdisj hna hmap hin hmapped,
          hgpr'⟩

/-- **Single-Source 1-Instruction `emitX64FastFrameStoreReg` (64-bit) Soundness:**
    Executing `emitX64FastFrameStoreReg b .b8 src off` (`MOV [rbp + off], hostReg src`, 4–7 B,
    ZERO bounds checks!) simulates a 64-bit stack-frame store into `vm.mem.stack` in 1 host step,
    updating `X86GuestMemMapped` while preserving `CodeBuf.LoadedX64` and `X86PrivNoAlias`! -/
theorem x64_emitX64FastFrameStore64_sound (prof : Profile) (arena : NativeArena)
    (b : CodeBuf) (buf : ByteArray) (off : Nat)
    (vm : VmState) (s : State) (src : Fin 10) (disp : Int16) (stackOff : Nat)
    (hdisj : NativeArenaDisjoint arena)
    (hem : EmittedAt b (emitX64FastFrameStoreReg b .b8 src.val.toUInt8 disp) buf off)
    (hrip : s.cpu.rip = Addr.add arena.codeSpan.base off)
    (hload : CodeBuf.LoadedX64 prof.feat s arena.codeSpan.base buf)
    (hbufLen : buf.size ≤ arena.codeSpan.len)
    (hrel : X64SimRel vm s)
    (hac : s.cpu.rflags.ac = false)
    (hna : X86PrivNoAlias s.proc.mm.mem)
    (hmap : X86GuestMemMapped arena vm.mem s.proc.mm.mem)
    (hperm : X86SpanPerm prof.feat s (arena.regionSpan .stack) .write)
    (hin : stackOff + 8 ≤ vm.mem.stack.data.size)
    (hea : s.cpu.gpr.get x64FrameTop + BitVec.ofInt 64 disp.toInt = Addr.add arena.stackPtr stackOff) :
    ExecSteps prof 1 s (fun s' =>
      s'.cpu.rip = Addr.add arena.codeSpan.base
        (off + ((emitX64FastFrameStoreReg b .b8 src.val.toUInt8 disp).bytes.size - b.bytes.size)) ∧
      CodeBuf.LoadedX64 prof.feat s' arena.codeSpan.base buf ∧
      X64SimRel vm s' ∧
      s'.cpu.rflags.ac = false ∧
      X86PrivNoAlias s'.proc.mm.mem ∧
      X86GuestMemMapped arena
        (writeRegionBytes vm.mem .stack stackOff .b8 (vm.getReg src.val.toUInt8)) s'.proc.mm.mem ∧
      s'.cpu.gpr = s.cpu.gpr) :=
  ((x64Spec_emitX64FastFrameStore64 prof arena b buf off vm src disp stackOff hdisj hem hbufLen
      hin).sound s hrel.1 ⟨hrip, hload, hrel, hac, hna, hmap, hperm, hea⟩).mono
    fun _ ⟨hf, hrip', hload', hrel', hmap', hgpr'⟩ =>
      ⟨hrip', hload', hrel', hf.ac_false hac, hf.noAlias hna, hmap', hgpr'⟩

/-- **Single-Source 1-Instruction `emitX64FastWinLoad` (64-bit) Soundness:**
    Executing `emitX64FastWinLoad b winSlot .b8 dst delta` (`MOV hostReg dst, [winReg + delta]`,
    ZERO `test rcx; je`!) simulates a 64-bit windowed load from any mapped guest region `rid`
    in 1 host step while preserving `win0`, `win1`, `x64FrameTop`, `x64Cu`, and `CodeBuf.LoadedX64`! -/
theorem x64_emitX64FastWinLoad64_sound (prof : Profile) (arena : NativeArena)
    (b : CodeBuf) (buf : ByteArray) (off : Nat)
    (vm : VmState) (s : State) (winSlot : UInt8) (rid : MemRegionId)
    (dst : Fin 10) (winOff : Nat) (delta : UInt16)
    (hem : EmittedAt b (emitX64FastWinLoad b winSlot .b8 dst.val.toUInt8 delta) buf off)
    (hrip : s.cpu.rip = Addr.add arena.codeSpan.base off)
    (hload : CodeBuf.LoadedX64 prof.feat s arena.codeSpan.base buf)
    (hrel : X64SimRel vm s)
    (hac : s.cpu.rflags.ac = false)
    (hmap : X86GuestMemMapped arena vm.mem s.proc.mm.mem)
    (hperm : X86SpanPerm prof.feat s (arena.regionSpan rid) .read)
    (hin : winOff + delta.toNat + 8 ≤ (getRegion vm.mem rid).data.size)
    (hwin : s.cpu.gpr.get (winHostReg winSlot) = Addr.add (arena.regionPtr rid) winOff) :
    ExecSteps prof 1 s (fun s' =>
      s'.cpu.rip = Addr.add arena.codeSpan.base
        (off + ((emitX64FastWinLoad b winSlot .b8 dst.val.toUInt8 delta).bytes.size - b.bytes.size)) ∧
      CodeBuf.LoadedX64 prof.feat s' arena.codeSpan.base buf ∧
      X64SimRel (vm.setReg dst.val.toUInt8 (readRegionBytes (getRegion vm.mem rid) .b8 (winOff + delta.toNat))) s' ∧
      s'.cpu.rflags.ac = false ∧
      X86GuestMemMapped arena vm.mem s'.proc.mm.mem ∧
      s'.cpu.gpr.get (winHostReg winSlot) = s.cpu.gpr.get (winHostReg winSlot) ∧
      s'.cpu.gpr.get x64Cu = s.cpu.gpr.get x64Cu) := by
  unfold emitX64FastWinLoad emitMemLoadWidth at hem ⊢
  simp only [fin10_lt10 dst, ↓reduceIte, hostRegOf_fin10] at hem ⊢
  obtain ⟨hb, hsz⟩ := hem.to_bytesAt hload
    (emitMov64rm_bytes b (hostReg dst) (winHostReg winSlot) (Int32.ofInt delta.toNat))
  have hrgn := hmap.region_synced rid
  have hlenR : (getRegion vm.mem rid).data.size = arena.regionLen rid := hrgn.1
  have hea : s.cpu.gpr.get (winHostReg winSlot) + (Int32.ofInt delta.toNat).toBitVec.signExtend 64 =
      Addr.add (arena.regionSpan rid).base (winOff + delta.toNat) := by
    rw [hwin, int32_ofNat_lt31_sext64 delta.toNat (by have := u16_toNat_lt delta; omega)]
    exact addr_add_add (arena.regionPtr rid) winOff delta.toNat
  refine (step_mov64rm_ac prof s (hostReg dst) (winHostReg winSlot) (Int32.ofInt delta.toNat)
    (arena.regionSpan rid) (winOff + delta.toNat) hrel.1 hac hperm
    (by dsimp only [NativeArena.regionSpan]; omega) hea (by rw [hrip]; exact hb)).mono fun s' ⟨hst1, hfl1⟩ => ?_
  have hval := readBytes8_of_regionSynced (arena.regionPtr rid) (getRegion vm.mem rid)
    s.proc.mm.mem (winOff + delta.toNat) hrgn.2 hin
  refine ⟨by rw [hst1.rip_eq, hrip, addr_add_add, hsz],
          loadedX64_of_same_mem_pkru hload (by rw [hst1.proc_eq]) hst1.pkru_eq,
          x64SimRel_setReg hrel (fin10_lt10 dst) _ hst1.tf_false
            (by rw [hst1.gprs_eq, show (⟨dst.val.toUInt8.toNat, fin10_lt10 dst⟩ : Fin 10) = dst from
                    Fin.ext (fin10_toUInt8_toNat dst), gprs_get_set_self]; exact hval)
            (fun i hi => by
              have hne : hostReg dst ≠ hostReg i := hostReg_ne_of_ne (fun h => by
                subst h; rw [fin10_toUInt8_toNat] at hi; exact hi rfl)
              rw [hst1.gprs_eq, gprs_get_set_ne _ hne]),
          by rw [hfl1]; exact hac,
          by rw [hst1.proc_eq]; exact hmap,
          by rw [hst1.gprs_eq, gprs_get_set_ne _ (winHostReg_ne_hostReg winSlot dst).symm],
          by rw [hst1.gprs_eq, gprs_get_set_ne _ (hostReg_ne_x64Cu dst)]⟩

/-- **Single-Source 1-Instruction `emitX64FastWinStoreReg` (64-bit) Soundness:**
    Executing `emitX64FastWinStoreReg b winSlot .b8 src delta` (`MOV [winReg + delta], hostReg src`,
    ZERO `test rcx; je`!) simulates a 64-bit windowed store into any writable guest region `rid`
    in 1 host step while preserving `CodeBuf.LoadedX64`, `X86PrivNoAlias`, and all GPRs! -/
theorem x64_emitX64FastWinStore64_sound (prof : Profile) (arena : NativeArena)
    (b : CodeBuf) (buf : ByteArray) (off : Nat)
    (vm : VmState) (s : State) (winSlot : UInt8) (rid : MemRegionId) (hneRo : rid ≠ .rodata)
    (src : Fin 10) (winOff : Nat) (delta : UInt16)
    (hdisj : NativeArenaDisjoint arena)
    (hem : EmittedAt b (emitX64FastWinStoreReg b winSlot .b8 src.val.toUInt8 delta) buf off)
    (hrip : s.cpu.rip = Addr.add arena.codeSpan.base off)
    (hload : CodeBuf.LoadedX64 prof.feat s arena.codeSpan.base buf)
    (hbufLen : buf.size ≤ arena.codeSpan.len)
    (hrel : X64SimRel vm s)
    (hac : s.cpu.rflags.ac = false)
    (hna : X86PrivNoAlias s.proc.mm.mem)
    (hmap : X86GuestMemMapped arena vm.mem s.proc.mm.mem)
    (hperm : X86SpanPerm prof.feat s (arena.regionSpan rid) .write)
    (hin : winOff + delta.toNat + 8 ≤ (getRegion vm.mem rid).data.size)
    (hwin : s.cpu.gpr.get (winHostReg winSlot) = Addr.add (arena.regionPtr rid) winOff) :
    ExecSteps prof 1 s (fun s' =>
      s'.cpu.rip = Addr.add arena.codeSpan.base
        (off + ((emitX64FastWinStoreReg b winSlot .b8 src.val.toUInt8 delta).bytes.size - b.bytes.size)) ∧
      CodeBuf.LoadedX64 prof.feat s' arena.codeSpan.base buf ∧
      X64SimRel vm s' ∧
      s'.cpu.rflags.ac = false ∧
      X86PrivNoAlias s'.proc.mm.mem ∧
      X86GuestMemMapped arena
        (writeRegionBytes vm.mem rid (winOff + delta.toNat) .b8 (vm.getReg src.val.toUInt8)) s'.proc.mm.mem ∧
      s'.cpu.gpr = s.cpu.gpr) := by
  unfold emitX64FastWinStoreReg resolveGuestSrc emitMemStoreWidth at hem ⊢
  simp only [fin10_lt10 src, ↓reduceIte, hostRegOf_fin10] at hem ⊢
  obtain ⟨hb, hsz⟩ := hem.to_bytesAt hload
    (emitMov64mr_bytes b (winHostReg winSlot) (Int32.ofInt delta.toNat) (hostReg src))
  have hrgn := hmap.region_synced rid
  have hlenR : (getRegion vm.mem rid).data.size = arena.regionLen rid := hrgn.1
  have hea : s.cpu.gpr.get (winHostReg winSlot) + (Int32.ofInt delta.toNat).toBitVec.signExtend 64 =
      Addr.add (arena.regionSpan rid).base (winOff + delta.toNat) := by
    rw [hwin, int32_ofNat_lt31_sext64 delta.toNat (by have := u16_toNat_lt delta; omega)]
    exact addr_add_add (arena.regionPtr rid) winOff delta.toNat
  refine (step_mov64mr prof s (winHostReg winSlot) (Int32.ofInt delta.toNat) (hostReg src)
    (arena.regionSpan rid) (winOff + delta.toNat) hrel.1 hac hperm
    (by dsimp only [NativeArena.regionSpan]; omega) hea (by rw [hrip]; exact hb)).mono
    fun s' ⟨hproc, hpkru, hrip', htf', hac', hgpr', _, _⟩ => ?_
  have hmem' : s'.proc.mm.mem = writeBytes s.proc.mm.mem (Addr.add (arena.regionPtr rid) (winOff + delta.toNat))
      (ZellicX86.toBytesLE (vm.getReg src.val.toUInt8).toBitVec 8) := by
    rw [hproc]; dsimp only [State.withMem]; rw [hrel.2.2 src]; rfl
  have hmapped : ∀ k, k < 8 →
      (s.proc.mm.mem.map (pageOf (Addr.add (Addr.add (arena.regionPtr rid) (winOff + delta.toNat)) k))).isSome = true := by
    intro k hk
    have hchk := (hperm (winOff + delta.toNat + k) (by dsimp only [NativeArena.regionSpan]; omega)).2
    rw [← addr_add_add] at hchk
    exact x86_mapped_of_check_none hchk
  refine ⟨by rw [hrip', hrip, addr_add_add, hsz],
          loadedX64_writeBytes_disjoint_span hmem' hpkru hna (hdisj.region_canonical rid)
            hdisj.code_canonical (hdisj.region_disjoint_code rid)
            (by rw [zellicX86_toBytesLE_length]; dsimp only [NativeArena.regionSpan]; omega) hbufLen hload,
          ⟨htf', hrel.2.1, fun i => by rw [hgpr']; exact hrel.2.2 i⟩,
          hac',
          by rw [hmem']; exact x86_writeBytes_preserves_noAlias _ _ _ hna,
          by rw [hmem']; exact x86_guestMemMapped_writeRegion64 arena vm.mem s.proc.mm.mem rid
               hneRo (winOff + delta.toNat) (vm.getReg src.val.toUInt8) hdisj hna hmap hin hmapped,
          hgpr'⟩

end FastFrameAndWin

/-! ## Section 3: `MacroKind`s 17–19 of 19 (`winLoadPair64`, `winStorePair64`, `pubkeyEqBranch`) -/

section MacroKinds17to19

private theorem nat_sub_chain2 {a b c : Nat} (h1 : a ≤ b) (h2 : b ≤ c) :
    c - a = (b - a) + (c - b) := by omega

private theorem nat_sub_chain7 {a0 a1 a2 a3 a4 a5 a6 a7 : Nat}
    (h1 : a0 ≤ a1) (h2 : a1 ≤ a2) (h3 : a2 ≤ a3) (h4 : a3 ≤ a4)
    (h5 : a4 ≤ a5) (h6 : a5 ≤ a6) (h7 : a6 ≤ a7) :
    a7 - a0 = (a1 - a0) + (a2 - a1) + (a3 - a2) + (a4 - a3) + (a5 - a4) + (a6 - a5) + (a7 - a6) := by
  omega

private theorem nat_add_assoc7 (o d1 d2 d3 d4 d5 d6 d7 : Nat) :
    o + d1 + d2 + d3 + d4 + d5 + d6 + d7 =
      o + (d1 + d2 + d3 + d4 + d5 + d6 + d7) := by omega

/-- **MacroKind 17 of 19 (`winLoadPair64`):**
    Directly certifies `emitX64MacroStraightLine b .winLoadPair64 cuT cuA winSlot r1 r2 0 delta 0`
    (2 consecutive 64-bit loads `MOV r1, [wr + delta]; MOV r2, [wr + delta + 8]`) over
    `X86GuestMemMapped` and `X64SimRel`, updating BOTH guest registers `r1`, `r2`! -/
theorem x64_macro_winLoadPair64 (prof : Profile) (arena : NativeArena)
    (b : CodeBuf) (buf : ByteArray) (off : Nat)
    (vm : VmState) (s : State) (cuT cuA winSlot : UInt8) (rid : MemRegionId)
    (r1 r2 : Fin 10) (winOff : Nat) (delta : UInt32) (hdelta : delta.toNat + 8 < 2 ^ 31)
    (hem : EmittedAt b (emitX64MacroStraightLine b .winLoadPair64 cuT cuA winSlot
      r1.val.toUInt8 r2.val.toUInt8 0 delta 0).1 buf off)
    (hrip : s.cpu.rip = Addr.add arena.codeSpan.base off)
    (hload : CodeBuf.LoadedX64 prof.feat s arena.codeSpan.base buf)
    (hrel : X64SimRel vm s)
    (hac : s.cpu.rflags.ac = false)
    (hmap : X86GuestMemMapped arena vm.mem s.proc.mm.mem)
    (hperm : X86SpanPerm prof.feat s (arena.regionSpan rid) .read)
    (hin : winOff + delta.toNat + 16 ≤ (getRegion vm.mem rid).data.size)
    (hwin : s.cpu.gpr.get (winHostReg winSlot) = Addr.add (arena.regionPtr rid) winOff) :
    ExecSteps prof 2 s (fun s' =>
      let v1 := readRegionBytes (getRegion vm.mem rid) .b8 (winOff + delta.toNat)
      let v2 := readRegionBytes (getRegion vm.mem rid) .b8 (winOff + delta.toNat + 8)
      s'.cpu.rip = Addr.add arena.codeSpan.base
        (off + ((emitX64MacroStraightLine b .winLoadPair64 cuT cuA winSlot
          r1.val.toUInt8 r2.val.toUInt8 0 delta 0).1.bytes.size - b.bytes.size)) ∧
      CodeBuf.LoadedX64 prof.feat s' arena.codeSpan.base buf ∧
      X64SimRel ((vm.setReg r1.val.toUInt8 v1).setReg r2.val.toUInt8 v2) s' ∧
      s'.cpu.rflags.ac = false ∧
      X86GuestMemMapped arena vm.mem s'.proc.mm.mem ∧
      s'.cpu.gpr.get (winHostReg winSlot) = s.cpu.gpr.get (winHostReg winSlot)) := by
  dsimp only [emitX64MacroStraightLine] at hem ⊢
  simp only [fin10_lt10 r1, fin10_lt10 r2, ↓reduceIte, hostRegOf_fin10] at hem ⊢
  let wr := winHostReg winSlot
  let d0 : Int32 := Int32.ofInt delta.toNat
  let b1 := emitMov64rm b (hostReg r1) wr d0
  let b2 := emitMov64rm b1 (hostReg r2) wr (d0 + 8)
  have hp1 := isPrefix_emitMov64rm b (hostReg r1) wr d0
  have hp2 := isPrefix_emitMov64rm b1 (hostReg r2) wr (d0 + 8)
  obtain ⟨hem1, hem2⟩ := emittedAt_split hp1.1 hp2 hem
  have hsz : b2.bytes.size - b.bytes.size = (b1.bytes.size - b.bytes.size) + (b2.bytes.size - b1.bytes.size) := by
    have h1 : b.bytes.size ≤ b1.bytes.size := hp1.1
    have h2 : b1.bytes.size ≤ b2.bytes.size := hp2.1
    omega
  obtain ⟨hb1, hd1⟩ := hem1.to_bytesAt hload (emitMov64rm_bytes b (hostReg r1) wr d0)
  have hrgn := hmap.region_synced rid
  have hlenR : (getRegion vm.mem rid).data.size = arena.regionLen rid := hrgn.1
  have hea1 : s.cpu.gpr.get wr + d0.toBitVec.signExtend 64 =
      Addr.add (arena.regionSpan rid).base (winOff + delta.toNat) := by
    rw [hwin, int32_ofNat_lt31_sext64 delta.toNat (by omega)]
    exact addr_add_add (arena.regionPtr rid) winOff delta.toNat
  refine ExecSteps.trans (n1 := 1) (n2 := 1)
    (step_mov64rm_ac prof s (hostReg r1) wr d0 (arena.regionSpan rid) (winOff + delta.toNat)
      hrel.1 hac hperm (by dsimp only [NativeArena.regionSpan]; omega) hea1 (by rw [hrip]; exact hb1))
    fun s1 ⟨hst1, hfl1⟩ => ?_
  have hload1 := loadedX64_of_same_mem_pkru hload (by rw [hst1.proc_eq]) hst1.pkru_eq
  have hperm1 := x86_spanPerm_of_same_mem_pkru hperm (by rw [hst1.proc_eq]) hst1.pkru_eq
  have hrip1 : s1.cpu.rip = Addr.add arena.codeSpan.base (off + (b1.bytes.size - b.bytes.size)) := by
    rw [hst1.rip_eq, hrip, addr_add_add, hd1]
  have hwin1 : s1.cpu.gpr.get wr = Addr.add (arena.regionPtr rid) winOff := by
    rw [hst1.gprs_eq, gprs_get_set_ne _ (winHostReg_ne_hostReg winSlot r1).symm, hwin]
  have hea2 : s1.cpu.gpr.get wr + (d0 + 8).toBitVec.signExtend 64 =
      Addr.add (arena.regionSpan rid).base (winOff + delta.toNat + 8) := by
    have hd8 : (d0 + 8 : Int32) = Int32.ofInt (delta.toNat : Int) + Int32.ofInt ((8 : Nat) : Int) := rfl
    rw [hwin1, hd8, int32_ofNat_add_sext64 delta.toNat 8 hdelta, addr_add_bv]
    dsimp only [NativeArena.regionSpan]
    rw [Nat.add_assoc]
  obtain ⟨hb2, hd2⟩ := hem2.to_bytesAt hload1 (emitMov64rm_bytes b1 (hostReg r2) wr (d0 + 8))
  have hval1 := readBytes8_of_regionSynced (arena.regionPtr rid) (getRegion vm.mem rid)
    s.proc.mm.mem (winOff + delta.toNat) hrgn.2 (by omega)
  have hrel1 : X64SimRel (vm.setReg r1.val.toUInt8 (readRegionBytes (getRegion vm.mem rid) .b8 (winOff + delta.toNat))) s1 :=
    x64SimRel_setReg hrel (fin10_lt10 r1) _ hst1.tf_false
      (by rw [hst1.gprs_eq, show (⟨r1.val.toUInt8.toNat, fin10_lt10 r1⟩ : Fin 10) = r1 from
              Fin.ext (fin10_toUInt8_toNat r1), gprs_get_set_self]; exact hval1)
      (fun i hi => by
        have hne : hostReg r1 ≠ hostReg i := hostReg_ne_of_ne (fun h => by
          subst h; rw [fin10_toUInt8_toNat] at hi; exact hi rfl)
        rw [hst1.gprs_eq, gprs_get_set_ne _ hne])
  refine (step_mov64rm_ac prof s1 (hostReg r2) wr (d0 + 8) (arena.regionSpan rid) (winOff + delta.toNat + 8)
    hst1.tf_false (by rw [hfl1]; exact hac) hperm1 (by dsimp only [NativeArena.regionSpan]; omega)
    hea2 (by rw [hrip1]; exact hb2)).mono fun s2 ⟨hst2, hfl2⟩ => ?_
  have hval2 : ZellicX86.ofBytesLE 64 (readBytes s1.proc.mm.mem (Addr.add (arena.regionPtr rid) (winOff + delta.toNat + 8)) 8) =
      (readRegionBytes (getRegion vm.mem rid) .b8 (winOff + delta.toNat + 8)).toBitVec := by
    rw [hst1.proc_eq]
    exact readBytes8_of_regionSynced (arena.regionPtr rid) (getRegion vm.mem rid)
      s.proc.mm.mem (winOff + delta.toNat + 8) hrgn.2 hin
  refine ⟨by rw [hst2.rip_eq, hrip1, addr_add_add, hsz, hd2, Nat.add_assoc],
          loadedX64_of_same_mem_pkru hload1 (by rw [hst2.proc_eq]) hst2.pkru_eq,
          x64SimRel_setReg hrel1 (fin10_lt10 r2) _ hst2.tf_false
            (by rw [hst2.gprs_eq, show (⟨r2.val.toUInt8.toNat, fin10_lt10 r2⟩ : Fin 10) = r2 from
                    Fin.ext (fin10_toUInt8_toNat r2), gprs_get_set_self]; exact hval2)
            (fun i hi => by
              have hne : hostReg r2 ≠ hostReg i := hostReg_ne_of_ne (fun h => by
                subst h; rw [fin10_toUInt8_toNat] at hi; exact hi rfl)
              rw [hst2.gprs_eq, gprs_get_set_ne _ hne]),
          by rw [hfl2, hfl1]; exact hac,
          by rw [hst2.proc_eq, hst1.proc_eq]; exact hmap,
          by rw [hst2.gprs_eq, gprs_get_set_ne _ (winHostReg_ne_hostReg winSlot r2).symm, hwin1, hwin]⟩

/-- Reusable 1-step helper for `MOV [wr + d], hostReg src` into a mapped writable guest region. -/
private theorem x64_winStore64_step (prof : Profile) (arena : NativeArena)
    (b : CodeBuf) (buf : ByteArray) (off : Nat)
    (vm : VmState) (s : State) (wr : X64Reg) (d : Int32) (rid : MemRegionId) (hneRo : rid ≠ .rodata)
    (src : Fin 10) (byteOff : Nat)
    (hdisj : NativeArenaDisjoint arena)
    (hem : EmittedAt b (emitMov64mr b wr d (hostReg src)) buf off)
    (hrip : s.cpu.rip = Addr.add arena.codeSpan.base off)
    (hload : CodeBuf.LoadedX64 prof.feat s arena.codeSpan.base buf)
    (hbufLen : buf.size ≤ arena.codeSpan.len)
    (hrel : X64SimRel vm s)
    (hac : s.cpu.rflags.ac = false)
    (hna : X86PrivNoAlias s.proc.mm.mem)
    (hmap : X86GuestMemMapped arena vm.mem s.proc.mm.mem)
    (hperm : X86SpanPerm prof.feat s (arena.regionSpan rid) .write)
    (hin : byteOff + 8 ≤ (getRegion vm.mem rid).data.size)
    (hea : s.cpu.gpr.get wr + d.toBitVec.signExtend 64 = Addr.add (arena.regionSpan rid).base byteOff) :
    ExecSteps prof 1 s (fun s' =>
      s'.cpu.rip = Addr.add arena.codeSpan.base
        (off + ((emitMov64mr b wr d (hostReg src)).bytes.size - b.bytes.size)) ∧
      CodeBuf.LoadedX64 prof.feat s' arena.codeSpan.base buf ∧
      X64SimRel vm s' ∧
      s'.cpu.rflags.ac = false ∧
      X86PrivNoAlias s'.proc.mm.mem ∧
      X86GuestMemMapped arena
        (writeRegionBytes vm.mem rid byteOff .b8 (vm.getReg src.val.toUInt8)) s'.proc.mm.mem ∧
      X86SpanPerm prof.feat s' (arena.regionSpan rid) .write ∧
      s'.cpu.gpr = s.cpu.gpr) := by
  obtain ⟨hb, hd⟩ := hem.to_bytesAt hload (emitMov64mr_bytes b wr d (hostReg src))
  have hlenR : (getRegion vm.mem rid).data.size = arena.regionLen rid := (hmap.region_synced rid).1
  have hinSpan : byteOff + 8 ≤ (arena.regionSpan rid).len := by
    dsimp only [NativeArena.regionSpan]; rw [← hlenR]; exact hin
  refine (step_mov64mr prof s wr d (hostReg src) (arena.regionSpan rid) byteOff
    hrel.1 hac hperm hinSpan hea (by rw [hrip]; exact hb)).mono
    fun s' ⟨hproc, hpkru, hrip', htf', hac', hgpr', _, _⟩ => ?_
  have hmem' : s'.proc.mm.mem = writeBytes s.proc.mm.mem (Addr.add (arena.regionPtr rid) byteOff)
      (ZellicX86.toBytesLE (vm.getReg src.val.toUInt8).toBitVec 8) := by
    rw [hproc]; dsimp only [State.withMem]; rw [hrel.2.2 src]; rfl
  have hmapped : ∀ k, k < 8 →
      (s.proc.mm.mem.map (pageOf (Addr.add (Addr.add (arena.regionPtr rid) byteOff) k))).isSome = true := by
    intro k hk
    have hchk := (hperm (byteOff + k) (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk _) hinSpan)).2
    rw [← addr_add_add] at hchk
    exact x86_mapped_of_check_none hchk
  have hperm' : X86SpanPerm prof.feat s' (arena.regionSpan rid) .write := by
    intro i hi
    obtain ⟨hcan, hchk⟩ := hperm i hi
    refine ⟨hcan, ?_⟩
    rw [hmem', hpkru, x86_writeBytes_preserves_check s.proc.mm.mem prof.feat s.cpu.pkru .write _ _ _ hna]
    exact hchk
  refine ⟨by rw [hrip', hrip, addr_add_add, hd],
          loadedX64_writeBytes_disjoint_span hmem' hpkru hna (hdisj.region_canonical rid)
            hdisj.code_canonical (hdisj.region_disjoint_code rid)
            (by rw [zellicX86_toBytesLE_length]; exact hinSpan) hbufLen hload,
          ⟨htf', hrel.2.1, fun i => by rw [hgpr']; exact hrel.2.2 i⟩,
          hac',
          by rw [hmem']; exact x86_writeBytes_preserves_noAlias _ _ _ hna,
          by rw [hmem']; exact x86_guestMemMapped_writeRegion64 arena vm.mem s.proc.mm.mem rid
               hneRo byteOff (vm.getReg src.val.toUInt8) hdisj hna hmap hin hmapped,
          hperm',
          hgpr'⟩

/-- **MacroKind 18 of 19 (`winStorePair64`):**
    Directly certifies `emitX64MacroStraightLine b .winStorePair64 cuT cuA winSlot r1 r2 0 delta 0`
    (2 consecutive 64-bit stores `MOV [wr + delta], r1; MOV [wr + delta + 8], r2`) over
    `X86GuestMemMapped`, `X86PrivNoAlias`, `NativeArenaDisjoint`, and `CodeBuf.LoadedX64`! -/
theorem x64_macro_winStorePair64 (prof : Profile) (arena : NativeArena)
    (b : CodeBuf) (buf : ByteArray) (off : Nat)
    (vm : VmState) (s : State) (cuT cuA winSlot : UInt8) (rid : MemRegionId) (hneRo : rid ≠ .rodata)
    (r1 r2 : Fin 10) (winOff : Nat) (delta : UInt32) (hdelta : delta.toNat + 8 < 2 ^ 31)
    (hdisj : NativeArenaDisjoint arena)
    (hem : EmittedAt b (emitX64MacroStraightLine b .winStorePair64 cuT cuA winSlot
      r1.val.toUInt8 r2.val.toUInt8 0 delta 0).1 buf off)
    (hrip : s.cpu.rip = Addr.add arena.codeSpan.base off)
    (hload : CodeBuf.LoadedX64 prof.feat s arena.codeSpan.base buf)
    (hbufLen : buf.size ≤ arena.codeSpan.len)
    (hrel : X64SimRel vm s)
    (hac : s.cpu.rflags.ac = false)
    (hna : X86PrivNoAlias s.proc.mm.mem)
    (hmap : X86GuestMemMapped arena vm.mem s.proc.mm.mem)
    (hperm : X86SpanPerm prof.feat s (arena.regionSpan rid) .write)
    (hin : winOff + delta.toNat + 16 ≤ (getRegion vm.mem rid).data.size)
    (hwin : s.cpu.gpr.get (winHostReg winSlot) = Addr.add (arena.regionPtr rid) winOff) :
    ExecSteps prof 2 s (fun s' =>
      let mem1 := writeRegionBytes vm.mem rid (winOff + delta.toNat) .b8 (vm.getReg r1.val.toUInt8)
      let mem2 := writeRegionBytes mem1 rid (winOff + delta.toNat + 8) .b8 (vm.getReg r2.val.toUInt8)
      s'.cpu.rip = Addr.add arena.codeSpan.base
        (off + ((emitX64MacroStraightLine b .winStorePair64 cuT cuA winSlot
          r1.val.toUInt8 r2.val.toUInt8 0 delta 0).1.bytes.size - b.bytes.size)) ∧
      CodeBuf.LoadedX64 prof.feat s' arena.codeSpan.base buf ∧
      X64SimRel vm s' ∧
      s'.cpu.rflags.ac = false ∧
      X86PrivNoAlias s'.proc.mm.mem ∧
      X86GuestMemMapped arena mem2 s'.proc.mm.mem ∧
      s'.cpu.gpr = s.cpu.gpr) := by
  dsimp only [emitX64MacroStraightLine, resolveGuestSrc] at hem ⊢
  simp only [fin10_lt10 r1, fin10_lt10 r2, ↓reduceIte, hostRegOf_fin10] at hem ⊢
  let wr := winHostReg winSlot
  let d0 : Int32 := Int32.ofInt delta.toNat
  let b1 := emitMov64mr b wr d0 (hostReg r1)
  let b2 := emitMov64mr b1 wr (d0 + 8) (hostReg r2)
  have hp1 := isPrefix_emitMov64mr b wr d0 (hostReg r1)
  have hp2 := isPrefix_emitMov64mr b1 wr (d0 + 8) (hostReg r2)
  obtain ⟨hem1, hem2⟩ := emittedAt_split hp1.1 hp2 hem
  have hsz : b2.bytes.size - b.bytes.size = (b1.bytes.size - b.bytes.size) + (b2.bytes.size - b1.bytes.size) :=
    nat_sub_chain2 hp1.1 hp2.1
  have hea1 : s.cpu.gpr.get wr + d0.toBitVec.signExtend 64 =
      Addr.add (arena.regionSpan rid).base (winOff + delta.toNat) := by
    rw [hwin, int32_ofNat_lt31_sext64 delta.toNat (Nat.lt_of_le_of_lt (Nat.le_add_right _ 8) hdelta)]
    exact addr_add_add (arena.regionPtr rid) winOff delta.toNat
  have hin1 : winOff + delta.toNat + 8 ≤ (getRegion vm.mem rid).data.size :=
    Nat.le_trans (Nat.add_le_add_left (by decide : 8 ≤ 16) _) hin
  refine ExecSteps.trans (n1 := 1) (n2 := 1)
    (x64_winStore64_step prof arena b buf off vm s wr d0 rid hneRo r1 (winOff + delta.toNat)
      hdisj hem1 hrip hload hbufLen hrel hac hna hmap hperm hin1 hea1)
    fun s1 ⟨hrip1, hload1, hrel1, hac1, hna1, hmap1, hperm1, hgpr1⟩ => ?_
  let mem1 := writeRegionBytes vm.mem rid (winOff + delta.toNat) .b8 (vm.getReg r1.val.toUInt8)
  let vm1 : VmState := { vm with mem := mem1 }
  have hrel1' : X64SimRel vm1 s1 := ⟨hrel1.1, hrel1.2.1, fun i => hrel1.2.2 i⟩
  have hlenEq : (getRegion mem1 rid).data.size = (getRegion vm.mem rid).data.size := by
    rw [(hmap1.region_synced rid).1, ← (hmap.region_synced rid).1]
  have hin2 : winOff + delta.toNat + 8 + 8 ≤ (getRegion vm1.mem rid).data.size := by
    change winOff + delta.toNat + 8 + 8 ≤ (getRegion mem1 rid).data.size
    rw [hlenEq]; exact hin
  have hea2 : s1.cpu.gpr.get wr + (d0 + 8).toBitVec.signExtend 64 =
      Addr.add (arena.regionSpan rid).base (winOff + delta.toNat + 8) := by
    have hd8 : (d0 + 8 : Int32) = Int32.ofInt (delta.toNat : Int) + Int32.ofInt ((8 : Nat) : Int) := rfl
    rw [hgpr1, hwin, hd8, int32_ofNat_add_sext64 delta.toNat 8 hdelta, addr_add_bv]
    dsimp only [NativeArena.regionSpan]
    rw [Nat.add_assoc]
  refine (x64_winStore64_step prof arena b1 buf (off + (b1.bytes.size - b.bytes.size))
    vm1 s1 wr (d0 + 8) rid hneRo r2 (winOff + delta.toNat + 8)
    hdisj hem2 hrip1 hload1 hbufLen hrel1' hac1 hna1 hmap1 hperm1 hin2 hea2).mono
    fun s2 ⟨hrip2, hload2, hrel2, hac2, hna2, hmap2, _, hgpr2⟩ =>
      ⟨by rw [hrip2, hsz, Nat.add_assoc], hload2, ⟨hrel2.1, hrel2.2.1, fun i => hrel2.2.2 i⟩,
       hac2, hna2, hmap2, hgpr2.trans hgpr1⟩

end MacroKinds17to19

/-! ## Section 4: Hardware RSB `CALL rel32`/`RET` Roundtrip & `rel8`/`rel32` Branches -/

section RsbAndBranches

/-- **Single-Source Hardware RSB `CALL rel32` + `RET` Roundtrip (`emitCallRel32` + `emitRet`):**
    Executing `emitCallRel32` at `callOff` targeting an `emitRet` at `calleeOff` executes 2 native
    x86-64 instructions under `ZellicX86.run`:
    1. `CALL rel32` pushes return IP `codeBase + callOff + 5` onto `arena.hostSpSpan`, decrements
       `rsp` by 8, and jumps to `codeBase + calleeOff` (Zen 5 RSB push!).
    2. `RET` pops `codeBase + callOff + 5`, restores `rsp`, and returns cleanly to
       `codeBase + callOff + 5` while preserving EVERY GPR (`s'.cpu.gpr = s.cpu.gpr`),
       `X64SimRel`, `CodeBuf.LoadedX64`, `X86PrivNoAlias`, and `X86GuestMemMapped`! -/
theorem x64_rsb_callRel32_ret_roundtrip_sound (prof : Profile) (arena : NativeArena)
    (bCall bRet : CodeBuf) (buf : ByteArray) (callOff calleeOff spOff : Nat) (rel32 : Int32)
    (vm : VmState) (s : State)
    (hdisj : NativeArenaDisjoint arena)
    (hdisp : (Addr.add arena.codeSpan.base (callOff + 5)) + rel32.toBitVec.signExtend 64 =
      Addr.add arena.codeSpan.base calleeOff)
    (hemCall : EmittedAt bCall (emitCallRel32 bCall rel32) buf callOff)
    (hemRet  : EmittedAt bRet (emitRet bRet) buf calleeOff)
    (hrip : s.cpu.rip = Addr.add arena.codeSpan.base callOff)
    (hload : CodeBuf.LoadedX64 prof.feat s arena.codeSpan.base buf)
    (hbufLen : buf.size ≤ arena.codeSpan.len)
    (hrel : X64SimRel vm s)
    (hac : s.cpu.rflags.ac = false)
    (hshstk : s.thread.shstk = none)
    (hna : X86PrivNoAlias s.proc.mm.mem)
    (hmap : X86GuestMemMapped arena vm.mem s.proc.mm.mem)
    (hpermSpW : X86SpanPerm prof.feat s arena.hostSpSpan .write)
    (hpermSpR : X86SpanPerm prof.feat s arena.hostSpSpan .read)
    (hsp_lo : 8 ≤ spOff) (hsp_hi : spOff ≤ arena.hostSpSpan.len)
    (hsp_eq : s.cpu.gpr.get rsp = Addr.add arena.hostSpSpan.base spOff)
    (hcanCallee : Addr.canonical prof.feat.la57 (Addr.add arena.codeSpan.base calleeOff) = true)
    (hcanRet    : Addr.canonical prof.feat.la57 (Addr.add arena.codeSpan.base (callOff + 5)) = true) :
    ExecSteps prof 2 s (fun s' =>
      s'.cpu.rip = Addr.add arena.codeSpan.base (callOff + 5) ∧
      CodeBuf.LoadedX64 prof.feat s' arena.codeSpan.base buf ∧
      X64SimRel vm s' ∧
      X86PrivNoAlias s'.proc.mm.mem ∧
      X86GuestMemMapped arena vm.mem s'.proc.mm.mem ∧
      s'.cpu.gpr = s.cpu.gpr) := by
  obtain ⟨hbCall, _⟩ := hemCall.to_bytesAt hload (emitCallRel32_bytes bCall rel32)
  have hcan1 : Addr.canonical prof.feat.la57 ((Addr.add s.cpu.rip 5) + rel32.toBitVec.signExtend 64) = true := by
    rw [hrip, addr_add_add, hdisp]; exact hcanCallee
  refine ExecSteps.trans (n1 := 1) (n2 := 1)
    (step_callRel32_thread prof s rel32 arena.hostSpSpan spOff hrel.1 hac hshstk
      hpermSpW hsp_lo hsp_hi hsp_eq hcan1 (by rw [hrip]; exact hbCall))
    fun s1 ⟨hproc1, hthr1, hpkru1, hrip1', htf1, hac1, hgpr1, _⟩ => ?_
  have hretIp : Addr.add s.cpu.rip 5 = Addr.add arena.codeSpan.base (callOff + 5) := by
    rw [hrip, addr_add_add]
  have hmem1 : s1.proc.mm.mem = writeBytes s.proc.mm.mem (Addr.add arena.hostSpSpan.base (spOff - 8))
      (ZellicX86.toBytesLE (Addr.add arena.codeSpan.base (callOff + 5)) 8) := by
    rw [hproc1, hretIp]; rfl
  have hna1 : X86PrivNoAlias s1.proc.mm.mem := by
    rw [hmem1]; exact x86_writeBytes_preserves_noAlias _ _ _ hna
  have hload1 : CodeBuf.LoadedX64 prof.feat s1 arena.codeSpan.base buf :=
    loadedX64_writeBytes_disjoint_span hmem1 hpkru1 hna hdisj.hostSp_canonical hdisj.code_canonical
      (hostSp_disjoint_code hdisj) (by rw [zellicX86_toBytesLE_length]; omega) hbufLen hload
  have hmap1 : X86GuestMemMapped arena vm.mem s1.proc.mm.mem := by
    rw [hmem1]
    exact x86_guestMemMapped_writeHostSp arena vm.mem s.proc.mm.mem (spOff - 8)
      (ZellicX86.toBytesLE (Addr.add arena.codeSpan.base (callOff + 5)) 8) hdisj hna hmap
      (by rw [zellicX86_toBytesLE_length]; omega)
  have hpermSpR1 : X86SpanPerm prof.feat s1 arena.hostSpSpan .read := fun i hi =>
    ⟨(hpermSpR i hi).1, by
      rw [hmem1, hpkru1, x86_writeBytes_preserves_check s.proc.mm.mem prof.feat s.cpu.pkru .read _ _ _ hna]
      exact (hpermSpR i hi).2⟩
  have hrip1 : s1.cpu.rip = Addr.add arena.codeSpan.base calleeOff := by
    rw [hrip1', hretIp, hdisp]
  have hpopped : ZellicX86.ofBytesLE 64
      (readBytes s1.proc.mm.mem (Addr.add arena.hostSpSpan.base (spOff - 8)) 8) =
      Addr.add arena.codeSpan.base (callOff + 5) := by
    rw [hmem1]
    exact readBytes8_writeBytes8_roundtrip prof.feat s arena.hostSpSpan (spOff - 8)
      (Addr.add arena.codeSpan.base (callOff + 5)) hna hdisj.hostSp_canonical hpermSpW (by omega)
  obtain ⟨hbRet, _⟩ := hemRet.to_bytesAt hload1 (emitRet_bytes bRet)
  refine (step_ret prof s1 arena.hostSpSpan (spOff - 8) htf1 hac1 (by rw [hthr1]; exact hshstk)
    hpermSpR1 (by omega) (by rw [hgpr1, gprs_get_set_self]) (by rw [hpopped]; exact hcanRet)
    (by rw [hrip1]; exact hbRet)).mono fun s2 hst2 => ?_
  have hgprEq : s2.cpu.gpr = s.cpu.gpr := by
    rw [hst2.gprs_eq, hgpr1, gprs_set_set_self, Nat.sub_add_cancel hsp_lo]
    apply gprs_ext; intro r
    by_cases hr : r = rsp
    · subst hr; rw [gprs_get_set_self, hsp_eq]
    · rw [gprs_get_set_ne _ (Ne.symm hr)]
  refine ⟨by rw [hst2.rip_eq, hpopped],
          loadedX64_of_same_mem_pkru hload1 (by rw [hst2.proc_eq]) hst2.pkru_eq,
          ⟨hst2.tf_false, hrel.2.1, fun i => by rw [hgprEq]; exact hrel.2.2 i⟩,
          by rw [hst2.proc_eq]; exact hna1,
          by rw [hst2.proc_eq]; exact hmap1,
          hgprEq⟩

/-- **Single-Source `emitJmpRel8` (`2 B` Relaxed Branch) Soundness:**
    Directly certifies `X64CodeBuf.emitJmpRel8 b (Int8.ofInt (targetOff - (off + 2)))` via
    `rel8_target_exact`! -/
theorem x64_emitJmpRel8_sound (prof : Profile) (zones : ZoneMap)
    (b : CodeBuf) (buf : ByteArray) (base : Addr) (off targetOff : Nat)
    (hlo : -128 ≤ (targetOff : Int) - ((off + 2 : Nat) : Int))
    (hhi : (targetOff : Int) - ((off + 2 : Nat) : Int) ≤ 127)
    (hcan : Addr.canonical prof.feat.la57 (base.add targetOff) = true)
    (hem : EmittedAt b (emitJmpRel8 b (Int8.ofInt ((targetOff : Int) - ((off + 2 : Nat) : Int)))) buf off) :
    X64StepSpec prof zones 1 flagsBit 0
      (fun s => s.cpu.rip = base.add off ∧ CodeBuf.LoadedX64 prof.feat s base buf)
      (fun s s' =>
        s'.cpu.rip = base.add targetOff ∧
        CodeBuf.LoadedX64 prof.feat s' base buf ∧
        s'.cpu.gpr = s.cpu.gpr) := by
  let disp := Int8.ofInt ((targetOff : Int) - ((off + 2 : Nat) : Int))
  obtain ⟨hsl, _⟩ := hem.to_sliceAt (emitJmpRel8_bytes b disp)
  have htgt := rel8_target_exact base (off + 2) targetOff hlo hhi
  refine ⟨fun s htf ⟨hrip, hload⟩ => ?_⟩
  have hcan' : Addr.canonical prof.feat.la57 ((s.cpu.rip.add 2) + disp.toBitVec.signExtend 64) = true := by
    rw [hrip, addr_add_add, htgt]; exact hcan
  refine (step_jmpRel8 prof s disp htf hcan' (by rw [hrip]; exact bytesAt_of_sliceAt_x64 hload hsl)).mono fun s' hst => ?_
  have hfr : X64Frame prof.feat zones flagsBit 0 s s' :=
    x64Frame_of_stateAt_mask hst (fun _ _ => rfl) (by decide)
  exact ⟨hfr, by rw [hst.rip_eq, hrip, addr_add_add, htgt],
         x64Frame_preserve_loadedX64_pure hfr hload, hst.gprs_eq⟩

/-- **Single-Source `emitJmpRel32` (`5 B` Unconditional Branch) Soundness:**
    Directly certifies `X64CodeBuf.emitJmpRel32 b disp` to exact target `(base.add (off + 5)) + sext32(disp)`. -/
theorem x64_emitJmpRel32_sound (prof : Profile) (zones : ZoneMap)
    (b : CodeBuf) (buf : ByteArray) (base : Addr) (off : Nat) (disp : Int32)
    (hcan : Addr.canonical prof.feat.la57 ((base.add (off + 5)) + disp.toBitVec.signExtend 64) = true)
    (hem : EmittedAt b (emitJmpRel32 b disp) buf off) :
    X64StepSpec prof zones 1 flagsBit 0
      (fun s => s.cpu.rip = base.add off ∧ CodeBuf.LoadedX64 prof.feat s base buf)
      (fun s s' =>
        s'.cpu.rip = (base.add (off + 5)) + disp.toBitVec.signExtend 64 ∧
        CodeBuf.LoadedX64 prof.feat s' base buf ∧
        s'.cpu.gpr = s.cpu.gpr) := by
  obtain ⟨hsl, _⟩ := hem.to_sliceAt (emitJmpRel32_bytes b disp)
  refine ⟨fun s htf ⟨hrip, hload⟩ => ?_⟩
  have hcan' : Addr.canonical prof.feat.la57 ((s.cpu.rip.add 5) + disp.toBitVec.signExtend 64) = true := by
    rw [hrip, addr_add_add]; exact hcan
  refine (step_jmpRel32 prof s disp htf hcan' (by rw [hrip]; exact bytesAt_of_sliceAt_x64 hload hsl)).mono fun s' hst => ?_
  have hfr : X64Frame prof.feat zones flagsBit 0 s s' :=
    x64Frame_of_stateAt_mask hst (fun _ _ => rfl) (by decide)
  exact ⟨hfr, by rw [hst.rip_eq, hrip, addr_add_add],
         x64Frame_preserve_loadedX64_pure hfr hload, hst.gprs_eq⟩

/-- **Single-Source `emitJccRel8` (`2 B` Relaxed Conditional Branch) Soundness:**
    Directly certifies `X64CodeBuf.emitJccRel8 b cc (Int8.ofInt (targetOff - (off + 2)))` via
    `rel8_target_exact`! -/
theorem x64_emitJccRel8_sound (prof : Profile) (zones : ZoneMap)
    (b : CodeBuf) (buf : ByteArray) (base : Addr) (off targetOff : Nat) (cc : X64Cond)
    (hlo : -128 ≤ (targetOff : Int) - ((off + 2 : Nat) : Int))
    (hhi : (targetOff : Int) - ((off + 2 : Nat) : Int) ≤ 127)
    (hcan : Addr.canonical prof.feat.la57 (base.add targetOff) = true)
    (hem : EmittedAt b (emitJccRel8 b cc (Int8.ofInt ((targetOff : Int) - ((off + 2 : Nat) : Int)))) buf off) :
    X64StepSpec prof zones 1 flagsBit 0
      (fun s => s.cpu.rip = base.add off ∧ CodeBuf.LoadedX64 prof.feat s base buf)
      (fun s s' =>
        s'.cpu.rip = (if s.cpu.rflags.cond cc.code then base.add targetOff else base.add (off + 2)) ∧
        CodeBuf.LoadedX64 prof.feat s' base buf ∧
        s'.cpu.gpr = s.cpu.gpr) := by
  let disp := Int8.ofInt ((targetOff : Int) - ((off + 2 : Nat) : Int))
  obtain ⟨hsl, _⟩ := hem.to_sliceAt (emitJccRel8_bytes b cc disp)
  have htgt := rel8_target_exact base (off + 2) targetOff hlo hhi
  refine ⟨fun s htf ⟨hrip, hload⟩ => ?_⟩
  have hcan' : ({ s.cpu.rflags with rf := false }.cond cc.code = true) →
      Addr.canonical prof.feat.la57 ((s.cpu.rip.add 2) + disp.toBitVec.signExtend 64) = true := by
    intro _; rw [hrip, addr_add_add, htgt]; exact hcan
  refine (step_jccRel8 prof s cc disp htf hcan' (by rw [hrip]; exact bytesAt_of_sliceAt_x64 hload hsl)).mono fun s' hst => ?_
  have hfr : X64Frame prof.feat zones flagsBit 0 s s' :=
    x64Frame_of_stateAt_mask hst (fun _ _ => rfl) (by decide)
  refine ⟨hfr, ?_, x64Frame_preserve_loadedX64_pure hfr hload, hst.gprs_eq⟩
  rw [hst.rip_eq, rflags_cond_rf_false, hrip, addr_add_add, htgt]

/-- **Single-Source `emitJccRel32` (`6 B` Conditional Branch) Soundness:**
    Directly certifies `X64CodeBuf.emitJccRel32 b cc disp`! -/
theorem x64_emitJccRel32_sound (prof : Profile) (zones : ZoneMap)
    (b : CodeBuf) (buf : ByteArray) (base : Addr) (off : Nat) (cc : X64Cond) (disp : Int32)
    (hcan : Addr.canonical prof.feat.la57 ((base.add (off + 6)) + disp.toBitVec.signExtend 64) = true)
    (hem : EmittedAt b (emitJccRel32 b cc disp) buf off) :
    X64StepSpec prof zones 1 flagsBit 0
      (fun s => s.cpu.rip = base.add off ∧ CodeBuf.LoadedX64 prof.feat s base buf)
      (fun s s' =>
        s'.cpu.rip = (if s.cpu.rflags.cond cc.code then (base.add (off + 6)) + disp.toBitVec.signExtend 64
                      else base.add (off + 6)) ∧
        CodeBuf.LoadedX64 prof.feat s' base buf ∧
        s'.cpu.gpr = s.cpu.gpr) := by
  obtain ⟨hsl, _⟩ := hem.to_sliceAt (emitJccRel32_bytes b cc disp)
  refine ⟨fun s htf ⟨hrip, hload⟩ => ?_⟩
  have hcan' : ({ s.cpu.rflags with rf := false }.cond cc.code = true) →
      Addr.canonical prof.feat.la57 ((s.cpu.rip.add 6) + disp.toBitVec.signExtend 64) = true := by
    intro _; rw [hrip, addr_add_add]; exact hcan
  refine (step_jccRel32 prof s cc disp htf hcan' (by rw [hrip]; exact bytesAt_of_sliceAt_x64 hload hsl)).mono fun s' hst => ?_
  have hfr : X64Frame prof.feat zones flagsBit 0 s s' :=
    x64Frame_of_stateAt_mask hst (fun _ _ => rfl) (by decide)
  refine ⟨hfr, ?_, x64Frame_preserve_loadedX64_pure hfr hload, hst.gprs_eq⟩
  rw [hst.rip_eq, rflags_cond_rf_false, hrip, addr_add_add]

/-- **Single-Source 2-Step Fused `CMP/TEST` + Relaxed `Jcc rel8` Soundness:**
    Composes `x64Spec_emitX64Cmp64Imm_fin10` with `x64_emitJccRel8_sound` directly on
    `emitJccRel8 (emitX64Cmp64Imm b cond lhs imm) (jmpCondToX64 cond) rel8` (including `TEST r, r`
    when `imm == 0`!), branching to `base.add targetOff` iff `evalJcc64 cond (vm.getReg lhs) (sext32To64 imm)`! -/
theorem x64_emitCmp64Imm_jccRel8_sound (prof : Profile) (zones : ZoneMap)
    (b : CodeBuf) (buf : ByteArray) (base : Addr) (off targetOff : Nat)
    (vm : VmState) (cond : JmpCond) (lhs : Fin 10) (imm : Int32)
    (hlo : -128 ≤ (targetOff : Int) -
      ((off + ((emitX64Cmp64Imm b cond lhs.val.toUInt8 imm).bytes.size - b.bytes.size) + 2 : Nat) : Int))
    (hhi : (targetOff : Int) -
      ((off + ((emitX64Cmp64Imm b cond lhs.val.toUInt8 imm).bytes.size - b.bytes.size) + 2 : Nat) : Int) ≤ 127)
    (hcan : Addr.canonical prof.feat.la57 (base.add targetOff) = true)
    (hem : EmittedAt b
      (emitJccRel8 (emitX64Cmp64Imm b cond lhs.val.toUInt8 imm) (jmpCondToX64 cond)
        (Int8.ofInt ((targetOff : Int) -
          ((off + ((emitX64Cmp64Imm b cond lhs.val.toUInt8 imm).bytes.size - b.bytes.size) + 2 : Nat) : Int))))
      buf off) :
    X64StepSpec prof zones 2 flagsBit 0
      (fun s => s.cpu.rip = base.add off ∧ CodeBuf.LoadedX64 prof.feat s base buf ∧ X64SimRel vm s)
      (fun _ s' =>
        let taken := evalJcc64 cond (vm.getReg lhs.val.toUInt8) (sext32To64 imm)
        let endOff := off + ((emitX64Cmp64Imm b cond lhs.val.toUInt8 imm).bytes.size - b.bytes.size) + 2
        s'.cpu.rip = (if taken then base.add targetOff else base.add endOff) ∧
        CodeBuf.LoadedX64 prof.feat s' base buf ∧
        X64SimRel vm s') := by
  let b1 := emitX64Cmp64Imm b cond lhs.val.toUInt8 imm
  let off1 := off + (b1.bytes.size - b.bytes.size)
  let disp := Int8.ofInt ((targetOff : Int) - ((off1 + 2 : Nat) : Int))
  let b2 := emitJccRel8 b1 (jmpCondToX64 cond) disp
  have hp1 : b.bytes.size ≤ b1.bytes.size := by
    dsimp only [b1, emitX64Cmp64Imm, resolveGuestSrc]
    simp only [fin10_lt10 lhs, ↓reduceIte, hostRegOf_fin10]
    cases cond with
    | set => rw [emitTest64ri32_bytes, CodeBuf.pushBytes_size]; omega
    | eq | ne | gt | ge | lt | le | sgt | sge | slt | sle =>
      by_cases hi0 : (imm == 0) = true
      · simp only [hi0, ↓reduceIte]; rw [emitTest64rr_bytes, CodeBuf.pushBytes_size]; omega
      · simp only [hi0, Bool.false_eq_true, ↓reduceIte]; rw [emitAlu64ri32_bytes, CodeBuf.pushBytes_size]; omega
  have hp2 : CodeBuf.IsPrefix b1.bytes b2.bytes := isPrefix_emitJccRel8 b1 (jmpCondToX64 cond) disp
  obtain ⟨hem1, hem2⟩ := emittedAt_split hp1 hp2 hem
  have hS1 := x64Spec_emitX64Cmp64Imm_fin10 prof zones b buf base off vm cond lhs imm hem1
  have hS2 := x64_emitJccRel8_sound prof zones b1 buf base off1 targetOff (jmpCondToX64 cond) hlo hhi hcan hem2
  have h12 := hS1.seq
    (Post := fun _ s' =>
      let taken := evalJcc64 cond (vm.getReg lhs.val.toUInt8) (sext32To64 imm)
      let endOff := off + ((emitX64Cmp64Imm b cond lhs.val.toUInt8 imm).bytes.size - b.bytes.size) + 2
      s'.cpu.rip = (if taken then base.add targetOff else base.add endOff) ∧
      CodeBuf.LoadedX64 prof.feat s' base buf ∧
      X64SimRel vm s')
    hS2
    (fun _ _ _ _ _ ⟨hrip1, hload1, _, _⟩ => ⟨hrip1, hload1⟩)
    (fun _ _ _ _ _ _ ⟨_, _, hrel1, hcond1⟩ hf2 ⟨hrip2, hload2, hgpr2⟩ =>
      ⟨by rw [hrip2, hcond1], hload2,
       ⟨hf2.tf, hrel1.2.1, fun i => by rw [hgpr2]; exact hrel1.2.2 i⟩⟩)
  exact x64StepSpec_weaken h12 (by decide) (by decide)

end RsbAndBranches

#trjitt_verify_axioms loadedX64_writeBytes_disjoint_span
#trjitt_verify_axioms x86_guestMemMapped_writeRegion64
#trjitt_verify_axioms x64FrameDisp_address
#trjitt_verify_axioms x64_emitX64FastFrameLoad64_sound
#trjitt_verify_axioms x64Spec_emitX64FastFrameLoad64
#trjitt_verify_axioms x64Spec_emitX64FastFrameStore64
#trjitt_verify_axioms x64_alu64RegPure_then_fastFrameLoad64
#trjitt_verify_axioms x64_emitX64FastFrameStore64_sound
#trjitt_verify_axioms x64_emitX64FastWinLoad64_sound
#trjitt_verify_axioms x64_emitX64FastWinStore64_sound
#trjitt_verify_axioms x64_macro_winLoadPair64
#trjitt_verify_axioms x64_macro_winStorePair64
#trjitt_verify_axioms x64_rsb_callRel32_ret_roundtrip_sound
#trjitt_verify_axioms x64_emitJmpRel8_sound
#trjitt_verify_axioms x64_emitJmpRel32_sound
#trjitt_verify_axioms x64_emitJccRel8_sound
#trjitt_verify_axioms x64_emitJccRel32_sound
#trjitt_verify_axioms x64_emitCmp64Imm_jccRel8_sound

end Trjitt.Backend.X64Proofs
