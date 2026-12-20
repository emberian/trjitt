import Trjitt.AxiomGate
import Trjitt.Sbpf
import Trjitt.SbpfSem
import Trjitt.Ir.PackedIr
import Trjitt.Backend.MachPlan
import Trjitt.Backend.VerifiedTarget
import Trjitt.Backend.BitVecBridges
import Trjitt.Backend.X64IsaLemmas
import Trjitt.Backend.X64CodeBuf
import Trjitt.Backend.X64EmitOps
import Trjitt.Backend.X64Emit
import Trjitt.Emit.ConstDiv
import Trjitt.Tactics.FrameSpec

/-!
# Single-Source Zen 5 x86-64 Verification Base (`Trjitt.Backend.X64ProofBase`)

Pure-kernel (`0 sorry`, `0 bv_decide`, `0 native_decide`, `0` mirror emitters, strictly standard
Lean axioms `[propext, Classical.choice, Quot.sound]` gated by `#trjitt_verify_axioms`)
`ZellicX86` `X64StepSpec` foundations, `applyX64Rel32Fixups`/`rel8` resolution, `push`/`pop`,
compact immediate/sign-extend/LDDW, all 6 `EndianKind`s, pure ALU64 register & immediate
`IMUL`, and Granlund-Montgomery `ConstDiv` (`Udiv64Magic` + `Udiv32Magic`) proofs proved
**directly on the exact production `CodeBuf` emitters** in `Trjitt.Backend.X64CodeBuf`,
`Trjitt.Backend.X64EmitOps`, and `Trjitt.Backend.X64Emit`.
-/

namespace Trjitt.Backend.X64Proofs

open BitVec
open ZellicX86
open ZellicX86.Decode
open Trjitt.Sbpf
open Trjitt.Ir
open Trjitt.Tactics
open Trjitt.Tactics.ZellicX86Sim
open Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Encoder
open Trjitt.Emit.X64Step
open Trjitt.Emit.X64Stepper
open Trjitt.Emit.ConstDiv
open Trjitt.Emit.MemAndCallSim
open Trjitt.Backend
open Trjitt.Backend.BitVecBridges
open Trjitt.Backend.X64IsaLemmas
open Trjitt.Backend.X64CodeBuf
open Trjitt.Backend.X64EmitOps
open Trjitt.Backend.X64Emit

/-! ## Section 1: Single-Source `EmittedAt`, Fixup Resolution, & Atomic `X64StepSpec` Builders -/

section CodeBufAndFixups

/-- Single-source code placement predicate: the exact bytes appended by transforming `b` into `b'`
    reside verbatim at byte offset `off` inside the host image `buf`. Works identically before
    fixup resolution (`IsPrefix`), after `applyX64Rel32Fixups`, and at remapped offsets after
    `finalizeX64CodeBuf` `rel8` branch relaxation. -/
def EmittedAt (b b' : CodeBuf) (buf : ByteArray) (off : Nat) : Prop :=
  b.bytes.size ≤ b'.bytes.size ∧
  off + (b'.bytes.size - b.bytes.size) ≤ buf.size ∧
  ∀ i, i < b'.bytes.size - b.bytes.size →
    buf.get! (off + i) = b'.bytes.get! (b.bytes.size + i)

theorem EmittedAt.of_isPrefix {b b' : CodeBuf} {buf : ByteArray}
    (hle : b.bytes.size ≤ b'.bytes.size)
    (hpre : CodeBuf.IsPrefix b'.bytes buf) :
    EmittedAt b b' buf b.bytes.size :=
  ⟨hle, by have := hpre.1; omega, fun i hi => hpre.2 (b.bytes.size + i) (by omega)⟩

theorem EmittedAt.of_sliceAt_eq {b b' : CodeBuf} {buf : ByteArray} {off : Nat} {bs : List UInt8}
    (heq : b'.bytes = CodeBuf.pushBytes b.bytes bs)
    (hs : CodeBuf.SliceAt buf off bs) :
    EmittedAt b b' buf off := by
  have hsz : b'.bytes.size = b.bytes.size + bs.length := by
    rw [heq, CodeBuf.pushBytes_size]
  have hsub : b'.bytes.size - b.bytes.size = bs.length := by omega
  have hsb' : CodeBuf.SliceAt b'.bytes b.bytes.size bs := by
    rw [heq]; exact CodeBuf.sliceAt_pushBytes b.bytes bs
  refine ⟨by omega, by rw [hsub]; exact hs.1, fun i hi => ?_⟩
  have hi' : i < bs.length := by omega
  rw [hs.2 i hi', hsb'.2 i hi']

/-- Transfer an `EmittedAt` placement across `X64Emit.applyX64Rel32Fixups` whenever the emitted
    byte span is disjoint from every 4-byte fixup slot in `cb.fixups`. -/
theorem EmittedAt.of_applyX64Rel32Fixups {b b' cb : CodeBuf}
    (targetOffs : Array UInt32) (pcTableId : UInt32) {bs : List UInt8}
    (heq : b'.bytes = CodeBuf.pushBytes b.bytes bs)
    (hpre : CodeBuf.IsPrefix b'.bytes cb.bytes)
    (hdisj : ∀ f ∈ cb.fixups.toList,
      f.1.toNat + 4 ≤ b.bytes.size ∨ b.bytes.size + bs.length ≤ f.1.toNat) :
    EmittedAt b b' (applyX64Rel32Fixups cb targetOffs pcTableId) b.bytes.size := by
  have hs0 : CodeBuf.SliceAt b'.bytes b.bytes.size bs := by
    rw [heq]; exact CodeBuf.sliceAt_pushBytes b.bytes bs
  have hs1 : CodeBuf.SliceAt cb.bytes b.bytes.size bs := CodeBuf.sliceAt_mono hpre hs0
  have hs2 : CodeBuf.SliceAt (applyX64Rel32Fixups cb targetOffs pcTableId) b.bytes.size bs :=
    sliceAt_applyX64Rel32Fixups_disjoint cb targetOffs pcTableId b.bytes.size bs hs1 hdisj
  exact EmittedAt.of_sliceAt_eq heq hs2

/-- Extract `CodeBuf.SliceAt` and exact byte delta directly from `EmittedAt`. -/
theorem EmittedAt.to_sliceAt {b b' : CodeBuf} {buf : ByteArray} {off : Nat} {bs : List Byte}
    (hem : EmittedAt b b' buf off)
    (heq : b'.bytes = CodeBuf.pushBytes b.bytes (bs.map byteToU8)) :
    CodeBuf.SliceAt buf off (bs.map byteToU8) ∧ b'.bytes.size - b.bytes.size = bs.length := by
  have hsz : b'.bytes.size = b.bytes.size + bs.length := by
    rw [heq, CodeBuf.pushBytes_size, List.length_map]
  have hsub : b'.bytes.size - b.bytes.size = bs.length := by omega
  have hsb' : CodeBuf.SliceAt b'.bytes b.bytes.size (bs.map byteToU8) := by
    rw [heq]; exact CodeBuf.sliceAt_pushBytes b.bytes (bs.map byteToU8)
  refine ⟨⟨by rw [List.length_map, ← hsub]; exact hem.2.1, fun i hi => ?_⟩, hsub⟩
  rw [hem.2.2 i (by rw [hsub]; simpa using hi), hsb'.2 i hi]

/-- Extract `ZellicX86Sim.BytesAt` and exact byte delta directly from `EmittedAt` + `LoadedX64`. -/
theorem EmittedAt.to_bytesAt {feat : Features} {s : State} {base : Addr}
    {b b' : CodeBuf} {buf : ByteArray} {off : Nat} {bs : List Byte}
    (hload : CodeBuf.LoadedX64 feat s base buf)
    (hem : EmittedAt b b' buf off)
    (heq : b'.bytes = CodeBuf.pushBytes b.bytes (bs.map byteToU8)) :
    BytesAt feat s (base.add off) bs ∧ b'.bytes.size - b.bytes.size = bs.length := by
  obtain ⟨hs, hsub⟩ := hem.to_sliceAt heq
  exact ⟨bytesAt_of_sliceAt_x64 hload hs, hsub⟩

theorem loadedX64_of_same_mem_pkru {feat : Features} {s s' : State}
    {base : Addr} {buf : ByteArray}
    (hload : CodeBuf.LoadedX64 feat s base buf)
    (hmem : s'.proc.mm.mem = s.proc.mm.mem)
    (hpkru : s'.cpu.pkru = s.cpu.pkru) :
    CodeBuf.LoadedX64 feat s' base buf := by
  intro i hi
  rw [hmem, hpkru]
  exact hload i hi

theorem x64Frame_preserve_loadedX64_pure {feat : Features} {zones : ZoneMap} {regMod : UInt32}
    {s s' : State} {base : Addr} {buf : ByteArray}
    (hf : X64Frame feat zones regMod 0 s s')
    (hload : CodeBuf.LoadedX64 feat s base buf) :
    CodeBuf.LoadedX64 feat s' base buf := by
  intro i hi
  obtain ⟨hcan, hchk, hrd⟩ := hload i hi
  refine ⟨hcan, ?_, ?_⟩
  · rw [hf.check .fetch (base.add i)]; exact hchk
  · rw [hf.mem (base.add i) (by simp)]; exact hrd

theorem x64StepSpec_weaken {prof : Profile} {zones : ZoneMap}
    {k : Nat} {m₁ m₂ : UInt32} {z₁ z₂ : UInt8}
    {Pre : State → Prop} {Post : State → State → Prop}
    (spec : X64StepSpec prof zones k m₁ z₁ Pre Post)
    (hm : ((m₁ &&& m₂) == m₁) = true) (hz : ((z₁ &&& z₂) == z₁) = true) :
    X64StepSpec prof zones k m₂ z₂ Pre Post where
  sound := fun s htf hpre =>
    (spec.sound s htf hpre).mono fun _ ⟨hf, hp⟩ => ⟨hf.weaken hm hz, hp⟩

/-! ### 1.1 Exact `applyX64Rel32Fixups` Target Recovery & `rel8` Resolution -/

private theorem foldl_patchI32LE_sliceAt_disj_aux (fixups : List (UInt32 × UInt32 × UInt8))
    (targetOffs : Array UInt32) (pcTableOff : Int) (buf : ByteArray) (off : Nat) (slice : List UInt8)
    (hs : CodeBuf.SliceAt buf off slice)
    (hdisj : ∀ f ∈ fixups, f.1.toNat + 4 ≤ off ∨ off + slice.length ≤ f.1.toNat) :
    CodeBuf.SliceAt
      (fixups.foldl (fun b (po, ti, kd) =>
        let tgtOff : Int :=
          if ti.toNat < targetOffs.size then (targetOffs[ti.toNat]!.toNat : Int) else 0
        let disp : Int32 :=
          if kd == fixupKindPcTableEntry then Int32.ofInt (tgtOff - pcTableOff)
          else Int32.ofInt (tgtOff - ((po.toNat + 4 : Nat) : Int))
        CodeBuf.patchI32LE b po.toNat disp) buf) off slice := by
  induction fixups generalizing buf with
  | nil => exact hs
  | cons f fs ih =>
    rcases f with ⟨po, ti, kd⟩
    dsimp only [List.foldl]
    have hhead := hdisj (po, ti, kd) (List.mem_cons_self ..)
    exact ih _ (CodeBuf.sliceAt_patchI32LE_disjoint _ hhead.symm hs)
      (fun g hg => hdisj g (List.mem_cons_of_mem _ hg))

private theorem foldl_patchI32LE_readI32LE_hit :
    ∀ (fixups : List (UInt32 × UInt32 × UInt8)) (targetOffs : Array UInt32) (pcTableOff : Int)
      (buf : ByteArray) (patchOff tgtId : UInt32) (kind : UInt8),
      (patchOff, tgtId, kind) ∈ fixups →
      patchOff.toNat + 4 ≤ buf.size →
      (∀ f ∈ fixups, f ≠ (patchOff, tgtId, kind) →
        f.1.toNat + 4 ≤ patchOff.toNat ∨ patchOff.toNat + 4 ≤ f.1.toNat) →
      CodeBuf.readI32LE
        (fixups.foldl (fun b (po, ti, kd) =>
          let tgtOff : Int :=
            if ti.toNat < targetOffs.size then (targetOffs[ti.toNat]!.toNat : Int) else 0
          let disp : Int32 :=
            if kd == fixupKindPcTableEntry then Int32.ofInt (tgtOff - pcTableOff)
            else Int32.ofInt (tgtOff - ((po.toNat + 4 : Nat) : Int))
          CodeBuf.patchI32LE b po.toNat disp) buf) patchOff.toNat =
        (let tgtOff : Int :=
          if tgtId.toNat < targetOffs.size then (targetOffs[tgtId.toNat]!.toNat : Int) else 0
         if kind == fixupKindPcTableEntry then Int32.ofInt (tgtOff - pcTableOff)
         else Int32.ofInt (tgtOff - ((patchOff.toNat + 4 : Nat) : Int)))
  | [], _, _, _, _, _, _, hmem, _, _ => by cases hmem
  | (po, ti, kd) :: rest, targetOffs, pcTableOff, buf, patchOff, tgtId, kind, hmem, hbound, hdisj => by
    dsimp only [List.foldl]
    by_cases heq : (po, ti, kd) = (patchOff, tgtId, kind)
    · have hpo : patchOff = po := (congrArg Prod.fst heq).symm
      have hti : tgtId = ti := (congrArg (fun x => x.2.1) heq).symm
      have hkd : kind = kd := (congrArg (fun x => x.2.2) heq).symm
      subst hpo; subst hti; subst hkd
      let tgtOff : Int :=
        if tgtId.toNat < targetOffs.size then (targetOffs[tgtId.toNat]!.toNat : Int) else 0
      let disp : Int32 :=
        if kind == fixupKindPcTableEntry then Int32.ofInt (tgtOff - pcTableOff)
        else Int32.ofInt (tgtOff - ((patchOff.toNat + 4 : Nat) : Int))
      by_cases hagain : (patchOff, tgtId, kind) ∈ rest
      · have hbound' : patchOff.toNat + 4 ≤ (CodeBuf.patchI32LE buf patchOff.toNat disp).size := by
          rw [CodeBuf.patchI32LE, CodeBuf.patchU32LE_size]; exact hbound
        exact foldl_patchI32LE_readI32LE_hit rest targetOffs pcTableOff _ patchOff tgtId kind
          hagain hbound' (fun f hf hne => hdisj f (List.mem_cons_of_mem _ hf) hne)
      · have hself : CodeBuf.SliceAt (CodeBuf.patchI32LE buf patchOff.toNat disp) patchOff.toNat
            (CodeBuf.u32LEBytes disp.toUInt32) :=
          CodeBuf.sliceAt_patchI32LE_self buf patchOff.toNat disp hbound
        have hfold := foldl_patchI32LE_sliceAt_disj_aux rest targetOffs pcTableOff
          (CodeBuf.patchI32LE buf patchOff.toNat disp) patchOff.toNat (CodeBuf.u32LEBytes disp.toUInt32)
          hself (fun f hf => by
            have hne : f ≠ (patchOff, tgtId, kind) := fun h => hagain (h ▸ hf)
            simpa [CodeBuf.u32LEBytes] using hdisj f (List.mem_cons_of_mem _ hf) hne)
        have hread := CodeBuf.readU32LE_of_sliceAt hfold
        unfold CodeBuf.readI32LE
        rw [hread]
    · have hmem' : (patchOff, tgtId, kind) ∈ rest := by
        cases hmem with
        | head => exact absurd rfl heq
        | tail _ hr => exact hr
      have hbound' : patchOff.toNat + 4 ≤
          (CodeBuf.patchI32LE buf po.toNat
            (let tgtOff : Int := if ti.toNat < targetOffs.size then (targetOffs[ti.toNat]!.toNat : Int) else 0
             if kd == fixupKindPcTableEntry then Int32.ofInt (tgtOff - pcTableOff)
             else Int32.ofInt (tgtOff - ((po.toNat + 4 : Nat) : Int)))).size := by
        rw [CodeBuf.patchI32LE, CodeBuf.patchU32LE_size]; exact hbound
      exact foldl_patchI32LE_readI32LE_hit rest targetOffs pcTableOff _ patchOff tgtId kind
        hmem' hbound' (fun f hf hne => hdisj f (List.mem_cons_of_mem _ hf) hne)

/-- **Exact `applyX64Rel32Fixups` Target Recovery:**
    Every non-`.pc_table` fixup `(patchOff, tgtId, kind)` in `cb.fixups` disjoint from every other
    fixup resolves via `readI32LE` to the exact signed `Int32` displacement `targetOffs[tgtId] - (patchOff + 4)`! -/
theorem applyX64Rel32Fixups_readI32LE_target (cb : CodeBuf) (targetOffs : Array UInt32)
    (pcTableId patchOff tgtId : UInt32) (kind : UInt8)
    (hmem : (patchOff, tgtId, kind) ∈ cb.fixups.toList)
    (hkind : kind ≠ fixupKindPcTableEntry)
    (htgt : tgtId.toNat < targetOffs.size)
    (hbound : patchOff.toNat + 4 ≤ cb.bytes.size)
    (hdisj : ∀ f ∈ cb.fixups.toList, f ≠ (patchOff, tgtId, kind) →
      f.1.toNat + 4 ≤ patchOff.toNat ∨ patchOff.toNat + 4 ≤ f.1.toNat) :
    CodeBuf.readI32LE (applyX64Rel32Fixups cb targetOffs pcTableId) patchOff.toNat =
      rel32Disp (patchOff.toNat + 4) targetOffs[tgtId.toNat]!.toNat := by
  unfold applyX64Rel32Fixups rel32Disp
  unfold CodeBuf.foldFixups
  rw [← Array.foldl_toList]
  have h := foldl_patchI32LE_readI32LE_hit cb.fixups.toList targetOffs
    (if pcTableId.toNat < targetOffs.size then (targetOffs[pcTableId.toNat]!.toNat : Int) else 0)
    cb.bytes patchOff tgtId kind hmem hbound hdisj
  have hkfalse : (kind == fixupKindPcTableEntry) = false := beq_eq_false_iff_ne.mpr hkind
  simpa [htgt, hkfalse] using h

/-- **Exact Signed 8-Bit Branch Target Resolution (`rel8_target_exact`):**
    For any relaxed 2-byte `JMP rel8` / `Jcc rel8` with displacement `delta ∈ [-128, 127]`,
    `(rip.add fromEnd) + (Int8.ofInt (targetOff - fromEnd)).toBitVec.signExtend 64 = rip.add targetOff`! -/
theorem rel8_target_exact (rip : Addr) (fromEnd targetOff : Nat)
    (hlo : -128 ≤ (targetOff : Int) - (fromEnd : Int))
    (hhi : (targetOff : Int) - (fromEnd : Int) ≤ 127) :
    (rip.add fromEnd) + (Int8.ofInt ((targetOff : Int) - (fromEnd : Int))).toBitVec.signExtend 64 =
      rip.add targetOff := by
  have h8 : (Int8.ofInt ((targetOff : Int) - (fromEnd : Int))).toBitVec.toInt =
      (targetOff : Int) - (fromEnd : Int) := by
    change (BitVec.ofInt 8 ((targetOff : Int) - (fromEnd : Int))).toInt = _
    rw [BitVec.toInt_ofInt]
    exact Int.bmod_eq_of_le hlo (by omega)
  have hsext : (Int8.ofInt ((targetOff : Int) - (fromEnd : Int))).toBitVec.signExtend 64 =
      BitVec.ofInt 64 ((targetOff : Int) - (fromEnd : Int)) := by
    rw [← BitVec.ofInt_toInt (x := (Int8.ofInt ((targetOff : Int) - (fromEnd : Int))).toBitVec.signExtend 64),
        BitVec.toInt_signExtend_of_le (by omega), h8]
  rw [hsext]
  simp only [Addr.add]
  have hsum : BitVec.ofNat 64 fromEnd + BitVec.ofInt 64 ((targetOff : Int) - (fromEnd : Int)) =
      BitVec.ofNat 64 targetOff := by
    rw [← BitVec.ofInt_natCast (w := 64) fromEnd, ← BitVec.ofInt_add]
    have : (fromEnd : Int) + ((targetOff : Int) - (fromEnd : Int)) = (targetOff : Int) := by omega
    rw [this, BitVec.ofInt_natCast]
  rw [BitVec.add_assoc, hsum]

/-! ### 1.2 Additional `emit*_bytes` & `step_push64` / `step_pop64` Lemmas -/

theorem emitNeg64_bytes (b : CodeBuf) (dst : X64Reg) :
    (emitNeg64 b dst).bytes = CodeBuf.pushBytes b.bytes ((neg64 dst).map byteToU8) := rfl

theorem emitShift64cl_bytes (b : CodeBuf) (op : X64ShiftOp) (dst : X64Reg) :
    (emitShift64cl b op dst).bytes = CodeBuf.pushBytes b.bytes ((shift64cl op dst).map byteToU8) := rfl

theorem emitImul64Wide_bytes (b : CodeBuf) (src : X64Reg) :
    (emitImul64Wide b src).bytes = CodeBuf.pushBytes b.bytes ((imul64Wide src).map byteToU8) := rfl

theorem emitRor16imm_bytes (b : CodeBuf) (dst : X64Reg) (imm : UInt8) :
    (emitRor16imm b dst imm).bytes = CodeBuf.pushBytes b.bytes ((ror16imm dst imm).map byteToU8) := rfl

theorem emitBswap32_bytes (b : CodeBuf) (dst : X64Reg) :
    (emitBswap32 b dst).bytes =
      CodeBuf.pushBytes b.bytes ((Trjitt.Emit.X64Encoder.bswap32 dst).map byteToU8) := by
  simp only [emitBswap32, Trjitt.Emit.X64Encoder.bswap32, pushRexOpt_eq,
             ← pushByteList_eq_pushBytes, pushByteList_append, pushByteList, byteToU8]; rfl

theorem emitBswap64_bytes (b : CodeBuf) (dst : X64Reg) :
    (emitBswap64 b dst).bytes =
      CodeBuf.pushBytes b.bytes ((Trjitt.Emit.X64Encoder.bswap64 dst).map byteToU8) := rfl

theorem emitTest64ri32_bytes (b : CodeBuf) (x : X64Reg) (imm : Int32) :
    (emitTest64ri32 b x imm).bytes = CodeBuf.pushBytes b.bytes ((test64ri32 x imm).map byteToU8) := by
  simp only [emitTest64ri32, test64ri32, pushLe32i_eq, ← pushByteList_eq_pushBytes,
             pushByteList_append, pushByteList, byteToU8]; rfl

private theorem x86_checkAccess_rip_rf' (feat : Features) (s : State) (sp : HostSpan)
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

/-- `PUSH r64` (`[REX] 50+rd`) over `ZellicX86.step`: pushes `s.cpu.gpr.get r` to `[rsp - 8]`,
    decrements `rsp` by 8, and preserves `RFLAGS` (except clearing `RF`). -/
theorem step_push64 (prof : Profile) (s : State) (r : X64Reg)
    (sp : HostSpan) (spOff : Nat)
    (htf : s.cpu.rflags.tf = false) (hac : s.cpu.rflags.ac = false)
    (hperm : X86SpanPerm prof.feat s sp .write)
    (hsp_lo : 8 ≤ spOff) (hsp_hi : spOff ≤ sp.len)
    (hsp_eq : s.cpu.gpr.get rsp = Addr.add sp.base spOff)
    (hcode : BytesAt prof.feat s s.cpu.rip (Trjitt.Emit.X64Encoder.push64 r)) :
    ExecSteps prof 1 s (fun s' =>
      s'.proc = (s.withMem (writeBytes s.proc.mm.mem (Addr.add sp.base (spOff - 8))
        (ZellicX86.toBytesLE (s.cpu.gpr.get r) 8))).proc ∧
      s'.cpu.pkru = s.cpu.pkru ∧
      s'.cpu.rip = s.cpu.rip.add (Trjitt.Emit.X64Encoder.push64 r).length ∧
      s'.cpu.rflags = { s.cpu.rflags with rf := false } ∧
      s'.cpu.gpr = s.cpu.gpr.set rsp (Addr.add sp.base (spOff - 8))) := by
  refine ExecSteps.one_of_bytesAt htf hcode (fun f => decode_push64 prof.feat f r) ?_
  have hsp_sub : Addr.add sp.base spOff - 8 = Addr.add sp.base (spOff - 8) := by
    simp only [Addr.add]
    have hsplit : spOff = (spOff - 8) + 8 := by omega
    conv => lhs; rw [hsplit, BitVec.ofNat_add, ← BitVec.add_assoc]
    simp [BitVec.add_sub_cancel]
  have h4 : (4 : ZellicX86.Reg) = rsp := rfl
  dsimp only [exec, Sem.push]
  simp only [Bool.false_eq_true, show ¬ ((64 : Nat) ≠ 64) by decide, ↓reduceIte, readOp,
             ZellicX86.push64, Prog.readReg, Prog.writeReg, Prog.write, done, Prog.bind,
             Bind.bind, Pure.pure, Prog.run, State.modCpu, regOf_val, setWidth_64_self,
             h4, hsp_eq, hsp_sub, show (64 / 8 : Nat) = 8 by decide]
  rw [x86_checkAccess_rip_rf' prof.feat s sp .write true (spOff - 8) 8 _ false hac hperm (by omega)]
  simp only [Pure.pure, Req.bind, State.withMem]
  exact ReqAll.pure ⟨_, rfl, ⟨rfl, rfl, rfl, rfl, rfl⟩⟩

/-- `POP r64` (`[REX] 58+rd`) over `ZellicX86.step`: loads `[rsp]`, increments `rsp` by 8,
    writes `r` (`r ≠ rsp`), and preserves `RFLAGS` (except clearing `RF`)! -/
theorem step_pop64 (prof : Profile) (s : State) (r : X64Reg)
    (sp : HostSpan) (spOff : Nat)
    (htf : s.cpu.rflags.tf = false) (hac : s.cpu.rflags.ac = false)
    (hperm : X86SpanPerm prof.feat s sp .read)
    (hsp_hi : spOff + 8 ≤ sp.len)
    (hsp_eq : s.cpu.gpr.get rsp = Addr.add sp.base spOff)
    (hcode : BytesAt prof.feat s s.cpu.rip (Trjitt.Emit.X64Encoder.pop64 r)) :
    ExecSteps prof 1 s (fun s' =>
      StateAtFlags s s' (s.cpu.rip.add (Trjitt.Emit.X64Encoder.pop64 r).length)
        ((s.cpu.gpr.set rsp (Addr.add sp.base (spOff + 8))).set r
          (ZellicX86.ofBytesLE 64 (readBytes s.proc.mm.mem (Addr.add sp.base spOff) 8)))
        (fun f' => f' = { s.cpu.rflags with rf := false })) := by
  refine ExecSteps.one_of_bytesAt htf hcode (fun f => decode_pop64 prof.feat f r) ?_
  have hsp_add : Addr.add sp.base spOff + 8 = Addr.add sp.base (spOff + 8) := by
    simp only [Addr.add, BitVec.add_assoc]; congr 1; exact (BitVec.ofNat_add spOff 8).symm
  have h4 : (4 : ZellicX86.Reg) = rsp := rfl
  dsimp only [exec, Sem.pop]
  simp only [Bool.false_eq_true, show ¬ ((64 : Nat) ≠ 64) by decide, ↓reduceIte, writeOp,
             ZellicX86.pop64, Prog.readReg, Prog.writeReg, Prog.read, done, Prog.bind,
             Bind.bind, Pure.pure, Prog.run, State.modCpu,
             h4, hsp_eq, show (64 / 8 : Nat) = 8 by decide]
  rw [x86_checkAccess_rip_rf' prof.feat s sp .read true spOff 8 _ false hac hperm hsp_hi]
  simp only [Pure.pure, Req.bind, hsp_add]
  refine ReqAll.pure ⟨_, rfl, ⟨⟨rfl, rfl, rfl, htf, ?_⟩, rfl⟩⟩
  simp only [State.modCpu, regOf_val, setWidth_64_self, h4, hsp_eq, show (64 / 8 : Nat) = 8 by decide]

/-! ### 1.3 Pure `RFLAGS` Equivalence for `TEST r, r` vs `CMP r, 0` -/

/-- `TEST x, x` (`CF=0, OF=0, ZF=(x==0), SF=x.msb`) yields the exact same condition bit as
    `evalJcc64 c x 0` for ALL 10 non-`.set` `JmpCond`s! -/
theorem test_self_rflags_cond_eq_evalJcc64_zero (c : JmpCond) (hns : c ≠ .set)
    (a : UInt64) (f : Rflags) (af : Bool) :
    (f.arith (a.toBitVec &&& a.toBitVec) false false af).cond (jmpCondToX64 c).code =
      evalJcc64 c a 0 := by
  have h0 : (0 : UInt64).toBitVec = 0#64 := rfl
  have hand : a.toBitVec &&& a.toBitVec = a.toBitVec := BitVec.and_self
  have hsub : a.toBitVec - (0 : UInt64).toBitVec = a.toBitVec := by rw [h0, BitVec.sub_zero]
  have hbor : borrowSub a.toBitVec (0 : UInt64).toBitVec false = false := by
    simp [borrowSub]
  have hovf : overflowSub a.toBitVec (0 : UInt64).toBitVec a.toBitVec = false := by
    rw [h0]; simp [overflowSub]
  have hcmp := rflags_cond_eq_evalJcc64 c hns a 0 f
  rw [hsub, hbor, hovf] at hcmp
  rw [hand, ← hcmp]
  cases c with
  | set => exact absurd rfl hns
  | eq | ne | gt | ge | lt | le | sgt | sge | slt | sle =>
    simp [jmpCondToX64, X64Cond.code, Rflags.cond, Rflags.arith]

/-! ### 1.4 Reusable Bitmask-Disjointness Helpers & Generic Pure-Slice `X64StepSpec` Builders -/

theorem hostReg_bit_disj_other (dst i : Fin 10) (hne : i ≠ dst) :
    ((regBit (hostReg dst).val &&& regBit (hostReg i).val) == 0) = true := by
  revert dst i hne; decide

theorem hostReg_mask_disj_other (dst : Fin 10) (scrMask : UInt32)
    (hscr : ((x64GuestRegsMask &&& scrMask) == 0) = true) :
    ∀ i : Fin 10, i ≠ dst → (((regBit (hostReg dst).val ||| scrMask) &&& regBit (hostReg i).val) == 0) = true := by
  intro i hne
  have h1 : ((regBit (hostReg dst).val &&& regBit (hostReg i).val) == 0) = true :=
    hostReg_bit_disj_other dst i hne
  have h2 : ((scrMask &&& regBit (hostReg i).val) == 0) = true :=
    u32_disj_regBit (by have := (hostReg i).isLt; omega) hscr (x64GuestRegsMask_contains i)
  rw [u32_and_eq_zero_iff] at h1 h2 ⊢
  rw [UInt32.toBitVec_or]
  apply BitVec.eq_of_getElem_eq
  intro k hk
  have hb1 := congrArg (fun x : BitVec 32 => x[k]) h1
  have hb2 := congrArg (fun x : BitVec 32 => x[k]) h2
  simp only [BitVec.getElem_and, BitVec.getElem_or, BitVec.getElem_zero] at hb1 hb2 ⊢
  cases hA : (regBit (hostReg dst).val).toBitVec[k] <;>
    cases hB : scrMask.toBitVec[k] <;>
    cases hC : (regBit (hostReg i).val).toBitVec[k] <;>
    simp_all

theorem mask_dst02f_self (dst : Fin 10) :
    (((regBit (hostReg dst).val ||| regBit 0 ||| regBit 2 ||| flagsBit) &&& regBit (hostReg dst).val) == 0) = false := by
  revert dst; decide

theorem mask_dst02f_rax (dst : Fin 10) :
    (((regBit (hostReg dst).val ||| regBit 0 ||| regBit 2 ||| flagsBit) &&& regBit rax.val) == 0) = false := by
  revert dst; decide

theorem mask_dst02f_rdx (dst : Fin 10) :
    (((regBit (hostReg dst).val ||| regBit 0 ||| regBit 2 ||| flagsBit) &&& regBit rdx.val) == 0) = false := by
  revert dst; decide

theorem mask_sub_dstf_dst02f (dst : Fin 10) :
    (((regBit (hostReg dst).val ||| flagsBit) &&& (regBit (hostReg dst).val ||| regBit 0 ||| regBit 2 ||| flagsBit)) ==
     (regBit (hostReg dst).val ||| flagsBit)) = true := by
  revert dst; decide

theorem mask_sub_0f_dst02f (dst : Fin 10) :
    (((regBit rax.val ||| flagsBit) &&& (regBit (hostReg dst).val ||| regBit 0 ||| regBit 2 ||| flagsBit)) ==
     (regBit rax.val ||| flagsBit)) = true := by
  revert dst; decide

theorem mask_sub_2f_dst02f (dst : Fin 10) :
    (((regBit rdx.val ||| flagsBit) &&& (regBit (hostReg dst).val ||| regBit 0 ||| regBit 2 ||| flagsBit)) ==
     (regBit rdx.val ||| flagsBit)) = true := by
  revert dst; decide

theorem mask_0f_disj_dst (dst : Fin 10) :
    (((regBit rax.val ||| flagsBit) &&& regBit (hostReg dst).val) == 0) = true := by
  revert dst; decide

theorem mask_1f_disj_dst (dst : Fin 10) :
    (((regBit rcx.val ||| flagsBit) &&& regBit (hostReg dst).val) == 0) = true := by
  revert dst; decide

theorem mask_sub_1f_dstf_dst1f (dst : Fin 10) :
    ((((regBit rcx.val ||| flagsBit) ||| (regBit (hostReg dst).val ||| flagsBit)) &&&
      (regBit (hostReg dst).val ||| regBit 1 ||| flagsBit)) ==
     ((regBit rcx.val ||| flagsBit) ||| (regBit (hostReg dst).val ||| flagsBit))) = true := by
  revert dst; decide

theorem u32_zero_subset (m : UInt32) : (((0 : UInt32) &&& m) == 0) = true := by
  simp

theorem u32_self_subset (m : UInt32) : (((m ||| m) &&& m) == (m ||| m)) = true := by
  rw [UInt32.or_self, UInt32.and_self, beq_self_eq_true]

theorem u8_zero_subset (z : UInt8) : (((0 : UInt8) &&& z) == 0) = true := by
  simp

/-- Lift a single-register `StateAt` step over `BytesAt` into a reusable `X64StepSpec`
    parameterized by `CodeBuf.LoadedX64` and `CodeBuf.SliceAt`. -/
theorem x64Spec_reg_of_bytes {prof : Profile} {zones : ZoneMap} {k : Nat}
    {dst : X64Reg} {base : Addr} {buf : ByteArray} {off : Nat} {bs : List Byte}
    {valFn : State → BitVec 64}
    (hstep : ∀ s, s.cpu.rflags.tf = false → BytesAt prof.feat s s.cpu.rip bs →
      ExecSteps prof k s (fun s' => StateAt s s' (s.cpu.rip.add bs.length) (s.cpu.gpr.set dst (valFn s))))
    (hslice : CodeBuf.SliceAt buf off (bs.map byteToU8)) :
    X64StepSpec prof zones k (regBit dst.val ||| flagsBit) 0
      (fun s => s.cpu.rip = base.add off ∧ CodeBuf.LoadedX64 prof.feat s base buf)
      (fun s s' => s'.cpu.rip = base.add (off + bs.length) ∧
                   CodeBuf.LoadedX64 prof.feat s' base buf ∧
                   s'.cpu.gpr.get dst = valFn s) := by
  refine ⟨fun s htf ⟨hrip, hload⟩ => ?_⟩
  have hbytes : BytesAt prof.feat s s.cpu.rip bs := by
    rw [hrip]; exact bytesAt_of_sliceAt_x64 hload hslice
  refine (hstep s htf hbytes).mono fun s' hst => ?_
  have hfr : X64Frame prof.feat zones (regBit dst.val ||| flagsBit) 0 s s' := by
    refine X64Frame.of_proc_eq hst.tf_false hst.pkru_eq hst.proc_eq ?_
      (fun h0 => absurd (u32_and_or_eq_zero_right h0) (by decide))
    intro r hclear
    rw [hst.gprs_eq]
    have hne : dst ≠ r := by
      intro heq; subst heq
      have h0 := u32_and_or_eq_zero_left (a := regBit dst.val) (b := flagsBit) (m := regBit dst.val) hclear
      rw [u32_and_eq_zero_iff] at h0
      have hlt : dst.val < 32 := by have := dst.isLt; omega
      have hbit := congrArg (fun x : BitVec 32 => x.getLsbD dst.val) h0
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero] at hbit
      have hr1 : (regBit dst.val).toBitVec.getLsbD dst.val = true := by
        unfold regBit
        have htoNat : dst.val.toUInt32.toNat = dst.val := by
          simp only [Nat.toUInt32, UInt32.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
        rw [Trjitt.Tactics.u32_toBitVec_shiftLeft_lt (1 : UInt32) dst.val.toUInt32 (by omega),
            htoNat, BitVec.getLsbD_shiftLeft]
        simp [hlt]
      simp [hr1] at hbit
    exact gprs_get_set_ne s.cpu.gpr hne (valFn s)
  refine ⟨hfr, ?_, x64Frame_preserve_loadedX64_pure hfr hload, by rw [hst.gprs_eq, gprs_get_set_self]⟩
  rw [hst.rip_eq, hrip, addr_add_add]

/-- Convert a host register update on `hostReg dst` into an `X64SimRel` update using an `X64Frame`. -/
theorem x64SimRel_update_of_frame {feat : Features} {zones : ZoneMap} {regMod : UInt32} {zoneMod : UInt8}
    {vm : VmState} {s s' : State} {dst : Fin 10} {v : UInt64}
    (hrel : X64SimRel vm s)
    (hf : X64Frame feat zones regMod zoneMod s s')
    (hdisj : ∀ i : Fin 10, i ≠ dst → ((regMod &&& regBit (hostReg i).val) == 0) = true)
    (hdst : s'.cpu.gpr.get (hostReg dst) = v.toBitVec) :
    X64SimRel (vm.setReg dst.val.toUInt8 v) s' := by
  have hd_u8 : dst.val.toUInt8.toNat = dst.val := by
    simp only [Nat.toUInt8, UInt8.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
  refine x64SimRel_setReg hrel (hdst := by omega) v hf.tf ?_ ?_
  · have hfin : (⟨dst.val.toUInt8.toNat, by omega⟩ : Fin 10) = dst := Fin.ext hd_u8
    rw [hfin]; exact hdst
  · intro i hne
    have hne' : i ≠ dst := fun h => hne (by rw [h, hd_u8])
    exact hf.gpr (hostReg i) (hdisj i hne')

end CodeBufAndFixups

/-! ## Section 2: Single-Source `X64StepSpec` Proofs for `emitImm64Compact`, `Lddw`, `Endian`, & `Alu64` -/

section CoreAluAndEndian

private theorem uint64_lt_2p32_setWidth (v : UInt64) (hlt : v < 0x100000000) :
    (v.toBitVec.setWidth 32).setWidth 64 = v.toBitVec := by
  apply BitVec.eq_of_toNat_eq
  have hltN : v.toNat < 2 ^ 32 := UInt64.lt_iff_toNat_lt.mp hlt
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth]
  change (v.toNat % 2 ^ 32) % 2 ^ 64 = v.toNat
  rw [Nat.mod_eq_of_lt hltN, Nat.mod_eq_of_lt (by omega)]

private theorem uint64_ge_neg2p31_signExtend (v : UInt64) (hge : v ≥ 0xFFFFFFFF80000000) :
    (Int32.ofUInt32 v.toUInt32).toBitVec.signExtend 64 = v.toBitVec := by
  apply BitVec.eq_of_toNat_eq
  have hgeN : 0xFFFFFFFF80000000 ≤ v.toNat := UInt64.le_iff_toNat_le.mp hge
  have hlt64 : v.toNat < 2 ^ 64 := v.toBitVec.isLt
  have hlo : v.toNat % 2 ^ 32 = v.toNat - (2 ^ 64 - 2 ^ 32) := by omega
  have htoNat : (Int32.ofUInt32 v.toUInt32).toBitVec.toNat = v.toNat % 2 ^ 32 := by
    change v.toUInt32.toNat = v.toNat % 2 ^ 32
    rw [UInt64.toNat_toUInt32]
  have hmsb : (Int32.ofUInt32 v.toUInt32).toBitVec.msb = true := by
    rw [BitVec.msb_eq_toInt, BitVec.toInt, htoNat]
    have hnot : ¬ (2 * (v.toNat % 2 ^ 32) < 2 ^ 32) := by omega
    simp only [hnot, ↓reduceIte]
    exact decide_eq_true (by omega)
  rw [BitVec.toNat_signExtend, hmsb]
  simp only [↓reduceIte, BitVec.toNat_setWidth, htoNat]
  rw [Nat.mod_eq_of_lt (by omega)]
  change v.toNat % 2 ^ 32 + (2 ^ 64 - 2 ^ 32) = v.toNat
  omega

/-- **Single-Source `emitImm64Compact` Soundness (All 4 Encoding Tiers):**
    Proves directly on `X64EmitOps.emitImm64Compact b dst v` that executing 1 instruction
    materializes exact `v.toBitVec` into `dst` with footprint `regBit dst.val ||| flagsBit`. -/
theorem x64Spec_emitImm64Compact (prof : Profile) (zones : ZoneMap)
    (b : CodeBuf) (buf : ByteArray) (base : Addr) (off : Nat)
    (dst : X64Reg) (v : UInt64)
    (hem : EmittedAt b (emitImm64Compact b dst v) buf off) :
    X64StepSpec prof zones 1 (regBit dst.val ||| flagsBit) 0
      (fun s => s.cpu.rip = base.add off ∧ CodeBuf.LoadedX64 prof.feat s base buf)
      (fun _ s' => s'.cpu.rip = base.add (off + ((emitImm64Compact b dst v).bytes.size - b.bytes.size)) ∧
                   CodeBuf.LoadedX64 prof.feat s' base buf ∧
                   s'.cpu.gpr.get dst = v.toBitVec) := by
  unfold emitImm64Compact at hem ⊢
  by_cases hv0 : (v == 0) = true
  · have hv0' : v = 0 := beq_iff_eq.mp hv0
    subst hv0'
    simp only [beq_self_eq_true, ↓reduceIte] at hem ⊢
    obtain ⟨hsl, hsz⟩ := hem.to_sliceAt (emitAlu32rr_bytes b .xor dst dst)
    have hspec := x64Spec_reg_of_bytes (prof := prof) (zones := zones) (dst := dst)
      (base := base) (buf := buf) (off := off) (bs := alu32rr .xor dst dst)
      (valFn := fun _ => (0 : UInt64).toBitVec)
      (fun s htf hbytes => (step_alu32rr prof s .xor (by decide) dst dst htf hbytes).mono fun s' hst => by
        simpa [evalX64Alu, BitVec.xor_self] using hst) hsl
    simpa [hsz] using hspec
  · simp only [hv0, Bool.false_eq_true, ↓reduceIte] at hem ⊢
    by_cases hlt : v < 0x100000000
    · simp only [hlt, ↓reduceIte] at hem ⊢
      obtain ⟨hsl, hsz⟩ := hem.to_sliceAt (emitMov32ri_bytes b dst v.toUInt32)
      have hspec := x64Spec_reg_of_bytes (prof := prof) (zones := zones) (dst := dst)
        (base := base) (buf := buf) (off := off) (bs := mov32ri dst v.toUInt32)
        (valFn := fun _ => v.toBitVec)
        (fun s htf hbytes => (step_mov32ri prof s dst v.toUInt32 htf hbytes).mono fun s' hst => by
          simpa [UInt64.toBitVec_toUInt32, uint64_lt_2p32_setWidth v hlt] using hst) hsl
      simpa [hsz] using hspec
    · simp only [hlt, ↓reduceIte] at hem ⊢
      by_cases hge : v ≥ 0xFFFFFFFF80000000
      · simp only [hge, ↓reduceIte] at hem ⊢
        obtain ⟨hsl, hsz⟩ := hem.to_sliceAt (emitMov64ri32_bytes b dst (Int32.ofUInt32 v.toUInt32))
        have hlen7 : (mov64ri32 dst (Int32.ofUInt32 v.toUInt32)).length = 7 := rfl
        have hspec := x64Spec_reg_of_bytes (prof := prof) (zones := zones) (dst := dst)
          (base := base) (buf := buf) (off := off) (bs := mov64ri32 dst (Int32.ofUInt32 v.toUInt32))
          (valFn := fun _ => v.toBitVec)
          (fun s htf hbytes => (step_mov64ri32 prof s dst (Int32.ofUInt32 v.toUInt32) htf hbytes).mono fun s' hst => by
            rw [hlen7, ← uint64_ge_neg2p31_signExtend v hge]; exact hst) hsl
        simpa [hsz] using hspec
      · simp only [hge, ↓reduceIte] at hem ⊢
        obtain ⟨hsl, hsz⟩ := hem.to_sliceAt (emitMov64ri_bytes b dst v)
        have hlen10 : (mov64ri dst v).length = 10 := rfl
        have hspec := x64Spec_reg_of_bytes (prof := prof) (zones := zones) (dst := dst)
          (base := base) (buf := buf) (off := off) (bs := mov64ri dst v)
          (valFn := fun _ => v.toBitVec)
          (fun s htf hbytes => (step_mov64ri prof s dst v htf hbytes).mono fun s' hst => by
            rw [hlen10]; exact hst) hsl
        simpa [hsz] using hspec

/-- **Single-Source `emitSext32Compact` Soundness (All 3 Encoding Tiers):**
    Materializes exact `(sext32To64 imm).toBitVec` into `dst` in 1 instruction. -/
theorem x64Spec_emitSext32Compact (prof : Profile) (zones : ZoneMap)
    (b : CodeBuf) (buf : ByteArray) (base : Addr) (off : Nat)
    (dst : X64Reg) (imm : Int32)
    (hem : EmittedAt b (emitSext32Compact b dst imm) buf off) :
    X64StepSpec prof zones 1 (regBit dst.val ||| flagsBit) 0
      (fun s => s.cpu.rip = base.add off ∧ CodeBuf.LoadedX64 prof.feat s base buf)
      (fun _ s' => s'.cpu.rip = base.add (off + ((emitSext32Compact b dst imm).bytes.size - b.bytes.size)) ∧
                   CodeBuf.LoadedX64 prof.feat s' base buf ∧
                   s'.cpu.gpr.get dst = (sext32To64 imm).toBitVec) := by
  unfold emitSext32Compact at hem ⊢
  by_cases hi0 : (imm == 0) = true
  · have hi0' : imm = 0 := beq_iff_eq.mp hi0
    subst hi0'
    simp only [beq_self_eq_true, ↓reduceIte] at hem ⊢
    obtain ⟨hsl, hsz⟩ := hem.to_sliceAt (emitAlu32rr_bytes b .xor dst dst)
    have hspec := x64Spec_reg_of_bytes (prof := prof) (zones := zones) (dst := dst)
      (base := base) (buf := buf) (off := off) (bs := alu32rr .xor dst dst)
      (valFn := fun _ => (sext32To64 0).toBitVec)
      (fun s htf hbytes => (step_alu32rr prof s .xor (by decide) dst dst htf hbytes).mono fun s' hst => by
        simpa [evalX64Alu, BitVec.xor_self, sext32To64_toBitVec] using hst) hsl
    simpa [hsz] using hspec
  · simp only [hi0, Bool.false_eq_true, ↓reduceIte] at hem ⊢
    by_cases hnn : imm.toInt ≥ 0
    · simp only [hnn, ↓reduceIte] at hem ⊢
      obtain ⟨hsl, hsz⟩ := hem.to_sliceAt (emitMov32ri_bytes b dst imm.toUInt32)
      have hsext_eq : imm.toUInt32.toBitVec.setWidth 64 = (sext32To64 imm).toBitVec := by
        rw [sext32To64_toBitVec]
        have hmsb : imm.toBitVec.msb = false := by
          rw [BitVec.msb_eq_toInt]
          have hnn' : ¬ (imm.toBitVec.toInt < 0) := by change ¬ (imm.toInt < 0); omega
          exact decide_eq_false hnn'
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_signExtend, hmsb]
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        rfl
      have hspec := x64Spec_reg_of_bytes (prof := prof) (zones := zones) (dst := dst)
        (base := base) (buf := buf) (off := off) (bs := mov32ri dst imm.toUInt32)
        (valFn := fun _ => (sext32To64 imm).toBitVec)
        (fun s htf hbytes => (step_mov32ri prof s dst imm.toUInt32 htf hbytes).mono fun s' hst => by
          rw [← hsext_eq]; exact hst) hsl
      simpa [hsz] using hspec
    · simp only [hnn, ↓reduceIte] at hem ⊢
      obtain ⟨hsl, hsz⟩ := hem.to_sliceAt (emitMov64ri32_bytes b dst imm)
      have hlen7 : (mov64ri32 dst imm).length = 7 := rfl
      have hspec := x64Spec_reg_of_bytes (prof := prof) (zones := zones) (dst := dst)
        (base := base) (buf := buf) (off := off) (bs := mov64ri32 dst imm)
        (valFn := fun _ => (sext32To64 imm).toBitVec)
        (fun s htf hbytes => (step_mov64ri32 prof s dst imm htf hbytes).mono fun s' hst => by
          rw [hlen7, sext32To64_toBitVec]; exact hst) hsl
      simpa [hsz] using hspec

/-- **Single-Source `emitX64Lddw` Soundness:**
    Proves `X64EmitOps.emitX64Lddw b dst imm64` updates `X64SimRel vm → X64SimRel (vm.setReg dst imm64)`
    in 1 step while preserving `r15`, `rbp`, `rdx`, `rcx`, and all other guest registers. -/
theorem x64Spec_emitX64Lddw (prof : Profile) (zones : ZoneMap)
    (b : CodeBuf) (buf : ByteArray) (base : Addr) (off : Nat)
    (vm : VmState) (dst : Fin 10) (imm64 : UInt64)
    (hem : EmittedAt b (emitX64Lddw b dst.val.toUInt8 imm64) buf off) :
    X64StepSpec prof zones 1 (regBit (hostReg dst).val ||| flagsBit) 0
      (fun s => s.cpu.rip = base.add off ∧ CodeBuf.LoadedX64 prof.feat s base buf ∧ X64SimRel vm s)
      (fun _ s' => s'.cpu.rip = base.add (off + ((emitX64Lddw b dst.val.toUInt8 imm64).bytes.size - b.bytes.size)) ∧
                   CodeBuf.LoadedX64 prof.feat s' base buf ∧
                   X64SimRel (vm.setReg dst.val.toUInt8 imm64) s') := by
  have hlt : dst.val.toUInt8.toNat < 10 := by
    simp only [Nat.toUInt8, UInt8.toNat_ofNat']; rw [Nat.mod_eq_of_lt (by omega)]; exact dst.isLt
  have hhr : hostRegOf dst.val.toUInt8 = hostReg dst := by
    unfold hostRegOf; simp only [hlt, ↓reduceDIte]
    congr 1; apply Fin.ext
    simp only [Nat.toUInt8, UInt8.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
  have heqEmit : emitX64Lddw b dst.val.toUInt8 imm64 = emitImm64Compact b (hostReg dst) imm64 := by
    unfold emitX64Lddw; simp only [hlt, ↓reduceIte, hhr]
  rw [heqEmit] at hem ⊢
  refine (x64Spec_emitImm64Compact prof zones b buf base off (hostReg dst) imm64 hem).conseq
    (fun _ ⟨hrip, hload, _⟩ => ⟨hrip, hload⟩) ?_
  intro s s' _ ⟨_, _, hrel⟩ hf ⟨hrip', hload', hdst⟩
  refine ⟨hrip', hload', x64SimRel_update_of_frame hrel hf
    (hostReg_mask_disj_other dst flagsBit (by decide)) hdst⟩

private theorem bv_setWidth16_64_eq_and_ffff (x : UInt64) :
    (x.toBitVec.setWidth 16).setWidth 64 = (x &&& 0xFFFF).toBitVec := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_setWidth, UInt64.toBitVec_and, BitVec.getLsbD_and, hi, decide_true, Bool.true_and]
  have hm : (0xFFFF : UInt64).toBitVec.getLsbD i = decide (i < 16) := by
    have : ∀ k : Fin 64, (0xFFFF : UInt64).toBitVec.getLsbD k.val = decide (k.val < 16) := by decide
    exact this ⟨i, hi⟩
  rw [hm]; cases decide (i < 16) <;> simp

private theorem bv_ror16_movzx16_eq_bswap16 (x : UInt64) :
    ((((x.toBitVec &&& BitVec.ofNat 64 0xFFFFFFFFFFFF0000) |||
       ((x.toBitVec.setWidth 16).rotateRight 8).setWidth 64).setWidth 16).setWidth 64) =
      (Sbpf.bswap16 x).toBitVec := by
  rw [bswap16_toBitVec]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_or, BitVec.getLsbD_and, hi, decide_true, Bool.true_and]
  have hmhi : ∀ k : Fin 64, k.val < 16 → (BitVec.ofNat 64 0xFFFFFFFFFFFF0000).getLsbD k.val = false := by decide
  have hmff : ∀ k : Fin 16, (BitVec.ofNat 32 0xFFFF).getLsbD k.val = true := by decide
  have hmff_hi : ∀ k : Fin 64, ¬ (k.val < 16) → (BitVec.ofNat 32 0xFFFF).getLsbD k.val = false := by decide
  have hsw : ((x.toBitVec.setWidth 32 &&& BitVec.ofNat 32 0xFFFF).setWidth 64).setWidth 16 = x.toBitVec.setWidth 16 := by
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    have hj32 : j < 32 := by omega
    have hj64 : j < 64 := by omega
    simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_and, hj, hj32, hj64,
               decide_true, Bool.true_and, hmff ⟨j, hj⟩, Bool.and_true]
  by_cases h16 : i < 16
  · have hhi0 := hmhi ⟨i, hi⟩ h16
    simp only [h16, decide_true, Bool.true_and, hhi0, Bool.and_false, Bool.false_or, hsw]
  · have h0 := hmff_hi ⟨i, hi⟩ h16
    simp only [h16, decide_false, Bool.false_and, h0, Bool.and_false, Bool.false_or]
    exact (BitVec.getLsbD_of_ge _ _ (show 16 ≤ i by omega)).symm

/-- Exact host step count of `X64EmitOps.emitX64Endian`. -/
def endianSteps : EndianKind → Nat
  | .le64 => 0
  | .be16 => 2
  | _     => 1

/-- **Single-Source `emitX64Endian` Soundness (All 6 `EndianKind`s):**
    Proves directly on `X64EmitOps.emitX64Endian` that `.le16`/`.le32`/`.le64`/`.be16`/`.be32`/`.be64`
    update `X64SimRel` identically to `Sbpf.evalEndian`! -/
theorem x64Spec_emitX64Endian (prof : Profile) (zones : ZoneMap)
    (b : CodeBuf) (buf : ByteArray) (base : Addr) (off : Nat)
    (vm : VmState) (kind : EndianKind) (dst : Fin 10)
    (hem : EmittedAt b (emitX64Endian b kind dst.val.toUInt8) buf off) :
    X64StepSpec prof zones (endianSteps kind) (regBit (hostReg dst).val ||| flagsBit) 0
      (fun s => s.cpu.rip = base.add off ∧ CodeBuf.LoadedX64 prof.feat s base buf ∧ X64SimRel vm s)
      (fun _ s' => s'.cpu.rip = base.add (off + ((emitX64Endian b kind dst.val.toUInt8).bytes.size - b.bytes.size)) ∧
                   CodeBuf.LoadedX64 prof.feat s' base buf ∧
                   X64SimRel (vm.setReg dst.val.toUInt8 (evalEndian kind (vm.getReg dst.val.toUInt8))) s') := by
  have hlt : dst.val.toUInt8.toNat < 10 := by
    simp only [Nat.toUInt8, UInt8.toNat_ofNat']; rw [Nat.mod_eq_of_lt (by omega)]; exact dst.isLt
  have hnotge : ¬ (dst.val.toUInt8.toNat ≥ 10) := by omega
  have hhr : hostRegOf dst.val.toUInt8 = hostReg dst := by
    unfold hostRegOf; simp only [hlt, ↓reduceDIte]
    congr 1; apply Fin.ext; simp only [Nat.toUInt8, UInt8.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
  have hread : ∀ s, X64SimRel vm s → s.cpu.gpr.get (hostReg dst) = (vm.getReg dst.val.toUInt8).toBitVec :=
    fun s hrel => hrel.2.2 dst
  cases kind with
  | le64 =>
    have heqEmit : emitX64Endian b .le64 dst.val.toUInt8 = b := by unfold emitX64Endian; simp only [hnotge, ↓reduceIte]
    rw [heqEmit] at hem ⊢
    refine ⟨fun s htf ⟨hrip, hload, hrel⟩ =>
      ExecSteps.zero ⟨(X64Frame.refl prof.feat zones s htf).weaken (z₂ := 0) (u32_zero_subset _) (by decide), ?_, hload, ?_⟩⟩
    · simpa [Nat.sub_self, addr_add_zero] using hrip
    · exact x64SimRel_update_of_frame hrel
        ((X64Frame.refl prof.feat zones s htf).weaken (m₂ := regBit (hostReg dst).val ||| flagsBit) (z₂ := 0) (u32_zero_subset _) (by decide))
        (hostReg_mask_disj_other dst flagsBit (by decide)) (hread s hrel)
  | le16 =>
    have heqEmit : emitX64Endian b .le16 dst.val.toUInt8 = emitMovzx16_64 b (hostReg dst) (hostReg dst) := by
      unfold emitX64Endian; simp only [hnotge, ↓reduceIte, hhr]
    rw [heqEmit] at hem ⊢
    obtain ⟨hslice, hsz⟩ := hem.to_sliceAt (emitMovzx16_64_bytes b (hostReg dst) (hostReg dst))
    have hlen4 : (movzx16_64 (hostReg dst) (hostReg dst)).length = 4 := rfl
    have h1 := x64Spec_reg_of_bytes (prof := prof) (zones := zones) (dst := hostReg dst)
      (base := base) (buf := buf) (off := off) (bs := movzx16_64 (hostReg dst) (hostReg dst))
      (valFn := fun s => ((s.cpu.gpr.get (hostReg dst)).setWidth 16).setWidth 64)
      (fun s htf hb => (step_movzx16_64 prof s (hostReg dst) (hostReg dst) htf hb).mono fun s' hst => by
        rw [hlen4]; exact hst.1) hslice
    refine h1.conseq (fun _ ⟨hrip, hload, _⟩ => ⟨hrip, hload⟩) ?_
    intro s s' _ ⟨_, _, hrel⟩ hf ⟨hrip', hload', hdst⟩
    rw [hsz]
    refine ⟨hrip', hload', x64SimRel_update_of_frame hrel hf
      (hostReg_mask_disj_other dst flagsBit (by decide)) ?_⟩
    rw [hdst, hread s hrel, bv_setWidth16_64_eq_and_ffff]; rfl
  | le32 =>
    have heqEmit : emitX64Endian b .le32 dst.val.toUInt8 = emitMov32rr b (hostReg dst) (hostReg dst) := by
      unfold emitX64Endian; simp only [hnotge, ↓reduceIte, hhr]
    rw [heqEmit] at hem ⊢
    obtain ⟨hslice, hsz⟩ := hem.to_sliceAt (emitMov32rr_bytes b (hostReg dst) (hostReg dst))
    have h1 := x64Spec_reg_of_bytes (prof := prof) (zones := zones) (dst := hostReg dst)
      (base := base) (buf := buf) (off := off) (bs := mov32rr (hostReg dst) (hostReg dst))
      (valFn := fun s => ((s.cpu.gpr.get (hostReg dst)).setWidth 32).setWidth 64)
      (fun s htf hb => step_mov32rr prof s (hostReg dst) (hostReg dst) htf hb) hslice
    refine h1.conseq (fun _ ⟨hrip, hload, _⟩ => ⟨hrip, hload⟩) ?_
    intro s s' _ ⟨_, _, hrel⟩ hf ⟨hrip', hload', hdst⟩
    rw [hsz]
    refine ⟨hrip', hload', x64SimRel_update_of_frame hrel hf
      (hostReg_mask_disj_other dst flagsBit (by decide)) ?_⟩
    rw [hdst, hread s hrel, ← zext32_toBitVec]; rfl
  | be32 =>
    have heqEmit : emitX64Endian b .be32 dst.val.toUInt8 = emitBswap32 b (hostReg dst) := by
      unfold emitX64Endian; simp only [hnotge, ↓reduceIte, hhr]
    rw [heqEmit] at hem ⊢
    obtain ⟨hslice, hsz⟩ := hem.to_sliceAt (emitBswap32_bytes b (hostReg dst))
    have h1 := x64Spec_reg_of_bytes (prof := prof) (zones := zones) (dst := hostReg dst)
      (base := base) (buf := buf) (off := off) (bs := Trjitt.Emit.X64Encoder.bswap32 (hostReg dst))
      (valFn := fun s => (ZellicX86.bswap ((s.cpu.gpr.get (hostReg dst)).setWidth 32)).setWidth 64)
      (fun s htf hb => step_bswap32 prof s (hostReg dst) htf hb) hslice
    refine h1.conseq (fun _ ⟨hrip, hload, _⟩ => ⟨hrip, hload⟩) ?_
    intro s s' _ ⟨_, _, hrel⟩ hf ⟨hrip', hload', hdst⟩
    rw [hsz]
    refine ⟨hrip', hload', x64SimRel_update_of_frame hrel hf
      (hostReg_mask_disj_other dst flagsBit (by decide)) ?_⟩
    rw [hdst, hread s hrel, ← bswap32_toBitVec]; rfl
  | be64 =>
    have heqEmit : emitX64Endian b .be64 dst.val.toUInt8 = emitBswap64 b (hostReg dst) := by
      unfold emitX64Endian; simp only [hnotge, ↓reduceIte, hhr]
    rw [heqEmit] at hem ⊢
    obtain ⟨hslice, hsz⟩ := hem.to_sliceAt (emitBswap64_bytes b (hostReg dst))
    have hlen3 : (Trjitt.Emit.X64Encoder.bswap64 (hostReg dst)).length = 3 := rfl
    have h1 := x64Spec_reg_of_bytes (prof := prof) (zones := zones) (dst := hostReg dst)
      (base := base) (buf := buf) (off := off) (bs := Trjitt.Emit.X64Encoder.bswap64 (hostReg dst))
      (valFn := fun s => ZellicX86.bswap (s.cpu.gpr.get (hostReg dst)))
      (fun s htf hb => (step_bswap64 prof s (hostReg dst) htf hb).mono fun s' hst => by
        rw [hlen3]; exact hst) hslice
    refine h1.conseq (fun _ ⟨hrip, hload, _⟩ => ⟨hrip, hload⟩) ?_
    intro s s' _ ⟨_, _, hrel⟩ hf ⟨hrip', hload', hdst⟩
    rw [hsz]
    refine ⟨hrip', hload', x64SimRel_update_of_frame hrel hf
      (hostReg_mask_disj_other dst flagsBit (by decide)) ?_⟩
    rw [hdst, hread s hrel, ← bswap64_toBitVec]; rfl
  | be16 =>
    have heqEmit : emitX64Endian b .be16 dst.val.toUInt8 =
        emitMovzx16_64 (emitRor16imm b (hostReg dst) 8) (hostReg dst) (hostReg dst) := by
      unfold emitX64Endian; simp only [hnotge, ↓reduceIte, hhr]
    rw [heqEmit] at hem ⊢
    let bs1 := ror16imm (hostReg dst) 8
    let bs2 := movzx16_64 (hostReg dst) (hostReg dst)
    have hbytesAll : (emitMovzx16_64 (emitRor16imm b (hostReg dst) 8) (hostReg dst) (hostReg dst)).bytes =
        CodeBuf.pushBytes b.bytes ((bs1 ++ bs2).map byteToU8) := by
      rw [emitMovzx16_64_bytes, emitRor16imm_bytes, ← CodeBuf.pushBytes_append, ← List.map_append]
    obtain ⟨hslAll0, hsz0⟩ := hem.to_sliceAt hbytesAll
    have hslAll : CodeBuf.SliceAt buf off ((bs1.map byteToU8) ++ (bs2.map byteToU8)) := by
      simpa [List.map_append] using hslAll0
    have hsz : (emitMovzx16_64 (emitRor16imm b (hostReg dst) 8) (hostReg dst) (hostReg dst)).bytes.size - b.bytes.size =
        bs1.length + bs2.length := by
      simpa [List.length_append] using hsz0
    have hlen1 : bs1.length = 5 := rfl
    have hlen2 : bs2.length = 4 := rfl
    have hs1 := x64Spec_reg_of_bytes (prof := prof) (zones := zones) (dst := hostReg dst)
      (base := base) (buf := buf) (off := off) (bs := bs1)
      (valFn := fun s =>
        let old := s.cpu.gpr.get (hostReg dst)
        (old &&& BitVec.ofNat 64 0xFFFFFFFFFFFF0000) ||| ((old.setWidth 16).rotateRight 8).setWidth 64)
      (fun s htf hb => (step_ror16_8 prof s (hostReg dst) htf hb).mono fun s' hst => by
        rw [hlen1]; exact hst) hslAll.append_left
    have hs2 := x64Spec_reg_of_bytes (prof := prof) (zones := zones) (dst := hostReg dst)
      (base := base) (buf := buf) (off := off + bs1.length) (bs := bs2)
      (valFn := fun s => ((s.cpu.gpr.get (hostReg dst)).setWidth 16).setWidth 64)
      (fun s htf hb => (step_movzx16_64 prof s (hostReg dst) (hostReg dst) htf hb).mono fun s' hst => by
        rw [hlen2]; exact hst.1) (by simpa [List.length_map] using hslAll.append_right)
    have hseq : X64StepSpec prof zones (1 + 1)
        ((regBit (hostReg dst).val ||| flagsBit) ||| (regBit (hostReg dst).val ||| flagsBit)) (0 ||| 0)
        (fun s => s.cpu.rip = base.add off ∧ CodeBuf.LoadedX64 prof.feat s base buf ∧ X64SimRel vm s)
        (fun _ s' => s'.cpu.rip = base.add (off + (bs1.length + bs2.length)) ∧
                     CodeBuf.LoadedX64 prof.feat s' base buf ∧
                     X64SimRel (vm.setReg dst.val.toUInt8 (evalEndian .be16 (vm.getReg dst.val.toUInt8))) s') := by
      refine X64StepSpec.seq (hs1.conseq (fun _ ⟨hrip, hload, _⟩ => ⟨hrip, hload⟩)
        (fun _ _ _ _ _ p => p)) hs2 ?_ ?_
      · intro _ _ _ _ _ ⟨hrip1, hload1, _⟩; exact ⟨hrip1, hload1⟩
      · intro s s1 s2 _ ⟨_, _, hrel⟩ hf1 ⟨_, _, hd1⟩ hf2 ⟨hrip2, hload2, hd2⟩
        rw [Nat.add_assoc] at hrip2
        have hfr := hf1.trans hf2
        have hdisj : ∀ i : Fin 10, i ≠ dst →
            ((((regBit (hostReg dst).val ||| flagsBit) ||| (regBit (hostReg dst).val ||| flagsBit)) &&&
              regBit (hostReg i).val) == 0) = true := by
          intro i hne
          have h := hostReg_mask_disj_other dst flagsBit (by decide) i hne
          simpa [UInt32.or_self] using h
        refine ⟨hrip2, hload2, x64SimRel_update_of_frame hrel hfr hdisj ?_⟩
        rw [hd2, hd1, hread s hrel, bv_ror16_movzx16_eq_bswap16]; rfl
    have hweaken : X64StepSpec prof zones 2 (regBit (hostReg dst).val ||| flagsBit) 0
        (fun s => s.cpu.rip = base.add off ∧ CodeBuf.LoadedX64 prof.feat s base buf ∧ X64SimRel vm s)
        (fun _ s' => s'.cpu.rip = base.add (off + (bs1.length + bs2.length)) ∧
                     CodeBuf.LoadedX64 prof.feat s' base buf ∧
                     X64SimRel (vm.setReg dst.val.toUInt8 (evalEndian .be16 (vm.getReg dst.val.toUInt8))) s') := by
      simpa [UInt32.or_self] using hseq
    simpa [endianSteps, hsz] using hweaken

/-! ### 2.1 Single-Source `emitX64Alu64RegPure` & `emitX64Alu64ImmPure` (`X64StepSpec`) -/

/-- Exact host step count of `X64EmitOps.emitX64Alu64RegPure`. -/
def alu64RegPureSteps (op : AluOp) (sameReg : Bool) : Nat :=
  match op with
  | .mov => if sameReg then 0 else 1
  | .lsh | .rsh | .arsh => 2
  | .uhmul | .shmul => 3
  | .hor64 | .div | .mod | .sdiv | .smod => 0
  | _ => 1

/-- Exact `regMod` bitmask of `X64EmitOps.emitX64Alu64RegPure`. -/
def alu64RegPureMask (op : AluOp) (dst : X64Reg) : UInt32 :=
  match op with
  | .lsh | .rsh | .arsh => regBit dst.val ||| regBit 1 ||| flagsBit
  | .uhmul | .shmul     => regBit dst.val ||| regBit 0 ||| regBit 2 ||| flagsBit
  | _                   => regBit dst.val ||| flagsBit

/-- Predicate identifying the 13 pure (non-trapping) 64-bit register ALU ops. -/
def IsPureAlu64Reg : AluOp → Prop
  | .add | .sub | .mul | .or | .and | .xor | .mov | .neg | .lsh | .rsh | .arsh | .uhmul | .shmul => True
  | _ => False

/-- **Single-Source `emitX64Alu64RegPure` Soundness (All 13 Pure Register Ops):**
    Proves directly on `X64EmitOps.emitX64Alu64RegPure` over `ZellicX86` that every pure 64-bit
    register ALU op simulates `Sbpf.evalAlu64` and updates `X64SimRel` with minimal scratch mask. -/
theorem x64Spec_emitX64Alu64RegPure (prof : Profile) (zones : ZoneMap)
    (ver : Version) (b : CodeBuf) (buf : ByteArray) (base : Addr) (off : Nat)
    (vm : VmState) (op : AluOp) (hpure : IsPureAlu64Reg op) (dst src : Fin 10)
    (hem : EmittedAt b (emitX64Alu64RegPure b op (hostReg dst) (hostReg src)).1 buf off) :
    ∃ res, evalAlu64 ver op false (vm.getReg dst.val.toUInt8) (vm.getReg src.val.toUInt8) = some res ∧
      X64StepSpec prof zones (alu64RegPureSteps op (hostReg dst == hostReg src))
        (alu64RegPureMask op (hostReg dst)) 0
        (fun s => s.cpu.rip = base.add off ∧ CodeBuf.LoadedX64 prof.feat s base buf ∧ X64SimRel vm s)
        (fun _ s' =>
          s'.cpu.rip = base.add (off + ((emitX64Alu64RegPure b op (hostReg dst) (hostReg src)).1.bytes.size - b.bytes.size)) ∧
          CodeBuf.LoadedX64 prof.feat s' base buf ∧
          X64SimRel (vm.setReg dst.val.toUInt8 res) s') := by
  have hread : ∀ s (r : Fin 10), X64SimRel vm s → s.cpu.gpr.get (hostReg r) = (vm.getReg r.val.toUInt8).toBitVec :=
    fun s r hrel => hrel.2.2 r
  have mkAlu1 : ∀ (xop : X64AluOp) (hnc : xop ≠ .cmp) (res : UInt64)
      (heval : res.toBitVec = evalX64Alu xop (vm.getReg dst.val.toUInt8).toBitVec (vm.getReg src.val.toUInt8).toBitVec)
      (hem1 : EmittedAt b (emitAlu64rr b xop (hostReg dst) (hostReg src)) buf off),
      X64StepSpec prof zones 1 (regBit (hostReg dst).val ||| flagsBit) 0
        (fun s => s.cpu.rip = base.add off ∧ CodeBuf.LoadedX64 prof.feat s base buf ∧ X64SimRel vm s)
        (fun _ s' => s'.cpu.rip = base.add (off + ((emitAlu64rr b xop (hostReg dst) (hostReg src)).bytes.size - b.bytes.size)) ∧
                     CodeBuf.LoadedX64 prof.feat s' base buf ∧
                     X64SimRel (vm.setReg dst.val.toUInt8 res) s') := by
    intro xop hnc res heval hem1
    obtain ⟨hsl, hsz⟩ := hem1.to_sliceAt (emitAlu64rr_bytes b xop (hostReg dst) (hostReg src))
    have hlen3 : (alu64rr xop (hostReg dst) (hostReg src)).length = 3 := rfl
    have h1 := x64Spec_reg_of_bytes (prof := prof) (zones := zones) (dst := hostReg dst)
      (base := base) (buf := buf) (off := off) (bs := alu64rr xop (hostReg dst) (hostReg src))
      (valFn := fun s => evalX64Alu xop (s.cpu.gpr.get (hostReg dst)) (s.cpu.gpr.get (hostReg src)))
      (fun s htf hb => (step_alu64rr prof s xop hnc (hostReg dst) (hostReg src) htf hb).mono fun s' hst => by
        rw [hlen3]; exact hst) hsl
    refine h1.conseq (fun _ ⟨hrip, hload, _⟩ => ⟨hrip, hload⟩) ?_
    intro s s' _ ⟨_, _, hrel⟩ hf ⟨hrip', hload', hdst⟩
    rw [hsz]
    refine ⟨hrip', hload', x64SimRel_update_of_frame hrel hf
      (hostReg_mask_disj_other dst flagsBit (by decide)) ?_⟩
    rw [hdst, hread s dst hrel, hread s src hrel, ← heval]
  have mkShiftCl : ∀ (sop : X64ShiftOp) (res : UInt64)
      (heval : res.toBitVec = evalX64Shift sop (vm.getReg dst.val.toUInt8).toBitVec
        (((vm.getReg src.val.toUInt8).toBitVec.setWidth 8).toNat % 64))
      (hem2 : EmittedAt b (emitShift64cl (emitMov64rr b rcx (hostReg src)) sop (hostReg dst)) buf off),
      X64StepSpec prof zones 2 (regBit (hostReg dst).val ||| regBit 1 ||| flagsBit) 0
        (fun s => s.cpu.rip = base.add off ∧ CodeBuf.LoadedX64 prof.feat s base buf ∧ X64SimRel vm s)
        (fun _ s' => s'.cpu.rip = base.add (off + ((emitShift64cl (emitMov64rr b rcx (hostReg src)) sop (hostReg dst)).bytes.size - b.bytes.size)) ∧
                     CodeBuf.LoadedX64 prof.feat s' base buf ∧
                     X64SimRel (vm.setReg dst.val.toUInt8 res) s') := by
    intro sop res heval hem2
    let bs1 := mov64rr rcx (hostReg src)
    let bs2 := shift64cl sop (hostReg dst)
    have hbytesAll : (emitShift64cl (emitMov64rr b rcx (hostReg src)) sop (hostReg dst)).bytes =
        CodeBuf.pushBytes b.bytes ((bs1 ++ bs2).map byteToU8) := by
      rw [emitShift64cl_bytes, emitMov64rr_bytes, ← CodeBuf.pushBytes_append, ← List.map_append]
    obtain ⟨hslAll0, hsz0⟩ := hem2.to_sliceAt hbytesAll
    have hslAll : CodeBuf.SliceAt buf off ((bs1.map byteToU8) ++ (bs2.map byteToU8)) := by
      simpa [List.map_append] using hslAll0
    have hsz : (emitShift64cl (emitMov64rr b rcx (hostReg src)) sop (hostReg dst)).bytes.size - b.bytes.size =
        bs1.length + bs2.length := by simpa [List.length_append] using hsz0
    have hlen1 : bs1.length = 3 := rfl
    have hlen2 : bs2.length = 3 := rfl
    have hs1 := x64Spec_reg_of_bytes (prof := prof) (zones := zones) (dst := rcx)
      (base := base) (buf := buf) (off := off) (bs := bs1)
      (valFn := fun s => s.cpu.gpr.get (hostReg src))
      (fun s htf hb => (step_mov64rr prof s rcx (hostReg src) htf hb).mono fun s' hst => by
        rw [hlen1]; exact hst) hslAll.append_left
    have hs2 := x64Spec_reg_of_bytes (prof := prof) (zones := zones) (dst := hostReg dst)
      (base := base) (buf := buf) (off := off + bs1.length) (bs := bs2)
      (valFn := fun s => evalX64Shift sop (s.cpu.gpr.get (hostReg dst)) (((s.cpu.gpr.get rcx).setWidth 8).toNat % 64))
      (fun s htf hb => (step_shift64cl prof s sop (hostReg dst) htf hb).mono fun s' hst => by
        rw [hlen2]; exact hst) (by simpa [List.length_map] using hslAll.append_right)
    have hseq : X64StepSpec prof zones (1 + 1)
        ((regBit rcx.val ||| flagsBit) ||| (regBit (hostReg dst).val ||| flagsBit)) (0 ||| 0)
        (fun s => s.cpu.rip = base.add off ∧ CodeBuf.LoadedX64 prof.feat s base buf ∧ X64SimRel vm s)
        (fun _ s' => s'.cpu.rip = base.add (off + (bs1.length + bs2.length)) ∧
                     CodeBuf.LoadedX64 prof.feat s' base buf ∧
                     X64SimRel (vm.setReg dst.val.toUInt8 res) s') := by
      refine X64StepSpec.seq (hs1.conseq (fun _ ⟨hrip, hload, _⟩ => ⟨hrip, hload⟩)
        (fun _ _ _ _ _ p => p)) hs2 ?_ ?_
      · intro _ _ _ _ _ ⟨hrip1, hload1, _⟩; exact ⟨hrip1, hload1⟩
      · intro s s1 s2 _ ⟨_, _, hrel⟩ hf1 ⟨_, _, hrcx⟩ hf2 ⟨hrip2, hload2, hdst⟩
        rw [Nat.add_assoc] at hrip2
        have hdst1 : s1.cpu.gpr.get (hostReg dst) = s.cpu.gpr.get (hostReg dst) :=
          hf1.gpr (hostReg dst) (mask_1f_disj_dst dst)
        have hfr := (hf1.trans hf2).weaken (m₂ := regBit (hostReg dst).val ||| regBit 1 ||| flagsBit)
          (z₂ := 0) (mask_sub_1f_dstf_dst1f dst) (by decide)
        refine ⟨hrip2, hload2, x64SimRel_update_of_frame hrel hfr
          (by
            have h := hostReg_mask_disj_other dst (regBit 1 ||| flagsBit) (by decide)
            simpa [UInt32.or_assoc] using h) ?_⟩
        rw [hdst, hdst1, hrcx, hread s dst hrel, hread s src hrel, ← heval]
    have hfinal := x64StepSpec_weaken (z₂ := 0) hseq (mask_sub_1f_dstf_dst1f dst) (by decide)
    simpa [hsz] using hfinal
  cases op with
  | hor64 | div | mod | sdiv | smod => exact absurd hpure (by simp [IsPureAlu64Reg])
  | add =>
    refine ⟨_, rfl, ?_⟩
    simpa [emitX64Alu64RegPure, alu64RegPureSteps, alu64RegPureMask] using
      mkAlu1 .add (by decide) _ rfl hem
  | sub =>
    refine ⟨_, rfl, ?_⟩
    simpa [emitX64Alu64RegPure, alu64RegPureSteps, alu64RegPureMask] using
      mkAlu1 .sub (by decide) _ rfl hem
  | or =>
    refine ⟨_, rfl, ?_⟩
    simpa [emitX64Alu64RegPure, alu64RegPureSteps, alu64RegPureMask] using
      mkAlu1 .or (by decide) _ rfl hem
  | and =>
    refine ⟨_, rfl, ?_⟩
    simpa [emitX64Alu64RegPure, alu64RegPureSteps, alu64RegPureMask] using
      mkAlu1 .and (by decide) _ rfl hem
  | xor =>
    refine ⟨_, rfl, ?_⟩
    simpa [emitX64Alu64RegPure, alu64RegPureSteps, alu64RegPureMask] using
      mkAlu1 .xor (by decide) _ rfl hem
  | mul =>
    refine ⟨_, rfl, ?_⟩
    dsimp only [emitX64Alu64RegPure, alu64RegPureSteps, alu64RegPureMask] at hem ⊢
    obtain ⟨hsl, hsz⟩ := hem.to_sliceAt (emitImul64rr_bytes b (hostReg dst) (hostReg src))
    have hlen4 : (imul64rr (hostReg dst) (hostReg src)).length = 4 := rfl
    have h1 := x64Spec_reg_of_bytes (prof := prof) (zones := zones) (dst := hostReg dst)
      (base := base) (buf := buf) (off := off) (bs := imul64rr (hostReg dst) (hostReg src))
      (valFn := fun s => s.cpu.gpr.get (hostReg dst) * s.cpu.gpr.get (hostReg src))
      (fun s htf hb => (step_imul64rr prof s (hostReg dst) (hostReg src) htf hb).mono fun s' hst => by
        rw [hlen4]; exact hst) hsl
    refine h1.conseq (fun _ ⟨hrip, hload, _⟩ => ⟨hrip, hload⟩) ?_
    intro s s' _ ⟨_, _, hrel⟩ hf ⟨hrip', hload', hdst⟩
    rw [hsz]
    refine ⟨hrip', hload', x64SimRel_update_of_frame hrel hf
      (hostReg_mask_disj_other dst flagsBit (by decide)) ?_⟩
    rw [hdst, hread s dst hrel, hread s src hrel]; rfl
  | mov =>
    refine ⟨_, rfl, ?_⟩
    dsimp only [emitX64Alu64RegPure, alu64RegPureSteps, alu64RegPureMask] at hem ⊢
    by_cases hsame : (hostReg dst == hostReg src) = true
    · have heqr : dst = src := hostReg_injective (beq_iff_eq.mp hsame)
      subst heqr
      simp only [beq_self_eq_true, ↓reduceIte] at hem ⊢
      refine ⟨fun s htf ⟨hrip, hload, hrel⟩ =>
        ExecSteps.zero ⟨(X64Frame.refl prof.feat zones s htf).weaken (z₂ := 0) (u32_zero_subset _) (by decide), ?_, hload, ?_⟩⟩
      · simpa [Nat.sub_self, addr_add_zero] using hrip
      · exact x64SimRel_update_of_frame hrel
          ((X64Frame.refl prof.feat zones s htf).weaken (m₂ := regBit (hostReg dst).val ||| flagsBit) (z₂ := 0) (u32_zero_subset _) (by decide))
          (hostReg_mask_disj_other dst flagsBit (by decide)) (hread s dst hrel)
    · simp only [hsame, Bool.false_eq_true, ↓reduceIte] at hem ⊢
      obtain ⟨hsl, hsz⟩ := hem.to_sliceAt (emitMov64rr_bytes b (hostReg dst) (hostReg src))
      have hlen3 : (mov64rr (hostReg dst) (hostReg src)).length = 3 := rfl
      have h1 := x64Spec_reg_of_bytes (prof := prof) (zones := zones) (dst := hostReg dst)
        (base := base) (buf := buf) (off := off) (bs := mov64rr (hostReg dst) (hostReg src))
        (valFn := fun s => s.cpu.gpr.get (hostReg src))
        (fun s htf hb => (step_mov64rr prof s (hostReg dst) (hostReg src) htf hb).mono fun s' hst => by
          rw [hlen3]; exact hst) hsl
      refine h1.conseq (fun _ ⟨hrip, hload, _⟩ => ⟨hrip, hload⟩) ?_
      intro s s' _ ⟨_, _, hrel⟩ hf ⟨hrip', hload', hdst⟩
      rw [hsz]
      refine ⟨hrip', hload', x64SimRel_update_of_frame hrel hf
        (hostReg_mask_disj_other dst flagsBit (by decide)) ?_⟩
      rw [hdst, hread s src hrel]
  | neg =>
    refine ⟨_, rfl, ?_⟩
    dsimp only [emitX64Alu64RegPure, alu64RegPureSteps, alu64RegPureMask] at hem ⊢
    obtain ⟨hsl, hsz⟩ := hem.to_sliceAt (emitNeg64_bytes b (hostReg dst))
    have hlen3 : (neg64 (hostReg dst)).length = 3 := rfl
    have h1 := x64Spec_reg_of_bytes (prof := prof) (zones := zones) (dst := hostReg dst)
      (base := base) (buf := buf) (off := off) (bs := neg64 (hostReg dst))
      (valFn := fun s => 0 - s.cpu.gpr.get (hostReg dst))
      (fun s htf hb => (step_neg64 prof s (hostReg dst) htf hb).mono fun s' hst => by
        rw [hlen3]; exact hst) hsl
    refine h1.conseq (fun _ ⟨hrip, hload, _⟩ => ⟨hrip, hload⟩) ?_
    intro s s' _ ⟨_, _, hrel⟩ hf ⟨hrip', hload', hdst⟩
    rw [hsz]
    refine ⟨hrip', hload', x64SimRel_update_of_frame hrel hf
      (hostReg_mask_disj_other dst flagsBit (by decide)) ?_⟩
    rw [hdst, hread s dst hrel]; rfl
  | lsh =>
    refine ⟨_, rfl, ?_⟩
    simpa [emitX64Alu64RegPure, alu64RegPureSteps, alu64RegPureMask] using
      mkShiftCl .shl _ (uint64_shl_and63_toBitVec _ _) hem
  | rsh =>
    refine ⟨_, rfl, ?_⟩
    simpa [emitX64Alu64RegPure, alu64RegPureSteps, alu64RegPureMask] using
      mkShiftCl .shr _ (uint64_shr_and63_toBitVec _ _) hem
  | arsh =>
    refine ⟨_, rfl, ?_⟩
    simpa [emitX64Alu64RegPure, alu64RegPureSteps, alu64RegPureMask] using
      mkShiftCl .sar _ (arsh64_toBitVec _ _) hem
  | uhmul =>
    refine ⟨_, rfl, ?_⟩
    dsimp only [emitX64Alu64RegPure, alu64RegPureSteps, alu64RegPureMask] at hem ⊢
    let bs1 := mov64rr rax (hostReg dst)
    let bs2 := mul64 (hostReg src)
    let bs3 := mov64rr (hostReg dst) rdx
    have hbytesAll : (emitMov64rr (emitMul64 (emitMov64rr b rax (hostReg dst)) (hostReg src)) (hostReg dst) rdx).bytes =
        CodeBuf.pushBytes b.bytes (((bs1 ++ bs2) ++ bs3).map byteToU8) := by
      simp only [bs1, bs2, bs3, emitMov64rr_bytes, emitMul64_bytes,
                 ← CodeBuf.pushBytes_append, ← List.map_append]
    obtain ⟨hslAll0, hsz0⟩ := hem.to_sliceAt hbytesAll
    have hslAll : CodeBuf.SliceAt buf off (((bs1.map byteToU8) ++ (bs2.map byteToU8)) ++ (bs3.map byteToU8)) := by
      simpa [List.map_append] using hslAll0
    have hsz : (emitMov64rr (emitMul64 (emitMov64rr b rax (hostReg dst)) (hostReg src)) (hostReg dst) rdx).bytes.size - b.bytes.size =
        bs1.length + bs2.length + bs3.length := by
      simpa [List.length_append, Nat.add_assoc] using hsz0
    have hsl1 := hslAll.append_left.append_left
    have hsl2 : CodeBuf.SliceAt buf (off + bs1.length) (bs2.map byteToU8) := by
      simpa [List.length_map] using hslAll.append_left.append_right
    have hsl3 : CodeBuf.SliceAt buf (off + bs1.length + bs2.length) (bs3.map byteToU8) := by
      simpa [List.length_map, List.length_append, Nat.add_assoc] using hslAll.append_right
    refine ⟨fun s htf ⟨hrip, hload, hrel⟩ => ?_⟩
    have hb1 : BytesAt prof.feat s s.cpu.rip bs1 := by rw [hrip]; exact bytesAt_of_sliceAt_x64 hload hsl1
    refine ExecSteps.trans (n1 := 1) (n2 := 2) (step_mov64rr prof s rax (hostReg dst) htf hb1) fun s1 hst1 => ?_
    have hload1 := loadedX64_of_same_mem_pkru hload (by rw [hst1.proc_eq]) hst1.pkru_eq
    have hb2 : BytesAt prof.feat s1 s1.cpu.rip bs2 := by
      rw [hst1.rip_eq, hrip, addr_add_add]; exact bytesAt_of_sliceAt_x64 hload1 hsl2
    refine ExecSteps.trans (n1 := 1) (n2 := 1) (step_mul64 prof s1 (hostReg src) hst1.tf_false hb2) fun s2 hst2 => ?_
    have hload2 := loadedX64_of_same_mem_pkru hload1 (by rw [hst2.proc_eq]) hst2.pkru_eq
    have hb3 : BytesAt prof.feat s2 s2.cpu.rip bs3 := by
      rw [hst2.rip_eq, hst1.rip_eq, hrip, addr_add_add, addr_add_add]
      exact bytesAt_of_sliceAt_x64 hload2 hsl3
    refine (step_mov64rr prof s2 (hostReg dst) rdx hst2.tf_false hb3).mono fun s3 hst3 => ?_
    have hst13 := (hst1.trans hst2).trans hst3
    have hfr : X64Frame prof.feat zones (regBit (hostReg dst).val ||| regBit 0 ||| regBit 2 ||| flagsBit) 0 s s3 := by
      refine X64Frame.of_proc_eq hst3.tf_false hst13.pkru_eq hst13.proc_eq ?_
        (fun h0 => absurd (u32_and_or_eq_zero_right h0) (by decide))
      intro r hclear
      have hneDst : hostReg dst ≠ r := fun h => by subst h; rw [mask_dst02f_self dst] at hclear; cases hclear
      have hneRax : rax ≠ r := fun h => by subst h; rw [mask_dst02f_rax dst] at hclear; cases hclear
      have hneRdx : rdx ≠ r := fun h => by subst h; rw [mask_dst02f_rdx dst] at hclear; cases hclear
      rw [hst3.gprs_eq, gprs_get_set_ne _ hneDst, hst2.gprs_eq, gprs_get_set_ne _ hneRdx,
          gprs_get_set_ne _ hneRax, hst1.gprs_eq, gprs_get_set_ne _ hneRax]
    refine ⟨hfr, ?_, x64Frame_preserve_loadedX64_pure hfr hload, ?_⟩
    · rw [hst3.rip_eq, hst2.rip_eq, hst1.rip_eq, hrip, hsz]
      simp only [bs1, bs2, bs3, mov64rr, mul64, List.length_cons, List.length_nil, addr_add_add]
    · refine x64SimRel_update_of_frame hrel hfr
        (by have h := hostReg_mask_disj_other dst (regBit 0 ||| regBit 2 ||| flagsBit) (by decide)
            simpa [UInt32.or_assoc] using h) ?_
      rw [hst3.gprs_eq, gprs_get_set_self, hst2.gprs_eq, gprs_get_set_self, hst1.gprs_eq,
          gprs_get_set_self, gprs_get_set_ne _ (hostReg_ne_rax src).symm,
          hread s dst hrel, hread s src hrel]
      exact (uhmul_toBitVec _ _).symm
  | shmul =>
    refine ⟨_, rfl, ?_⟩
    dsimp only [emitX64Alu64RegPure, alu64RegPureSteps, alu64RegPureMask] at hem ⊢
    let bs1 := mov64rr rax (hostReg dst)
    let bs2 := imul64Wide (hostReg src)
    let bs3 := mov64rr (hostReg dst) rdx
    have hbytesAll : (emitMov64rr (emitImul64Wide (emitMov64rr b rax (hostReg dst)) (hostReg src)) (hostReg dst) rdx).bytes =
        CodeBuf.pushBytes b.bytes (((bs1 ++ bs2) ++ bs3).map byteToU8) := by
      simp only [bs1, bs2, bs3, emitMov64rr_bytes, emitImul64Wide_bytes,
                 ← CodeBuf.pushBytes_append, ← List.map_append]
    obtain ⟨hslAll0, hsz0⟩ := hem.to_sliceAt hbytesAll
    have hslAll : CodeBuf.SliceAt buf off (((bs1.map byteToU8) ++ (bs2.map byteToU8)) ++ (bs3.map byteToU8)) := by
      simpa [List.map_append] using hslAll0
    have hsz : (emitMov64rr (emitImul64Wide (emitMov64rr b rax (hostReg dst)) (hostReg src)) (hostReg dst) rdx).bytes.size - b.bytes.size =
        bs1.length + bs2.length + bs3.length := by
      simpa [List.length_append, Nat.add_assoc] using hsz0
    have hsl1 := hslAll.append_left.append_left
    have hsl2 : CodeBuf.SliceAt buf (off + bs1.length) (bs2.map byteToU8) := by
      simpa [List.length_map] using hslAll.append_left.append_right
    have hsl3 : CodeBuf.SliceAt buf (off + bs1.length + bs2.length) (bs3.map byteToU8) := by
      simpa [List.length_map, List.length_append, Nat.add_assoc] using hslAll.append_right
    refine ⟨fun s htf ⟨hrip, hload, hrel⟩ => ?_⟩
    have hb1 : BytesAt prof.feat s s.cpu.rip bs1 := by rw [hrip]; exact bytesAt_of_sliceAt_x64 hload hsl1
    refine ExecSteps.trans (n1 := 1) (n2 := 2) (step_mov64rr prof s rax (hostReg dst) htf hb1) fun s1 hst1 => ?_
    have hload1 := loadedX64_of_same_mem_pkru hload (by rw [hst1.proc_eq]) hst1.pkru_eq
    have hb2 : BytesAt prof.feat s1 s1.cpu.rip bs2 := by
      rw [hst1.rip_eq, hrip, addr_add_add]; exact bytesAt_of_sliceAt_x64 hload1 hsl2
    refine ExecSteps.trans (n1 := 1) (n2 := 1) (step_imul64Wide prof s1 (hostReg src) hst1.tf_false hb2) fun s2 hst2 => ?_
    have hload2 := loadedX64_of_same_mem_pkru hload1 (by rw [hst2.proc_eq]) hst2.pkru_eq
    have hb3 : BytesAt prof.feat s2 s2.cpu.rip bs3 := by
      rw [hst2.rip_eq, hst1.rip_eq, hrip, addr_add_add, addr_add_add]
      exact bytesAt_of_sliceAt_x64 hload2 hsl3
    refine (step_mov64rr prof s2 (hostReg dst) rdx hst2.tf_false hb3).mono fun s3 hst3 => ?_
    have hst13 := (hst1.trans hst2).trans hst3
    have hfr : X64Frame prof.feat zones (regBit (hostReg dst).val ||| regBit 0 ||| regBit 2 ||| flagsBit) 0 s s3 := by
      refine X64Frame.of_proc_eq hst3.tf_false hst13.pkru_eq hst13.proc_eq ?_
        (fun h0 => absurd (u32_and_or_eq_zero_right h0) (by decide))
      intro r hclear
      have hneDst : hostReg dst ≠ r := fun h => by subst h; rw [mask_dst02f_self dst] at hclear; cases hclear
      have hneRax : rax ≠ r := fun h => by subst h; rw [mask_dst02f_rax dst] at hclear; cases hclear
      have hneRdx : rdx ≠ r := fun h => by subst h; rw [mask_dst02f_rdx dst] at hclear; cases hclear
      rw [hst3.gprs_eq, gprs_get_set_ne _ hneDst, hst2.gprs_eq, gprs_get_set_ne _ hneRdx,
          gprs_get_set_ne _ hneRax, hst1.gprs_eq, gprs_get_set_ne _ hneRax]
    refine ⟨hfr, ?_, x64Frame_preserve_loadedX64_pure hfr hload, ?_⟩
    · rw [hst3.rip_eq, hst2.rip_eq, hst1.rip_eq, hrip, hsz]
      simp only [bs1, bs2, bs3, mov64rr, imul64Wide, List.length_cons, List.length_nil, addr_add_add]
    · refine x64SimRel_update_of_frame hrel hfr
        (by have h := hostReg_mask_disj_other dst (regBit 0 ||| regBit 2 ||| flagsBit) (by decide)
            simpa [UInt32.or_assoc] using h) ?_
      rw [hst3.gprs_eq, gprs_get_set_self, hst2.gprs_eq, gprs_get_set_self, hst1.gprs_eq,
          gprs_get_set_self, gprs_get_set_ne _ (hostReg_ne_rax src).symm,
          hread s dst hrel, hread s src hrel]
      exact (shmul_toBitVec _ _).symm

/-- **Single-Source 1-Instruction `IMUL64 r64, r64, imm32` (`emitX64Alu64ImmPure .mul`) Soundness:**
    Certifies the Zen 5 `0x6B`/`0x69` 3-operand immediate multiply directly inside `emitX64Alu64ImmPure`! -/
theorem x64Spec_emitX64Alu64ImmPure_mul (prof : Profile) (zones : ZoneMap)
    (ver : Version) (b : CodeBuf) (buf : ByteArray) (base : Addr) (off : Nat)
    (vm : VmState) (dst : Fin 10) (imm : Int32)
    (hem : EmittedAt b (emitX64Alu64ImmPure ver b .mul (hostReg dst) imm).1 buf off) :
    X64StepSpec prof zones 1 (regBit (hostReg dst).val ||| flagsBit) 0
      (fun s => s.cpu.rip = base.add off ∧ CodeBuf.LoadedX64 prof.feat s base buf ∧ X64SimRel vm s)
      (fun _ s' =>
        s'.cpu.rip = base.add (off + ((emitX64Alu64ImmPure ver b .mul (hostReg dst) imm).1.bytes.size - b.bytes.size)) ∧
        CodeBuf.LoadedX64 prof.feat s' base buf ∧
        X64SimRel (vm.setReg dst.val.toUInt8 (vm.getReg dst.val.toUInt8 * sext32To64 imm)) s') := by
  dsimp only [emitX64Alu64ImmPure] at hem ⊢
  obtain ⟨hsl, hsz⟩ := hem.to_sliceAt (emitImul64rri32_bytes b (hostReg dst) (hostReg dst) imm)
  have h1 := x64Spec_reg_of_bytes (prof := prof) (zones := zones) (dst := hostReg dst)
    (base := base) (buf := buf) (off := off) (bs := imul64rri32 (hostReg dst) (hostReg dst) imm)
    (valFn := fun s => s.cpu.gpr.get (hostReg dst) * imm.toBitVec.signExtend 64)
    (fun s htf hb => step_imul64rri32 prof s (hostReg dst) (hostReg dst) imm htf hb) hsl
  refine h1.conseq (fun _ ⟨hrip, hload, _⟩ => ⟨hrip, hload⟩) ?_
  intro s s' _ ⟨_, _, hrel⟩ hf ⟨hrip', hload', hdst⟩
  rw [hsz]
  refine ⟨hrip', hload', x64SimRel_update_of_frame hrel hf
    (hostReg_mask_disj_other dst flagsBit (by decide)) ?_⟩
  rw [hdst, hrel.2.2 dst, ← sext32To64_toBitVec]; rfl

end CoreAluAndEndian


theorem bv_mul64_hi_toNat (a b : BitVec 64) :
    ((a.setWidth 128 * b.setWidth 128).extractLsb' 64 64).toNat = (a.toNat * b.toNat) / 2 ^ 64 := by
  rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, BitVec.toNat_mul,
      BitVec.toNat_setWidth, BitVec.toNat_setWidth]
  have ha : a.toNat < 2 ^ 64 := a.isLt
  have hb : b.toNat < 2 ^ 64 := b.isLt
  have ha128 : a.toNat < 2 ^ 128 := Nat.lt_trans ha (by decide)
  have hb128 : b.toNat < 2 ^ 128 := Nat.lt_trans hb (by decide)
  rw [Nat.mod_eq_of_lt ha128, Nat.mod_eq_of_lt hb128]
  have hprod : a.toNat * b.toNat < 2 ^ 128 := by
    have := Nat.mul_lt_mul_of_lt_of_lt ha hb
    simpa [show (2 ^ 64 : Nat) * 2 ^ 64 = 2 ^ 128 by decide] using this
  have hq : a.toNat * b.toNat / 2 ^ 64 < 2 ^ 64 :=
    Nat.div_lt_of_lt_mul (by simpa [show (2 ^ 64 : Nat) * 2 ^ 64 = 2 ^ 128 by decide] using hprod)
  rw [Nat.mod_eq_of_lt hprod, Nat.mod_eq_of_lt hq]

theorem emittedAt_split {b b1 b2 : CodeBuf} {buf : ByteArray} {off : Nat}
    (hle1 : b.bytes.size ≤ b1.bytes.size)
    (hpre12 : CodeBuf.IsPrefix b1.bytes b2.bytes)
    (hem : EmittedAt b b2 buf off) :
    EmittedAt b b1 buf off ∧ EmittedAt b1 b2 buf (off + (b1.bytes.size - b.bytes.size)) := by
  have hle2 : b1.bytes.size ≤ b2.bytes.size := hpre12.1
  refine ⟨⟨hle1, by have := hem.2.1; omega, fun i hi => ?_⟩,
          ⟨hle2, by have := hem.2.1; omega, fun i hi => ?_⟩⟩
  · rw [hem.2.2 i (by omega), hpre12.2 (b.bytes.size + i) (by omega)]
  · have hidx : off + (b1.bytes.size - b.bytes.size) + i = off + ((b1.bytes.size - b.bytes.size) + i) := by omega
    have hidx2 : b.bytes.size + ((b1.bytes.size - b.bytes.size) + i) = b1.bytes.size + i := by omega
    rw [hidx, hem.2.2 _ (by omega), hidx2]

theorem isPrefix_emitImm64Compact (b : CodeBuf) (dst : X64Reg) (v : UInt64) :
    CodeBuf.IsPrefix b.bytes (emitImm64Compact b dst v).bytes := by
  unfold emitImm64Compact
  split
  · rw [emitAlu32rr_bytes]; exact CodeBuf.isPrefix_pushBytes _ _
  · split
    · rw [emitMov32ri_bytes]; exact CodeBuf.isPrefix_pushBytes _ _
    · split
      · rw [emitMov64ri32_bytes]; exact CodeBuf.isPrefix_pushBytes _ _
      · rw [emitMov64ri_bytes]; exact CodeBuf.isPrefix_pushBytes _ _

theorem isPrefix_emitMul64 (b : CodeBuf) (src : X64Reg) :
    CodeBuf.IsPrefix b.bytes (emitMul64 b src).bytes := by
  rw [emitMul64_bytes]; exact CodeBuf.isPrefix_pushBytes _ _

theorem isPrefix_emitMov64rr (b : CodeBuf) (dst src : X64Reg) :
    CodeBuf.IsPrefix b.bytes (emitMov64rr b dst src).bytes := by
  rw [emitMov64rr_bytes]; exact CodeBuf.isPrefix_pushBytes _ _

theorem isPrefix_emitMov32rr (b : CodeBuf) (dst src : X64Reg) :
    CodeBuf.IsPrefix b.bytes (emitMov32rr b dst src).bytes := by
  rw [emitMov32rr_bytes]; exact CodeBuf.isPrefix_pushBytes _ _

theorem isPrefix_emitAlu64rr (b : CodeBuf) (op : X64AluOp) (dst src : X64Reg) :
    CodeBuf.IsPrefix b.bytes (emitAlu64rr b op dst src).bytes := by
  rw [emitAlu64rr_bytes]; exact CodeBuf.isPrefix_pushBytes _ _

theorem isPrefix_emitShift64imm (b : CodeBuf) (op : X64ShiftOp) (dst : X64Reg) (imm : UInt8) :
    CodeBuf.IsPrefix b.bytes (emitShift64imm b op dst imm).bytes := by
  rw [emitShift64imm_bytes]; exact CodeBuf.isPrefix_pushBytes _ _


#trjitt_verify_axioms EmittedAt.of_applyX64Rel32Fixups
#trjitt_verify_axioms applyX64Rel32Fixups_readI32LE_target
#trjitt_verify_axioms rel8_target_exact
#trjitt_verify_axioms step_push64
#trjitt_verify_axioms step_pop64
#trjitt_verify_axioms test_self_rflags_cond_eq_evalJcc64_zero
#trjitt_verify_axioms x64Spec_emitImm64Compact
#trjitt_verify_axioms x64Spec_emitSext32Compact
#trjitt_verify_axioms x64Spec_emitX64Lddw
#trjitt_verify_axioms x64Spec_emitX64Endian
#trjitt_verify_axioms x64Spec_emitX64Alu64RegPure
#trjitt_verify_axioms x64Spec_emitX64Alu64ImmPure_mul

end Trjitt.Backend.X64Proofs
