import Trjitt.Backend.Arm64MacroProofs
import Trjitt.Backend.TargetCfgSim
import Trjitt.Backend.IndexedWinGuard
import Trjitt.EndToEndWitness
import Trjitt.CAbiExports

/-!
# ARM64 memory, linked control flow and execution of a compiled block

The executable witness is `MovExit.compileArm64_e2e`. It starts with
verified sBPF text and uses the complete production compilation pipeline.
`MovExit.packedSegment_execution` also goes through the simulation interface.
Both have closed entry and exit states. The reusable instruction theorems
below use the extended LNSym stepper and the production relocation pass.
-/

namespace Trjitt.Backend.Arm64MemCallProofs

open BitVec Trjitt.Sbpf Trjitt.Ir
open Trjitt.Tactics Trjitt.Tactics.LnsymSim Trjitt.Tactics.FrameSpec
open Trjitt.Emit.Arm64Encoder Trjitt.Emit.Arm64Stepper Trjitt.Emit.Arm64BranchFrames
open Trjitt.Emit.MemAndCallSim
open Trjitt.Backend.BitVecBridges Trjitt.Backend.Arm64IsaLemmas
open Trjitt.Backend.Arm64Emit Trjitt.Backend.Arm64ExtStepper
open Trjitt.Backend.Arm64ProofBase Trjitt.Backend.Arm64CoreSpecs
open Trjitt.Backend.TargetCfgSim
open Trjitt.EndToEnd Trjitt.CAbiExports

/-! ## Stores and instruction fetch

LNSym has separate instruction and data stores. Preservation of fetch is
unconditional. Preservation of the corresponding data bytes uses separation. -/

theorem loadedArm64_write_mem_bytes {s : ArmState} {base : BitVec 64} {code : ByteArray}
    (h : CodeBuf.LoadedArm64 s base code) (n : Nat) (addr : BitVec 64) (v : BitVec (n * 8)) :
    CodeBuf.LoadedArm64 (write_mem_bytes n addr v s) base code :=
  loadedArm64_of_program_eq h (write_mem_bytes_program addr v)

theorem loadedArm64_write_disjoint {s : ArmState} {base : BitVec 64} {code : ByteArray}
    (h : CodeBuf.LoadedArm64 s base code) (dst : HostSpan) (off n : Nat) (v : BitVec (n * 8))
    (hd : dst.canonicalLa48) (hc : (HostSpan.mk base code.size).canonicalLa48)
    (hsep : dst.disjoint ⟨base, code.size⟩) (hb : off + n ≤ dst.len) :
    let s' := write_mem_bytes n (dst.base + BitVec.ofNat 64 off) v s
    CodeBuf.LoadedArm64 s' base code ∧
      ∀ i, i < code.size → s'.mem (base + BitVec.ofNat 64 i) = s.mem (base + BitVec.ofNat 64 i) :=
  ⟨loadedArm64_write_mem_bytes h _ _ _,
   write_mem_bytes_preserves_disjoint_span s dst _ off n v hd hc hsep hb⟩

theorem arm64_guestMem_writeRegion {a : NativeArena} {m : GuestMem} {s : ArmState}
    {code : ByteArray} (rid : MemRegionId) (hr : rid ≠ .rodata) (off : Nat) (mw : MemWidth)
    (val : UInt64) (hd : NativeArenaDisjoint a) (hm : GuestMemMapped a m s)
    (hc : CtxMetadataLoaded a s) (hl : CodeBuf.LoadedArm64 s a.codeBase code)
    (hs : code.size ≤ a.codeBytes) (hb : off + mw.bytes.toNat ≤ (getRegion m rid).data.size) :
    let s' := write_mem_bytes mw.bytes.toNat (a.regionPtr rid + BitVec.ofNat 64 off)
      (setWidth (mw.bytes.toNat * 8) val.toBitVec) s
    GuestMemMapped a (writeRegionBytes m rid off mw val) s' ∧ CtxMetadataLoaded a s' ∧
    CodeBuf.LoadedArm64 s' a.codeBase code ∧
    (∀ i, i < code.size → s'.mem (a.codeBase + BitVec.ofNat 64 i) = s.mem (a.codeBase + BitVec.ofNat 64 i)) ∧
    (∀ i, i < a.spSize → s'.mem (a.spBase + BitVec.ofNat 64 i) = s.mem (a.spBase + BitVec.ofNat 64 i)) := by
  have hp : ProgramLoadedAt s a.codeBase [] := by intro i hi; simp at hi
  obtain ⟨hm', hc', _, hbytes, hsp⟩ :=
    writeRegionBytes_lnsym_preserves_arena a m s [] rid hr off mw val hd hm hc hp hb
  exact ⟨hm', hc', loadedArm64_write_mem_bytes hl _ _ _, fun i hi => hbytes i (Nat.lt_of_lt_of_le hi hs), hsp⟩

/-! ## Single-instruction accesses in the opcode dispatcher -/

def AtWord (base : BitVec 64) (code : ByteArray) (i : Nat) (s : ArmState) : Prop :=
  CodeBuf.LoadedArm64 s base code ∧ r .PC s = wordAddr base i

section Access

variable (zones : ZoneMap) (base : BitVec 64) (code : ByteArray)
  (b : CodeBuf) (env : EmitEnv) (pc i : Nat) (mw : MemWidth)

theorem fastFrameLoad (dst : Reg) (off : Int16) (hd : dst.toNat < 11)
    (v : Int16) (addr : frameAddr (fixedFrame4K env.ver env.cfg) mw off = .signed v)
    (lo : -256 ≤ v.toInt) (hi : v.toInt ≤ 255) (hs : b.bytes.size = 4 * i)
    (hp : CodeBuf.IsPrefix (emitOpToBuf b env pc (.fastFrameLoad mw dst off)).bytes code) :
    Arm64StepSpec stepi_arm64_ext zones 1 (regBit (gprOf dst).toNat ||| regBit xTmp1.toNat) 0
      (AtWord base code i) (fun s t => AtWord base code (i+1) t ∧
        r (.GPR (gprOf dst)) t = setWidth 64
          (read_mem_bytes mw.bytes.toNat (r (.GPR xFrameTop) s + BitVec.ofInt 64 v.toInt) s)) := by
  simp only [emitOpToBuf, addr] at hp
  have h := emitFastFrameLoadToBuf_spec zones base code b i mw dst v hd hs hp
  rw [show measureFastFrameLoadWords v = 1 by simp [measureFastFrameLoadWords, lo, hi]] at h
  exact h.conseq (fun _ h => h) (fun _ _ _ _ _ ⟨hl, hp', hr⟩ => ⟨⟨hl, hp'⟩, hr⟩)

private theorem win_ne (ws : UInt8) : winRegOf ws ≠ 31#5 := by
  unfold winRegOf; split <;> decide

theorem fastWinLoad (ws : UInt8) (dst src : Reg) (off : Int16) (d : UInt16)
    (hd : dst.toNat < 11) (ha : d.toNat % memWidthScale mw = 0)
    (hr : d.toNat / memWidthScale mw < 4096) (hs : b.bytes.size = 4 * i)
    (hp : CodeBuf.IsPrefix (emitOpToBuf b env pc (.fastWinLoad ws mw dst src off d)).bytes code) :
    Arm64StepSpec stepi_arm64_ext zones 1 (regBit (gprOf dst).toNat) 0 (AtWord base code i)
      (fun s t => AtWord base code (i+1) t ∧ r (.GPR (gprOf dst)) t = setWidth 64
        (read_mem_bytes mw.bytes.toNat (r (.GPR (winRegOf ws)) s + BitVec.ofNat 64 d.toNat) s)) := by
  have hn : gprOf dst ≠ winRegOf ws := by
    intro h
    have ht := congrArg BitVec.toNat h
    simp [gprOf, sbpfGpr, winRegOf, xWin0, xWin1] at ht
    split at ht <;> simp at ht <;> omega
  have h := emitFastWinLoadToBuf_spec zones base code b i (winRegOf ws) mw (gprOf dst) d.toNat
    (sbpfGpr_ne_31 hd) (win_ne ws) hn hs hp
  rw [show measureFastWinAccessWords mw d.toNat = 1 by simp [measureFastWinAccessWords, ha, hr]] at h
  exact h.conseq (fun _ h => h) (fun _ _ _ _ _ ⟨hl, hp', hv⟩ => ⟨⟨hl, hp'⟩, hv⟩)

/-- A store changes precisely the specified bytes. The caller need only
supply a region mapping, with no quantified post-store frame assumption. -/
def RegionStore (base : BitVec 64) (code : ByteArray) (i : Nat) (mw : MemWidth)
    (src : Reg) (addr : ArmState → BitVec 64) : Prop :=
  ∀ (a : NativeArena) (m : GuestMem) (rid : MemRegionId) (off : Nat),
    base = a.codeBase → code.size ≤ a.codeBytes → NativeArenaDisjoint a → rid ≠ .rodata →
    off + mw.bytes.toNat ≤ (getRegion m rid).data.size →
    Arm64StepSpec stepi_arm64_ext (fun _ => 1) 1 0 1
      (fun s => AtWord base code i s ∧ GuestMemMapped a m s ∧ CtxMetadataLoaded a s ∧
        addr s = a.regionPtr rid + BitVec.ofNat 64 off)
      (fun s t => AtWord base code (i+1) t ∧ CtxMetadataLoaded a t ∧
        GuestMemMapped a (writeRegionBytes m rid off mw (UInt64.ofBitVec (r (.GPR (gprOf src)) s))) t ∧
        t = w .PC (wordAddr base (i+1)) (write_mem_bytes mw.bytes.toNat (addr s)
          (setWidth (mw.bytes.toNat * 8) (r (.GPR (gprOf src)) s)) s))

private theorem regionStore_of_write (src : Reg) (addr : ArmState → BitVec 64)
    (h : Arm64StepSpec stepi_arm64_ext (fun _ => 1) 1 0 1
      (fun s => CodeBuf.LoadedArm64 s base code ∧ r .PC s = wordAddr base i ∧
        ∀ p : BitVec 64, ((1 : UInt8) &&& 1 == 0) = true →
          (write_mem_bytes mw.bytes.toNat (addr s)
            (setWidth (mw.bytes.toNat * 8) (r (.GPR (gprOf src)) s)) s).mem p = s.mem p)
      (fun s t => CodeBuf.LoadedArm64 t base code ∧ r .PC t = wordAddr base (i+1) ∧
        t = w .PC (wordAddr base (i+1)) (write_mem_bytes mw.bytes.toNat (addr s)
          (setWidth (mw.bytes.toNat * 8) (r (.GPR (gprOf src)) s)) s))) :
    RegionStore base code i mw src addr := by
  intro a m rid off he hs hd hr hb
  subst base
  refine h.conseq (fun _ ⟨⟨hl,hpc⟩,_⟩ => ⟨hl,hpc,fun _ he => by contradiction⟩) ?_
  intro s t _ hpre _ hpost
  obtain ⟨⟨hl,_⟩,hm,hc,ha⟩ := hpre
  obtain ⟨hl',hpc,ht⟩ := hpost
  refine ⟨⟨hl',hpc⟩, ?_, ?_, ht⟩
  all_goals
    have hm' := arm64_guestMem_writeRegion rid hr off mw
      (UInt64.ofBitVec (r (.GPR (gprOf src)) s)) hd hm hc hl hs hb
    rw [ht, ha]
  · exact hm'.2.1.of_w (by decide)
  · exact hm'.1.of_w _ _

theorem fastFrameStore (src : Reg) (off : Int16) (hd : src.toNat < 11)
    (v : Int16) (addr : frameAddr (fixedFrame4K env.ver env.cfg) mw off = .signed v)
    (lo : -256 ≤ v.toInt) (hi : v.toInt ≤ 255) (hs : b.bytes.size = 4 * i)
    (hp : CodeBuf.IsPrefix (emitOpToBuf b env pc (.fastFrameStoreReg mw src off)).bytes code) :
    RegionStore base code i mw src (fun s => r (.GPR xFrameTop) s + BitVec.ofInt 64 v.toInt) := by
  simp only [emitOpToBuf, addr] at hp
  exact regionStore_of_write base code i mw src _
    (emitFastFrameStoreRegToBuf_stur_spec _ _ base code b i mw src v hd lo hi hs hp)

theorem fastWinStore (ws : UInt8) (dst src : Reg) (off : Int16) (d : UInt16)
    (hd : src.toNat < 11) (ha : d.toNat % memWidthScale mw = 0)
    (hr : d.toNat / memWidthScale mw < 4096) (hs : b.bytes.size = 4 * i)
    (hp : CodeBuf.IsPrefix (emitOpToBuf b env pc (.fastWinStoreReg ws mw dst src off d)).bytes code) :
    RegionStore base code i mw src (fun s => r (.GPR (winRegOf ws)) s + BitVec.ofNat 64 d.toNat) :=
  regionStore_of_write base code i mw src _
    (emitFastWinStoreRegToBuf_scaled_spec _ _ base code b i (winRegOf ws) mw (gprOf src)
      d.toNat (sbpfGpr_ne_31 hd) (win_ne ws) ha hr hs hp)

/-- The pin and displacement cancel for every fixed frame offset. -/
theorem frameAddress (fp : BitVec 64) (off : Int16) (lo : -4096 ≤ off.toInt) :
    fp - 4096#64 + BitVec.ofNat 64 (off.toInt + 4096).toNat =
      fp + BitVec.ofInt 64 off.toInt := by
  rw [show BitVec.ofNat 64 (off.toInt + 4096).toNat = BitVec.ofInt 64 (off.toInt + 4096) by
    rw [← BitVec.ofInt_natCast, Int.toNat_of_nonneg (by omega)]]
  rw [BitVec.ofInt_add, BitVec.add_comm (BitVec.ofInt 64 off.toInt), ← BitVec.add_assoc]
  exact congrArg (· + BitVec.ofInt 64 off.toInt) (BitVec.sub_add_cancel fp 4096#64)

theorem frameScaledLoad (dst : Reg) (off : Int16) (hd : dst.toNat < 11)
    (fixed : fixedFrame4K env.ver env.cfg = true) (lo : -4096 ≤ off.toInt)
    (ha : (off.toInt + 4096).toNat % memWidthScale mw = 0)
    (hr : (off.toInt + 4096).toNat / memWidthScale mw < 4096) (hs : b.bytes.size = 4*i)
    (hp : CodeBuf.IsPrefix (emitOpToBuf b env pc (.fastFrameLoad mw dst off)).bytes code) :
    Arm64StepSpec stepi_arm64_ext zones 1 (regBit (gprOf dst).toNat) 0 (AtWord base code i)
      (fun s t => AtWord base code (i+1) t ∧ r (.GPR (gprOf dst)) t = setWidth 64
        (read_mem_bytes mw.bytes.toNat
          (r (.GPR xFrameTop) s + BitVec.ofNat 64 (off.toInt + 4096).toNat) s)) := by
  simp [emitOpToBuf, frameAddr, fixed, show 0 ≤ off.toInt + 4096 by omega, ha] at hp
  have hn : gprOf dst ≠ xFrameTop := by
    intro he
    have ht := congrArg BitVec.toNat he
    simp [gprOf, sbpfGpr, xFrameTop] at ht
    omega
  have h := emitFastWinLoadToBuf_spec zones base code b i xFrameTop mw (gprOf dst)
    (off.toInt + 4096).toNat (sbpfGpr_ne_31 hd) (by decide) hn hs hp
  rw [show measureFastWinAccessWords mw (off.toInt + 4096).toNat = 1 by
    simp [measureFastWinAccessWords, ha, hr]] at h
  exact h.conseq (fun _ h => h) (fun _ _ _ _ _ ⟨hl, hpc, hv⟩ => ⟨⟨hl, hpc⟩, hv⟩)

theorem frameScaledStore (src : Reg) (off : Int16) (hd : src.toNat < 11)
    (fixed : fixedFrame4K env.ver env.cfg = true) (lo : -4096 ≤ off.toInt)
    (ha : (off.toInt + 4096).toNat % memWidthScale mw = 0)
    (hr : (off.toInt + 4096).toNat / memWidthScale mw < 4096) (hs : b.bytes.size = 4*i)
    (hp : CodeBuf.IsPrefix (emitOpToBuf b env pc (.fastFrameStoreReg mw src off)).bytes code) :
    RegionStore base code i mw src (fun s =>
      r (.GPR xFrameTop) s + BitVec.ofNat 64 (off.toInt + 4096).toNat) := by
  simp [emitOpToBuf, frameAddr, fixed, show 0 ≤ off.toInt + 4096 by omega, ha] at hp
  exact regionStore_of_write base code i mw src _
    (emitFastWinStoreRegToBuf_scaled_spec _ _ base code b i xFrameTop mw (gprOf src)
      (off.toInt + 4096).toNat (sbpfGpr_ne_31 hd) (by decide) ha hr hs hp)

end Access

/-! ## Relocations in the final image -/

section Link
variable {b cb : CodeBuf} {offs : Array UInt32} {base : BitVec 64} {i j : Nat} {tgt : UInt32}

/-- The arithmetic and table obligations common to all branch sites. -/
structure BranchSite (b cb : CodeBuf) (offs : Array UInt32) (tgt : UInt32)
    (i j bits : Nat) : Prop where
  wf : CodeBufFixupsWf cb
  pos : b.bytes.size = 4 * i
  fits : b.bytes.size < 2^32
  bound : tgt.toNat < offs.size
  dest : offs[tgt.toNat]!.toNat = 4 * j
  lo : -(2^bits : Int) ≤ (j : Int) - i
  hi : (j : Int) - i < 2^bits

private theorem fetch_fixup {bits : Nat} {op : BitVec 32} {kind : UInt8}
    (site : BranchSite b cb offs tgt i j bits)
    (ext : CodeBufExtends (emitFixupWord b op tgt kind) cb) {s : ArmState}
    (hl : CodeBuf.LoadedArm64 s base (applyArm64Fixups cb offs)) :
    fetch_inst (wordAddr base i) s =
      some (patchArm64Word (UInt32.ofBitVec op) kind (4*i) (4*j)).toBitVec := by
  have hm : (b.bytes.size.toUInt32,tgt,kind) ∈ cb.fixups.toList :=
    ext.mem_fixups (by simp [emitFixupWord, CodeBuf.emitArm64Word, CodeBuf.emitU32LE])
  have ha : b.bytes.size.toUInt32.toNat = 4*i := by
    rw [← site.pos]; simp [Nat.toUInt32, UInt32.toNat_ofNat', Nat.mod_eq_of_lt site.fits]
  have hr : readU32LE (emitFixupWord b op tgt kind).bytes (4*i) = UInt32.ofBitVec op := by
    rw [← site.pos]
    exact CodeBuf.readU32LE_of_sliceAt (CodeBuf.sliceAt_emitU32LE b _)
  have hf := applyArm64Fixups_fetch_inst_hit hl site.wf hm ha site.bound
  rwa [ext.readU32LE_eq (by simp [site.pos]), hr, site.dest] at hf

private theorem wordAddr_add_imm14 (base : BitVec 64) (i j : Nat)
    (lo : -(2^13 : Int) ≤ (j : Int) - i) (hi : (j : Int) - i < 2^13) :
    wordAddr base i + signExtend 64 (BitVec.ofInt 14 ((j : Int) - i) ++ 0#2) = wordAddr base j := by
  rw [← wordAddr_add_imm19 base i j (by omega) (by omega)]
  congr 1
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_signExtend_of_le (by omega), BitVec.toInt_signExtend_of_le (by omega)]
  have a : (BitVec.ofInt 14 ((j : Int) - i)).toInt = (j : Int) - i :=
    BitVec.toInt_ofInt_eq_self (by decide) lo hi
  have c : (BitVec.ofInt 19 ((j : Int) - i)).toInt = (j : Int) - i :=
    BitVec.toInt_ofInt_eq_self (by decide) (by omega) (by omega)
  rw [BitVec.toInt_eq_toNat_cond] at a c
  simp only [BitVec.toInt_eq_toNat_cond, BitVec.toNat_append, BitVec.toNat_ofNat,
    Nat.zero_mod, Nat.shiftLeft_eq, Nat.or_zero]
  split at a <;> split at c <;> split <;> split <;> omega

private theorem testBitReg (ne : Bool) (rt : BitVec 5) (imm : BitVec 14) :
    extractLsb' 0 5 (encodeTestBit0 ne rt imm) = rt := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  have h : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
  cases ne <;> rcases h with rfl | rfl | rfl | rfl | rfl <;>
    simp [encodeTestBit0, BitVec.getLsbD_extractLsb', BitVec.getLsbD_or,
      BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_ofNat]

theorem stepTestBit0 (s : ArmState) (addr : BitVec 64) (rt : BitVec 5) (ne : Bool)
    (imm : BitVec 14) (hr : rt ≠ 31#5) (herr : r .ERR s = .None)
    (hpc : r .PC s = addr) (hf : fetch_inst addr s = some (encodeTestBit0 ne rt imm)) :
    stepi_arm64_ext s =
      w .PC (if (r (.GPR rt) s).getLsbD 0 == ne then addr + signExtend 64 (imm ++ 0#2)
             else addr + 4#64) s := by
  have hd : decode_raw_inst (encodeTestBit0 ne rt imm) = none := by
    cases ne <;> simp only [encodeTestBit0, Bool.false_eq_true, ↓reduceIte] <;> trjitt_lnsym_decode
  simp only [stepi_arm64_ext, read_err, read_pc, herr, hpc, hf, hd]
  cases ne <;> simp only [encodeTestBit0, Bool.false_eq_true, ↓reduceIte,
    trjitt_lnsym_decode_simp, Trjitt.Tactics.bv_zeroExtend_eq_setWidth,
    Trjitt.Tactics.bv_extractLsb'_or, trjittLnsymExtractSimproc, BitVec.reduceOr, BitVec.zero_or,
    BitVec.or_zero, BitVec.reduceEq, BitVec.reduceNe, trjittBvBeqConstSimproc, Bool.true_and,
    Bool.and_true, Bool.false_and, Bool.and_false, read_gpr_zr, read_gpr, hr, getLsbD_setWidth]
  all_goals
    simp [hr, Trjitt.Tactics.bv_extractLsb'_or, trjittLnsymExtractSimproc,
      BitVec.reduceOr, BitVec.zero_or, BitVec.or_zero]

  · rw [show extractLsb' 0 5 (0x36000000#32 ||| setWidth 32 imm <<< 5 ||| setWidth 32 rt) = rt
      from testBitReg false rt imm]
  · rw [show extractLsb' 0 5 (0x37000000#32 ||| setWidth 32 imm <<< 5 ||| setWidth 32 rt) = rt
      from testBitReg true rt imm]

private theorem deltaWords (i j : Nat) :
    (((4*j : Nat) : Int) - ((4*i : Nat) : Int)) / 4 = (j : Int) - i := by omega

theorem bitBranch_spec (zones : ZoneMap) (base : BitVec 64) (rt : BitVec 5) (ne : Bool)
    (hr : rt ≠ 31#5) (site : BranchSite b cb offs tgt i j 13)
    (ext : CodeBufExtends (emitBitBranch b ne rt tgt true) cb) :
    Arm64StepSpec stepi_arm64_ext zones 1 0 0 (AtWord base (applyArm64Fixups cb offs) i)
      (fun s t => AtWord base (applyArm64Fixups cb offs)
        (if (r (.GPR rt) s).getLsbD 0 == ne then j else i+1) t) := by
  have patch : (patchArm64Word (UInt32.ofBitVec (encodeTestBit0 ne rt 0#14))
      (if ne then 9 else 8) (4*i) (4*j)).toBitVec =
      encodeTestBit0 ne rt (BitVec.ofInt 14 ((j : Int) - i)) := by
    have low : ∀ n r, extractLsb' 0 5 (encodeTestBit0 n r 0#14) = r := by decide
    cases ne <;> simp only [Bool.false_eq_true, ↓reduceIte, patchArm64Word,
      UInt32.toBitVec_ofBitVec, low, deltaWords]
  refine Arm64StepSpec.of_single ?_
  intro s herr h
  simp only [emitBitBranch, ↓reduceIte] at ext
  have hf := fetch_fixup site ext h.1
  rw [patch] at hf
  rw [stepTestBit0 s _ rt ne _ hr herr h.2 hf, wordAddr_add_imm14 base i j site.lo site.hi, wordAddr_succ]
  have fr := arm64Frame_w_pc zones (if (r (.GPR rt) s).getLsbD 0 == ne then wordAddr base j
    else wordAddr base (i+1)) herr
  exact ⟨fr, loadedArm64_of_program_eq h.1 fr.prog, by rw [r_of_w_same]; split <;> rfl⟩

/-- The dead destination is preserved. The second guest PC supplies the
    displacement for either ALU width. -/
theorem fusedAndOne (zones : ZoneMap) (base : BitVec 64) (env : EmitEnv) (pc : Nat)
    (is32 ne : Bool) (dst src : Reg) (off : Int16) (hd : dst.toNat < 11)
    (near : env.bitNear (env.pcToBlockId (jumpPcOf (pc+1) off)) = true)
    (site : BranchSite b cb offs (env.pcToBlockId (jumpPcOf (pc+1) off)) i j 13)
    (ext : CodeBufExtends (emitOpToBuf b env pc
      (.fusedCmpBranch is32 true .and (if ne then .ne else .eq) dst src off 1 0)) cb) :
    Arm64StepSpec stepi_arm64_ext zones 1 0 0 (AtWord base (applyArm64Fixups cb offs) i)
      (fun s t => AtWord base (applyArm64Fixups cb offs)
        (if (r (.GPR (gprOf dst)) s).getLsbD 0 == ne then j else i+1) t) := by
  apply bitBranch_spec zones base _ ne (sbpfGpr_ne_31 hd) site
  cases ne <;> simp only [emitOpToBuf, Bool.false_eq_true, ↓reduceIte, near] at ext <;> exact ext

private theorem cbz32_patched (zones : ZoneMap) (base : BitVec 64) (rt : BitVec 5)
    (hr : rt ≠ 31#5) (site : BranchSite b cb offs tgt i j 18)
    (ext : CodeBufExtends (emitFixupWord b (encodeCbz32 rt 0#19) tgt 6) cb) :
    Arm64StepSpec stepi_arm64_ext zones 1 0 0 (AtWord base (applyArm64Fixups cb offs) i)
      (fun s t => AtWord base (applyArm64Fixups cb offs)
        (if setWidth 32 (r (.GPR rt) s) = 0#32 then j else i+1) t) := by
  refine Arm64StepSpec.of_single ?_
  intro s herr h
  have hf := fetch_fixup site ext h.1
  have low : ∀ r, extractLsb' 0 5 (encodeCbz32 r 0#19) = r := by decide
  simp only [patchArm64Word, UInt32.toBitVec_ofBitVec, low, deltaWords] at hf
  have he := stepi_ext_eq_stepi_of_decode herr h.2 hf (decode_encodeCbz32 rt _)
    ⟨trivial, trivial⟩ (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
  rw [he, Trjitt.Backend.Arm64IsaLemmas.stepi_encodeCbz32 s _ _ _ hr herr h.2 hf,
    wordAddr_add_imm19 base i j site.lo site.hi, wordAddr_succ]
  have fr := arm64Frame_w_pc zones (if setWidth 32 (r (.GPR rt) s) = 0#32 then wordAddr base j
    else wordAddr base (i+1)) herr
  exact ⟨fr, loadedArm64_of_program_eq h.1 fr.prog, by rw [r_of_w_same]; split <;> rfl⟩

private theorem cbnz32_patched (zones : ZoneMap) (base : BitVec 64) (rt : BitVec 5)
    (hr : rt ≠ 31#5) (site : BranchSite b cb offs tgt i j 18)
    (ext : CodeBufExtends (emitFixupWord b (encodeCbnz32 rt 0#19) tgt 7) cb) :
    Arm64StepSpec stepi_arm64_ext zones 1 0 0 (AtWord base (applyArm64Fixups cb offs) i)
      (fun s t => AtWord base (applyArm64Fixups cb offs)
        (if setWidth 32 (r (.GPR rt) s) ≠ 0#32 then j else i+1) t) := by
  refine Arm64StepSpec.of_single ?_
  intro s herr h
  have hf := fetch_fixup site ext h.1
  have low : ∀ r, extractLsb' 0 5 (encodeCbnz32 r 0#19) = r := by decide
  simp only [patchArm64Word, UInt32.toBitVec_ofBitVec, low, deltaWords] at hf
  have he := stepi_ext_eq_stepi_of_decode herr h.2 hf (decode_encodeCbnz32 rt _)
    ⟨trivial, trivial⟩ (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
  rw [he, Trjitt.Backend.Arm64IsaLemmas.stepi_encodeCbnz32 s _ _ _ hr herr h.2 hf,
    wordAddr_add_imm19 base i j site.lo site.hi, wordAddr_succ]
  have fr := arm64Frame_w_pc zones (if setWidth 32 (r (.GPR rt) s) ≠ 0#32 then wordAddr base j
    else wordAddr base (i+1)) herr
  exact ⟨fr, loadedArm64_of_program_eq h.1 fr.prog, by rw [r_of_w_same]; split <;> rfl⟩

/-- Both ordinary and fused zero comparisons use this relocated branch.
    W-register comparisons deliberately ignore the upper 32 bits. -/
theorem zeroBranch_spec (zones : ZoneMap) (base : BitVec 64) (rt : BitVec 5) (is32 ne : Bool)
    (hr : rt ≠ 31#5) (site : BranchSite b cb offs tgt i j 18)
    (ext : CodeBufExtends (emitZeroBranch b is32 ne rt tgt true) cb) :
    Arm64StepSpec stepi_arm64_ext zones 1 0 0 (AtWord base (applyArm64Fixups cb offs) i)
      (fun s t =>
        let x := r (.GPR rt) s
        let test := if is32 then
                      if ne then decide (setWidth 32 x ≠ 0#32) else decide (setWidth 32 x = 0#32)
                    else if ne then decide (x ≠ 0#64) else decide (x = 0#64)
        AtWord base (applyArm64Fixups cb offs) (if test then j else i+1) t) := by
  cases is32 <;> cases ne <;> simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]
  · exact (stepSpec_cbz64_patched zones base rt hr i j site.lo site.hi).conseq
      (fun _ ⟨hl,hpc⟩ => ⟨hpc, fetch_fixup site (op := encodeCbz64 rt 0#19) (kind := 3) ext hl⟩)
      (fun _ _ _ h hf hp => ⟨loadedArm64_of_program_eq h.1 hf.prog, by rw [hp]; split <;> rfl⟩)
  · exact (stepSpec_cbnz64_patched zones base rt hr i j site.lo site.hi).conseq
      (fun _ ⟨hl,hpc⟩ => ⟨hpc, fetch_fixup site (op := encodeCbnz64 rt 0#19) (kind := 4) ext hl⟩)
      (fun _ _ _ h hf hp => ⟨loadedArm64_of_program_eq h.1 hf.prog, by rw [hp]; split <;> rfl⟩)
  · exact cbz32_patched zones base rt hr site ext
  · exact cbnz32_patched zones base rt hr site ext

theorem lowBitTest (x : BitVec 64) (is32 ne : Bool) :
    (let zero := if is32 then decide (setWidth 32 x &&& 1#32 = 0#32)
                 else decide (x &&& 1#64 = 0#64)
     if ne then !zero else zero) = (x.getLsbD 0 == ne) := by
  simp only [BitVec.and_one_eq_setWidth_ofBool_getLsbD,
    show (setWidth 32 x).getLsbD 0 = x.getLsbD 0 by simp]
  cases is32 <;> cases ne <;> cases x.getLsbD 0 <;> decide

theorem jccZero (zones : ZoneMap) (base : BitVec 64) (env : EmitEnv) (pc : Nat)
    (is32 ne : Bool) (dst : Reg) (off : Int16) (hd : dst.toNat < 11)
    (near : env.isNearBlock (env.pcToBlockId (jumpPcOf pc off)) = true)
    (site : BranchSite b cb offs (env.pcToBlockId (jumpPcOf pc off)) i j 18)
    (ext : CodeBufExtends (emitOpToBuf b env pc
      (if is32 then .jcc32Imm (if ne then .ne else .eq) dst off 0
       else .jcc64Imm (if ne then .ne else .eq) dst off 0)) cb) :
    Arm64StepSpec stepi_arm64_ext zones 1 0 0 (AtWord base (applyArm64Fixups cb offs) i)
      (fun s t =>
        let x := r (.GPR (gprOf dst)) s
        let test := if is32 then
                      if ne then decide (setWidth 32 x ≠ 0#32) else decide (setWidth 32 x = 0#32)
                    else if ne then decide (x ≠ 0#64) else decide (x = 0#64)
        AtWord base (applyArm64Fixups cb offs) (if test then j else i+1) t) := by
  apply zeroBranch_spec zones base _ is32 ne (sbpfGpr_ne_31 hd) site
  have hz : zeroTest (if ne then .ne else .eq) 0 = true := by cases ne <;> rfl
  have hn : ((if ne then JmpCond.ne else .eq) == .ne) = ne := by cases ne <;> rfl
  cases is32 <;> simp only [Bool.false_eq_true, ↓reduceIte, emitOpToBuf, near, emitImmJcc, hz, hn] at ext <;> exact ext

theorem emitBToTarget_spec (zones : ZoneMap) (base : BitVec 64)
    (site : BranchSite b cb offs tgt i j 25) (ext : CodeBufExtends (emitBToTarget b tgt) cb) :
    Arm64StepSpec stepi_arm64_ext zones 1 0 0 (AtWord base (applyArm64Fixups cb offs) i)
      (fun _ t => AtWord base (applyArm64Fixups cb offs) j t) :=
  (stepSpec_b_patched zones base (UInt32.ofBitVec (encodeB 0#26)) i j site.lo site.hi).conseq
    (fun _ ⟨hl,hpc⟩ => ⟨hpc, fetch_fixup site ext hl⟩)
    (fun _ _ _ h hf hpc => ⟨loadedArm64_of_program_eq h.1 hf.prog, hpc⟩)

theorem emitBcondToTarget_spec (zones : ZoneMap) (base : BitVec 64) (cond : BitVec 4)
    (site : BranchSite b cb offs tgt i j 18)
    (ext : CodeBufExtends (emitBcondToTarget b cond tgt true) cb) :
    Arm64StepSpec stepi_arm64_ext zones 1 0 0 (AtWord base (applyArm64Fixups cb offs) i)
      (fun s t => AtWord base (applyArm64Fixups cb offs)
        (if ConditionHolds cond s then j else i+1) t) :=
  (stepSpec_bcond_patched zones base cond i j site.lo site.hi).conseq
    (fun _ ⟨hl,hpc⟩ => ⟨hpc, fetch_fixup site ext hl⟩)
    (fun s t _ h hf hpc => ⟨loadedArm64_of_program_eq h.1 hf.prog, by rw [hpc]; split <;> rfl⟩)

/-- A non-relocated instruction can sit after arbitrary earlier fixups. -/
private theorem fetch_plain {op : BitVec 32} {s : ArmState}
    (hw : CodeBufFixupsWf b) (hs : b.bytes.size = 4*i)
    (he : CodeBufExtends (b.emitArm64Word op) cb)
    (hl : CodeBuf.LoadedArm64 s base (applyArm64Fixups cb offs)) :
    fetch_inst (wordAddr base i) s = some op := by
  have hspan : CodeBuf.SliceAt (b.emitArm64Word op).bytes (4*i) (CodeBuf.wordsToLEBytes [op]) := by
    rw [← hs]
    exact CodeBuf.sliceAt_emitArm64Words b [op]
  exact (applyArm64Fixups_programLoadedAt_of_pure_span (b₁ := b.emitArm64Word op) hl hw rfl he hs hspan).fetch_zero

/-- Link an instruction setting NZCV and a near conditional branch, preserving
the first instruction's register result through both possible successors. -/
theorem flags_branch {op : BitVec 32} {cond : BitVec 4} {mask : UInt32}
    (zones : ZoneMap) (base : BitVec 64) (test : ArmState → Bool)
    (post : ArmState → ArmState → Prop)
    (stable : ∀ s t u, post s t → Arm64Frame zones 0 0 t u → post s u)
    (hw : CodeBufFixupsWf b)
    (site : BranchSite (b.emitArm64Word op) cb offs tgt (i+1) j 18)
    (ext : CodeBufExtends (emitBcondToTarget (b.emitArm64Word op) cond tgt true) cb)
    (step : Arm64StepSpec stepi_arm64_ext zones 1 mask 0
      (fun s => r .PC s = wordAddr base i ∧ fetch_inst (wordAddr base i) s = some op)
      (fun s t => r .PC t = wordAddr base i + 4#64 ∧ ConditionHolds cond t = test s ∧ post s t)) :
    Arm64StepSpec stepi_arm64_ext zones 2 mask 0 (AtWord base (applyArm64Fixups cb offs) i)
      (fun s t => AtWord base (applyArm64Fixups cb offs) (if test s then j else i+2) t ∧ post s t) := by
  have hs := site.pos
  rw [emitArm64Word_size] at hs
  have he := (CodeBufExtends.emitFixupWord _ (encodeBcond cond 0#19) tgt fixupBcond19 site.fits).trans ext
  have h1 : Arm64StepSpec stepi_arm64_ext zones 1 mask 0 (AtWord base (applyArm64Fixups cb offs) i)
      (fun s t => r .PC t = wordAddr base i + 4#64 ∧ ConditionHolds cond t = test s ∧ post s t) :=
    step.conseq (fun _ h => ⟨h.2, fetch_plain hw (by omega) he h.1⟩) (fun _ _ _ _ _ h => h)
  have hmask : mask ||| 0 = mask := by simp
  conv => arg 4; rw [← hmask]
  refine h1.seq (emitBcondToTarget_spec zones base cond site ext) ?_ ?_
  · intro s t _ h hf hpost
    exact ⟨loadedArm64_of_program_eq h.1 hf.prog, by rw [hpost.1, wordAddr_succ]⟩
  · intro s t u _ _ _ h hf hu
    rw [h.2.1] at hu
    exact ⟨hu, stable _ _ _ h.2.2 hf⟩

private theorem sub_lt (x y : BitVec 64) (s : ArmState) :
    ConditionHolds Cond.lt (w (.GPR xCu) (x-y) (write_pstate (AddWithCarry x (~~~y) 1#1).2 s)) =
      decide (x.toInt < y.toInt) := by
  have h := conditionHolds_cmp_eq_evalJcc64 .slt (by decide) x y s
  change ConditionHolds Cond.lt _ = decide (x.toInt < y.toInt) at h
  rw [← h]
  have he : ∀ f, read_flag f (w (.GPR xCu) (x-y) (write_pstate (AddWithCarry x (~~~y) 1#1).2 s)) =
      read_flag f (write_pstate (AddWithCarry x (~~~y) 1#1).2 s) :=
    fun _ => r_of_w_different (fun eq => by cases eq)
  simp only [ConditionHolds, he]

/-- The single immediate header used for nonempty blocks costing at most 4095 CU.
The slow stub receives the already subtracted counter, even on underflow. -/
theorem emitBlockHeaderToBuf_spec (zones : ZoneMap) (base : BitVec 64) (cost : UInt32)
    (pos : 0 < cost.toNat) (small : cost.toNat < 4096) (hw : CodeBufFixupsWf b)
    (site : BranchSite (b.emitArm64Word (encodeSubsImm64 xCu xCu (BitVec.ofNat 12 cost.toNat)))
      cb offs tgt (i+1) j 18)
    (ext : CodeBufExtends (emitBlockHeaderToBuf b cost tgt) cb) :
    Arm64StepSpec stepi_arm64_ext zones 2 (regBit xCu.toNat ||| flagsBit) 0
      (AtWord base (applyArm64Fixups cb offs) i)
      (fun s t => AtWord base (applyArm64Fixups cb offs)
        (if decide ((r (.GPR xCu) s).toInt < cost.toNat) then j else i+2) t ∧
        r (.GPR xCu) t = r (.GPR xCu) s - BitVec.ofNat 64 cost.toNat) := by
  simp only [emitBlockHeaderToBuf, beq_eq_false_iff_ne.mpr (Nat.ne_of_gt pos),
    Bool.false_eq_true, small, ↓reduceIte] at ext
  let imm := BitVec.ofNat 12 cost.toNat
  have himm : zeroExtend 64 imm = BitVec.ofNat 64 cost.toNat := by
    apply BitVec.eq_of_toNat_eq
    simp only [imm, zeroExtend_eq_setWidth, toNat_setWidth, toNat_ofNat]
    omega
  have hval : (BitVec.ofNat 64 cost.toNat).toInt = (cost.toNat : Int) := by
    rw [BitVec.toInt_eq_msb_cond, BitVec.msb_eq_decide, BitVec.toNat_ofNat]
    split <;> simp only [decide_eq_true_eq] at * <;> omega
  refine flags_branch (cond := Cond.lt) zones base
    (fun s => decide ((r (.GPR xCu) s).toInt < cost.toNat))
    (fun s t => r (.GPR xCu) t = r (.GPR xCu) s - BitVec.ofNat 64 cost.toNat)
    (fun _ _ _ h hf => (hf.gpr xCu (by decide)).trans h) hw site ext ?_
  refine Arm64StepSpec.of_single ?_
  intro s herr h
  obtain ⟨hpc,hf⟩ := h
  have heq := stepi_ext_eq_stepi_of_decode herr hpc hf (decode_encodeSubsImm64 xCu xCu imm 0#1)
    ⟨trivial, trivial⟩ (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
  rw [heq, stepi_encodeSubsImm64 s _ xCu xCu imm (by decide) herr hpc hf, himm]
  refine ⟨arm64Frame_w_gpr_pstate_pc zones xCu (by decide) _ _ _ herr, ?_, ?_, r_of_w_same⟩
  · rw [r_of_w_different (fun h => StateField.noConfusion h), r_pc_write_pstate, r_of_w_same]
  · rw [sub_lt, hval]

theorem jcc64Reg_spec (zones : ZoneMap) (base : BitVec 64) (env : EmitEnv)
    (pc : Nat) (cond : JmpCond) (dst src : Reg) (off : Int16) (hn : cond ≠ .set)
    (hd : dst.toNat < 11) (hs : src.toNat < 11)
    (near : env.isNearBlock (env.pcToBlockId (jumpPcOf pc off)) = true)
    (hw : CodeBufFixupsWf b)
    (site : BranchSite (b.emitArm64Word (encodeCmpReg64 (gprOf dst) (gprOf src))) cb offs
      (env.pcToBlockId (jumpPcOf pc off)) (i+1) j 18)
    (ext : CodeBufExtends (emitOpToBuf b env pc (.jcc64Reg cond dst src off)) cb) :
    Arm64StepSpec stepi_arm64_ext zones 2 flagsBit 0 (AtWord base (applyArm64Fixups cb offs) i)
      (fun s t => AtWord base (applyArm64Fixups cb offs)
        (if evalJcc64 cond (UInt64.ofBitVec (r (.GPR (gprOf dst)) s))
          (UInt64.ofBitVec (r (.GPR (gprOf src)) s)) then j else i+2) t) := by
  have hc : (cond == .set) = false := by cases cond <;> first | rfl | contradiction
  simp only [emitOpToBuf, emitCmp64FlagsToBuf, Bool.false_eq_true, hc, ↓reduceIte, near] at ext
  have step := stepSpec_cmpReg64 zones (wordAddr base i) (gprOf dst) (gprOf src)
    (sbpfGpr_ne_31 hd) (sbpfGpr_ne_31 hs)
  exact (flags_branch (cond := jmpCondToArmCond cond) zones base
    (fun s => evalJcc64 cond (UInt64.ofBitVec (r (.GPR (gprOf dst)) s))
      (UInt64.ofBitVec (r (.GPR (gprOf src)) s))) (fun _ _ => True)
    (fun _ _ _ h _ => h) hw site ext
    (step.conseq (fun _ h => h) (fun _ _ _ _ _ h => ⟨h.1,h.2 cond hn,trivial⟩))).conseq
    (fun _ h => h) (fun _ _ _ _ _ h => h.1)

private theorem cmp32_reg (s : ArmState) (addr : BitVec 64) (rn rm : BitVec 5)
    (hn : rn ≠ 31#5) (hm : rm ≠ 31#5) (herr : r .ERR s = .None)
    (hpc : r .PC s = addr) (hf : fetch_inst addr s = some (encodeCmpReg32 rn rm)) :
    stepi_arm64_ext s = write_pstate
      (AddWithCarry (setWidth 32 (r (.GPR rn) s)) (~~~(setWidth 32 (r (.GPR rm) s))) 1#1).2
      (w .PC (addr+4#64) s) := by
  have hd := decode_encodeSubsReg32 31#5 rn rm 0#2 0#6
  rw [stepi_arm64_ext_eq_of_fetch_decode s addr _ _ herr hpc hf hd]
  simp [exec_inst_arm64_ext, exec_inst_arm64_full, exec_inst_arm64, exec_inst,
    DPR.exec_add_sub_shifted_reg, decode_shift, shift_reg, read_gpr_zr, read_gpr, hn, hm,
    write_gpr_zr, read_pc, hpc, write_pc]

/-- For a W-register comparison only the low 32 bits participate in NZCV. -/
theorem jcc32Reg_spec (zones : ZoneMap) (base : BitVec 64) (env : EmitEnv)
    (pc : Nat) (cond : JmpCond) (dst src : Reg) (off : Int16) (hn : cond ≠ .set)
    (hd : dst.toNat < 11) (hs : src.toNat < 11)
    (near : env.isNearBlock (env.pcToBlockId (jumpPcOf pc off)) = true)
    (hw : CodeBufFixupsWf b)
    (site : BranchSite (b.emitArm64Word (encodeCmpReg32 (gprOf dst) (gprOf src))) cb offs
      (env.pcToBlockId (jumpPcOf pc off)) (i+1) j 18)
    (ext : CodeBufExtends (emitOpToBuf b env pc (.jcc32Reg cond dst src off)) cb) :
    Arm64StepSpec stepi_arm64_ext zones 2 flagsBit 0 (AtWord base (applyArm64Fixups cb offs) i)
      (fun s t =>
        let nzcv := (AddWithCarry (setWidth 32 (r (.GPR (gprOf dst)) s))
          (~~~(setWidth 32 (r (.GPR (gprOf src)) s))) 1#1).2
        AtWord base (applyArm64Fixups cb offs)
          (if ConditionHolds (jmpCondToArmCond cond) (write_pstate nzcv s) then j else i+2) t) := by
  have hc : (cond == .set) = false := by cases cond <;> first | rfl | contradiction
  simp only [emitOpToBuf, emitCmp32FlagsToBuf, Bool.false_eq_true, hc, ↓reduceIte, near] at ext
  let test := fun (s : ArmState) => ConditionHolds (jmpCondToArmCond cond) (write_pstate
    (AddWithCarry (setWidth 32 (r (.GPR (gprOf dst)) s))
          (~~~(setWidth 32 (r (.GPR (gprOf src)) s))) 1#1).2 s)
  refine (flags_branch (mask := flagsBit) (cond := jmpCondToArmCond cond) zones base
    test (fun _ _ => True) (fun _ _ _ h _ => h) hw site ext ?_).conseq
    (fun _ h => h) (fun _ _ _ _ _ h => h.1)
  refine Arm64StepSpec.of_single ?_
  intro s herr h
  rw [cmp32_reg s _ _ _ (sbpfGpr_ne_31 hd) (sbpfGpr_ne_31 hs) herr h.1 h.2]
  refine ⟨arm64Frame_write_pstate_w_pc zones _ _ herr, ?_, ?_, trivial⟩
  · rw [r_pc_write_pstate, r_of_w_same]
  · have he : ∀ f ps (s t : ArmState), read_flag f (write_pstate ps s) = read_flag f (write_pstate ps t) := by
      intro f ps s t; cases f <;> simp [read_flag, write_pstate, r_of_w_same, r_of_w_different]
    unfold test ConditionHolds
    rw [he .N _ _ s, he .Z _ _ s, he .C _ _ s, he .V _ _ s]
    rfl

/-- The fused ALU and conditional jump use the second guest PC for the
displacement. The comparison sees the newly computed destination. -/
theorem fusedCmpBranch_add64 (zones : ZoneMap) (base : BitVec 64) (env : EmitEnv)
    (pc : Nat) (cond : JmpCond) (dst src : Reg) (off : Int16) (delta imm : Int32)
    (hd : dst.toNat < 11) (hn : cond ≠ .set)
    (ha : 0 < delta.toInt ∧ delta.toInt < 4096)
    (hz : zeroTest cond imm = false) (hc : 0 ≤ imm.toInt ∧ imm.toInt < 4096)
    (near : env.isNearBlock (env.pcToBlockId (jumpPcOf (pc+1) off)) = true)
    (hw : CodeBufFixupsWf b)
    (site : BranchSite ((b.emitArm64Word
        (encodeAddImm64 (gprOf dst) (gprOf dst) (BitVec.ofNat 12 delta.toInt.toNat))).emitArm64Word
        (Arm64Emit.encodeCmpImm64 (gprOf dst) (BitVec.ofNat 12 imm.toInt.toNat))) cb offs
      (env.pcToBlockId (jumpPcOf (pc+1) off)) (i+2) j 18)
    (ext : CodeBufExtends
      (emitOpToBuf b env pc (.fusedCmpBranch false true .add cond dst src off delta imm)) cb) :
    let value := fun (s : ArmState) => r (.GPR (gprOf dst)) s + BitVec.ofNat 64 delta.toInt.toNat
    Arm64StepSpec stepi_arm64_ext zones 3 (regBit (gprOf dst).toNat ||| flagsBit) 0
      (AtWord base (applyArm64Fixups cb offs) i)
      (fun s t => AtWord base (applyArm64Fixups cb offs)
        (if evalJcc64 cond (UInt64.ofBitVec (value s)) (UInt64.ofNat imm.toInt.toNat)
          then j else i+3) t ∧ r (.GPR (gprOf dst)) t = value s) := by
  intro value
  have hns : (cond == .set) = false := by cases cond <;> first | rfl | contradiction
  simp [emitOpToBuf, emitImmJcc, hz, emitAlu64ImmToBuf, emitCmp64FlagsToBuf, near, hns,
    ha.1, ha.2, show delta.toInt ≠ 0 by omega, hc.1, hc.2] at ext
  let rd := gprOf dst
  let a := BitVec.ofNat 12 delta.toInt.toNat
  let c := BitVec.ofNat 12 imm.toInt.toNat
  let w1 := encodeAddImm64 rd rd a
  let w2 := Arm64Emit.encodeCmpImm64 rd c
  have hsz := site.pos
  simp only [emitArm64Word_size] at hsz
  have he := (CodeBufExtends.emitFixupWord _ (encodeBcond (jmpCondToArmCond cond) 0#19) _
    fixupBcond19 site.fits).trans ext
  have hfirst : CodeBufExtends (b.emitArm64Word w1) cb :=
    (CodeBufExtends.emitArm64Word _ w2).trans he
  have hx : zeroExtend 64 a = BitVec.ofNat 64 delta.toInt.toNat := by
    apply BitVec.eq_of_toNat_eq
    simp only [a, zeroExtend_eq_setWidth, toNat_setWidth, toNat_ofNat]; omega
  have hy : zeroExtend 64 c = (UInt64.ofNat imm.toInt.toNat).toBitVec := by
    apply BitVec.eq_of_toNat_eq
    change (zeroExtend 64 c).toNat = (BitVec.ofNat 64 imm.toInt.toNat).toNat
    simp only [c, zeroExtend_eq_setWidth, toNat_setWidth, toNat_ofNat]; omega
  have h1 : Arm64StepSpec stepi_arm64_ext zones 1 (regBit rd.toNat) 0
      (AtWord base (applyArm64Fixups cb offs) i)
      (fun s t => AtWord base (applyArm64Fixups cb offs) (i+1) t ∧ r (.GPR rd) t = value s) :=
    (stepSpec_addImm64 zones (wordAddr base i) rd rd a (sbpfGpr_ne_31 hd)).conseq
      (fun _ h => ⟨h.2, fetch_plain hw (by omega) hfirst h.1⟩)
      (fun _ _ _ h hf h' => ⟨⟨loadedArm64_of_program_eq h.1 hf.prog,
        h'.1.trans (wordAddr_succ _ _)⟩, by rw [h'.2,hx]⟩)
  have h2 := flags_branch (i := i+1) (cond := jmpCondToArmCond cond) zones base
    (fun s => evalJcc64 cond (UInt64.ofBitVec (r (.GPR rd) s)) (UInt64.ofNat imm.toInt.toNat))
    (fun _ _ => True) (fun _ _ _ h _ => h) (hw.emitArm64Word w1) site ext
    ((stepSpec_cmpImm64 zones (wordAddr base (i+1)) rd c).conseq (fun _ h => h)
      (fun _ _ _ _ _ h => ⟨h.1, by rw [h.2 cond hn,hy], trivial⟩))
  refine h1.seq h2 (fun _ _ _ _ _ h => h.1) ?_
  intro s t u _ _ _ h hf hp
  have hn31 := sbpfGpr_ne_31 hd
  have hf0 : (flagsBit &&& regBit rd.toNat == 0) = true := by
    change (regBit (31#5).toNat &&& regBit (gprOf dst).toNat == 0) = true
    exact regBit_disj_of_ne (Ne.symm hn31)
  rw [h.2] at hp
  exact ⟨hp.1,(hf.gpr _ hf0).trans h.2⟩

end Link

private theorem movFixups (b : CodeBuf) (rd : BitVec 5) (u : UInt64) :
    (emitMovImm64ToBuf b rd u).fixups = b.fixups := by
  unfold emitMovImm64ToBuf
  dsimp only
  repeat first | split | rfl

private theorem extends_mov (b : CodeBuf) (rd : BitVec 5) (u : UInt64) :
    CodeBufExtends b (emitMovImm64ToBuf b rd u) := by
  exact CodeBufExtends.of_appendBytes (isPrefix_emitMovImm64ToBuf b rd u) (movFixups b rd u)

private theorem before_word {a b : CodeBuf} {op : BitVec 32}
    (h : CodeBufExtends (a.emitArm64Word op) b) : CodeBufExtends a b :=
  (CodeBufExtends.emitArm64Word a op).trans h

private theorem before_five {a b : CodeBuf} {u v w x y : BitVec 32}
    (h : CodeBufExtends (((((a.emitArm64Word u).emitArm64Word v).emitArm64Word w).emitArm64Word x).emitArm64Word y) b) :
    CodeBufExtends a b :=
  before_word (before_word (before_word (before_word (before_word h))))

private theorem before_mov {a b : CodeBuf} {rd : BitVec 5} {u : UInt64}
    (h : CodeBufExtends (emitMovImm64ToBuf a rd u) b) : CodeBufExtends a b :=
  (extends_mov a rd u).trans h

/-! ## Coalesced guards with a materialized debit -/

section WideBudget
variable {b cb : CodeBuf} {offs : Array UInt32} {i j : Nat} {tgt : UInt32}

theorem emittedAt_final {b' : CodeBuf} (hw : CodeBufFixupsWf b) (hs : b.bytes.size = 4*i)
    (hfix : b'.fixups = b.fixups) (hle : b.bytes.size ≤ b'.bytes.size)
    (he : CodeBufExtends b' cb) :
    X64Proofs.EmittedAt b b' (applyArm64Fixups cb offs) (4*i) := by
  have hb := he.bytesPrefix.1
  refine ⟨hle,by rw [applyArm64Fixups_size]; omega,?_⟩
  intro k hk
  rw [applyArm64Fixups_eq_foldFixupsU32, foldFixupsU32_get!_disjoint, ← hs,
    he.bytesPrefix.2 _ (by omega)]
  intro f hf
  have h := CodeBufExtends.fixups_disjoint_pure_span hw hfix he
    (off := 4*i+k) (len := 1) (by omega) (by omega) f hf
  unfold FixupSlotDisjoint at h
  omega

private theorem subs_reg_lt (zones : ZoneMap) (addr : BitVec 64) :
    Arm64StepSpec stepi_arm64_ext zones 1 (regBit xCu.toNat ||| flagsBit) 0
      (fun s => r .PC s = addr ∧ fetch_inst addr s = some (encodeSubsReg64 xCu xCu xTmp1))
      (fun s t => r .PC t = addr + 4#64 ∧ ConditionHolds Cond.lt t =
        decide ((r (.GPR xCu) s).toInt < (r (.GPR xTmp1) s).toInt) ∧
        r (.GPR xCu) t = r (.GPR xCu) s - r (.GPR xTmp1) s) := by
  refine Arm64StepSpec.of_single ?_
  intro s err h
  have heq := stepi_ext_eq_stepi_of_decode err h.1 h.2
    (decode_encodeSubsReg64 xCu xCu xTmp1 0#2 0#6)
    ⟨trivial, trivial⟩ (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
  rw [heq, stepi_encodeSubsReg64 s addr xCu xCu xTmp1 (by decide) (by decide) (by decide) err h.1 h.2]
  exact ⟨arm64Frame_w_gpr_pstate_pc zones xCu (by decide) _ _ _ err,
    by rw [r_of_w_different (by decide), r_pc_write_pstate, r_of_w_same],sub_lt _ _ _, r_of_w_same⟩

/-- Large blocks materialize the full unsigned 32-bit debit in x13.
The materialization may itself follow arbitrary earlier patch sites. -/
theorem emitBlockHeaderToBuf_large (zones : ZoneMap) (base : BitVec 64) (cost : UInt32)
    (large : 4096 ≤ cost.toNat) (hw : CodeBufFixupsWf b) (hs : b.bytes.size = 4*i)
    (site : BranchSite ((emitMovImm64ToBuf b xTmp1 cost.toUInt64).emitArm64Word
        (encodeSubsReg64 xCu xCu xTmp1)) cb offs tgt (i + measureMovImm64Words cost.toUInt64 + 1) j 18)
    (ext : CodeBufExtends (emitBlockHeaderToBuf b cost tgt) cb) :
    Arm64StepSpec stepi_arm64_ext zones (measureMovImm64Words cost.toUInt64 + 2)
      (regBit xTmp1.toNat ||| (regBit xCu.toNat ||| flagsBit)) 0
      (AtWord base (applyArm64Fixups cb offs) i)
      (fun s t => AtWord base (applyArm64Fixups cb offs)
        (if decide ((r (.GPR xCu) s).toInt < cost.toNat) then j
          else i + measureMovImm64Words cost.toUInt64 + 2) t ∧
        r (.GPR xCu) t = r (.GPR xCu) s - cost.toUInt64.toBitVec) := by
  have hn : cost.toNat ≠ 0 := by omega
  simp only [emitBlockHeaderToBuf, beq_eq_false_iff_ne.mpr hn, Bool.false_eq_true,
    Nat.not_lt.mpr large, ↓reduceIte] at ext
  have he := before_word ((CodeBufExtends.emitFixupWord _ (encodeBcond Cond.lt 0#19) _
    fixupBcond19 site.fits).trans ext)
  have hfix := movFixups b xTmp1 cost.toUInt64
  have hle := (extends_mov b xTmp1 cost.toUInt64).bytesPrefix.1
  have h1 := IndexedWinGuard.emitMovImm64ToBuf_spec_at zones base (applyArm64Fixups cb offs)
    b i xTmp1 cost.toUInt64 (by decide) (emittedAt_final hw hs hfix hle he)
  have h2 := flags_branch (cond := Cond.lt) zones base
    (fun s => decide ((r (.GPR xCu) s).toInt < (r (.GPR xTmp1) s).toInt))
    (fun s t => r (.GPR xCu) t = r (.GPR xCu) s - r (.GPR xTmp1) s)
    (fun _ _ _ h hf => (hf.gpr xCu (by decide)).trans h)
    (hw.of_appendBytes hfix hle) site ext (subs_reg_lt zones _)
  have hv : cost.toUInt64.toBitVec.toInt = (cost.toNat : Int) := by
    have hnat : cost.toUInt64.toBitVec.toNat = cost.toNat := by simp
    have lt : cost.toNat < 2^63 := Nat.lt_trans cost.toBitVec.isLt (by decide)
    simp only [BitVec.toInt_eq_msb_cond, BitVec.msb_eq_decide, hnat, Nat.reduceSub,
      Nat.not_le.mpr lt, decide_false, Bool.false_eq_true, ↓reduceIte]
  refine h1.seq h2 (fun _ _ _ _ _ h => ⟨h.1,h.2.1⟩) ?_
  intro s t u _ _ hf h _ h'
  rw [h.2.2, hf.gpr xCu (by decide), hv] at h'
  exact h'

end WideBudget

/-! ## Immediate comparisons -/

section ImmediateBranches
variable {b cb : CodeBuf} {offs : Array UInt32} {base : BitVec 64} {i j : Nat} {tgt : UInt32}

private theorem cmp32_eq (x y : BitVec 32) (s : ArmState) :
    ConditionHolds Cond.eq (write_pstate (AddWithCarry x (~~~y) 1#1).2 s) = decide (x = y) := by
  have hz : read_flag .Z (write_pstate (AddWithCarry x (~~~y) 1#1).2 s) =
      (if (AddWithCarry x (~~~y) 1#1).1 = 0#32 then 1#1 else 0#1) := by
    simp [read_flag, write_pstate, r_of_w_different, r_of_w_same, AddWithCarry,make_pstate]
  have hsub : x - y = 0#32 ↔ x = y := by
    constructor
    · intro he; have ht := congrArg BitVec.toNat he
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat] at ht
      apply BitVec.eq_of_toNat_eq; omega
    · intro he; rw [he, BitVec.sub_self]
  simp only [fst_AddWithCarry_eq_sub_neg,BitVec.not_not,hsub] at hz
  have hc : extractLsb' 1 3 Cond.eq = 0#3 := by decide
  have hi : ¬lsb Cond.eq 0 = 1#1 := by decide
  simp only [ConditionHolds, hc, hi, false_and, ↓reduceIte, hz]
  by_cases h : x = y <;> simp [h]

private theorem cmp32_immediate (zones : ZoneMap) (addr : BitVec 64) (rn : BitVec 5)
    (imm : BitVec 12) :
    Arm64StepSpec stepi_arm64_ext zones 1 flagsBit 0
      (fun s => r .PC s = addr ∧ fetch_inst addr s = some (encodeCmpImm32 rn imm))
      (fun s t => r .PC t = addr + 4#64 ∧
        ConditionHolds Cond.eq t = decide (setWidth 32 (r (.GPR rn) s) = zeroExtend 32 imm) ∧ True) := by
  refine Arm64StepSpec.of_single ?_
  intro s herr h
  have hd := decode_encodeSubsImm32 31#5 rn imm 0#1
  have hs : stepi_arm64_ext s = write_pstate
      (AddWithCarry (setWidth 32 (r (.GPR rn) s)) (~~~(zeroExtend 32 imm)) 1#1).2
      (w .PC (addr+4#64) s) := by
    rw [stepi_arm64_ext_eq_of_fetch_decode s addr _ _ herr h.1 h.2 hd]
    have himm : zeroExtend 32 (~~~(0#52 ++ imm)) = ~~~(zeroExtend 32 imm) := by
      apply BitVec.eq_of_toNat_eq
      simp only [zeroExtend_eq_setWidth, toNat_setWidth, toNat_append, toNat_not, toNat_ofNat,
        Nat.zero_mod, Nat.zero_shiftLeft, Nat.zero_or]
      omega
    simp [exec_inst_arm64_ext, exec_inst_arm64_full, exec_inst_arm64, exec_inst,
      DPI.exec_add_sub_imm, read_gpr, write_gpr_zr, read_pc, h.1, write_pc, himm]
  rw [hs]
  exact ⟨arm64Frame_write_pstate_w_pc zones _ _ herr,
    by rw [r_pc_write_pstate,r_of_w_same],cmp32_eq _ _ _, trivial⟩

theorem jcc32Imm_eq (zones : ZoneMap) (base : BitVec 64) (env : EmitEnv)
    (pc : Nat) (dst : Reg) (off : Int16) (imm : Int32) (small : imm.toUInt32.toNat < 4096)
    (hz : zeroTest .eq imm = false)
    (near : env.isNearBlock (env.pcToBlockId (jumpPcOf pc off)) = true)
    (hw : CodeBufFixupsWf b)
    (site : BranchSite (b.emitArm64Word (encodeCmpImm32 (gprOf dst)
      (BitVec.ofNat 12 imm.toUInt32.toNat))) cb offs (env.pcToBlockId (jumpPcOf pc off)) (i+1) j 18)
    (ext : CodeBufExtends (emitOpToBuf b env pc (.jcc32Imm .eq dst off imm)) cb) :
    Arm64StepSpec stepi_arm64_ext zones 2 flagsBit 0 (AtWord base (applyArm64Fixups cb offs) i)
      (fun s t => AtWord base (applyArm64Fixups cb offs)
        (if decide (setWidth 32 (r (.GPR (gprOf dst)) s) = imm.toUInt32.toBitVec)
          then j else i+2) t) := by
  let c := BitVec.ofNat 12 imm.toUInt32.toNat
  have hx : zeroExtend 32 c = imm.toUInt32.toBitVec := by
    apply BitVec.eq_of_toNat_eq
    change (zeroExtend 32 c).toNat = imm.toUInt32.toNat
    simp only [c, zeroExtend_eq_setWidth, toNat_setWidth, toNat_ofNat]; omega
  simp only [emitOpToBuf, emitImmJcc, hz, emitCmp32FlagsToBuf, small, near, ↓reduceIte,
    show (JmpCond.eq == .set) = false from rfl, Bool.false_eq_true] at ext
  have step := cmp32_immediate zones (wordAddr base i) (gprOf dst) c
  rw [hx] at step
  exact (flags_branch (cond := Cond.eq) zones base _ (fun _ _ => True)
    (fun _ _ _ h _ => h) hw site ext step).conseq
    (fun _ h => h) (fun _ _ _ _ _ h => h.1)

end ImmediateBranches

/-- W-register add followed by an equality test on its low word.
Target selection is relative to the branch slot at pc + 1. -/
theorem fusedCmpBranch_add32_eq {b cb : CodeBuf} {offs : Array UInt32} {i j : Nat}
    (zones : ZoneMap) (base : BitVec 64) (env : EmitEnv) (pc : Nat)
    (dst src : Reg) (off : Int16) (delta imm : Int32)
    (hd : dst.toNat < 11) (hv : env.ver.explicitSignExt = true)
    (ha : 0 < delta.toInt ∧ delta.toInt < 4096) (small : imm.toUInt32.toNat < 4096)
    (hz : zeroTest .eq imm = false)
    (near : env.isNearBlock (env.pcToBlockId (jumpPcOf (pc+1) off)) = true)
    (hw : CodeBufFixupsWf b)
    (site : BranchSite ((b.emitArm64Word
        (encodeAddImm32 (gprOf dst) (gprOf dst) (BitVec.ofNat 12 delta.toInt.toNat))).emitArm64Word
        (encodeCmpImm32 (gprOf dst) (BitVec.ofNat 12 imm.toUInt32.toNat))) cb offs
      (env.pcToBlockId (jumpPcOf (pc+1) off)) (i+2) j 18)
    (ext : CodeBufExtends
      (emitOpToBuf b env pc (.fusedCmpBranch true true .add .eq dst src off delta imm)) cb) :
    let value := fun (s : ArmState) => setWidth 32 (r (.GPR (gprOf dst)) s) +
      BitVec.ofNat 32 delta.toInt.toNat
    Arm64StepSpec stepi_arm64_ext zones 3 (regBit (gprOf dst).toNat ||| flagsBit) 0
      (AtWord base (applyArm64Fixups cb offs) i)
      (fun s t => AtWord base (applyArm64Fixups cb offs)
        (if decide (value s = imm.toUInt32.toBitVec) then j else i+3) t ∧
        r (.GPR (gprOf dst)) t = zeroExtend 64 (value s)) := by
  intro value
  let rd := gprOf dst
  let a := BitVec.ofNat 12 delta.toInt.toNat
  let op := encodeAddImm32 rd rd a
  have htail : CodeBufExtends (emitOpToBuf (b.emitArm64Word op) env (pc+1)
      (.jcc32Imm .eq dst off imm)) cb := by
    simp [emitOpToBuf, emitAlu32ImmToBuf, alu32NeedsSext, hv, ha.1, ha.2,
      show delta.toInt ≠ 0 by omega] at ext
    exact ext
  have h2 := jcc32Imm_eq (i := i+1) zones base env (pc+1) dst off imm small hz near
    (hw.emitArm64Word op) site htail
  simp only [emitOpToBuf, emitImmJcc, hz, emitCmp32FlagsToBuf, small, near, ↓reduceIte,
    show (JmpCond.eq == .set) = false from rfl, Bool.false_eq_true] at htail
  have he := before_word ((CodeBufExtends.emitFixupWord _ (encodeBcond Cond.eq 0#19) _
    fixupBcond19 site.fits).trans htail)
  have hs := site.pos
  simp only [emitArm64Word_size] at hs
  have hx : zeroExtend 32 a = BitVec.ofNat 32 delta.toInt.toNat := by
    apply BitVec.eq_of_toNat_eq
    simp only [a, zeroExtend_eq_setWidth, toNat_setWidth, toNat_ofNat]; omega
  have h1 : Arm64StepSpec stepi_arm64_ext zones 1 (regBit rd.toNat) 0
      (AtWord base (applyArm64Fixups cb offs) i)
      (fun s t => AtWord base (applyArm64Fixups cb offs) (i+1) t ∧ r (.GPR rd) t = zeroExtend 64 (value s)) :=
    (stepSpec_addImm32 zones (wordAddr base i) rd rd a (sbpfGpr_ne_31 hd)).conseq
      (fun _ h => ⟨h.2, fetch_plain hw (by omega) he h.1⟩)
      (fun _ _ _ h hf h' => ⟨⟨loadedArm64_of_program_eq h.1 hf.prog,
        h'.1.trans (wordAddr_succ _ _)⟩, by rw [h'.2,hx]⟩)
  refine h1.seq h2 (fun _ _ _ _ _ h => h.1) ?_
  intro s t u _ _ _ h hf hp
  have hg : (flagsBit &&& regBit rd.toNat == 0) = true :=
    regBit_disj_of_ne (a := 31#5) (b := rd) (Ne.symm (sbpfGpr_ne_31 hd))
  have heq : setWidth 32 (r (.GPR (gprOf dst)) t) = value s := by
    rw [h.2]; simp
  rw [heq] at hp
  exact ⟨hp,(hf.gpr _ hg).trans h.2⟩

/-! ## Slice entry -/

/-- A plain slice has no window probe and is a zero-step transition. -/
theorem plain_guard (env : EmitEnv) (b : CodeBuf) (s : ArmState) :
    emitSliceGuardToBuf b env .plain = b ∧ StepN arm64HostMachine 0 s s :=
  ⟨rfl, .zero s⟩

open Trjitt.Backend.IndexedWinGuard in
/-- The production indexed single-window slice either establishes a valid
host pointer at the body or reaches the resolved deoptimization target. -/
theorem sliceGuard_indexed (zones : ZoneMap) (env : EmitEnv) (useIdx : env.useIndexedWin = true)
    (a : NativeArena) (vm : VmState) (base : BitVec 64) (code : ByteArray)
    (b : CodeBuf) (i miss : Nat) (g : WindowGuardPlan) (s : ArmState)
    (hr : g.baseReg.toNat < 11) (hs : 0 < g.span.toNat)
    (hb : CanonicalRegionBands vm.mem) (hv : Arm64RegRel vm s)
    (hm : GuestMemMapped a vm.mem s)
    (ht : Arm64IndexedTableLoaded env.ver env.cfg a vm.mem g.writable
      (if g.writable then arm64WrWinTblOff else arm64RoWinTblOff) s)
    (hc : Arm64IndexedWinGuardLoaded code b i miss g
      (if g.writable then arm64WrWinTblOff else arm64RoWinTblOff)
      (env.coldDeoptOf g.coldDeoptSliceId) true)
    (hl : AtWord base code i s) :
    let start := vm.getReg g.baseReg + sext32To64 g.minOff
    let hit := indexedWinHits env.ver env.cfg a vm.mem g start
    ∃ k t, StepN arm64HostMachine k s t ∧ Arm64RegRel vm t ∧ GuestMemMapped a vm.mem t ∧
      CodeBuf.LoadedArm64 t base code ∧
      (hit → r .PC t = wordAddr base (i + ((emitSliceGuardToBuf b env (.guarded1 g)).bytes.size -
        b.bytes.size) / 4) ∧ CheckedWinPtrValid a vm g (r (.GPR (winRegOf g.winSlot)) t)) ∧
      (¬hit → r .PC t = wordAddr base miss ∧ r (.GPR (winRegOf g.winSlot)) t = start.toBitVec) := by
  obtain ⟨k,_,hl',hv',hm',_,_,_,_,hh,hmiss⟩ := emitArm64IndexedWinGuard_spec zones env.ver env.cfg
    a vm base code b i miss g _ _ true s hr hs (by split <;> decide) hb hv hm ht hc hl.1 hl.2
  refine ⟨k,_,stepN_arm64HostMachine_of_runSteps k s,hv',hm',hl',?_,hmiss⟩
  simpa [emitSliceGuardToBuf_size, measureSliceGuardWords, useIdx] using hh

/-! ## Calls and EXIT dispatch -/

/-- The maximum includes the root frame. On a full stack only CMP and
B.CS run. In particular no stack store or frame bump precedes this test. -/
theorem emitCallPushToBuf_guard {b cb : CodeBuf} {offs : Array UInt32} {tgt : UInt32}
    {i j : Nat} (zones : ZoneMap) (base : BitVec 64) (ver : Version) (cfg : AgaveConfig)
    (small : cfg.maxCallDepth - 1 < 4096) (hw : CodeBufFixupsWf b)
    (site : BranchSite (b.emitArm64Word
        (Arm64Emit.encodeCmpImm64 xCallDepth (BitVec.ofNat 12 (cfg.maxCallDepth - 1))))
      cb offs tgt (i+1) j 18)
    (ext : CodeBufExtends (emitCallPushToBuf b ver cfg tgt) cb) :
    Arm64StepSpec stepi_arm64_ext zones 2 flagsBit 0 (AtWord base (applyArm64Fixups cb offs) i)
      (fun s t => AtWord base (applyArm64Fixups cb offs)
        (if decide (cfg.maxCallDepth - 1 ≤ (r (.GPR xCallDepth) s).toNat) then j else i+2) t) := by
  let imm := BitVec.ofNat 12 (cfg.maxCallDepth - 1)
  let b1 := b.emitArm64Word (Arm64Emit.encodeCmpImm64 xCallDepth imm)
  let b2 := emitBcondToTarget b1 Cond.cs tgt true
  have hmax : (if cfg.maxCallDepth == 0 then 0 else cfg.maxCallDepth - 1) = cfg.maxCallDepth - 1 := by
    split <;> simp only [beq_iff_eq] at * <;> omega
  have he : CodeBufExtends b2 cb := by
    unfold emitCallPushToBuf at ext
    simp only [hmax, small, ↓reduceIte] at ext
    -- The common prefix ends after the branch. Peel the optional bump
    -- and the five words that allocate the frame and advance the depth.
    split at ext
    · exact before_five ext
    · split at ext
      · exact before_five (before_word (before_word ext))
      · split at ext
        · exact before_five (before_word (before_word ext))
        · exact before_five (before_mov (before_word (before_word ext)))
  have hval : (zeroExtend 64 imm).toNat = cfg.maxCallDepth - 1 := by
    simp only [imm, zeroExtend_eq_setWidth, toNat_setWidth, toNat_ofNat]; omega
  refine (flags_branch (cond := Cond.cs) (mask := flagsBit) zones base
    (fun s => decide (cfg.maxCallDepth - 1 ≤ (r (.GPR xCallDepth) s).toNat))
    (fun _ _ => True) (fun _ _ _ h _ => h) hw site he ?_).conseq
    (fun _ h => h) (fun _ _ _ _ _ h => h.1)
  refine (stepSpec_cmpImm64 zones (wordAddr base i) xCallDepth imm).conseq
    (fun _ h => h) ?_
  intro s t _ _ _ h
  refine ⟨h.1, ?_, trivial⟩
  have hc := h.2 .ge (by decide)
  rw [← hval]
  exact hc

/-- EXIT dispatch happens at the call site. Only a nested EXIT enters
the shared callee helper. The root skips that branch and records halt_pc. -/
theorem exit_dispatch {b cb : CodeBuf} {offs : Array UInt32} {i j : Nat}
    (base : BitVec 64) (env : EmitEnv) (pc : Nat) (has : env.hasInternalCalls = true)
    (hw : CodeBufFixupsWf b)
    (site : BranchSite (b.emitArm64Word (encodeCbz64 xCallDepth 2#19))
      cb offs env.helperCalleeRet (i+1) j 25)
    (fit : cb.bytes.size < 2^32) (ext : CodeBufExtends (emitOpToBuf b env pc .exit) cb)
    (s : ArmState) (hp : AtWord base (applyArm64Fixups cb offs) i s) (err : r .ERR s = .None) :
    ∃ t, StepN arm64HostMachine (if r (.GPR xCallDepth) s = 0#64 then 1 else 2) s t ∧
      Arm64Frame (fun _ => 0) 0 0 s t ∧
      AtWord base (applyArm64Fixups cb offs)
        (if r (.GPR xCallDepth) s = 0#64 then i+2 else j) t := by
  let op := encodeCbz64 xCallDepth 2#19
  let past := emitBToTarget (b.emitArm64Word op) env.helperCalleeRet
  let last := (emitMovImm64ToBuf past xTmp1 (UInt64.ofNat pc)).emitArm64Word (encodeStr64 xTmp1 xCtx 24#12)
  simp only [emitOpToBuf,has,↓reduceIte] at ext
  have hl : last.bytes.size < 2^32 :=
    Nat.lt_of_le_of_lt ((isPrefix_emitBToTarget last env.epOk).trans ext.bytesPrefix).1 fit
  have he : CodeBufExtends past cb := before_mov (before_word
    ((CodeBufExtends.emitFixupWord last (encodeB 0#26) env.epOk fixupB26 hl).trans ext))
  have he1 := (CodeBufExtends.emitFixupWord _ (encodeB 0#26) env.helperCalleeRet fixupB26 site.fits).trans he
  have hs := site.pos
  rw [emitArm64Word_size] at hs
  obtain ⟨hf,hpc⟩ := (stepSpec_cbz64 (fun _ => 0) (wordAddr base i) xCallDepth 2#19
    (by decide)).sound s err ⟨hp.2,fetch_plain hw (by omega) he1 hp.1⟩
  have load := loadedArm64_of_program_eq hp.1 hf.prog
  split at hpc
  · rename_i hz
    simp only [hz, ↓reduceIte]
    refine ⟨_,stepN_arm64HostMachine_of_runSteps 1 s,hf,load,?_⟩
    rw [hpc, ← wordAddr_succ base (i+1), ← wordAddr_succ, BitVec.add_assoc (wordAddr base i) 4#64 4#64]
    rfl
  · rename_i hn
    simp only [hn, ↓reduceIte]
    obtain ⟨hf',hp'⟩ := (emitBToTarget_spec (fun _ => 0) base site he).sound _
      hf.err ⟨load,hpc.trans (wordAddr_succ _ _)⟩
    exact ⟨_,stepN_arm64HostMachine_of_runSteps 2 s,hf.trans hf',hp'⟩

/-! ## Exit status -/

/-- Store the exit status at offset 96 before entering the common epilogue.
The exact memory equality also protects every other context field. -/
theorem emitEpEntry_spec {b cb : CodeBuf} {offs : Array UInt32} {tgt : UInt32}
    {i j : Nat} (base : BitVec 64) (ec : ExitCode) (hw : CodeBufFixupsWf b)
    (site : BranchSite ((b.emitArm64Word (encodeMovz64 xTmp1
      (BitVec.ofNat 16 ec.toUInt32.toNat) 0#2)).emitArm64Word (encodeStr32 xTmp1 xCtx 24#12))
      cb offs tgt (i+2) j 25)
    (ext : CodeBufExtends (emitEpEntry tgt b ec) cb) :
    Arm64StepSpec stepi_arm64_ext (fun _ => 1) 3 (regBit xTmp1.toNat) 1
      (AtWord base (applyArm64Fixups cb offs) i)
      (fun s t => AtWord base (applyArm64Fixups cb offs) j t ∧
        t.mem = (write_mem_bytes 4 (r (.GPR xCtx) s + 96#64) ec.toUInt32.toBitVec s).mem) := by
  unfold emitEpEntry at ext
  let imm := BitVec.ofNat 16 ec.toUInt32.toNat
  let op := encodeMovz64 xTmp1 imm 0#2
  let mov := stepSpec_movz64 (fun _ => 1) (wordAddr base i) xTmp1 imm 0#2 (by decide)
  let str := stepSpec_storeWidth (fun _ => 1) 1 (wordAddr base (i+1)) .b4 xTmp1 xCtx 24#12
    (by decide) (by decide)
  have he := (CodeBufExtends.emitFixupWord _ (encodeB 0#26) tgt fixupB26 site.fits).trans ext
  have hs := site.pos
  simp only [emitArm64Word_size] at hs
  have hv : setWidth 32 (BitVec.partInstall (0#2 ++ 0#4).toNat 16 imm 0#64) =
      ec.toUInt32.toBitVec := by
    unfold imm
    cases ec <;> decide
  have both : Arm64StepSpec stepi_arm64_ext (fun _ => 1) 2 (regBit xTmp1.toNat) 1
      (AtWord base (applyArm64Fixups cb offs) i)
      (fun s t => AtWord base (applyArm64Fixups cb offs) (i+2) t ∧
        t.mem = (write_mem_bytes 4 (r (.GPR xCtx) s + 96#64) ec.toUInt32.toBitVec s).mem) := by
    refine Arm64StepSpec.seq (Pre₁ := AtWord base (applyArm64Fixups cb offs) i)
      (Post₁ := fun s t => AtWord base (applyArm64Fixups cb offs) (i+1) t ∧
        setWidth 32 (r (.GPR xTmp1) t) = ec.toUInt32.toBitVec)
      (mov.conseq ?_ ?_) str ?_ ?_
    · intro s h
      exact ⟨h.2, fetch_plain hw (by omega) (before_word he) h.1⟩
    · intro s t _ h hf hp
      exact ⟨⟨loadedArm64_of_program_eq h.1 hf.prog,hp.1.trans (wordAddr_succ _ _)⟩,by rw [hp.2,hv]⟩
    · intro s t _ _ _ h
      exact ⟨h.1.2,fetch_plain (hw.emitArm64Word op) (by rw [emitArm64Word_size]; omega)
        he h.1.1,fun _ hx => by contradiction⟩
    · intro s t u _ _ hf hp hf' hp'
      refine ⟨⟨loadedArm64_of_program_eq hp.1.1 hf'.prog,hp'.1.trans (wordAddr_succ _ _)⟩,?_⟩
      rw [hp'.2, ArmState.mem_w_eq_mem]
      change (write_mem_bytes 4 (r (.GPR xCtx) t + 96#64)
        (setWidth 32 (r (.GPR xTmp1) t)) t).mem = _
      rw [hp.2, hf.gpr xCtx (by decide)]
      exact mem_write_mem_bytes_of_mem_eq hf.mem_eq_of_pure _ _ _
  refine both.seq (emitBToTarget_spec _ base site ext) (fun _ _ _ _ _ h => h.1) ?_
  intro _ _ _ _ _ _ h hf hp
  exact ⟨hp,hf.mem_eq_of_pure.trans h.2⟩

/-! ## The shared epilogue -/

section Epilogue

/-- A pair in the ABI consists of adjacent 64-bit fields, low register first. -/
def putPair (s : ArmState) (lo hi : BitVec 5) (offset : BitVec 64) (m : Memory) : Memory :=
  Memory.write_bytes 16 (r (.GPR xCtx) s + offset)
    ((r (.GPR hi) s ++ r (.GPR lo) s).cast (by decide)) m

def savedContext (s : ArmState) : Memory :=
  s.mem
    |> putPair s (gprOf 0) (gprOf 1) 0#64
    |> putPair s (gprOf 2) (gprOf 3) 16#64
    |> putPair s (gprOf 4) (gprOf 5) 32#64
    |> putPair s (gprOf 6) (gprOf 7) 48#64
    |> putPair s (gprOf 8) (gprOf 9) 64#64
    |> putPair s (gprOf 10) xCu 80#64

private structure Cursor (cb : CodeBuf) (offs : Array UInt32) (base : BitVec 64)
    (b : CodeBuf) (i : Nat) (s : ArmState) : Prop where
  wf : CodeBufFixupsWf b
  size : b.bytes.size = 4*i
  pc : r .PC s = wordAddr base i
  ok : r .ERR s = .None
  loaded : CodeBuf.LoadedArm64 s base (applyArm64Fixups cb offs)

variable {cb b : CodeBuf} {offs : Array UInt32} {base : BitVec 64} {i : Nat} {s : ArmState}

private theorem Cursor.advance (h : Cursor cb offs base b i s) {t : ArmState}
    (hp : r .PC t = wordAddr base i + 4#64) (he : r .ERR t = .None)
    (hg : t.program = s.program) (op : BitVec 32) :
    Cursor cb offs base (b.emitArm64Word op) (i+1) t :=
  ⟨h.wf.emitArm64Word _, by rw [emitArm64Word_size, h.size]; omega, hp.trans (wordAddr_succ _ _),
   he, loadedArm64_of_program_eq h.loaded hg⟩

private theorem Cursor.addSP (h : Cursor cb offs base b i s)
    {rn : BitVec 5} {imm : BitVec 12}
    (he : CodeBufExtends (b.emitArm64Word (encodeAddImm64 31#5 rn imm)) cb) :
    ∃ t, arm64HostMachine.step s t ∧
      Cursor cb offs base (b.emitArm64Word (encodeAddImm64 31#5 rn imm)) (i+1) t ∧
      r (.GPR 31#5) t = r (.GPR rn) s + zeroExtend 64 imm ∧
      (∀ rn, rn ≠ 31#5 → r (.GPR rn) t = r (.GPR rn) s) ∧ t.mem = s.mem := by
  have hf := fetch_plain h.wf h.size he h.loaded
  have hs := stepi_arm64_ext_eq_of_fetch_decode s _ _ _ h.ok h.pc hf
    (decode_encodeAddImm64 31#5 rn imm 0#1)
  have himm : (0#52 ++ imm) = zeroExtend 64 imm := by
    apply BitVec.eq_of_toNat_eq; simp; omega
  have hstep : stepi_arm64_ext s =
      w (.GPR 31#5) (r (.GPR rn) s + zeroExtend 64 imm) (w .PC (wordAddr base i + 4#64) s) := by
    rw [hs]
    simp [exec_inst_arm64_ext, exec_inst_arm64_full, exec_inst_arm64, exec_inst,
      DPI.exec_add_sub_imm, read_gpr, write_gpr, h.pc, read_pc, write_pc,
      fst_AddWithCarry_eq_add, himm]
  refine ⟨_, hstep.symm, h.advance ?_ ?_ ?_ _, r_of_w_same, ?_, ?_⟩
  all_goals simp [r_of_w_different, r_of_w_same, h.ok, w_program, ArmState.mem_w_eq_mem]
  intro j hj; rw [r_of_w_different (by simp [hj]),r_of_w_different (by simp)]

private theorem Cursor.store (h : Cursor cb offs base b i s)
    {lo hi : BitVec 5} {imm : BitVec 7} (hl : lo ≠ 31#5) (hh : hi ≠ 31#5)
    (he : CodeBufExtends (b.emitArm64Word (encodeStp64Signed lo hi xCtx imm)) cb) :
    ∃ t, arm64HostMachine.step s t ∧
      Cursor cb offs base (b.emitArm64Word (encodeStp64Signed lo hi xCtx imm)) (i+1) t ∧
      (∀ rn, r (.GPR rn) t = r (.GPR rn) s) ∧
      t.mem = putPair s lo hi (signExtend 64 imm <<< 3) s.mem := by
  obtain ⟨hf, hp, hs⟩ :=
    (stepSpec_stp64Signed (fun _ => 1) 1 _ lo hi xCtx imm hl hh).sound s h.ok
      ⟨h.pc,fetch_plain h.wf h.size he h.loaded,fun h => by contradiction, fun _ h => by contradiction⟩
  refine ⟨_, rfl, h.advance hp hf.err hf.prog _, fun rn => hf.gpr rn (by simp), ?_⟩
  change (runSteps stepi_arm64_ext 1 s).mem = _
  rw [hs, ArmState.mem_w_eq_mem, Memory.write_mem_bytes_eq_mem_write_bytes]
  rfl

private theorem Cursor.pop (h : Cursor cb offs base b i s)
    {lo hi : BitVec 5} (hl : lo ≠ 31#5) (hh : hi ≠ 31#5) (hne : lo ≠ hi)
    (hsp : CheckSPAlignment s)
    (he : CodeBufExtends (b.emitArm64Word (encodeLdp64Post lo hi 31#5 2#7)) cb) :
    ∃ t, arm64HostMachine.step s t ∧
      Cursor cb offs base (b.emitArm64Word (encodeLdp64Post lo hi 31#5 2#7)) (i+1) t ∧
      r (.GPR 31#5) t = r (.GPR 31#5) s + 16#64 ∧
      r (.GPR hi) t = extractLsb' 64 64 (read_mem_bytes 16 (r (.GPR 31#5) s) s) ∧
      t.mem = s.mem := by
  have hs := stepi_ext_encodeLdp64Post_sp s _ lo hi _ hl hh hne hsp h.ok h.pc
    (fetch_plain h.wf h.size he h.loaded)
  dsimp only at hs
  refine ⟨_, hs.symm, h.advance r_of_w_same ?_ ?_ _, ?_, ?_, ?_⟩
  · simp [r_of_w_different, h.ok]
  · simp only [w_program]
  · rw [r_of_w_different (by decide),r_of_w_same]; rfl
  · rw [r_of_w_different (by simp),r_of_w_different (by simp [hh]),r_of_w_same]
  · simp only [ArmState.mem_w_eq_mem]

private theorem putPair_eq {t : ArmState}
    (h : ∀ rn, rn ≠ 31#5 → r (.GPR rn) t = r (.GPR rn) s)
    {a b : BitVec 5} (ha : a ≠ 31#5) (hb : b ≠ 31#5) (off : BitVec 64) (m : Memory) :
    putPair t a b off m = putPair s a b off m := by
  unfold putPair
  rw [h _ ha,h _ hb,h xCtx (by decide)]

private theorem Cursor.save (h : Cursor cb offs base b i s)
    {src : ArmState} {m : Memory}
    (hregs : ∀ rn, rn ≠ 31#5 → r (.GPR rn) s = r (.GPR rn) src)
    (hm : s.mem = m) {lo hi : BitVec 5} {imm : BitVec 7} (hl : lo ≠ 31#5) (hh : hi ≠ 31#5)
    (he : CodeBufExtends (b.emitArm64Word (encodeStp64Signed lo hi xCtx imm)) cb) :
    ∃ t, arm64HostMachine.step s t ∧
      Cursor cb offs base (b.emitArm64Word (encodeStp64Signed lo hi xCtx imm)) (i+1) t ∧
      (∀ rn, rn ≠ 31#5 → r (.GPR rn) t = r (.GPR rn) src) ∧
      t.mem = putPair src lo hi (signExtend 64 imm <<< 3) m ∧
      r (.GPR 31#5) t = r (.GPR 31#5) s := by
  obtain ⟨t,st,c,g,me⟩ := h.store hl hh he
  exact ⟨t,st,c,fun r hr => (g r).trans (hregs r hr),
    by rw [me,hm,putPair_eq hregs hl hh],g _⟩

set_option maxHeartbeats 1200000 in
/-- All six STPs, both post-indexed LDPs and RET. The return address
is the saved LR read from the host stack *after* context writeback, so
the equation also specifies ordering if a malformed context aliases it. -/
theorem emitCommonEpilogueToBuf_spec
    (hw : CodeBufFixupsWf b) (hs : b.bytes.size = 4*i)
    (he : CodeBufExtends (emitCommonEpilogueToBuf b) cb)
    (hp : AtWord base (applyArm64Fixups cb offs) i s)
    (herr : r .ERR s = .None) (ha : Aligned (r (.GPR 29#5) s) 4) :
    ∃ t, StepN arm64HostMachine 11 s t ∧ r .ERR t = .None ∧
      CodeBuf.LoadedArm64 t base (applyArm64Fixups cb offs) ∧
      t.mem = savedContext s ∧
      r (.GPR 31#5) t = r (.GPR 29#5) s + 192#64 ∧
      r .PC t = extractLsb' 64 64 (read_mem_bytes 16 (r (.GPR 29#5) s + 176#64) t) := by
  unfold emitCommonEpilogueToBuf at he
  dsimp only [encodeMovToSp] at he
  have e10 := before_word he
  have e9 := before_word e10
  have e8 := before_word e9
  have e7 := before_word e8
  have e6 := before_word e7
  have e5 := before_word e6
  have e4 := before_word e5
  have e3 := before_word e4
  have e2 := before_word e3
  have e1 := before_word e2
  have c0 : Cursor cb offs base b i s := ⟨hw,hs,hp.2,herr,hp.1⟩
  obtain ⟨s1,h1,c1,sp1,g1,m1⟩ := c0.addSP e1
  obtain ⟨s2,h2,c2,sp2,g2,m2⟩ := c1.addSP e2
  have g : ∀ rn, rn ≠ 31#5 → r (.GPR rn) s2 = r (.GPR rn) s :=
    fun rn hn => (g2 rn hn).trans (g1 rn hn)
  obtain ⟨s3,h3,c3,g3,m3,sp3⟩ := c2.save g (m2.trans m1) (by decide) (by decide) e3
  obtain ⟨s4,h4,c4,g4,m4,sp4⟩ := c3.save g3 m3 (by decide) (by decide) e4
  obtain ⟨s5,h5,c5,g5,m5,sp5⟩ := c4.save g4 m4 (by decide) (by decide) e5
  obtain ⟨s6,h6,c6,g6,m6,sp6⟩ := c5.save g5 m5 (by decide) (by decide) e6
  obtain ⟨s7,h7,c7,g7,m7,sp7⟩ := c6.save g6 m6 (by decide) (by decide) e7
  obtain ⟨s8,h8,c8,_,m8,sp8⟩ := c7.save g7 m7 (by decide) (by decide) e8
  have p8 : r (.GPR 31#5) s8 = r (.GPR 29#5) s + 160#64 := by
    rw [sp8,sp7,sp6,sp5,sp4,sp3,sp2,sp1,BitVec.add_assoc]; rfl
  have a8 := CheckSPAlignment_of_r_sp_aligned p8 (aligned4_add_mul16 _ 10 ha)
  obtain ⟨s9,h9,c9,sp9,_,m9⟩ := c8.pop (by decide) (by decide) (by decide) a8 e9
  have p9 : r (.GPR 31#5) s9 = r (.GPR 29#5) s + 176#64 := by
    rw [sp9,p8,BitVec.add_assoc]; rfl
  have a9 := CheckSPAlignment_of_r_sp_aligned p9 (aligned4_add_mul16 _ 11 ha)
  obtain ⟨s10,h10,c10,sp10,lr,m10⟩ := c9.pop (by decide) (by decide) (by decide) a9 e10
  obtain ⟨hf,pc⟩ := (stepSpec_ret (fun _ => 0) _ 30#5).sound s10 c10.ok
    ⟨c10.pc,fetch_plain c10.wf c10.size he c10.loaded⟩
  refine ⟨runSteps stepi_arm64_ext 1 s10,
    .succ h1 (.succ h2 (.succ h3 (.succ h4 (.succ h5 (.succ h6 (.succ h7 (.succ h8
    (.succ h9 (.succ h10 (.succ rfl (.zero _))))))))))), hf.err,
    loadedArm64_of_program_eq c10.loaded hf.prog, ?_, ?_, ?_⟩
  · exact hf.mem_eq_of_pure.trans (m10.trans (m9.trans m8))
  · rw [hf.sp,sp10,p9,BitVec.add_assoc]; rfl
  · rw [pc,lr,p9,read_mem_bytes_eq_of_mem_eq (hf.mem_eq_of_pure.trans m10)]

end Epilogue

/-! ## Saving the caller frame -/

section Push
variable {cb b : CodeBuf} {offs : Array UInt32} {base : BitVec 64} {i : Nat} {s : ArmState}

/-- The caller saves three pairs of live values and a pair containing LR
and a zero padding word. SP after the push is the base of the frame. -/
def callFrame (s : ArmState) (sp : BitVec 64) : Memory :=
  let pair := fun (a b : BitVec 64) => (b ++ a).cast (by decide : 64+64 = 16*8)
  let m := Memory.write_bytes 16 sp
    (pair (r (.GPR (gprOf 6)) s) (r (.GPR (gprOf 7)) s)) s.mem
  let m := Memory.write_bytes 16 (sp + 16#64)
    (pair (r (.GPR (gprOf 8)) s) (r (.GPR (gprOf 9)) s)) m
  let m := Memory.write_bytes 16 (sp + 32#64)
    (pair (r (.GPR (gprOf 10)) s) (r (.GPR xFrameTop) s)) m
  Memory.write_bytes 16 (sp + 48#64) (pair (r (.GPR 30#5) s) 0#64) m

private theorem Cursor.storeSP (h : Cursor cb offs base b i s)
    {lo hi : BitVec 5} {imm : BitVec 7} (hl : lo ≠ 31#5)
    (hsp : CheckSPAlignment s)
    (he : CodeBufExtends (b.emitArm64Word (encodeStp64Signed lo hi 31#5 imm)) cb) :
    ∃ t, arm64HostMachine.step s t ∧
      Cursor cb offs base (b.emitArm64Word (encodeStp64Signed lo hi 31#5 imm)) (i+1) t ∧
      (∀ rn, r (.GPR rn) t = r (.GPR rn) s) ∧
      t.mem = Memory.write_bytes 16 (r (.GPR 31#5) s + (signExtend 64 imm <<< 3))
        (((if hi = 31#5 then 0#64 else r (.GPR hi) s) ++ r (.GPR lo) s).cast (by decide)) s.mem := by
  have hf := fetch_plain h.wf h.size he h.loaded
  have hs : stepi_arm64_ext s = w .PC (wordAddr base i + 4#64)
      (write_mem_bytes 16 (r (.GPR 31#5) s + (signExtend 64 imm <<< 3))
        (((if hi = 31#5 then 0#64 else r (.GPR hi) s) ++ r (.GPR lo) s).cast (by decide)) s) := by
    by_cases hh : hi = 31#5
    · subst hi
      rw [stepi_arm64_ext_eq_of_fetch_decode s _ _ _ h.ok h.pc hf
        (decode_encodeStp64Signed lo 31#5 31#5 imm)]
      simp [exec_inst_arm64_ext, exec_inst_arm64_full, exec_inst_arm64, exec_inst,
        LDST.exec_reg_pair_signed_offset, LDST.exec_reg_pair_common, LDST.reg_pair_constrain_unpredictable,
        LDST.reg_pair_operation,ldst_read,read_gpr_zr,read_gpr,hl,hsp,read_pc,h.pc,write_pc,
        show ¬lsb 2#2 0 = 1#1 by decide]
      rfl'
    · have heq := stepi_ext_eq_stepi_of_decode h.ok h.pc hf (decode_encodeStp64Signed lo hi 31#5 imm)
        ⟨trivial, trivial⟩ (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
      rw [heq,ite_eq_right hh]
      exact Trjitt.Emit.MemAndCallSim.stepi_encodeStp64Signed s _ _ _ _ _ hl hh (fun _ => hsp) h.ok h.pc hf
  refine ⟨_,hs.symm,h.advance r_of_w_same ?_ ?_ _,?_,?_⟩
  · simp [r_of_w_different,r_of_write_mem_bytes,h.ok]
  · simp only [w_program,write_mem_bytes_program]
  · intro rn; rw [r_of_w_different (by simp),r_of_write_mem_bytes]
  · rw [ArmState.mem_w_eq_mem, Memory.write_mem_bytes_eq_mem_write_bytes]

private theorem Cursor.bump (h : Cursor cb offs base b i s) {rd : BitVec 5}
    {sh : BitVec 1} (hd : rd ≠ 31#5)
    (he : CodeBufExtends (b.emitArm64Word (encodeAddImm64 rd rd 1#12 sh)) cb) :
    ∃ t, arm64HostMachine.step s t ∧
      Cursor cb offs base (b.emitArm64Word (encodeAddImm64 rd rd 1#12 sh)) (i+1) t ∧
      r (.GPR rd) t = r (.GPR rd) s + (if sh = 0#1 then 1#64 else 4096#64) ∧
      (∀ rn, rn ≠ rd → r (.GPR rn) t = r (.GPR rn) s) ∧ t.mem = s.mem := by
  have hf := fetch_plain h.wf h.size he h.loaded
  have hs := stepi_ext_eq_stepi_of_decode h.ok h.pc hf (decode_encodeAddImm64 rd rd 1#12 sh)
    ⟨trivial, trivial⟩ (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
  rw [stepi_encodeAddImm64Shift s _ _ _ _ _ hd h.ok h.pc hf] at hs
  refine ⟨_, hs.symm, h.advance ?_ ?_ ?_ _, r_of_w_same, ?_, ?_⟩
  all_goals simp [r_of_w_different, r_of_w_same, h.ok, w_program, ArmState.mem_w_eq_mem]
  intro j hj; rw [r_of_w_different (by simp [hj]),r_of_w_different (by simp)]

private theorem Cursor.alloc (h : Cursor cb offs base b i s)
    (hsp : CheckSPAlignment s)
    (he : CodeBufExtends (b.emitArm64Word
      (encodeStp64Pre (gprOf 6) (gprOf 7) 31#5 (BitVec.ofInt 7 (-8)))) cb) :
    ∃ t, arm64HostMachine.step s t ∧
      Cursor cb offs base (b.emitArm64Word
        (encodeStp64Pre (gprOf 6) (gprOf 7) 31#5 (BitVec.ofInt 7 (-8)))) (i+1) t ∧
      r (.GPR 31#5) t = r (.GPR 31#5) s + BitVec.ofInt 64 (-64) ∧
      (∀ rn, rn ≠ 31#5 → r (.GPR rn) t = r (.GPR rn) s) ∧
      t.mem = Memory.write_bytes 16 (r (.GPR 31#5) t)
        ((r (.GPR (gprOf 7)) s ++ r (.GPR (gprOf 6)) s).cast (by decide)) s.mem := by
  have hs := stepi_ext_encodeStp64Pre_sp s _ _ _ _ (by decide) (by decide) hsp h.ok h.pc
    (fetch_plain h.wf h.size he h.loaded)
  dsimp only at hs
  refine ⟨_,hs.symm,h.advance r_of_w_same ?_ ?_ _,?_,?_,?_⟩
  · simp [r_of_w_different,r_of_write_mem_bytes,h.ok]
  · simp only [w_program,write_mem_bytes_program]
  · rw [r_of_w_different (by decide),r_of_w_same]; rfl
  · intro rn hn; rw [r_of_w_different (by simp), r_of_w_different (by simp [hn]),r_of_write_mem_bytes]
  · rw [r_of_w_different (by decide),r_of_w_same,ArmState.mem_w_eq_mem,ArmState.mem_w_eq_mem,
      Memory.write_mem_bytes_eq_mem_write_bytes]

set_option maxHeartbeats 400000 in
/-- The v3 default ABI with a 4 KiB automatic frame increment. This holds
for arbitrary caller values, depth, code placement and subsequent fixups. -/
theorem emitCallPushToBuf_v3 {j : Nat} {tgt : UInt32}
    (hw : CodeBufFixupsWf b)
    (site : BranchSite (b.emitArm64Word (Arm64Emit.encodeCmpImm64 xCallDepth 63#12))
      cb offs tgt (i+1) j 18)
    (ext : CodeBufExtends (emitCallPushToBuf b .v3 (.forVersion .v3) tgt) cb)
    (hp : AtWord base (applyArm64Fixups cb offs) i s) (herr : r .ERR s = .None)
    (ha : CheckSPAlignment s) (room : (r (.GPR xCallDepth) s).toNat < 63) :
    let sp := r (.GPR 31#5) s + BitVec.ofInt 64 (-64)
    ∃ t, StepN arm64HostMachine 9 s t ∧ r .ERR t = .None ∧
      AtWord base (applyArm64Fixups cb offs) (i+9) t ∧
      r (.GPR 31#5) t = sp ∧ t.mem = callFrame s sp ∧
      r (.GPR xCallDepth) t = r (.GPR xCallDepth) s + 1#64 ∧
      r (.GPR (gprOf 10)) t = r (.GPR (gprOf 10)) s + 4096#64 ∧
      r (.GPR xFrameTop) t = r (.GPR xFrameTop) s + 4096#64 := by
  intro sp
  obtain ⟨hf,hp2⟩ := (emitCallPushToBuf_guard (fun _ => 0) base .v3 (.forVersion .v3)
    (by decide) hw site ext).sound s herr hp
  let s2 := runSteps stepi_arm64_ext 2 s
  have hpc : r .PC s2 = wordAddr base (i+2) := by
    have hn : ¬ (AgaveConfig.forVersion .v3).maxCallDepth - 1 ≤ (r (.GPR xCallDepth) s).toNat :=
      Nat.not_le.mpr room
    simpa only [hn, decide_false, Bool.false_eq_true, ↓reduceIte] using hp2.2
  let b1 := b.emitArm64Word (Arm64Emit.encodeCmpImm64 xCallDepth 63#12)
  have c2 : Cursor cb offs base (emitBcondToTarget b1 Cond.cs tgt true) (i+2) s2 :=
    ⟨(hw.emitArm64Word _).emitFixupWord _ _ _ site.fits,
      by simp only [emitBcondToTarget, ↓reduceIte, emitFixupWord_size, b1, site.pos]; omega,
      hpc, hf.err, hp2.1⟩
  have g2 : ∀ j, j ≠ 31#5 → r (.GPR j) s2 = r (.GPR j) s :=
    fun reg hj => hf.gpr reg (regBit_disj_of_ne (a := 31#5) (b := reg) (Ne.symm hj))
  simp only [emitCallPushToBuf, AgaveConfig.forVersion, callStackBumpBytes,
    Version.manualStackFrameBump, Nat.reduceSub, Nat.reduceDiv, Nat.reduceMod,
    Nat.reduceLT, Nat.reduceBEq, ↓reduceIte, Bool.false_eq_true, decide_true,
    Bool.true_and] at ext
  have e8 := before_word ext
  have e7 := before_word e8
  have e6 := before_word e7
  have e5 := before_word e6
  have e4 := before_word e5
  have e3 := before_word e4
  obtain ⟨s3,h3,c3,sp3,g3,m3⟩ := c2.alloc (CheckSPAlignment_of_r_sp_eq hf.sp ha) e3
  have p3 : r (.GPR 31#5) s3 = sp := by rw [sp3]; exact congrArg (· + _) hf.sp
  have align : Aligned (r (.GPR 31#5) s) 4 := by
    simpa only [CheckSPAlignment, read_gpr, setWidth_eq] using ha
  have ha3 := aligned4_add_mul16 (r (.GPR 31#5) s) (-4) align
  rw [show (16 : Int) * (-4) = -64 by decide] at ha3
  have a3 := CheckSPAlignment_of_r_sp_aligned p3 ha3
  obtain ⟨s4,h4,c4,g4,m4⟩ := c3.storeSP (by decide) a3 e4
  have a4 := CheckSPAlignment_of_r_sp_eq (g4 31#5) a3
  obtain ⟨s5,h5,c5,g5,m5⟩ := c4.storeSP (by decide) a4 e5
  obtain ⟨s6,h6,c6,g6,m6⟩ := c5.storeSP (by decide) (CheckSPAlignment_of_r_sp_eq (g5 31#5) a4) e6
  obtain ⟨s7,h7,c7,d7,g7,m7⟩ := c6.bump (by decide) e7
  obtain ⟨s8,h8,c8,d8,g8,m8⟩ := c7.bump (by decide) e8
  obtain ⟨s9,h9,c9,d9,g9,m9⟩ := c8.bump (by decide) ext
  have tailRun : StepN arm64HostMachine 7 s2 s9 :=
    .succ h3 (.succ h4 (.succ h5 (.succ h6 (.succ h7 (.succ h8 (.succ h9 (.zero _)))))))
  have total := (stepN_arm64HostMachine_of_runSteps 2 s).trans tailRun
  refine ⟨s9, total, c9.ok, ⟨c9.loaded,c9.pc⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rw [g9 _ (by decide),g8 _ (by decide),g7 _ (by decide),g6,g5,g4,p3]
  · rw [m9,m8,m7,m6,m5,m4,m3,hf.mem_eq_of_pure]
    simp only [g5,g4,p3]
    unfold callFrame
    simp (disch := decide) only [g3,g2]
    rfl
  · rw [g9 _ (by decide),g8 _ (by decide),d7,g6,g5,g4,g3 _ (by decide),g2 _ (by decide)]; rfl
  · rw [g9 _ (by decide),d8,g7 _ (by decide),g6,g5,g4,g3 _ (by decide),g2 _ (by decide)]; rfl
  · rw [d9,g8 _ (by decide),g7 _ (by decide),g6,g5,g4,g3 _ (by decide),g2 _ (by decide)]; rfl

end Push

/-! ## Loading a byte image in LNSym -/

def imageWords (buf : ByteArray) :=
  List.ofFn (fun i : Fin (buf.size / 4) => (readU32LE buf (4 * i.val)).toBitVec)

/-- The witness uses separate code, context and host stack addresses.
Start with a nonzero status so that a missing success write is detectable. -/
def entry (buf : ByteArray) : ArmState :=
  let s := set_program ArmState.default (wordsToProgram 0x10000#64 (imageWords buf))
  let s := w .PC 0x10000#64 (w (.GPR 31#5) 0x40000#64 (w (.GPR 30#5) 0x80000#64 s))
  let s := w (.GPR xCtx) 0x20000#64 s
  let s := write_mem_bytes 8 0x20008#64 0x400000000#64 s
  let s := write_mem_bytes 8 0x20050#64 0x200001000#64 s
  let s := write_mem_bytes 8 0x20058#64 100#64 s
  write_mem_bytes 4 0x20060#64 255#32 s

theorem entry_loaded (buf : ByteArray) (hs : buf.size < 2^64) :
    CodeBuf.LoadedArm64 (entry buf) 0x10000#64 buf := by
  have hl := programLoadedAt_set_program ArmState.default 0x10000#64 (imageWords buf)
    (by simp only [imageWords, List.length_ofFn]; omega)
  intro i hi
  have h := hl i (by simp only [imageWords, List.length_ofFn]; omega)
  simp only [imageWords, List.getElem_ofFn] at h
  unfold fetch_inst at *
  simp only [entry, write_mem_bytes_program, w_program]
  exact h

/-! ## Concrete call frames

Exercise the actual BL return address, the callee's 48-byte pop and the
caller's remaining 16-byte pop. Distinct sentinels detect register swaps. -/

def callImage : ByteArray :=
  let b := emitCallPushToBuf {} .v3 (.forVersion .v3) 0
  let callee := (b.bytes.size + 12).toUInt32
  let b := emitBlToTarget b 1
  let b := b.emitArm64Word (encodeLdp64Post 30#5 31#5 31#5 2#7)
  let b := b.emitArm64Word (encodeRet 30#5)
  let b := emitMovImm64ToBuf b (gprOf 6) 999
  let b := emitCalleeRetHelperToBuf b
  let depthFault := b.bytes.size.toUInt32
  let b := emitEpEntry 2 b .callDepthExceeded
  applyArm64Fixups (emitCommonEpilogueToBuf b) #[depthFault, callee, b.bytes.size.toUInt32]

def caller (depth : BitVec 64) : ArmState :=
  let s := w (.GPR xCallDepth) depth (entry callImage)
  let s := w (.GPR (gprOf 6)) 16#64 (w (.GPR (gprOf 7)) 17#64 s)
  let s := w (.GPR (gprOf 8)) 18#64 (w (.GPR (gprOf 9)) 19#64 s)
  w (.GPR (gprOf 10)) 0x200001000#64 (w (.GPR xFrameTop) 0x60000#64 s)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem call_push_pop :
    let p := runSteps stepi_arm64_ext 9 (caller 0#64)
    let t := runSteps stepi_arm64_ext 8 p
    StepN arm64HostMachine 9 (caller 0#64) p ∧ StepN arm64HostMachine 8 p t ∧
    r .ERR t = .None ∧ r .PC p = 0x10024#64 ∧
    r (.GPR xCallDepth) p = 1#64 ∧ r (.GPR 31#5) p = 0x3ffc0#64 ∧
    r (.GPR (gprOf 10)) p = 0x200002000#64 ∧ r (.GPR xFrameTop) p = 0x61000#64 ∧
    read_mem_bytes 8 0x3ffc0#64 p = 16#64 ∧ read_mem_bytes 8 0x3ffc8#64 p = 17#64 ∧
    read_mem_bytes 8 0x3ffd0#64 p = 18#64 ∧ read_mem_bytes 8 0x3ffd8#64 p = 19#64 ∧
    read_mem_bytes 8 0x3ffe0#64 p = 0x200001000#64 ∧ read_mem_bytes 8 0x3ffe8#64 p = 0x60000#64 ∧
    read_mem_bytes 8 0x3fff0#64 p = 0x80000#64 ∧
    r .PC t = 0x1002c#64 ∧ r (.GPR 30#5) t = 0x80000#64 ∧
    r (.GPR 31#5) t = 0x40000#64 ∧ r (.GPR xCallDepth) t = 0#64 ∧
    r (.GPR (gprOf 6)) t = 16#64 ∧ r (.GPR (gprOf 7)) t = 17#64 ∧
    r (.GPR (gprOf 8)) t = 18#64 ∧ r (.GPR (gprOf 9)) t = 19#64 ∧
    r (.GPR (gprOf 10)) t = 0x200001000#64 ∧ r (.GPR xFrameTop) t = 0x60000#64 := by
  refine ⟨stepN_arm64HostMachine_of_runSteps _ _,stepN_arm64HostMachine_of_runSteps _ _,?_⟩
  decide +kernel

/-- An actual depth fault targets the resolved stub. Nothing was pushed. -/
theorem call_depth_limit :
    let t := runSteps stepi_arm64_ext 2 (caller 63#64)
    StepN arm64HostMachine 2 (caller 63#64) t ∧
    r .ERR t = .None ∧ r .PC t = 0x10048#64 ∧ r (.GPR xCallDepth) t = 63#64 ∧
    r (.GPR 31#5) t = 0x40000#64 ∧ r (.GPR (gprOf 10)) t = 0x200001000#64 := by
  refine ⟨stepN_arm64HostMachine_of_runSteps _ _,?_⟩
  decide +kernel

/-- Entry and halt conditions on the native context for integer-only programs.
The argument register x0 points at the context. Offset 96 is a 32-bit status,
whereas offset 192 holds the guest PC as a 64-bit slot number. -/
def contextRegs (ctx : BitVec 64) (s : ArmState) (vm : VmState) : Prop :=
  (∀ i : Fin 11, read_mem_bytes 8 (ctx + BitVec.ofNat 64 (8*i.val)) s =
    (vm.getReg i.val.toUInt8).toBitVec) ∧
  read_mem_bytes 8 (ctx + 88#64) s = vm.cu.toBitVec

def haltRel (ctx sp ret : BitVec 64) (code : ExitCode) (vm : VmState) (s : ArmState) : Prop :=
  r .ERR s = .None ∧ r .PC s = ret ∧ r (.GPR 31#5) s = sp ∧ contextRegs ctx s vm ∧
  read_mem_bytes 4 (ctx + 96#64) s = code.toUInt32.toBitVec ∧
  read_mem_bytes 8 (ctx + 192#64) s = BitVec.ofNat 64 vm.pc

/-! ## Closing a terminating fast block

The following constructor is deliberately local to one program and set of
entries. Every admitted entry must reach a funded block and exhibit its
native trace. This rules out the cold path by arithmetic and discharges
all the impossible exits by determinism of stepPackedIr. -/

def Boundary (s : ArmState) (st : PackedIrState) (refund : Nat) : Prop :=
  r .ERR s = .None ∧ r (.GPR xCu) s = st.vm.cu.toBitVec - BitVec.ofNat 64 refund ∧
  ∀ i : Fin 11, r (.GPR (sbpfGpr i.val)) s = (st.vm.getReg i.val.toUInt8).toBitVec

inductive Arm64BlockTrace (ir : PackedIrProg) (plan : MachPlan) (sys : SyscallHandler)
    (halt : ExitCode → VmState → ArmState → Prop) :
    Nat → PackedIrState → ArmState → Prop where
  | next {n n' st st' s t k} :
      Boundary s st n →
      machPlanEndsUnit ir plan st.vm.pc = false →
      stepPackedIr ir sys st = .cont st' →
      StepN arm64HostMachine k s t →
      Arm64BlockTrace ir plan sys halt n' st' t →
      Arm64BlockTrace ir plan sys halt n st s
  | done {n st s t k code vm} :
      Boundary s st n →
      stepPackedIr ir sys st = .halt code vm →
      StepN arm64HostMachine (k+1) s t → halt code vm t →
      Arm64BlockTrace ir plan sys halt n st s

structure Arm64BlockSim (ir : PackedIrProg) (plan : MachPlan) (sys : SyscallHandler) where
  codeBase : BitVec 64
  start : PackedIrState → ArmState → Prop
  stop : ExitCode → VmState → ArmState → Prop
  initial : ∃ st s, start st s ∧ PackedIrStateValid st
  loaded : ∀ st s, start st s →
    CodeBuf.LoadedArm64 s codeBase (compileArm64 ir plan).code
  enter : ∀ st s, start st s → PackedIrStateValid st →
    st.coldMidBlock = false ∧
    ∃ blk, findMachBlock plan st.vm.pc = some blk ∧
      (blk.blockMaxCu.toNat : Int) ≤ st.vm.cu.toInt ∧
      ∃ k t, StepN arm64HostMachine k s t ∧
        Arm64BlockTrace ir plan sys stop blk.blockMaxCu.toNat st t

private theorem Arm64BlockSim.funded {ir plan sys} (sim : Arm64BlockSim ir plan sys)
    {st s} (h : sim.start st s) (hv : PackedIrStateValid st) : machPlanFastEntry plan st := by
  obtain ⟨hf,b,hb,hcu,_⟩ := sim.enter st s h hv
  exact ⟨hf,b,hb,hcu⟩

def Arm64BlockSim.toMachPlan {ir plan sys} (sim : Arm64BlockSim ir plan sys) :
    MachPlanTargetSimSpec arm64HostMachine ir plan sys where
  entryRel := sim.start
  haltRel := sim.stop
  fastStateRel := fun _ => Arm64BlockTrace ir plan sys sim.stop
  coldStateRel := fun st _ s => sim.start st s ∧ ¬ machPlanFastEntry plan st
  fast_header := by
    intro st s b h hv _ hb _
    obtain ⟨_,b',hb',_,h'⟩ := sim.enter st s h hv
    rw [hb] at hb'
    cases hb'
    exact h'
  fast_step := by
    intro st0 st st' s b n ht _ _ _ h
    cases ht with
    | next _ _ hs hn tail =>
      rw [h] at hs
      cases hs
      exact ⟨_,_,hn,Or.inl ⟨_,tail⟩⟩
    | done _ hs _ _ => rw [h] at hs; cases hs
  fast_exit_cont := by
    intro st0 st st' s b n ht _ _ hend h
    cases ht with
    | next _ he _ _ _ => rw [he] at hend; contradiction
    | done _ hs _ _ => rw [h] at hs; cases hs
  fast_exit_span := by
    intro st0 st st' s b n d short ht _ _ h
    cases ht with
    | next _ _ hs _ _ | done _ hs _ _ => rw [h] at hs; cases hs
  fast_exit_halt := by
    intro st0 st s b n code vm ht _ _ h
    cases ht with
    | next _ _ hs _ _ => rw [h] at hs; cases hs
    | done _ hs hn he =>
      rw [h] at hs
      cases hs
      exact ⟨_,_,Nat.succ_pos _,hn,he⟩
  fast_exit_haltSpan := by
    intro st0 st s b n d code vm short ht _ _ h
    cases ht with
    | next _ _ hs _ _ | done _ hs _ _ => rw [h] at hs; cases hs
  cold_enter := by
    intro st s h hv hslow
    exact False.elim (hslow (sim.funded h hv))
  cold_step := by
    intro st0 st st' s hc hv _ _ _
    exact False.elim (hc.2 (sim.funded hc.1 hv))
  cold_exit_cont := by
    intro st0 st st' s hc hv _ _ _
    exact False.elim (hc.2 (sim.funded hc.1 hv))
  cold_exit_span := by
    intro st0 st st' s d short hc hv _ _
    exact False.elim (hc.2 (sim.funded hc.1 hv))
  cold_exit_halt := by
    intro st0 st s code vm hc hv _ _
    exact False.elim (hc.2 (sim.funded hc.1 hv))
  cold_exit_haltSpan := by
    intro st0 st s d code vm short hc hv _ _
    exact False.elim (hc.2 (sim.funded hc.1 hv))

def Arm64BlockSim.toPacked {ir plan sys} (sim : Arm64BlockSim ir plan sys) :
    PackedSegmentSimSpec arm64HostMachine packedSemantics ir sys :=
  sim.toMachPlan.toPackedSegmentSimSpec

/-! ## Closed C-ABI execution and block simulation -/

namespace MovExit

/-- The verified bytecode is the same two-slot program used by EndToEnd. -/
def program : VerifiedProgram :=
  (verifyProgramWithConfig .v3 nonVacSbpfV3Text 0 (.forVersion .v3)).toOption.get (by decide +kernel)

def ir := cabiOptPass.run (liftVerifiedProgramWithRaw program nonVacSbpfV3Text)
def plan := buildMachPlan ir (FastFrontend.buildBlockBoundsCfg ir)
def bytes := (compileArm64 ir plan).code
def start : PackedIrState := {vm := nonVacSbpfVm0}
def moved : PackedIrState := {vm := {nonVacSbpfVm0.setReg 0 42 with pc := 1, cu := 99}}
def result : VmState := { moved.vm with cu := 98 }

set_option maxRecDepth 8192

theorem accepted : verifyProgramWithConfig .v3 nonVacSbpfV3Text 0 (.forVersion .v3) = .ok program := by
  rfl'

private theorem compile_of_accepted (v : Version) (cfg : AgaveConfig)
    (text : ByteArray) (prog : VerifiedProgram)
    (h : verifyProgramWithConfig v text 0 cfg = .ok prog) :
    let p := cabiOptPass.run (liftVerifiedProgramWithRaw prog text)
    verifyAndCompilePacked v cfg text 0 1 =
      .ok (compileArm64 p (buildMachPlan p (FastFrontend.buildBlockBoundsCfg p))).code := by
  unfold verifyAndCompilePacked verifyAndCompilePackedWithPreset FastFrontend.verifyAndLiftPacked
  rw [h]
  rfl

theorem compiled : verifyAndCompilePacked .v3 (.forVersion .v3) nonVacSbpfV3Text 0 1 = .ok bytes :=
  compile_of_accepted _ _ _ _ accepted

theorem guest : Trjitt.Sbpf.runFuel program defaultSyscallHandler 8 nonVacSbpfVm0 = .halt .ok result := by
  rfl'

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1000000 in
theorem packed_steps :
    stepPackedIr ir defaultSyscallHandler start = .cont moved ∧
    stepPackedIr ir defaultSyscallHandler moved = .halt .ok result := by
  have h : ir.getSlot 0 = .alu64Imm .mov 0 42 ∧ ir.getSlot 1 = .exit ∧ ir.numSlots = 2 := by
    decide +kernel
  constructor
  · rw [stepPackedIr, ite_eq_right (by decide), h.2.2, ite_eq_right (by decide), ite_eq_right (by decide),
      show start.vm.pc = 0 from rfl, h.1]
    rfl
  · rw [stepPackedIr, ite_eq_right (by decide), h.2.2, ite_eq_right (by decide), ite_eq_right (by decide),
      show moved.vm.pc = 1 from rfl, h.2.1]
    rfl

theorem entry_context (buf : ByteArray) : contextRegs 0x20000#64 (entry buf) nonVacSbpfVm0 := by
  unfold contextRegs
  have hm : (entry buf).mem = (entry ByteArray.empty).mem := by
    simp only [entry, Memory.write_mem_bytes_eq_mem_write_bytes, ArmState.mem_w_eq_mem, set_program]
  simp only [read_mem_bytes_eq_of_mem_eq hm]
  decide +kernel

/-- Boundaries are just before MOV, before EXIT and after RET.
The guest CU is 100 and 99 at the first two points. The native register
already holds 98 at both because the header charged both slots. -/
def afterHeader := runSteps stepi_arm64_ext 68 (entry bytes)
def afterMov := stepi_arm64_ext afterHeader
def returned := runSteps stepi_arm64_ext 17 afterMov
def stopped := haltRel 0x20000#64 0x40000#64 0x80000#64

def Execution : Prop :=
  bytes.size < 65536 ∧
  r .PC (runSteps stepi_arm64_ext 66 (entry bytes)) = 0x10108#64 ∧
  r .PC afterHeader = 0x10110#64 ∧ Boundary afterHeader start 2 ∧
  r .PC afterMov = 0x10114#64 ∧ Boundary afterMov moved 1 ∧
  stopped .ok result returned

theorem layout :
    (findMachBlock plan 0).map MachBlock.blockMaxCu = some 2 ∧
    machPlanEndsUnit ir plan 0 = false := by
  decide +kernel

private def simulation (cert : Execution) : Arm64BlockSim ir plan defaultSyscallHandler where
  codeBase := 0x10000#64
  start := fun st ms => st = start ∧ ms = entry bytes
  stop := stopped
  initial := ⟨start,entry bytes,⟨rfl,rfl⟩,packedIrStateValid_init _⟩
  loaded := by
    rintro _ _ ⟨rfl,rfl⟩
    exact entry_loaded bytes (Nat.lt_trans cert.1 (by decide))
  enter := by
    rintro _ _ ⟨rfl,rfl⟩ _
    have hl := layout.1
    cases he : findMachBlock plan 0 with
    | none => rw [he] at hl; cases hl
    | some blk =>
      rw [he] at hl
      have hb : blk.blockMaxCu = 2 := Option.some.inj hl
      refine ⟨rfl,blk,he,?_,68,afterHeader,stepN_arm64HostMachine_of_runSteps _ _,?_⟩
      · rw [hb]; decide
      · rw [hb]
        exact .next cert.2.2.2.1 layout.2 packed_steps.1
          (stepN_arm64HostMachine_of_runSteps 1 afterHeader)
          (.done cert.2.2.2.2.2.1 packed_steps.2
            (stepN_arm64HostMachine_of_runSteps 17 afterMov) cert.2.2.2.2.2.2)

theorem packed_run : packedSemantics.runFuel ir defaultSyscallHandler 8 nonVacSbpfVm0 =
    .halt .ok result := by
  change packedSemantics.runState ir defaultSyscallHandler 8 start = _
  rw [PackedSemantics.runState, show packedSemantics.step ir defaultSyscallHandler start =
        .cont moved from packed_steps.1]
  change packedSemantics.runState ir defaultSyscallHandler 7 moved = _
  rw [PackedSemantics.runState, show packedSemantics.step ir defaultSyscallHandler moved =
        .halt .ok result from packed_steps.2]

theorem execution_of_sim (sim : Arm64BlockSim ir plan defaultSyscallHandler)
    (h : sim.start start (entry bytes)) :
    ∃ k t, 1 ≤ k ∧ StepN arm64HostMachine k (entry bytes) t ∧ sim.stop .ok result t :=
  sim.toMachPlan.whole_run_exact 8 nonVacSbpfVm0 (entry bytes) h packed_run (Or.inl (by decide))

set_option maxHeartbeats 4000000 in
theorem execution : Execution := by
  unfold Execution stopped haltRel contextRegs Boundary
  decide +kernel

def blockSim : Arm64BlockSim ir plan defaultSyscallHandler := simulation execution

/-- No target class or external entry premise. The loaded code is the
actual C ABI result. Check all context registers and both meter values,
and require a clean return to the saved address with the original SP. -/
theorem compileArm64_e2e :
    verifyProgramWithConfig .v3 nonVacSbpfV3Text 0 (.forVersion .v3) = .ok program ∧
    verifyAndCompilePacked .v3 (.forVersion .v3) nonVacSbpfV3Text 0 1 =
      .ok (compileArm64 ir plan).code ∧
    Trjitt.Sbpf.runFuel program defaultSyscallHandler 8 nonVacSbpfVm0 = .halt .ok result ∧
    result.getReg 0 = 42 ∧ result.cu = 98 ∧ result.pc = 1 ∧
    CodeBuf.LoadedArm64 (entry bytes) 0x10000#64 bytes ∧
    contextRegs 0x20000#64 (entry bytes) nonVacSbpfVm0 ∧
    StepN arm64HostMachine 86 (entry bytes) returned ∧
    haltRel 0x20000#64 0x40000#64 0x80000#64 .ok result returned :=
  ⟨accepted,compiled,guest,by decide,by decide,rfl,blockSim.loaded start _ ⟨rfl,rfl⟩,
    entry_context _,(stepN_arm64HostMachine_of_runSteps 68 (entry bytes)).trans
      ((stepN_arm64HostMachine_of_runSteps 1 afterHeader).trans
        (stepN_arm64HostMachine_of_runSteps 17 afterMov)), execution.2.2.2.2.2.2⟩

/-- Independently consume the concrete block proof through the generic
stuttering simulation interface used by the end-to-end theorems. -/
theorem packedSegment_execution :
    blockSim.toPacked.entryRel start (entry bytes) ∧
    ∃ k t, 1 ≤ k ∧ StepN arm64HostMachine k (entry bytes) t ∧
      blockSim.toPacked.haltRel .ok result t ∧ stopped .ok result t := by
  have he : blockSim.start start (entry bytes) := ⟨rfl,rfl⟩
  obtain ⟨k,t,hk,hn,ht⟩ := execution_of_sim blockSim he
  exact ⟨he,k,t,hk,hn,ht,ht⟩

end MovExit

#trjitt_verify_axioms loadedArm64_write_mem_bytes
#trjitt_verify_axioms loadedArm64_write_disjoint
#trjitt_verify_axioms arm64_guestMem_writeRegion
#trjitt_verify_axioms frameAddress
#trjitt_verify_axioms frameScaledLoad
#trjitt_verify_axioms frameScaledStore
#trjitt_verify_axioms fastFrameLoad
#trjitt_verify_axioms fastWinLoad
#trjitt_verify_axioms fastFrameStore
#trjitt_verify_axioms fastWinStore
#trjitt_verify_axioms stepTestBit0
#trjitt_verify_axioms bitBranch_spec
#trjitt_verify_axioms fusedAndOne
#trjitt_verify_axioms zeroBranch_spec
#trjitt_verify_axioms jccZero
#trjitt_verify_axioms lowBitTest
#trjitt_verify_axioms emitBToTarget_spec
#trjitt_verify_axioms emitBcondToTarget_spec
#trjitt_verify_axioms flags_branch
#trjitt_verify_axioms emitBlockHeaderToBuf_spec
#trjitt_verify_axioms jcc64Reg_spec
#trjitt_verify_axioms jcc32Reg_spec
#trjitt_verify_axioms fusedCmpBranch_add64
#trjitt_verify_axioms emittedAt_final
#trjitt_verify_axioms emitBlockHeaderToBuf_large
#trjitt_verify_axioms jcc32Imm_eq
#trjitt_verify_axioms fusedCmpBranch_add32_eq
#trjitt_verify_axioms plain_guard
#trjitt_verify_axioms sliceGuard_indexed
#trjitt_verify_axioms emitCallPushToBuf_guard
#trjitt_verify_axioms exit_dispatch
#trjitt_verify_axioms emitEpEntry_spec
#trjitt_verify_axioms emitCommonEpilogueToBuf_spec
#trjitt_verify_axioms emitCallPushToBuf_v3
#trjitt_verify_axioms entry_loaded
#trjitt_verify_axioms call_push_pop
#trjitt_verify_axioms call_depth_limit
#trjitt_verify_axioms Arm64BlockSim.toMachPlan
#trjitt_verify_axioms Arm64BlockSim.toPacked
#trjitt_verify_axioms MovExit.accepted
#trjitt_verify_axioms MovExit.compiled
#trjitt_verify_axioms MovExit.guest
#trjitt_verify_axioms MovExit.packed_steps
#trjitt_verify_axioms MovExit.entry_context
#trjitt_verify_axioms MovExit.layout
#trjitt_verify_axioms MovExit.packed_run
#trjitt_verify_axioms MovExit.execution_of_sim
#trjitt_verify_axioms MovExit.execution
#trjitt_verify_axioms MovExit.compileArm64_e2e
#trjitt_verify_axioms MovExit.packedSegment_execution

end Trjitt.Backend.Arm64MemCallProofs
