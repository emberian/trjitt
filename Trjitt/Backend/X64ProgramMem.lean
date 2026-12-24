import Trjitt.Backend.X64SyscallHost
import Trjitt.Backend.X64CallHalt

/-!
# The guest's final memory in the C caller's hands (x86-64)

`HostReads a m t`: in host state `t` the context points to every flat region and to the table of mapped accounts, and the
bytes behind those pointers are the bytes of the guest memory `m`. An account that a store made private is read through its
new pointer, the one the table holds now.

`hostReads_of_mapped`: a state that mirrors `m` still does when the way back to the C caller wrote only the host stack and
the results in the context (`EndKept`).
-/

namespace Trjitt.Backend.X64ProgramMem

open ZellicX86
open Trjitt.Sbpf Trjitt.Ir Trjitt.Tactics.ZellicX86Sim Trjitt.Tactics.FrameSpec
open Trjitt.Emit.MemAndCallSim
open Trjitt.Backend.X64Adequacy Trjitt.Backend.X64HostOracle Trjitt.Backend.X64OpSimCall

/-- **The host holds the guest memory `m`** where the context of `a` says. -/
structure HostReads (a : X64Abi) (m : GuestMem) (t : State) : Prop where
  size    : ∀ rid, (oracleEnv a).field64 t.proc.mm.mem (flatLenOff rid) = BitVec.ofNat 64 (getRegion m rid).data.size
  bytes   : ∀ rid i, i < (getRegion m rid).data.size →
              t.proc.mm.mem.readByte (Addr.add ((oracleEnv a).field64 t.proc.mm.mem (flatPtrOff rid)) i) = ((getRegion m rid).data.get! i).toBitVec
  count   : (oracleEnv a).field64 t.proc.mm.mem 0x110 = BitVec.ofNat 64 m.extRegions.size
  /-- No length wraps, so what is read has one meaning. -/
  fit     : (∀ rid, (getRegion m rid).data.size < 2 ^ 64) ∧ m.extRegions.size < 2 ^ 64 ∧ ∀ i, i < m.extRegions.size → (m.extRegions[i]!).data.size < 2 ^ 64
  /-- Account `i`, by entry `i` of the table: guest address, length, host pointer. -/
  account : ∀ i, i < m.extRegions.size → ∃ e : ExtEntry, e.At t.proc.mm.mem (Addr.add ((oracleEnv a).field64 t.proc.mm.mem 0x108) (32 * i)) ∧
              e.vmAddr = (m.extRegions[i]!).vaddr.toBitVec ∧ e.len = BitVec.ofNat 64 (m.extRegions[i]!).data.size ∧
              ∀ k, k < (m.extRegions[i]!).data.size → t.proc.mm.mem.readByte (e.hostPtr.add k) = ((m.extRegions[i]!).data.get! k).toBitVec

/-- **At an `exit` of the outermost activation the host still holds the guest's memory.** -/
theorem hostReads_of_mapped {ver : Version} {feat : Features} {a : X64Abi} {L : HostLayout} {m : GuestMem} {s t : State} (hwf : AbiWf a)
    (h : GuestMapped ver feat (oracleEnv a) L m s) (hf : L.Fixed m) (kept : EndKept a s t) : HostReads a m t := by
  have hctx := hwf.ctx_lt
  have hcs := hwf.ctx_stack_nat
  have field : ∀ off, 104 ≤ off → off + 8 ≤ 192 ∨ 200 ≤ off → off + 8 ≤ 280 →
      (oracleEnv a).field64 t.proc.mm.mem off = (oracleEnv a).field64 s.proc.mm.mem off := by
    intro off h1 h2 h3
    refine rd64_congr fun k hk => ?_
    rw [addr_add_add]
    have e : (a.ctx.add (off + k)).toNat = a.ctx.toNat + (off + k) := addr_add_toNat _ _ (by omega)
    exact kept (a.ctx.add (off + k)) (by omega) (by omega) (by omega)
  have own : ∀ sp, L.Owns m sp → ∀ i, i < sp.len → t.proc.mm.mem.readByte (sp.base.add i) = s.proc.mm.mem.readByte (sp.base.add i) := by
    intro sp hsp i hi
    have hc := h.owned_canon sp hsp
    obtain ⟨hd, hst, -⟩ := h.owned_sep sp hsp
    unfold HostSpan.canonicalLa48 la48UserLimit at hc
    unfold HostSpan.disjoint HostEnv.ctxSpan at hd
    unfold HostSpan.disjoint at hst
    simp only [oracleEnv, X64Abi.stackSpan] at hd hst
    have e : (sp.base.add i).toNat = sp.base.toNat + i := addr_add_toNat _ _ (by omega)
    exact kept (sp.base.add i) (by omega) (by omega) (by omega)
  have len : ∀ i, i < m.extRegions.size → (L.ext i).len = BitVec.ofNat 64 (m.extRegions[i]!).data.size := fun i hi => by
    rw [← (h.ext_rel i hi).len_eq (hf i hi), BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have flat : ∀ rid, (oracleEnv a).field64 t.proc.mm.mem (flatPtrOff rid) = L.flatPtr rid ∧
      (oracleEnv a).field64 t.proc.mm.mem (flatLenOff rid) = BitVec.ofNat 64 (getRegion m rid).data.size := fun rid =>
    ⟨(field _ (by cases rid <;> decide) (by cases rid <;> decide) (by cases rid <;> decide)).trans (h.flat_ptr rid),
      (field _ (by cases rid <;> decide) (by cases rid <;> decide) (by cases rid <;> decide)).trans (h.flat_len rid)⟩
  have ptr : (oracleEnv a).field64 t.proc.mm.mem 0x108 = L.extPtr := (field 0x108 (by decide) (by decide) (by decide)).trans h.ext_ptr
  have tab : ∀ i, i < m.extRegions.size → ∀ j, j < 32 →
      t.proc.mm.mem.readByte (L.extPtr.add (32 * i + j)) = s.proc.mm.mem.readByte (L.extPtr.add (32 * i + j)) := fun i hi j hj =>
    own ⟨L.extPtr, 32 * m.extRegions.size⟩ .table (32 * i + j) (show 32 * i + j < 32 * m.extRegions.size by omega)
  have fit : (∀ rid, (getRegion m rid).data.size < 2 ^ 64) ∧ m.extRegions.size < 2 ^ 64 ∧ ∀ i, i < m.extRegions.size → (m.extRegions[i]!).data.size < 2 ^ 64 := by
    refine ⟨fun rid => ?_, ?_, fun i hi => by rw [← (h.ext_rel i hi).len_eq (hf i hi)]; exact (L.ext i).len.isLt⟩
    · by_cases hr : rid = .rodata
      · subst hr; exact Nat.lt_of_le_of_lt h.rodata_size (by decide)
      · exact Nat.lt_of_le_of_lt (h.flat_size rid hr) (by decide)
    · have hc := h.owned_canon _ .table
      unfold HostSpan.canonicalLa48 la48UserLimit at hc
      dsimp only at hc
      omega
  refine ⟨fun rid => (flat rid).2, ?_, ?_, fit, ?_⟩
  · intro rid i hi
    rw [(flat rid).1]
    exact (own ⟨L.flatPtr rid, (getRegion m rid).data.size⟩ (.flat rid) i hi).trans (h.flat_sync rid i hi)
  · exact (field 0x110 (by decide) (by decide) (by decide)).trans h.ext_count
  · intro i hi
    have hT := tab i hi
    obtain ⟨h1, h2, h3, h4⟩ := h.ext_at i hi
    refine ⟨L.ext i, ?_, (h.ext_rel i hi).vaddr_eq, len i hi, fun k hk => ?_⟩
    · rw [ptr]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [← h1]; apply rd64_congr; intro k hk
        rw [addr_add_add]; exact hT k (by omega)
      · rw [← h2]; apply rd64_congr; intro k hk
        rw [addr_add_add, addr_add_add]; exact hT (8 + k) (by omega)
      · rw [← h3]; apply rd64_congr; intro k hk
        rw [addr_add_add, addr_add_add]; exact hT (16 + k) (by omega)
      · rw [← h4]; apply rd32_congr; intro k hk
        rw [addr_add_add, addr_add_add]; exact hT (24 + k) (by omega)
    · have hk' : k < (L.ext i).len.toNat := by rw [(h.ext_rel i hi).len_eq (hf i hi)]; exact hk
      exact (own ⟨(L.ext i).hostPtr, (L.ext i).len.toNat⟩ (.ext i hi) k hk').trans ((h.ext_rel i hi).synced k hk')

#trjitt_verify_axioms hostReads_of_mapped

end Trjitt.Backend.X64ProgramMem
