import Trjitt.Backend.RegionTable
import Trjitt.Backend.X64SyscallHost
import Trjitt.Backend.X64CallHalt

/-!
# The guest's final memory in the C caller's hands (x86-64)

`HostReads a m t`: in host state `t` the context points to every flat region and to the table of mapped accounts, and the
bytes behind those pointers are the bytes of the guest memory `m`. An account that a store made private is read through the
pointers that the table holds now, and one that is shown in pieces through its pieces (`AccountsAt`).

`hostReads_of_mapped`: a state that mirrors `m` still does when the way back to the C caller wrote only the host stack and
the results in the context (`EndKept`).
-/

namespace Trjitt.Backend.X64ProgramMem
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

open ZellicX86
open Trjitt.Sbpf Trjitt.Ir Trjitt.Tactics.ZellicX86Sim Trjitt.Tactics.FrameSpec
open Trjitt.Emit.MemAndCallSim
open Trjitt.Backend.X64Adequacy Trjitt.Backend.X64HostOracle Trjitt.Backend.X64OpSimCall

/-- **The host holds the guest memory `m`** where the context of `a` says. -/
structure HostReads (a : X64Abi) (m : GuestMem) (t : State) (policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop := by table_policy) : Prop where
  size    : ∀ rid, (oracleEnv a).field64 t.proc.mm.mem (flatLenOff rid) = BitVec.ofNat 64 (getRegion m rid).data.size
  bytes   : ∀ rid i, i < (getRegion m rid).data.size →
              t.proc.mm.mem.readByte (Addr.add ((oracleEnv a).field64 t.proc.mm.mem (flatPtrOff rid)) i) = ((getRegion m rid).data.get! i).toBitVec
  /-- No length wraps, so what is read has one meaning. -/
  fit     : ∀ rid, (getRegion m rid).data.size < 2 ^ 64
  /-- The accounts, by the entries of the table: guest address, length, host pointer. -/
  accounts : ∃ L : HostLayout, AccountsAt (fun k e => e.At t.proc.mm.mem (Addr.add ((oracleEnv a).field64 t.proc.mm.mem 0x108) (32 * k)))
              t.proc.mm.mem.readByte ((oracleEnv a).field64 t.proc.mm.mem 0x110) m L

/-- A host state holds one guest memory: the same regions, up to what the context does not say about flat ones, and the same accounts. -/
theorem HostReads.unique {a : X64Abi} {m m' : GuestMem} {t : State} (h : HostReads a m t TableOk) (h' : HostReads a m' t TableOk) :
    (∀ rid, (getRegion m' rid).data = (getRegion m rid).data) ∧ m'.extRegions = m.extRegions := by
  have hs : ∀ rid, (getRegion m' rid).data.size = (getRegion m rid).data.size := fun rid => by
    have e := congrArg BitVec.toNat ((h'.size rid).symm.trans (h.size rid))
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (h'.fit rid), Nat.mod_eq_of_lt (h.fit rid)] at e
    exact e
  refine ⟨fun rid => (bytes_ext (hs rid) fun i hi => (h.bytes rid i hi).symm.trans (h'.bytes rid i (by rw [hs rid]; exact hi))).symm, ?_⟩
  obtain ⟨L, k⟩ := h.accounts
  obtain ⟨L', k'⟩ := h'.accounts
  refine k.unique (fun _ e e' ⟨p1, p2, p3, p4⟩ ⟨q1, q2, q3, q4⟩ => ?_) k' fun rid _ => hs rid
  cases e; cases e'
  cases p1.symm.trans q1; cases p2.symm.trans q2; cases p3.symm.trans q3; cases p4.symm.trans q4
  rfl

/-- **At an `exit` of the outermost activation the host still holds the guest's memory.** -/
theorem hostReads_of_mapped {ver : Version} {feat : Features} {a : X64Abi} {L : HostLayout} {m : GuestMem} {s t : State} (hwf : AbiWf a)
    (h : GuestMapped ver feat (oracleEnv a) L m s) (kept : EndKept a s t) : HostReads a m t := by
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
  have flat : ∀ rid, (oracleEnv a).field64 t.proc.mm.mem (flatPtrOff rid) = L.flatPtr rid ∧
      (oracleEnv a).field64 t.proc.mm.mem (flatLenOff rid) = BitVec.ofNat 64 (getRegion m rid).data.size := fun rid =>
    ⟨(field _ (by cases rid <;> decide) (by cases rid <;> decide) (by cases rid <;> decide)).trans (h.flat_ptr rid),
      (field _ (by cases rid <;> decide) (by cases rid <;> decide) (by cases rid <;> decide)).trans (h.flat_len rid)⟩
  have ptr : (oracleEnv a).field64 t.proc.mm.mem 0x108 = L.extPtr := (field 0x108 (by decide) (by decide) (by decide)).trans h.ext_ptr
  have tab : ∀ i, i < L.count → ∀ j, j < 32 →
      t.proc.mm.mem.readByte (L.extPtr.add (32 * i + j)) = s.proc.mm.mem.readByte (L.extPtr.add (32 * i + j)) := fun i hi j hj =>
    own ⟨L.extPtr, 32 * L.count⟩ .table (32 * i + j) (show 32 * i + j < 32 * L.count by omega)
  have fit : ∀ rid, (getRegion m rid).data.size < 2 ^ 64 := fun rid => by
    by_cases hr : rid = .rodata
    · subst hr; exact Nat.lt_of_le_of_lt h.rodata_size (by decide)
    · exact Nat.lt_of_le_of_lt (h.flat_size rid hr) (by decide)
  have small : L.count < 2 ^ 64 := by
    have hc := h.owned_canon _ .table
    unfold HostSpan.canonicalLa48 la48UserLimit at hc
    dsimp only at hc
    omega
  refine ⟨fun rid => (flat rid).2, ?_, fit, L, (field 0x110 (by decide) (by decide) (by decide)).trans h.ext_count, small, ?_, h.ext_ok,
    ⟨h.flat_vaddr, h.flat_size, h.ext_sorted, h.ext_nowrap, h.ext_flat_disj⟩, fun i hi k hk => ?_⟩
  · intro rid i hi
    rw [(flat rid).1]
    exact (own ⟨L.flatPtr rid, (getRegion m rid).data.size⟩ (.flat rid) i hi).trans (h.flat_sync rid i hi)
  · intro i hi
    have hT := tab i hi
    obtain ⟨h1, h2, h3, h4⟩ := h.ext_at i hi
    rw [ptr]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [← h1]; apply rd64_congr; intro k hk
      rw [addr_add_add]; exact hT k (by omega)
    · rw [← h2]; apply rd64_congr; intro k hk
      rw [addr_add_add, addr_add_add]; exact hT (8 + k) (by omega)
    · rw [← h3]; apply rd64_congr; intro k hk
      rw [addr_add_add, addr_add_add]; exact hT (16 + k) (by omega)
    · rw [← h4]; apply rd32_congr; intro k hk
      rw [addr_add_add, addr_add_add]; exact hT (24 + k) (by omega)
  · exact (own ⟨L.acct i, (m.extRegions[i]!).data.size⟩ (.ext i hi) k hk).trans (h.ext_sync i hi k hk)

#trjitt_verify_axioms HostReads.unique
#trjitt_verify_axioms hostReads_of_mapped

end Trjitt.Backend.X64ProgramMem
