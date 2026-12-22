import Trjitt.Backend.Arm64GuestLoad

/-!
# The load helper's tables from the guest-memory invariant

`Tables` is what the lookup reads. `tables_of_mapped` gets it from `GuestMapped`, and
`tables_after` shows it survives writes to the native stack, which the helper's pushes are.
-/

namespace Trjitt.Backend.Arm64SlowMem

open BitVec
open Trjitt.Sbpf Trjitt.Emit.MemAndCallSim Trjitt.Backend.Arm64IsaLemmas
open Trjitt.Backend.Arm64HostOracle
open Trjitt.Backend.X64HostOracle (HostLayout)

/-- A 16-byte read is two 8-byte reads. -/
theorem read16_split (a : BitVec 64) (s : ArmState) :
    read_mem_bytes 16 a s = (read_mem_bytes 8 (a + 8#64) s ++ read_mem_bytes 8 a s).cast (by decide) := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [BitVec.getLsbD_cast, BitVec.getLsbD_append,
    Memory.State.read_mem_bytes_eq_mem_read_bytes, Memory.State.read_mem_bytes_eq_mem_read_bytes,
    Memory.State.read_mem_bytes_eq_mem_read_bytes, Memory.getLsbD_read_bytes (by decide),
    Memory.getLsbD_read_bytes (by decide), Memory.getLsbD_read_bytes (by decide)]
  by_cases h : j < 8 * 8
  · simp only [hj, h, decide_true, Bool.true_and, ↓reduceIte]
  · have e1 : j - 8 * 8 < 8 * 8 := by omega
    have e2 : (j - 8 * 8) % 8 = j % 8 := by omega
    have e3 : a + 8#64 + BitVec.ofNat 64 ((j - 8 * 8) / 8) = a + BitVec.ofNat 64 (j / 8) := by
      rw [show 8#64 = BitVec.ofNat 64 8 from rfl, BitVec.add_assoc, ← BitVec.ofNat_add]
      congr 2; omega
    simp only [hj, h, e1, e2, e3, decide_true, Bool.true_and, ↓reduceIte]

variable {ver : Version} {env : HostEnv} {L : HostLayout} {m : GuestMem} {s : ArmState}

theorem ctx_pair (s : ArmState) (off : Nat) :
    read_mem_bytes 16 (env.ctx + BitVec.ofNat 64 off) s =
      (env.field64 s (off + 8) ++ env.field64 s off).cast (by decide) := by
  rw [read16_split]
  unfold HostEnv.field64
  rw [show 8#64 = BitVec.ofNat 64 8 from rfl, BitVec.add_assoc, ← BitVec.ofNat_add]

/-- The ext-region entries of `placed`. -/
def extEntries (L : HostLayout) (m : GuestMem) : List Entry :=
  (List.range m.extRegions.size).map fun i => entryOf (m.extRegions[i]!, (L.ext i).hostPtr)

theorem placed_entries (L : HostLayout) (m : GuestMem) :
    (placed L m).map entryOf = entryOf (m.stack, L.flatPtr .stack) :: entryOf (m.input, L.flatPtr .input) ::
      entryOf (m.heap, L.flatPtr .heap) :: entryOf (m.rodata, L.flatPtr .rodata) :: extEntries L m := by
  simp only [placed, extEntries, List.map_cons, List.map_map]
  rfl

theorem tables_of_mapped (hm : GuestMapped ver env L m s) (hL : L.Fixed m)
    (hx : r (.GPR xCtx) s = env.ctx) :
    Tables ver s (entryOf (m.stack, L.flatPtr .stack)) (entryOf (m.input, L.flatPtr .input))
      (entryOf (m.heap, L.flatPtr .heap)) (entryOf (m.rodata, L.flatPtr .rodata)) L.extPtr
      (extEntries L m) := by
  have pair : ∀ off, read_mem_bytes 16 (r (.GPR xCtx) s + BitVec.ofNat 64 off) s =
      (env.field64 s (off + 8) ++ env.field64 s off).cast (by decide) := fun off => by rw [hx]; exact ctx_pair s off
  have hlen : (extEntries L m).length = m.extRegions.size := by simp [extEntries]
  have flat : ∀ rid, read_mem_bytes 16 (r (.GPR xCtx) s + BitVec.ofNat 64 (X64HostOracle.flatPtrOff rid)) s =
      ((entryOf (getRegion m rid, L.flatPtr rid)).len ++ (entryOf (getRegion m rid, L.flatPtr rid)).host).cast
        (by decide) := by
    intro rid
    rw [pair, hm.flat_ptr rid, show X64HostOracle.flatPtrOff rid + 8 = X64HostOracle.flatLenOff rid by
      cases rid <;> rfl, hm.flat_len rid]
    rfl
  refine
    { stack_vm := congrArg UInt64.toBitVec (hm.flat_vaddr .stack (by decide))
      input_vm := congrArg UInt64.toBitVec (hm.flat_vaddr .input (by decide))
      heap_vm := congrArg UInt64.toBitVec (hm.flat_vaddr .heap (by decide))
      rodata_vm := ?_
      stack_at := flat .stack
      input_at := flat .input
      heap_at := flat .heap
      rodata_at := flat .rodata
      table_at := ?_
      table_len := ?_
      entries := fun k hk => ?_ }
  · have h := hm.rodata_vaddr
    split
    · rename_i hv
      simp only [hv, ↓reduceIte] at h
      exact congrArg UInt64.toBitVec h
    · rename_i hv
      simp only [hv, Bool.false_eq_true, ↓reduceIte] at h
      rw [hx]; exact h
  · refine (pair 0x108).trans ?_
    rw [hm.ext_ptr, hm.ext_count, hlen]
  · have h := hm.owned_canon _ .table
    unfold HostSpan.canonicalLa48 la48UserLimit at h
    dsimp only at h
    rw [hlen]; omega
  · have hk' : k < m.extRegions.size := by omega
    obtain ⟨h1, h2, h3, _⟩ := hm.ext_at k hk'
    have hr := hm.ext_rel k hk'
    have hl : (L.ext k).len = BitVec.ofNat 64 (m.extRegions[k]!).data.size := by
      rw [← hr.len_eq (hL k hk'), BitVec.ofNat_toNat, BitVec.setWidth_eq]
    have he : (extEntries L m)[k] = entryOf (m.extRegions[k]!, (L.ext k).hostPtr) := by
      simp [extEntries]
    rw [he]
    refine ⟨?_, h3⟩
    rw [read16_split, h1, h2, hl, hr.vaddr_eq]
    rfl

/-- The tables after any change to memory confined to the 32 bytes below `sp` on the native stack. -/
theorem tables_after (hm : GuestMapped ver env L m s) (hw : EnvWf env) (hL : L.Fixed m)
    (hx : r (.GPR xCtx) s = env.ctx) {sp : BitVec 64}
    (hsp : env.stack.base.toNat + 32 ≤ sp.toNat ∧ sp.toNat ≤ env.stack.base.toNat + env.stack.len) :
    ∀ t : ArmState, (∀ a, ¬ Below sp a → t.mem a = s.mem a) → r (.GPR xCtx) t = r (.GPR xCtx) s →
      Tables ver t (entryOf (m.stack, L.flatPtr .stack)) (entryOf (m.input, L.flatPtr .input))
        (entryOf (m.heap, L.flatPtr .heap)) (entryOf (m.rodata, L.flatPtr .rodata)) L.extPtr
        (extEntries L m) := by
  intro t hmem ht
  refine tables_of_mapped (hm.frame (fun sp' hsp' a h1 h2 => hmem a ?_) (fun i hi => hmem _ ?_)) hL (ht.trans hx)
  · have hd := (hm.owned_sep sp' hsp').2
    unfold HostSpan.disjoint at hd
    unfold Below
    omega
  · have hd := hw.ctx_stack
    unfold HostSpan.disjoint HostEnv.ctxSpan at hd
    dsimp only at hd
    unfold Below
    rw [hw.ctx_add (by omega)]
    omega

#trjitt_verify_axioms read16_split
#trjitt_verify_axioms tables_of_mapped
#trjitt_verify_axioms tables_after

end Trjitt.Backend.Arm64SlowMem
