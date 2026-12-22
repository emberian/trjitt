import Trjitt.Ir.TargetIrWf

/-!
# Syscall handlers that write guest memory

`MemorySyscalls` describes the handlers a host can answer for from what compiled code hands it: a handler
reads `r0..r10`, the meter, guest memory and return data, and writes `r0..r10`, the meter, return data and
the writable regions of guest memory. Regions keep their address, length and access right.

`SameGuest` is what the host sees of a guest. The access right of an empty region is not part of it: the
context holds the writable length of a region, which is zero either way.
-/

namespace Trjitt.Ir

open Trjitt.Sbpf

/-! ## 1. Writes to guest memory -/

/-- `r'` is `r` with other contents, and only if `r` is writable. -/
structure RegionWrites (r r' : MemRegion) : Prop where
  vaddr    : r'.vaddr = r.vaddr
  writable : r'.writable = r.writable
  size     : r'.data.size = r.data.size
  kept     : r.writable = false → r'.data = r.data

theorem RegionWrites.refl (r : MemRegion) : RegionWrites r r := ⟨rfl, rfl, rfl, fun _ => rfl⟩

theorem RegionWrites.trans {a b c : MemRegion} (h : RegionWrites a b) (k : RegionWrites b c) : RegionWrites a c :=
  ⟨k.vaddr.trans h.vaddr, k.writable.trans h.writable, k.size.trans h.size,
    fun hw => (k.kept (h.writable.trans hw)).trans (h.kept hw)⟩

/-- `m'` is `m` with other contents in its writable regions. -/
structure MemWrites (m m' : GuestMem) : Prop where
  flat   : ∀ rid, RegionWrites (getRegion m rid) (getRegion m' rid)
  rodata : m'.rodata = m.rodata
  count  : m'.extRegions.size = m.extRegions.size
  ext    : ∀ i, i < m.extRegions.size → RegionWrites (m.extRegions[i]!) (m'.extRegions[i]!)

theorem MemWrites.refl (m : GuestMem) : MemWrites m m := ⟨fun _ => .refl _, rfl, rfl, fun _ _ => .refl _⟩

theorem MemWrites.trans {a b c : GuestMem} (h : MemWrites a b) (k : MemWrites b c) : MemWrites a c :=
  ⟨fun rid => (h.flat rid).trans (k.flat rid), k.rodata.trans h.rodata, k.count.trans h.count,
    fun i hi => (h.ext i hi).trans (k.ext i (by rw [h.count]; exact hi))⟩

/-! ## 2. What a host sees of a guest -/

/-- Same address and contents, and the same access right unless the region is empty. -/
structure SameRegion (r s : MemRegion) : Prop where
  vaddr    : r.vaddr = s.vaddr
  data     : r.data = s.data
  writable : r.data.size ≠ 0 → r.writable = s.writable

theorem SameRegion.refl (r : MemRegion) : SameRegion r r := ⟨rfl, rfl, fun _ => rfl⟩

structure SameMem (m n : GuestMem) : Prop where
  rodata : m.rodata = n.rodata
  stack  : SameRegion m.stack n.stack
  heap   : SameRegion m.heap n.heap
  input  : SameRegion m.input n.input
  ext    : m.extRegions = n.extRegions

theorem SameMem.refl (m : GuestMem) : SameMem m m := ⟨rfl, .refl _, .refl _, .refl _, rfl⟩

theorem SameMem.region {m n : GuestMem} (h : SameMem m n) (rid : MemRegionId) : SameRegion (getRegion m rid) (getRegion n rid) := by
  cases rid
  · exact h.stack
  · exact h.input
  · exact h.heap
  · show SameRegion m.rodata n.rodata
    rw [h.rodata]; exact .refl _

/-- `r0..r10`, the meter and guest memory agree. -/
structure SameGuest (a b : VmState) : Prop where
  regs : ∀ i, i < 11 → a.regs[i]! = b.regs[i]!
  cu   : a.cu = b.cu
  mem  : SameMem a.mem b.mem

/-- The two answers agree on kind, exit code and guest, and on return data if they continue. -/
def SameReply : StepOutcome → StepOutcome → Prop
  | .cont a, .cont b => SameGuest a b ∧ a.returnData = b.returnData ∧ a.returnProgramId = b.returnProgramId
  | .halt c a, .halt d b => c = d ∧ SameGuest a b
  | _, _ => False

/-! ## 3. The handlers -/

/-- **Handlers a host can serve from the context, guest memory and return data.** -/
structure MemorySyscalls (sys : SyscallHandler) : Prop where
  writes  : ∀ hash vm, RegsWf vm →
    match sys hash vm with
    | .cont vm' => MemWrites vm.mem vm'.mem
    | .halt code vm' => code ≠ .ok ∧ MemWrites vm.mem vm'.mem
  visible : ∀ hash a b, RegsWf a → RegsWf b → SameGuest a b → a.returnData = b.returnData →
    a.returnProgramId = b.returnProgramId → SameReply (sys hash a) (sys hash b)

/-- A handler that computes on registers and the meter only is one of them. -/
theorem RegisterSyscalls.memory {sys : SyscallHandler} (h : RegisterSyscalls sys) : MemorySyscalls sys where
  writes := fun hash vm _ => by
    have q := h.quiet hash vm
    cases hv : sys hash vm <;> rw [hv] at q
    · show MemWrites _ _
      rw [q.1]; exact .refl _
    · refine ⟨q.1, ?_⟩
      rw [q.2]; exact .refl _
  visible := fun hash a b _ _ s hd hp => by
    have v := h.visible hash a b s.regs s.cu
    have qa := h.quiet hash a
    have qb := h.quiet hash b
    cases ha : sys hash a <;> cases hb : sys hash b <;> rw [ha] at v qa <;> rw [hb] at v qb
    · exact ⟨⟨v.1, v.2, by rw [qa.1, qb.1]; exact s.mem⟩, qa.2.1.trans (hd.trans qb.2.1.symm), qa.2.2.trans (hp.trans qb.2.2.symm)⟩
    · exact v.elim
    · exact v.elim
    · exact ⟨v.1, v.2.1, v.2.2, by rw [qa.2, qb.2]; exact s.mem⟩

#trjitt_verify_axioms RegisterSyscalls.memory

end Trjitt.Ir
