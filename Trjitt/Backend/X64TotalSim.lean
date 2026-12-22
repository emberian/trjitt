import Trjitt.Backend.X64RoundTrip

/-!
# Entry states with a full guest stack

`VerifiedTarget` asks for an ABI entry state of every program. Fast frame accesses carry no
bounds check, so the guest stack must hold every frame the call-depth limit allows, and the
host stack must hold one native frame per guest call. `sizedAbi D` is a placement with room
for `D` nested calls and for any guest stack below `2^45` bytes.
-/

namespace Trjitt.Backend.X64Adequacy

open BitVec ZellicX86 Trjitt.Sbpf
open Trjitt.Emit.MemAndCallSim
open Trjitt.Backend

/-- Code at `2^32`, context at `2^33`, host stack at `2^34`, rodata at `2^39`, guest stack at
    `2^40`, heap and input at `2^46`. A nested call uses at most 112 bytes of host stack. -/
def sizedAbi (D : Nat) : X64Abi where
  codeBase := BitVec.ofNat 64 (2 ^ 32)
  codeLen := 2 ^ 31 - 4096
  ctx := BitVec.ofNat 64 (2 ^ 33)
  stackBase := BitVec.ofNat 64 (2 ^ 34)
  stackDepth := 112 * D + 4088
  retAddr := 0x500000#64
  saved := ⟨0, 0, 0, 0, 0, 0⟩
  rodataPtr := BitVec.ofNat 64 (2 ^ 39)
  stackPtr := BitVec.ofNat 64 (2 ^ 40)
  heapPtr := BitVec.ofNat 64 (2 ^ 46)
  inputPtr := BitVec.ofNat 64 (2 ^ 46)
  syscallTramp := 0
  userData := 0

/-- Canonical spans in increasing address order are a valid placement. -/
theorem placed_of_ordered {a : X64Abi} {l : RegionLens}
    (hc : ∀ s ∈ a.spans l, s.canonicalLa48)
    (ho : (a.spans l).Pairwise fun p q => p.base.toNat + p.len ≤ q.base.toNat) :
    Placed a l := by
  refine ⟨fun i hi => hc _ (List.getElem_mem hi), fun i j hi hj hne => ?_⟩
  have h := List.pairwise_iff_getElem.mp ho
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · exact Or.inl (h i j hi hj hlt)
  · exact Or.inr (h j i hj hi hgt)

/-- The placement holds a guest stack of `S` bytes when the other regions are empty. -/
theorem sizedAbi_placed (D S : Nat) (hD : D < 2 ^ 31) (hS : S < 2 ^ 45) :
    Placed (sizedAbi D) ⟨0, S, 0, 0⟩ := by
  have b0 : (sizedAbi D).codeBase.toNat = 2 ^ 32 := rfl
  have b1 : (sizedAbi D).ctx.toNat = 2 ^ 33 := rfl
  have b2 : (sizedAbi D).stackBase.toNat = 2 ^ 34 := rfl
  have b3 : (sizedAbi D).rodataPtr.toNat = 2 ^ 39 := rfl
  have b4 : (sizedAbi D).stackPtr.toNat = 2 ^ 40 := rfl
  have b5 : (sizedAbi D).heapPtr.toNat = 2 ^ 46 := rfl
  have b6 : (sizedAbi D).inputPtr.toNat = 2 ^ 46 := rfl
  have l0 : (sizedAbi D).codeLen = 2 ^ 31 - 4096 := rfl
  have l2 : (sizedAbi D).stackDepth = 112 * D + 4088 := rfl
  apply placed_of_ordered
  · simp only [X64Abi.spans, X64Abi.codeSpan, X64Abi.ctxSpan, X64Abi.stackSpan, List.mem_cons,
      List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, HostSpan.canonicalLa48,
      la48UserLimit, b0, b1, b2, b3, b4, b5, b6, l0, l2]
    omega
  · simp only [X64Abi.spans, X64Abi.codeSpan, X64Abi.ctxSpan, X64Abi.stackSpan,
      List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      List.Pairwise.nil, false_implies, implies_true, and_true, b0, b1, b2, b3, b4, b5, b6, l0, l2]
    omega

theorem sizedAbi_wf (D : Nat) (hD : D < 2 ^ 31) : AbiWf (sizedAbi D) where
  codeAligned := show 2 ^ 32 % 4096 = 0 by omega
  codePages := show (2 ^ 31 - 4096) % 4096 = 0 by omega
  codeReach := show 2 ^ 31 - 4096 < 2 ^ 31 by omega
  stackAligned := show (2 ^ 34 + (112 * D + 4088)) % 16 = 8 by omega
  stackRoom := show 272 ≤ 112 * D + 4088 by omega
  retCanon := show 0x500000 < 2 ^ 47 by omega
  placed := sizedAbi_placed D 0 hD (by omega)

/-- An entry state for every image shorter than the code span and every guest state whose only
    non-empty region is a stack of less than `2^45` bytes. -/
theorem sizedAbi_entry_pre (prof : Profile) (D : Nat) (img : ByteArray) (entryOff : Nat)
    (vm : VmState) (hD : D < 2 ^ 31) (hS : vm.mem.stack.data.size < 2 ^ 45)
    (hro : vm.mem.rodata.data.size = 0) (hhp : vm.mem.heap.data.size = 0)
    (hin : vm.mem.input.data.size = 0) (hsz : img.size < 2 ^ 31 - 4096) :
    AbiEntryPre prof (sizedAbi D) img entryOff vm (abiEntry (sizedAbi D) img entryOff vm) := by
  refine abiEntry_pre prof (sizedAbi D) img entryOff vm (sizedAbi_wf D hD) ?_ hsz
  have h : RegionLens.ofMem vm.mem = ⟨0, vm.mem.stack.data.size, 0, 0⟩ := by
    simp only [RegionLens.ofMem, hro, hhp, hin]
  exact h ▸ sizedAbi_placed D _ hD hS

#trjitt_verify_axioms placed_of_ordered
#trjitt_verify_axioms sizedAbi_placed
#trjitt_verify_axioms sizedAbi_wf
#trjitt_verify_axioms sizedAbi_entry_pre

end Trjitt.Backend.X64Adequacy
