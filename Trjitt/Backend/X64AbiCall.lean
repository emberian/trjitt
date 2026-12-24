import Trjitt.Backend.X64EntryLive
import Trjitt.Backend.X64TotalSim
import Trjitt.Backend.HostSim

/-!
# A C call exists

`abiCall_of_placed`: the entry state `abiEntry` is an `AbiCall` for every guest memory without mapped
accounts that fits a well-formed placement. `callAbi_call` gives the placement: `callAbi D` has room for
`D` nested calls and for the zeroed guest stack `VerifiedTarget.abi_entry_nonvacuous` asks for.
-/

namespace Trjitt.Backend.X64EntryLive

open ZellicX86
open Trjitt.Sbpf Trjitt.Ir
open Trjitt.Tactics Trjitt.Tactics.ZellicX86Sim Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Encoder Trjitt.Emit.X64Stepper Trjitt.Emit.MemAndCallSim
open Trjitt.Backend Trjitt.Backend.X64IsaLemmas Trjitt.Backend.TargetCfgSim
open Trjitt.Backend.X64HostOracle Trjitt.Backend.X64Adequacy Trjitt.Backend.X64Rel
open Trjitt.Backend.X64OpSimCall Trjitt.Backend.X64MemBetween

/-- Guest memory as the C API lays it out, with no mapped account. -/
structure PlainMem (ver : Version) (m : GuestMem) : Prop where
  rodata : m.rodata.vaddr = if ver.lowerRodataVaddr then 0 else 0x100000000
  stack  : m.stack.vaddr = 0x200000000
  heap   : m.heap.vaddr = 0x300000000
  input  : m.input.vaddr = 0x400000000
  ro     : m.rodata.writable = false
  size   : ∀ rid, (getRegion m rid).data.size ≤ 2 ^ 32
  noExt  : m.extRegions = #[]

/-- The layout of a placement without mapped accounts. -/
def plainLayout (a : X64Abi) (m : GuestMem) : HostLayout where
  flatPtr := fun rid => match rid with
    | .rodata => a.rodataPtr | .stack => a.stackPtr | .heap => a.heapPtr | .input => a.inputPtr
  opened := fun rid => openLen (getRegion m rid) (a.opened rid)
  acct := fun _ => 0
  extPtr := 0
  count := 0
  ext := fun _ => ⟨0, 0, 0, 0⟩
  home := fun _ => .table

theorem ctx_field {prof : Profile} {a : X64Abi} {img : ByteArray} {off : Nat} {vm : VmState} {s : State}
    (h : AbiEntryPre prof a img off vm s) {k : Nat} (hk : k < 35) :
    (oracleEnv a).field64 s.proc.mm.mem (8 * k) = ctxWord a vm k := h.ctx.word k hk

/-- **The entry state is a C call.** -/
theorem abiCall_of_placed {prof : Profile} {a : X64Abi} {img : ByteArray} {ver : Version} {cfg : AgaveConfig} {vm : VmState}
    (hwf : AbiWf a) (hroom : StackRoom a cfg) (hpl : Placed a (.ofMem vm.mem)) (hm : PlainMem ver vm.mem)
    (hsz : img.size < a.codeLen)
    (hptr : ∀ rid, (plainLayout a vm.mem).flatPtr rid ≠ 0)
    (ht : a.syscallTramp ≠ 0) (hc : ∀ la57, Addr.canonical la57 a.syscallTramp = true)
    (ho : ¬ (a.codeBase.toNat ≤ a.syscallTramp.toNat ∧ a.syscallTramp.toNat < a.codeBase.toNat + a.codeLen))
    (hx : a.extPtr = 0) (hn0 : a.extCount = 0) (hop : ∀ rid, (getRegion vm.mem rid).data.size ≤ a.opened rid) :
    AbiCall prof a img ver cfg vm (abiEntry a img 0 vm) := by
  have hpre := abiEntry_pre prof a img 0 vm hwf hpl hsz
  have hreg := abiEntry_regions prof a img 0 vm hwf hpl hm.ro
  have hg := abiEntry_guestMem a img 0 vm hwf hpl hm.ro
  obtain ⟨_, _, g3, _, _, g6, _, _, g9, _, _, g12⟩ := hg
  have hn : ∀ i, ¬ i < vm.mem.extRegions.size := by rw [hm.noExt]; intro i; simp
  have hspan : ∀ rid, (⟨(plainLayout a vm.mem).flatPtr rid, (getRegion vm.mem rid).data.size⟩ : HostSpan) =
      (a.arena vm.mem).regionSpan rid := by intro rid; cases rid <;> rfl
  have hown : ∀ {P : HostSpan → Prop}, (∀ rid, P ⟨(plainLayout a vm.mem).flatPtr rid, (getRegion vm.mem rid).data.size⟩) →
      P ⟨0, 0⟩ → ∀ sp, (plainLayout a vm.mem).Owns vm.mem sp → P sp := by
    intro P h1 h2 sp h
    cases h with
    | flat rid => exact h1 rid
    | table => exact h2
    | ext i h => exact absurd h (hn i)
  have hidx : ∀ rid : MemRegionId, ∃ i : Nat, 3 ≤ i ∧ ∃ hi : i < 7,
      (a.spans (.ofMem vm.mem))[i]'(by simpa using hi) =
        ⟨(plainLayout a vm.mem).flatPtr rid, (getRegion vm.mem rid).data.size⟩ ∧
      i = (match rid with | .rodata => 3 | .stack => 4 | .heap => 5 | .input => 6) := by
    intro rid
    cases rid with
    | rodata => exact ⟨3, by decide, by decide, rfl, rfl⟩
    | stack => exact ⟨4, by decide, by decide, rfl, rfl⟩
    | heap => exact ⟨5, by decide, by decide, rfl, rfl⟩
    | input => exact ⟨6, by decide, by decide, rfl, rfl⟩
  have hcanon : ∀ rid, HostSpan.canonicalLa48 ⟨(plainLayout a vm.mem).flatPtr rid, (getRegion vm.mem rid).data.size⟩ := by
    intro rid
    obtain ⟨i, -, hi, e, -⟩ := hidx rid
    rw [← e]; exact hpl.1 i (by simpa using hi)
  have hsep : ∀ rid (j : Nat) (hj : j < 3), HostSpan.disjoint
      ⟨(plainLayout a vm.mem).flatPtr rid, (getRegion vm.mem rid).data.size⟩ ((a.spans (.ofMem vm.mem))[j]'(by simp; omega)) := by
    intro rid j hj
    obtain ⟨i, h3, hi, e, -⟩ := hidx rid
    rw [← e]; exact hpl.2 i j (by simpa using hi) (by simp; omega) (by omega)
  have hsync : ∀ rid, X86RegionBytesSynced ((plainLayout a vm.mem).flatPtr rid) (getRegion vm.mem rid)
      (abiEntry a img 0 vm).proc.mm.mem := by
    intro rid
    cases rid with
    | rodata => exact g3
    | stack => exact g6
    | heap => exact g9
    | input => exact g12
  have w := fun {k : Nat} (hk : k < 35) => ctx_field hpre hk
  have hz : ∀ (p : HostSpan), HostSpan.disjoint ⟨0, 0⟩ p := fun p => Or.inl (Nat.zero_le _)
  have hL : LayoutOf a (plainLayout a vm.mem) := ⟨rfl, rfl, rfl, rfl⟩
  have hbase : ∀ rid, rid ≠ .rodata → (getRegion vm.mem rid).vaddr = flatBase rid := by
    intro rid hr
    cases rid with
    | rodata => exact absurd rfl hr
    | stack => exact hm.stack
    | heap => exact hm.heap
    | input => exact hm.input
  have hro := hm.size .rodata
  have hrv : vm.mem.rodata.vaddr.toNat ≤ 2 ^ 32 := by rw [hm.rodata]; split <;> decide
  have hrs : vm.mem.rodata.data.size ≤ 2 ^ 32 := hro
  refine
    { wf := hwf, room := hroom, pre := hpre, df := abiEntry_df a img 0 vm, codeR := abiEntry_codeR prof.feat a img 0 vm hwf
      placed := hpl
      memory := ⟨plainLayout a vm.mem, hL, ?_, ⟨fun _ => ⟨0, 0⟩, fun i hi => absurd hi (hn i),
        fun i _ hi => absurd hi (hn i)⟩⟩
      tramp := ?_ }
  · exact
      { flat_vaddr := hbase
        flat_size := fun rid _ => hm.size rid
        rodata_vaddr := by
          split
          · rename_i h; rw [hm.rodata, h]; rfl
          · exact w (k := 21) (by decide)
        rodata_ro := hm.ro
        rodata_nowrap := by omega
        rodata_low := by omega
        rodata_size := hrs
        leave := fun e => answers_of_word (vm := vm) ((w (k := 24) (by decide)).symm.trans e)
        flat_ptr := fun rid => by
          cases rid with
          | rodata => exact w (k := 13) (by decide)
          | stack => exact w (k := 15) (by decide)
          | heap => exact w (k := 17) (by decide)
          | input => exact w (k := 19) (by decide)
        flat_len := fun rid => by
          cases rid with
          | rodata => exact w (k := 14) (by decide)
          | stack => exact w (k := 16) (by decide)
          | heap => exact w (k := 18) (by decide)
          | input => exact w (k := 20) (by decide)
        flat_wptr := fun rid hr => by
          cases rid with
          | rodata => exact absurd rfl hr
          | stack => exact w (k := 25) (by decide)
          | heap => exact w (k := 27) (by decide)
          | input => exact w (k := 29) (by decide)
        flat_wlen := fun rid hr => by
          cases rid with
          | rodata => exact absurd rfl hr
          | stack => exact w (k := 26) (by decide)
          | heap => exact w (k := 28) (by decide)
          | input => exact w (k := 30) (by decide)
        flat_sync := hsync
        flat_write := fun rid hw => by
          rw [hspan]
          refine hreg.regionW rid ?_
          cases rid with
          | rodata => exact absurd (hw.symm.trans hm.ro) (by decide)
          | stack => exact hw
          | heap => exact hw
          | input => exact hw
        ext_count := (w (k := 34) (by decide)).trans (congrArg (BitVec.ofNat 64) hn0)
        ext_ptr := (w (k := 33) (by decide)).trans hx
        ext_ptr_ne := fun h => absurd rfl h
        ext_at := fun i hi => absurd hi (Nat.not_lt_zero i)
        ext_ok := .empty rfl (by rw [hm.noExt]; rfl) fun rid => openLen_all (hop rid)
        ext_write := fun i hi => absurd hi (Nat.not_lt_zero i)
        ext_sync := fun i hi => absurd hi (hn i)
        ext_sorted := fun _ j _ hj => absurd hj (hn j)
        ext_nowrap := fun i hi => absurd hi (hn i)
        ext_flat_disj := fun i hi => absurd hi (hn i)
        owned_canon := hown (P := fun sp => sp.canonicalLa48) hcanon (by unfold HostSpan.canonicalLa48 la48UserLimit; decide)
        owned_read := hown (P := fun sp => X86SpanPerm prof.feat (abiEntry a img 0 vm) sp .read)
          (fun rid => by rw [hspan]; exact hreg.regionR rid) (fun i hi => absurd hi (Nat.not_lt_zero i))
        owned_sep := hown (P := fun sp => sp.disjoint (oracleEnv a).ctxSpan ∧ sp.disjoint (oracleEnv a).stack ∧
            sp.disjoint (oracleEnv a).code)
          (fun rid => ⟨hsep rid 1 (by decide), hsep rid 2 (by decide), hsep rid 0 (by decide)⟩) ⟨hz _, hz _, hz _⟩
        owned_nonnull := hown (P := fun sp => sp.len ≠ 0 → sp.base ≠ 0) (fun rid _ => hptr rid) (fun h => absurd rfl h)
        apart := by
          have hv : ∀ i, ¬ (Owner.ext i).Valid vm.mem := hn
          have ht : span (plainLayout a vm.mem) vm.mem .table = ⟨0, 0⟩ := rfl
          intro o o' h h' hne
          cases o with
          | ext i => exact absurd h (hv i)
          | table => rw [ht]; exact hz _
          | flat r =>
            cases o' with
            | ext i => exact absurd h' (hv i)
            | table => rw [ht]; exact Or.inr (Nat.zero_le _)
            | flat r' =>
              obtain ⟨i, -, hi, e, ei⟩ := hidx r
              obtain ⟨j, -, hj, e', ej⟩ := hidx r'
              show HostSpan.disjoint ⟨(plainLayout a vm.mem).flatPtr r, _⟩ ⟨(plainLayout a vm.mem).flatPtr r', _⟩
              rw [← e, ← e']
              refine hpl.2 i j (by simpa using hi) (by simpa using hj) fun hij => hne ?_
              subst hij
              rw [ei] at ej
              cases r <;> cases r' <;> first | rfl | (exact absurd ej (by decide)) }
  · have e : (oracleEnv a).tramp (abiEntry a img 0 vm).proc.mm.mem = a.syscallTramp := w (k := 22) (by decide)
    exact ⟨by rw [e]; exact ht, by rw [e]; exact hc _, by rw [e]; exact ho⟩

/-! ## A placement for every program -/

/-- `sizedAbi D` with a syscall trampoline below the image. -/
def callAbi (D : Nat) : X64Abi := { sizedAbi D with syscallTramp := 0x500000#64 }

theorem callAbi_placed (D S : Nat) (hD : D < 2 ^ 31) (hS : S < 2 ^ 45) : Placed (callAbi D) ⟨0, S, 0, 0⟩ :=
  sizedAbi_placed D S hD hS

theorem callAbi_wf (D : Nat) (hD : D < 2 ^ 31) : AbiWf (callAbi D) :=
  let h := sizedAbi_wf D hD
  ⟨h.codeAligned, h.codePages, h.codeReach, h.stackAligned, h.stackRoom, h.retCanon, callAbi_placed D 0 hD (by decide)⟩

/-- **A C call on a zeroed guest stack**, for every image shorter than 2 GiB and every configuration. -/
theorem callAbi_call {prof : Profile} {img : ByteArray} {ver : Version} {cfg : AgaveConfig} {vm : VmState} {S : Nat}
    (hD : cfg.maxCallDepth < 2 ^ 31) (hS : S ≤ 2 ^ 32) (hm : vm.mem = canonicalStackGuestMem ver S)
    (hsz : img.size < 2 ^ 31 - 4096) :
    AbiCall prof (callAbi cfg.maxCallDepth) img ver cfg vm (abiEntry (callAbi cfg.maxCallDepth) img 0 vm) := by
  have hst : vm.mem.stack.data.size = S := by rw [hm]; exact canonicalStackGuestMem_stack_size ver S
  have hlens : RegionLens.ofMem vm.mem = ⟨0, S, 0, 0⟩ := by
    unfold RegionLens.ofMem; rw [hst, hm]; rfl
  refine abiCall_of_placed (callAbi_wf _ hD) ?_ (by rw [hlens]; exact callAbi_placed _ S hD (by omega)) ?_ hsz ?_
    (show (0x500000#64 : BitVec 64) ≠ 0 by decide)
    (fun la57 => show Addr.canonical la57 0x500000#64 = true by cases la57 <;> decide) ?_ rfl rfl fun rid => ?_
  · show 264 + 112 * cfg.maxCallDepth + 304 ≤ 112 * cfg.maxCallDepth + 4088; omega
  · refine ⟨by rw [hm]; rfl, by rw [hm]; rfl, by rw [hm]; rfl, by rw [hm]; rfl, by rw [hm]; rfl, fun rid => ?_, by rw [hm]; rfl⟩
    cases rid with
    | stack => show vm.mem.stack.data.size ≤ _; omega
    | rodata => rw [hm]; exact Nat.zero_le _
    | heap => rw [hm]; exact Nat.zero_le _
    | input => rw [hm]; exact Nat.zero_le _
  · intro rid
    cases rid with
    | rodata => show BitVec.ofNat 64 (2 ^ 39) ≠ 0; decide
    | stack => show BitVec.ofNat 64 (2 ^ 40) ≠ 0; decide
    | heap => show BitVec.ofNat 64 (2 ^ 46) ≠ 0; decide
    | input => show BitVec.ofNat 64 (2 ^ 46) ≠ 0; decide
  · show ¬ (2 ^ 32 ≤ 0x500000 ∧ _)
    omega
  · show _ ≤ 2 ^ 32
    cases rid with
    | stack => show vm.mem.stack.data.size ≤ _; omega
    | rodata => rw [hm]; exact Nat.zero_le _
    | heap => rw [hm]; exact Nat.zero_le _
    | input => rw [hm]; exact Nat.zero_le _

#trjitt_verify_axioms abiCall_of_placed
#trjitt_verify_axioms callAbi_call

end Trjitt.Backend.X64EntryLive
