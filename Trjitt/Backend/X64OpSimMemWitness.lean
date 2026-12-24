import Trjitt.Backend.X64ServingHost
import Trjitt.Backend.X64OpSimWinGuard

/-!
# A machine state that satisfies the block invariant of the memory slots

Guest memory is a writable heap of 16 bytes at `0x300000000`; guest `r2` holds its address. Host
page `0x400` holds the native stack in its first 576 bytes, with the frame header and the two
window tables of the entry frame at `+304`, and the heap at `+0x800`. The first window register
points at the heap. `memInv_inhabited` states what the slot theorems of `X64OpSimMem`,
`X64OpSimRaw` and `X64OpSimWinGuard` assume about a state, all at once.
-/

namespace Trjitt.Backend.X64OpSimMemWitness

open ZellicX86
open Trjitt.Sbpf Trjitt.Ir
open Trjitt.Emit.X64Encoder Trjitt.Emit.X64Step Trjitt.Emit.X64Stepper Trjitt.Emit.MemAndCallSim
open Trjitt.Backend Trjitt.Backend.X64IsaLemmas Trjitt.Backend.TargetCfgSim
open Trjitt.Backend.X64Rel Trjitt.Backend.X64HostOracle Trjitt.Backend.X64OpSimMem

/-- The eight bytes of a word, low byte first. -/
def bytes8 (x : Nat) : List UInt8 := (List.range 8).map fun i => (x >>> (8 * i)).toUInt8

/-- The context: the heap as both the load and the store view, and a trampoline address. -/
def witCtx : ByteArray :=
  ⟨(List.replicate 0x88 (0 : UInt8) ++ bytes8 0x400800 ++ bytes8 16 ++ List.replicate 0x18 0 ++
    bytes8 0x500000 ++ List.replicate 0x20 0 ++ bytes8 0x400800 ++ bytes8 16 ++
    List.replicate 0x30 0).toArray⟩

/-- `adj_base` of table entry `tag` for host pointer `p`. -/
def adj (tag p : Nat) : Nat := (2 ^ 64 + p - tag * 2 ^ 32) % 2 ^ 64

/-- 304 bytes below the entry frame, its header, the read table and the write table. -/
def witPage : ByteArray :=
  ⟨(List.replicate 304 (0 : UInt8) ++
    ([0, 0x200000, 0, 0, 0x200000000, 0, 0x400130,
      0, 0, 0, 0, adj 2 0, 0, adj 3 0x400800, 16, adj 4 0, 0,
      0, 0, 0, 0, adj 2 0, 0, adj 3 0x400800, 16, adj 4 0, 0] : List Nat).flatMap bytes8).toArray⟩

def witEnv : HostEnv := ⟨0x200000, ⟨0x100000, 4096⟩, ⟨0x400000, 576⟩, false⟩

def witArena : NativeArena :=
  { codeBase := 0x100000, codeBytes := 4096, ctxBase := 0x200000, spBase := 0x400000, spSize := 576,
    rodataPtr := 0, rodataLen := 0, stackPtr := 0, stackLen := 0, heapPtr := 0x400800,
    heapLen := 16, inputPtr := 0, inputLen := 0 }

def witSite : X64Site :=
  { arena := witArena, bias := 0, entryRsp := 0x400130#64, caller := fun _ => 0, ret := fun _ _ => True,
    thunk := fun _ _ => True }

def witMem : GuestMem :=
  { canonicalEmptyGuestMem .v3 with
    heap := ⟨0x300000000, ⟨(List.replicate 16 (0 : UInt8)).toArray⟩, true⟩ }

def witLayout : HostLayout :=
  ⟨fun rid => match rid with | .heap => 0x400800 | _ => 0, fun rid => match rid with | .heap => 16 | _ => 0, fun _ => 0, 0, 0, fun _ => ⟨0, 0, 0, 0⟩, fun _ => .table⟩

def witSt : PackedIrState :=
  { vm := { regs := #[0, 0, 0x300000000, 0, 0, 0, 0, 0, 0, 0, 0x200000000], pc := 0, cu := 5,
            frames := #[], mem := witMem } }

def witHost : State :=
  let s := X64Machine.loadImage ByteArray.empty witCtx witPage
  { s with cpu := { s.cpu with
      gpr := (({ s.cpu.gpr with rsp := 0x400130, rdi := 0, rdx := 0x400800, r15 := 4 }).set
        (hostReg 2) 0x300000000) } }

theorem wit_flat : witLayout.flatPtr = witArena.regionPtr := by
  funext rid; cases rid <;> rfl

theorem wit_owns {P : HostSpan → Prop} (h0 : P ⟨0, 0⟩) (h1 : P ⟨0x400800, 16⟩) :
    ∀ sp, witLayout.Owns witMem sp → P sp := by
  intro sp h
  cases h with
  | flat rid => cases rid <;> first | exact h0 | exact h1
  | table => exact h0
  | ext i hi => exact absurd hi (Nat.not_lt_zero i)

theorem wit_noExt {P : Nat → Prop} : ∀ i, i < witMem.extRegions.size → P i :=
  fun i hi => absurd hi (Nat.not_lt_zero i)

set_option maxRecDepth 20000 in
theorem wit_envOk : EnvOk X64Machine.zellicBaseProfile.feat witEnv witHost := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, X64Rel.loadImage_noAlias _ _ _⟩
  all_goals first
    | (unfold HostSpan.canonicalLa48; decide +kernel)
    | (unfold HostSpan.disjoint; decide +kernel)
    | (unfold X86SpanPerm; decide +kernel)

set_option maxRecDepth 20000 in
theorem wit_sync : ∀ rid, X86RegionBytesSynced (witLayout.flatPtr rid) (getRegion witMem rid)
    witHost.proc.mm.mem := by
  intro rid
  cases rid
  case heap => unfold X86RegionBytesSynced; decide +kernel
  all_goals exact fun i hi => absurd hi (Nat.not_lt_zero i)

set_option maxRecDepth 20000 in
theorem wit_mapped : GuestMapped .v3 X64Machine.zellicBaseProfile.feat witEnv witLayout witMem
    witHost := by
  refine
    { flat_vaddr := fun rid hr => by cases rid <;> first | rfl | exact absurd rfl hr
      flat_size := fun rid _ => by cases rid <;> decide +kernel
      rodata_vaddr := by decide +kernel
      rodata_ro := rfl
      rodata_nowrap := by decide +kernel
      rodata_low := by decide +kernel
      rodata_size := by decide +kernel
      leave := by decide +kernel
      flat_ptr := fun rid => by cases rid <;> decide +kernel
      flat_len := fun rid => by cases rid <;> decide +kernel
      flat_wptr := fun rid _ => by cases rid <;> decide +kernel
      flat_wlen := fun rid _ => by cases rid <;> decide +kernel
      flat_sync := wit_sync
      flat_write := fun rid _ => ?_
      ext_count := by decide +kernel
      ext_ptr := by decide +kernel
      ext_ptr_ne := fun h => absurd rfl h
      ext_at := fun i hi => absurd hi (Nat.not_lt_zero i)
      ext_ok := .empty rfl rfl fun rid => by cases rid <;> decide +kernel
      ext_write := fun i hi => absurd hi (Nat.not_lt_zero i)
      ext_sync := wit_noExt
      ext_sorted := fun _ j _ hj => absurd hj (Nat.not_lt_zero j)
      ext_nowrap := wit_noExt
      ext_flat_disj := wit_noExt
      owned_canon := wit_owns ?_ ?_
      owned_read := wit_owns ?_ ?_
      owned_sep := wit_owns ?_ ?_
      owned_nonnull := wit_owns ?_ ?_
      apart := ?_ }
  any_goals (cases rid <;> unfold X86SpanPerm <;> decide +kernel)
  any_goals (unfold HostSpan.canonicalLa48; decide +kernel)
  any_goals (unfold X86SpanPerm; decide +kernel)
  any_goals (unfold HostSpan.disjoint; decide +kernel)
  any_goals decide +kernel
  · intro o o' ho ho' hne
    have h0 : ∀ o : Owner, o.Valid witMem → (∃ rid, o = .flat rid) ∨ o = .table := by
      intro o ho
      cases o with
      | flat rid => exact Or.inl ⟨rid, rfl⟩
      | table => exact Or.inr rfl
      | ext i => exact absurd ho (Nat.not_lt_zero i)
    unfold HostSpan.disjoint
    rcases h0 o ho with ⟨rid, rfl⟩ | rfl <;> rcases h0 o' ho' with ⟨rid', rfl⟩ | rfl
    all_goals first
      | exact absurd rfl hne
      | (cases rid <;> cases rid' <;> first | exact absurd rfl hne | decide +kernel)
      | (cases rid <;> decide +kernel)
      | (cases rid' <;> decide +kernel)

set_option maxRecDepth 20000 in
theorem wit_gmem : X86GuestMemMapped witArena witMem witHost.proc.mm.mem :=
  ⟨rfl, rfl, wit_sync .rodata, rfl, rfl, wit_sync .stack, rfl, rfl, wit_sync .heap, rfl, rfl,
    wit_sync .input⟩

set_option maxRecDepth 20000 in
theorem wit_boundary : X64Boundary witHost witSt 1 := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩ <;> decide +kernel

set_option maxRecDepth 20000 in
theorem wit_memInv (cfg : AgaveConfig) (hg : cfg.enableStackFrameGaps = false) :
    MemInv .v3 cfg X64Machine.zellicBaseProfile.feat witEnv witLayout witSite 304 witSt witHost where
  inv := ⟨by decide +kernel, .entry ⟨by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel⟩, wit_gmem, ctxMeta_of_mapped (env := witEnv) rfl wit_flat wit_mapped wit_gmem,
    perms_of_mapped rfl rfl wit_envOk wit_flat wit_mapped wit_gmem,
    ⟨rfl, rfl, X64Rel.loadImage_noAlias _ _ _⟩⟩
  ctx := rfl
  code := rfl
  stack := rfl
  env_ok := wit_envOk
  df := rfl
  entry := by decide +kernel
  topIn := by decide
  rsp := ⟨304, by decide +kernel, by decide, by decide, by decide +kernel⟩
  depth := by decide
  flat := wit_flat
  serv := ⟨fun _ => ⟨0, 0⟩, wit_noExt, fun i _ hi => absurd hi (Nat.not_lt_zero i)⟩
  mapped := wit_mapped
  tables := by
    unfold X64StoreFault.TablesHold X64Adequacy.tblWords X64Adequacy.tblOver
    rw [hg]
    decide +kernel
  tramp := ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
  saved := by decide +kernel
  codeR := by unfold X86SpanPerm; decide +kernel
  calls := Nat.zero_le _

/-- The first window register points at the 16 heap bytes at guest `r2`, writable. -/
theorem wit_win : WinAt witLayout witSt witHost (X64EmitOps.winHostReg 0) 2 0 16 true := by
  refine ⟨by decide +kernel, .flat .heap ?_ ?_ (fun _ => rfl) ?_⟩ <;> decide +kernel

/-- **The assumptions of the memory slots hold together**: the block invariant, the register
    relation with a debit outstanding, a live unit of compute and a writable window. -/
theorem memInv_inhabited (cfg : AgaveConfig) (hg : cfg.enableStackFrameGaps = false) :
    ∃ (env : HostEnv) (HL : HostLayout) (L : X64Site) (top : Nat) (st : PackedIrState) (s : State),
      MemInv .v3 cfg X64Machine.zellicBaseProfile.feat env HL L top st s ∧
      X64Boundary s st 1 ∧ ¬ st.vm.cu ≤ 0 ∧ st.coldMidBlock = false ∧ PackedIrStateValid st ∧
      WinAt HL st s (X64EmitOps.winHostReg 0) 2 0 16 true :=
  ⟨witEnv, witLayout, witSite, 304, witSt, witHost, wit_memInv cfg hg, wit_boundary,
    by decide +kernel, rfl, ⟨fun _ h => (nomatch h), fun _ h => (nomatch h)⟩, wit_win⟩

#trjitt_verify_axioms wit_mapped
#trjitt_verify_axioms wit_memInv
#trjitt_verify_axioms wit_win
#trjitt_verify_axioms memInv_inhabited

end Trjitt.Backend.X64OpSimMemWitness
