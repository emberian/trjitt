import Trjitt.Backend.TxPlacement
import Trjitt.Backend.Arm64TxHost
import Trjitt.Backend.Arm64LiftedRun
import Trjitt.Backend.Arm64ProgramMem
import Trjitt.Backend.Arm64ColdServed
import Trjitt.Backend.X64TxRun
import Trjitt.SolanaMemorySyscalls

/-!
# Compiled ARM64 programs on a transaction, with the built-in syscalls

`txState` is the state in which the C caller enters the image for guest memory with contents in all four
regions and with mapped accounts, some of them copy-on-write (`TxMem`, the memory of the x86-64 theorems). A `TxPlacement` says where the
image, the context, the native stack and all guest data lie, and `TxPlacement.Wf` asks that nothing overlaps and that the native stack has room.
`txState_call`: it is an `AbiCall`. `whole_tx_run_mem_at` runs any covered program on it, with a host that exists
(`memoryHost`), for syscalls that write guest memory. The cold paths are a hypothesis there (`ColdTo`);
`checked_tx_run_mem_at` discharges it for every covered program, indirect calls included.
After `ok` the C caller finds every flat region and every account
as the guest left it, a copy-on-write account behind the pointer to its private copy.
The names without `_at` are the same for `txPlacement`, which serves every transaction.
`lifted_universal_tx_run_mem` holds for every verified program and evaluates no block: `arm64FitsB` is about the image.
`Arm64TxRunUniversal` is about the image the C interface returns, of optimized programs too.
-/

namespace Trjitt.Backend.Arm64ProgramSim

open BitVec
open Trjitt.Sbpf Trjitt.Ir Trjitt.Tactics.FrameSpec Trjitt.Tactics.LnsymSim
open Trjitt.Emit.Arm64BranchFrames Trjitt.Emit.MemAndCallSim
open Trjitt.Backend.Arm64MemCallProofs Trjitt.Backend.Arm64SlowMem Trjitt.Backend.Arm64HostOracle
open Trjitt.Backend.Arm64Call Trjitt.Backend.Arm64Driver Trjitt.Backend.Arm64Adequacy
open Trjitt.Backend.X64HostOracle (HostLayout HostSide ExtEntry Owner)
open Trjitt.Backend.X64Adequacy (lookupByte openLen)
open Trjitt.Backend.Arm64IsaLemmas (xCtx)

/-! ## 1. Placements -/

/-- **Where the host has everything**: the image, the context, the native stack with the base of the image's own frame, the entry point for system
    calls, and the guest's memory. -/
structure TxPlacement where
  code      : BitVec 64
  ctx       : BitVec 64
  native    : BitVec 64
  nativeLen : Nat
  frame     : BitVec 64
  tramp     : BitVec 64
  places    : TxPlaces
  /-- The image may answer memory system calls itself. -/
  answers   : Bool

/-- The bytes of an image at `base`, and zero elsewhere. -/
def imageFrom (base : BitVec 64) (img : ByteArray) : Memory := fun x =>
  if base.toNat ≤ x.toNat ∧ x.toNat < base.toNat + img.size then (img.get! (x.toNat - base.toNat)).toBitVec else 0#8

def TxPlacement.env (P : TxPlacement) (img : ByteArray) : HostEnv := ⟨P.ctx, ⟨P.code, img.size⟩, ⟨P.native, P.nativeLen⟩, imageFrom P.code img, P.answers⟩

/-- Context, native stack and image. -/
def TxPlacement.own (P : TxPlacement) (img : ByteArray) : List HostSpan := [⟨P.ctx, 0x918⟩, ⟨P.native, P.nativeLen⟩, ⟨P.code, img.size⟩]

/-- All the memory of the call. -/
def TxPlacement.spans (P : TxPlacement) (img : ByteArray) (m : GuestMem) : List HostSpan := P.own img ++ (owners m).map (P.places.span m)

/-- Where the memory of the call lies, whatever the region table shows. -/
structure TxPlacement.Lies (P : TxPlacement) (img : ByteArray) (cfg : AgaveConfig) (m : GuestMem) : Prop where
  /-- Everything is in user space, and nothing overlaps. -/
  canon   : ∀ sp ∈ P.spans img m, sp.canonicalLa48
  apart   : (P.spans img m).Pairwise HostSpan.disjoint
  /-- The image is not at address 0, and what is not empty is not either. -/
  codeNe  : P.code ≠ 0#64
  nonnull : ∀ o ∈ owners m, (P.places.span m o).len ≠ 0 → (P.places.span m o).base ≠ 0
  /-- The native stack is aligned, with room for the image's frame and every nested call. -/
  align   : Aligned P.frame 4
  deep    : P.native.toNat + 192 + 80 * cfg.maxCallDepth ≤ P.frame.toNat
  room    : P.frame.toNat + 192 ≤ P.native.toNat + P.nativeLen
  /-- The entry point for system calls is outside the image. -/
  tramp   : P.tramp ≠ 0#64 ∧ ¬ (P.code.toNat ≤ P.tramp.toNat ∧ P.tramp.toNat < P.code.toNat + img.size)

/-- **A placement a host may choose** for the image `img` and guest memory `m` under the configuration `cfg`. -/
structure TxPlacement.Wf (P : TxPlacement) (img : ByteArray) (cfg : AgaveConfig) (m : GuestMem) : Prop extends P.Lies img cfg m where
  /-- The region table shows the accounts, whole or in pieces, and what is not open of the flat regions. -/
  table   : X64HostOracle.TableOk (P.places.layout m) m

section
variable {P : TxPlacement} {img : ByteArray} {cfg : AgaveConfig} {m : GuestMem}

theorem TxPlacement.Wf.pair (h : P.Wf img cfg m) : (P.own img).Pairwise HostSpan.disjoint ∧ ((owners m).map (P.places.span m)).Pairwise HostSpan.disjoint ∧
    ∀ a ∈ P.own img, ∀ b ∈ (owners m).map (P.places.span m), a.disjoint b := List.pairwise_append.mp h.apart

theorem TxPlacement.Wf.env (h : P.Wf img cfg m) : EnvWf (P.env img) := by
  have c := fun sp (hs : sp ∈ P.own img) => h.canon sp (List.mem_append_left _ hs)
  have p := h.pair.1
  unfold TxPlacement.own at c p
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at c p
  exact ⟨c.1, c.2.1, c.2.2, p.1.1, p.1.2, p.2.1⟩

theorem TxPlacement.Wf.image (h : P.Wf img cfg m) : ImageAt (P.env img) P.code img := by
  refine ⟨rfl, fun k hk => ?_⟩
  have c := h.env.code_canon
  unfold HostSpan.canonicalLa48 la48UserLimit at c
  have c : P.code.toNat + img.size < 2 ^ 47 := c
  have e : (P.code + BitVec.ofNat 64 k).toNat = P.code.toNat + k := add_toNat (by omega)
  show imageFrom P.code img _ = _
  unfold imageFrom
  rw [e, ite_eq_left (by omega), Nat.add_sub_cancel_left]

end

/-! ## 2. The C call -/

/-- Every span with what it holds. The context is written afterwards. -/
def TxPlacement.contents (P : TxPlacement) (img : ByteArray) (m : GuestMem) : List (HostSpan × (Nat → BitVec 8)) :=
  [(⟨P.ctx, 0x918⟩, fun _ => 0#8), (⟨P.native, P.nativeLen⟩, fun _ => 0#8), (⟨P.code, img.size⟩, fun i => (img.get! i).toBitVec)] ++ P.places.contents m

theorem TxPlacement.contents_spans (P : TxPlacement) (img : ByteArray) (m : GuestMem) : (P.contents img m).map Prod.fst = P.spans img m := by
  simp [TxPlacement.contents, TxPlacement.spans, TxPlacement.own, TxPlaces.contents, Function.comp_def]

/-- The 35 words of the context. -/
def txWord (Q : TxPlaces) (tramp : BitVec 64) (answers : Bool) (vm : VmState) (k : Nat) : BitVec 64 :=
  if k < 12 then contextWord vm k
  else if k = 13 then Q.flat .rodata
  else if k = 14 then BitVec.ofNat 64 vm.mem.rodata.data.size
  else if k = 15 then Q.flat .stack
  else if k = 16 then BitVec.ofNat 64 vm.mem.stack.data.size
  else if k = 17 then Q.flat .heap
  else if k = 18 then BitVec.ofNat 64 vm.mem.heap.data.size
  else if k = 19 then Q.flat .input
  else if k = 20 then BitVec.ofNat 64 vm.mem.input.data.size
  else if k = 21 then vm.mem.rodata.vaddr.toBitVec
  else if k = 22 then tramp
  else if k = 24 then (if answers then memLeaveWord else 0#64)
  else if k = 25 then Q.flat .stack
  else if k = 26 then BitVec.ofNat 64 (openLen vm.mem.stack (Q.opened .stack))
  else if k = 27 then Q.flat .heap
  else if k = 28 then BitVec.ofNat 64 (openLen vm.mem.heap (Q.opened .heap))
  else if k = 29 then Q.flat .input
  else if k = 30 then BitVec.ofNat 64 (openLen vm.mem.input (Q.opened .input))
  else if k = 33 then Q.table
  else if k = 34 then BitVec.ofNat 64 Q.count
  else 0#64

theorem leave_word {Q : TxPlaces} {tramp : BitVec 64} {answers : Bool} {vm : VmState} (h : txWord Q tramp answers vm 24 = memLeaveWord) : answers = true := by
  cases answers with
  | true => rfl
  | false => exact absurd (show (0#64 : BitVec 64) = memLeaveWord from h) (by decide)

/-- The registers and memory of the caller, before it fills the context. -/
def txBase (P : TxPlacement) (img : ByteArray) (ra : BitVec 64) (vm : VmState) : ArmState :=
  w .PC P.code (w (.GPR 31#5) (P.frame + 192#64) (w (.GPR 30#5) ra (w (.GPR xCtx) P.ctx
    (set_program { ArmState.default with mem := lookupByte (P.contents img vm.mem) } (wordsToProgram P.code (imageWords img))))))

/-- **The state in which the C caller enters the image.** -/
def txState (P : TxPlacement) (img : ByteArray) (ra : BitVec 64) (vm : VmState) : ArmState :=
  writeWords P.ctx (txWord P.places P.tramp P.answers vm) 35 (txBase P img ra vm)

section
variable {P : TxPlacement} {img : ByteArray} {cfg : AgaveConfig} {ra : BitVec 64} {vm : VmState} {ver : Version}

theorem tx_ctx (hP : P.Wf img cfg vm.mem) : P.ctx.toNat + 0x918 < 2 ^ 47 := hP.env.ctx_canon

theorem tx_mem (hP : P.Wf img cfg vm.mem) {x : BitVec 64} (h : x.toNat < P.ctx.toNat ∨ P.ctx.toNat + 280 ≤ x.toNat) :
    (txState P img ra vm).mem x = lookupByte (P.contents img vm.mem) x := by
  have := tx_ctx hP
  unfold txState
  rw [writeWords_other _ _ _ _ (by omega) (by omega)]
  simp only [txBase, ArmState.mem_w_eq_mem, set_program]

theorem tx_field (hP : P.Wf img cfg vm.mem) {k : Nat} (hk : k < 35) : (P.env img).field64 (txState P img ra vm) (8 * k) = txWord P.places P.tramp P.answers vm k :=
  read_writeWords P.ctx (txWord P.places P.tramp P.answers vm) 35 k _ hk (by have := tx_ctx hP; omega)

theorem tx_at (hP : P.Wf img cfg vm.mem) : AtWord P.code img 0 (txState P img ra vm) := by
  have c := hP.env.code_canon
  unfold HostSpan.canonicalLa48 la48UserLimit at c
  have c : P.code.toNat + img.size < 2 ^ 47 := c
  refine ⟨fun i hi => ?_, ?_⟩
  · have hl := programLoadedAt_set_program { ArmState.default with mem := lookupByte (P.contents img vm.mem) } P.code (imageWords img) (by simp only [imageWords, List.length_ofFn]; omega)
    have h := hl i (by simp only [imageWords, List.length_ofFn]; omega)
    simp only [imageWords, List.getElem_ofFn] at h
    unfold fetch_inst at *
    simp only [txState, txBase, writeWords_program, w_program]
    exact h
  · unfold txState txBase
    rw [r_writeWords, r_of_w_same]
    exact (BitVec.add_zero _).symm

/-- **A span outside the context holds its contents.** -/
theorem tx_byte (hP : P.Wf img cfg vm.mem) {sp : HostSpan} {f : Nat → BitVec 8} (h : (sp, f) ∈ P.contents img vm.mem) (hd : HostSpan.disjoint ⟨P.ctx, 0x918⟩ sp)
    {i : Nat} (hi : i < sp.len) : (txState P img ra vm).mem (sp.base + BitVec.ofNat 64 i) = f i := by
  have e := P.contents_spans img vm.mem
  have hc := hP.canon sp (e ▸ List.mem_map_of_mem (f := Prod.fst) h)
  have hc' := hc
  unfold HostSpan.canonicalLa48 la48UserLimit at hc'
  have ea : (sp.base + BitVec.ofNat 64 i).toNat = sp.base.toNat + i := add_toNat (by omega)
  unfold HostSpan.disjoint at hd
  dsimp only at hd
  rw [tx_mem hP (by omega)]
  exact lookupByte_of_mem (e ▸ hP.apart) h hc hi

/-- What the owners hold. -/
theorem tx_owner (hP : P.Wf img cfg vm.mem) {o : Owner} (ho : o.Valid vm.mem) {i : Nat} (hi : i < (P.places.span vm.mem o).len) :
    (txState P img ra vm).mem ((P.places.span vm.mem o).base + BitVec.ofNat 64 i) = P.places.byte vm.mem o i :=
  tx_byte hP (List.mem_append_right _ (List.mem_map_of_mem (f := fun o => (P.places.span vm.mem o, P.places.byte vm.mem o)) (mem_owners.mpr ho)))
    (hP.pair.2.2 _ (.head _) _ (List.mem_map_of_mem (mem_owners.mpr ho))) hi

/-- **Guest memory is mapped**, accounts included. -/
theorem tx_mapped (hm : TxMem ver vm.mem) (hP : P.Wf img cfg vm.mem) :
    GuestMapped ver (P.env img) (P.places.layout vm.mem) vm.mem (txState P img ra vm) := by
  have w := fun {k : Nat} (hk : k < 35) => tx_field (ra := ra) hP hk
  have inOwn : ∀ {sp : HostSpan}, (P.places.layout vm.mem).Owns vm.mem sp → sp ∈ (owners vm.mem).map (P.places.span vm.mem) := by
    intro sp h
    obtain ⟨o, ho, rfl⟩ := TxPlaces.owner h
    exact List.mem_map_of_mem ho
  have tab : ∀ i, i < P.places.count → ∀ k, k < 32 → (txState P img ra vm).mem (P.places.table + BitVec.ofNat 64 (32 * i + k)) =
      (entryWord (P.places.entry vm.mem i) (k / 8) >>> (8 * (k % 8))).setWidth 8 := fun i hi k hk =>
    (tx_owner hP (o := .table) trivial (show 32 * i + k < 32 * P.places.count by omega)).trans (TxPlaces.table_byte hk)
  have word : ∀ i, i < P.places.count → ∀ q n, q < 4 → n ≤ 8 → n ≠ 0 →
      read_mem_bytes n (P.places.table + BitVec.ofNat 64 (32 * i) + BitVec.ofNat 64 (8 * q)) (txState P img ra vm) = (entryWord (P.places.entry vm.mem i) q).setWidth (n * 8) := by
    intro i hi q n hq hn h0
    apply BitVec.eq_of_getLsbD_eq
    intro b hb
    rw [Memory.State.read_mem_bytes_eq_mem_read_bytes, Memory.getLsbD_read_bytes (by omega)]
    have e : P.places.table + BitVec.ofNat 64 (32 * i) + BitVec.ofNat 64 (8 * q) + BitVec.ofNat 64 (b / 8) =
        P.places.table + BitVec.ofNat 64 (32 * i + (8 * q + b / 8)) := by
      rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
    rw [e, tab i hi (8 * q + b / 8) (by omega)]
    have h1 : (8 * q + b / 8) / 8 = q := by omega
    have h2 : (8 * q + b / 8) % 8 = b / 8 := by omega
    have h3 : 8 * (b / 8) + b % 8 = b := by omega
    have h4 : b % 8 < 8 := by omega
    rw [h1, h2]
    simp [hb, h3, h4]
  refine
    { flat_vaddr := fun rid hr => ?_, flat_size := fun rid _ => hm.size rid, rodata_vaddr := ?_, rodata_ro := hm.ro
      rodata_nowrap := Nat.le_trans hm.low (by decide), rodata_low := hm.low, rodata_size := hm.size .rodata
      leave := fun h => leave_word ((w (k := 24) (by decide)).symm.trans h)
      flat_ptr := fun rid => ?_, flat_len := fun rid => ?_, flat_wptr := fun rid hr => ?_, flat_wlen := fun rid hr => ?_
      flat_sync := fun rid i hi => tx_owner hP (o := .flat rid) trivial hi, ext_count := w (k := 34) (by decide), ext_ptr := w (k := 33) (by decide)
      ext_ptr_ne := fun hn => hP.nonnull .table (mem_owners.mpr trivial) (show 32 * P.places.count ≠ 0 from fun h => hn (show P.places.count = 0 by omega))
      ext_at := fun i hi => ?_, ext_ok := hP.table, ext_sync := fun i k hi hk => tx_owner hP (o := .ext i) hi hk, ext_sorted := hm.sorted, ext_nowrap := hm.nowrap, ext_flat_disj := hm.apart
      owned_canon := fun sp h => hP.canon _ (List.mem_append_right _ (inOwn h))
      owned_sep := fun sp h => ⟨(hP.pair.2.2 _ (.head _) _ (inOwn h)).symm, (hP.pair.2.2 _ (.tail _ (.head _)) _ (inOwn h)).symm⟩
      owned_code := fun sp h => (hP.pair.2.2 _ (.tail _ (.tail _ (.head _))) _ (inOwn h)).symm
      owned_nonnull := fun sp h => ?_, apart := TxPlaces.apart_of hP.pair.2.1 }
  · cases rid with
    | rodata => exact absurd rfl hr
    | stack => exact hm.stack
    | heap => exact hm.heap
    | input => exact hm.input
  · by_cases hv : ver.lowerRodataVaddr = true
    · rw [ite_eq_left hv]; exact hm.rodata hv
    · rw [ite_eq_right hv]; exact w (k := 21) (by decide)
  · cases rid with
    | rodata => exact w (k := 13) (by decide)
    | stack => exact w (k := 15) (by decide)
    | heap => exact w (k := 17) (by decide)
    | input => exact w (k := 19) (by decide)
  · cases rid with
    | rodata => exact w (k := 14) (by decide)
    | stack => exact w (k := 16) (by decide)
    | heap => exact w (k := 18) (by decide)
    | input => exact w (k := 20) (by decide)
  · cases rid with
    | rodata => exact absurd rfl hr
    | stack => exact w (k := 25) (by decide)
    | heap => exact w (k := 27) (by decide)
    | input => exact w (k := 29) (by decide)
  · cases rid with
    | rodata => exact absurd rfl hr
    | stack => exact w (k := 26) (by decide)
    | heap => exact w (k := 28) (by decide)
    | input => exact w (k := 30) (by decide)
  · have w0 := word i hi 0 8 (by decide) (by decide) (by decide)
    have w3 := word i hi 3 4 (by decide) (by decide) (by decide)
    rw [show BitVec.ofNat 64 (8 * 0) = 0#64 from rfl, BitVec.add_zero] at w0
    refine ⟨w0.trans (BitVec.setWidth_eq _), (word i hi 1 8 (by decide) (by decide) (by decide)).trans (BitVec.setWidth_eq _),
      (word i hi 2 8 (by decide) (by decide) (by decide)).trans (BitVec.setWidth_eq _), w3.trans ?_⟩
    show ((P.places.entry vm.mem i).flags.setWidth 64).setWidth 32 = _
    apply BitVec.eq_of_toNat_eq
    have := (P.places.entry vm.mem i).flags.isLt
    rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (a := (P.places.entry vm.mem i).flags.toNat) (b := 2 ^ 64) (by omega), Nat.mod_eq_of_lt this]
    rfl
  · obtain ⟨o, ho, rfl⟩ := TxPlaces.owner h
    exact hP.nonnull o ho

/-- **`txState` is a C call**, in every placement. -/
theorem txState_call (hm : TxMem ver vm.mem) (hP : P.Wf img cfg vm.mem) :
    AbiCall ver (P.env img) P.frame ra vm (txState P img ra vm) := by
  have reg : ∀ f, r f (txState P img ra vm) = r f (txBase P img ra vm) := fun f => by unfold txState; exact r_writeWords _ _ _ _ _
  have h22 : (P.env img).tramp (txState P img ra vm) = P.tramp := tx_field (k := 22) hP (by decide)
  have hd := hP.deep
  have code := hP.env.code_canon
  unfold HostSpan.canonicalLa48 la48UserLimit at code
  have code : P.code.toNat + img.size < 2 ^ 47 := code
  refine { err := ?_, ctx := ?_, link := ?_, sp := ?_, align := hP.align, wf := hP.env, room := ⟨?_, hP.room⟩, regs := ⟨fun i => ?_, ?_⟩
           memory := ⟨P.places.layout vm.mem, tx_mapped hm hP⟩
           ready := ⟨by rw [h22]; exact hP.tramp.1, by rw [h22]; exact hP.tramp.2, fun x h1 h2 => ?_⟩ }
  · rw [reg]; unfold txBase
    rw [r_of_w_different (by decide), r_of_w_different (by decide), r_of_w_different (by decide), r_of_w_different (by decide)]
    with_unfolding_all rfl
  · rw [reg]; unfold txBase
    rw [r_of_w_different (by decide), r_of_w_different (by decide), r_of_w_different (by decide), r_of_w_same]; rfl
  · rw [reg]; unfold txBase
    rw [r_of_w_different (by decide), r_of_w_different (by decide), r_of_w_same]
  · rw [reg]; unfold txBase
    rw [r_of_w_different (by decide), r_of_w_same]
  · show P.native.toNat + 192 ≤ _; omega
  · refine (tx_field (ra := ra) (k := i.val) hP (by omega)).trans ?_
    unfold txWord contextWord
    rw [ite_eq_left (by omega), ite_eq_left i.isLt]
  · exact tx_field (k := 11) hP (by decide)
  · have h1 : P.code.toNat ≤ x.toNat := h1
    have h2 : x.toNat < P.code.toNat + img.size := h2
    have hx : x = P.code + BitVec.ofNat 64 (x.toNat - P.code.toNat) := by
      apply BitVec.eq_of_toNat_eq
      rw [add_toNat (by omega)]; omega
    have hb := tx_byte (ra := ra) hP (sp := ⟨P.code, img.size⟩) (f := fun i => (img.get! i).toBitVec) (.tail _ (.tail _ (.head _)))
      hP.env.ctx_code (i := x.toNat - P.code.toNat) (show _ < img.size by omega)
    rw [← hx] at hb
    refine hb.trans ?_
    show _ = imageFrom P.code img x
    unfold imageFrom
    rw [ite_eq_left ⟨h1, h2⟩]

end

/-! ## 3. A placement for every transaction -/

/-- The image, the context and the native stack where `callEnv` has them, the regions from `2^41`, the accounts from `2^44`,
    each whole in one entry of the table. `cow` says which writable accounts are still copy-on-write. -/
def txPlacement (D : Nat) (m : GuestMem) (cow : Nat → Bool) : TxPlacement where
  code := codeAt
  ctx := ctxAt
  native := nativeAt
  nativeLen := 80 * D + 4096
  frame := frameBase D
  tramp := 0x500000#64
  places := spreadPlaces (fun
    | .rodata => BitVec.ofNat 64 (2 ^ 41) | .stack => BitVec.ofNat 64 (2 ^ 42)
    | .heap => BitVec.ofNat 64 (5 * 2 ^ 40) | .input => BitVec.ofNat 64 (6 * 2 ^ 40)) m cow
  answers := false

theorem txPlacement_wf {img : ByteArray} {cfg : AgaveConfig} {ver : Version} {m : GuestMem} (hD : cfg.maxCallDepth < 2 ^ 31) (hs : img.size < 2 ^ 31) (hm : TxMem ver m) (cow : Nat → Bool) :
    (txPlacement cfg.maxCallDepth m cow).Wf img cfg m := by
  have hn := hm.count
  have s1 : m.rodata.data.size ≤ 2 ^ 32 := hm.size .rodata
  have s2 : m.stack.data.size ≤ 2 ^ 32 := hm.size .stack
  have s3 : m.heap.data.size ≤ 2 ^ 32 := hm.size .heap
  have s4 : m.input.data.size ≤ 2 ^ 32 := hm.size .input
  have e1 : (txPlacement cfg.maxCallDepth m cow).ctx.toNat = 0x200000000 := rfl
  have e2 : (txPlacement cfg.maxCallDepth m cow).code.toNat = 0x100000000 := rfl
  have e3 : (txPlacement cfg.maxCallDepth m cow).native.toNat = 0x10000000000 := rfl
  have e4 : (txPlacement cfg.maxCallDepth m cow).nativeLen = 80 * cfg.maxCallDepth + 4096 := rfl
  have e5 : (txPlacement cfg.maxCallDepth m cow).frame.toNat = 0x10000000000 + (80 * cfg.maxCallDepth + 1024) := call_base hD
  have p1 : ((txPlacement cfg.maxCallDepth m cow).places.span m (.flat .rodata)).base.toNat = 2 ^ 41 := rfl
  have p2 : ((txPlacement cfg.maxCallDepth m cow).places.span m (.flat .stack)).base.toNat = 2 ^ 42 := rfl
  have p3 : ((txPlacement cfg.maxCallDepth m cow).places.span m (.flat .heap)).base.toNat = 5 * 2 ^ 40 := rfl
  have p4 : ((txPlacement cfg.maxCallDepth m cow).places.span m (.flat .input)).base.toNat = 6 * 2 ^ 40 := rfl
  have p5 : ((txPlacement cfg.maxCallDepth m cow).places.span m .table).base.toNat = 2 ^ 43 := rfl
  have l1 : ((txPlacement cfg.maxCallDepth m cow).places.span m (.flat .rodata)).len ≤ 2 ^ 32 := s1
  have l2 : ((txPlacement cfg.maxCallDepth m cow).places.span m (.flat .stack)).len ≤ 2 ^ 32 := s2
  have l3 : ((txPlacement cfg.maxCallDepth m cow).places.span m (.flat .heap)).len ≤ 2 ^ 32 := s3
  have l4 : ((txPlacement cfg.maxCallDepth m cow).places.span m (.flat .input)).len ≤ 2 ^ 32 := s4
  have l5 : ((txPlacement cfg.maxCallDepth m cow).places.span m .table).len ≤ 2 ^ 16 := by show 32 * m.extRegions.size ≤ _; omega
  have ext : ∀ i, i < m.extRegions.size → ((txPlacement cfg.maxCallDepth m cow).places.span m (.ext i)).base.toNat = 2 ^ 44 + i * 2 ^ 33 ∧
      ((txPlacement cfg.maxCallDepth m cow).places.span m (.ext i)).len ≤ 2 ^ 32 := fun i hi => ⟨two_pow_toNat (by omega), hm.extLen i hi⟩
  -- every owner lies between the native stack and `2^46`
  have own : ∀ o ∈ owners m, 2 ^ 41 ≤ ((txPlacement cfg.maxCallDepth m cow).places.span m o).base.toNat ∧
      ((txPlacement cfg.maxCallDepth m cow).places.span m o).base.toNat + ((txPlacement cfg.maxCallDepth m cow).places.span m o).len < 2 ^ 46 := by
    intro o ho
    cases o with
    | flat rid => cases rid <;> omega
    | table => omega
    | ext i => have := ext i (mem_owners.mp ho); have : i < m.extRegions.size := mem_owners.mp ho; omega
  refine
    { canon := ?_, apart := ?_, codeNe := show codeAt ≠ 0#64 by decide, nonnull := fun o ho _ e => ?_, align := ?_, deep := by omega, room := by omega, table := whole_table hm cow (fun _ => Nat.le_refl _) rfl fun _ _ => rfl
      tramp := ⟨show (0x500000#64 : BitVec 64) ≠ 0#64 by decide, show ¬ (0x100000000 ≤ 0x500000 ∧ _) by omega⟩ }
  · intro sp h
    unfold HostSpan.canonicalLa48 la48UserLimit
    rcases List.mem_append.mp h with h | h
    · simp only [TxPlacement.own, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl <;> dsimp only <;> omega
    · obtain ⟨o, ho, rfl⟩ := List.mem_map.mp h
      have := own o ho; omega
  · refine List.pairwise_append.mpr ⟨?_, ?_, fun a ha b hb => ?_⟩
    · simp only [TxPlacement.own, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, List.Pairwise.nil, false_implies, implies_true, and_true,
        HostSpan.disjoint]
      omega
    · refine List.pairwise_map.mpr ?_
      unfold owners
      simp only [List.pairwise_cons, List.mem_cons, List.mem_map, List.mem_range, forall_eq_or_imp, HostSpan.disjoint]
      refine ⟨⟨by omega, by omega, by omega, by omega, ?_⟩, ⟨by omega, by omega, by omega, ?_⟩, ⟨by omega, by omega, ?_⟩, ⟨by omega, ?_⟩, ?_, ?_⟩
      · rintro _ ⟨i, hi, rfl⟩; have := ext i hi; omega
      · rintro _ ⟨i, hi, rfl⟩; have := ext i hi; omega
      · rintro _ ⟨i, hi, rfl⟩; have := ext i hi; omega
      · rintro _ ⟨i, hi, rfl⟩; have := ext i hi; omega
      · rintro _ ⟨i, hi, rfl⟩; have := ext i hi; omega
      · refine List.pairwise_map.mpr (List.pairwise_lt_range.imp_of_mem fun {i j} hi hj hij => ?_)
        have := ext i (List.mem_range.mp hi)
        have := ext j (List.mem_range.mp hj)
        omega
    · obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hb
      have := own o ho
      simp only [TxPlacement.own, List.mem_cons, List.not_mem_nil, or_false] at ha
      unfold HostSpan.disjoint
      rcases ha with rfl | rfl | rfl <;> dsimp only <;> omega
  · have := (own o ho).1
    rw [e] at this
    exact absurd this (by decide)
  · unfold Aligned
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.extractLsb'_toNat, e5, Nat.shiftRight_zero]
    show _ = 0
    omega

/-- Whether the image may answer memory system calls itself changes nothing about a placement. -/
theorem TxPlacement.Wf.answering {P : TxPlacement} {img : ByteArray} {cfg : AgaveConfig} {m : GuestMem} (h : P.Wf img cfg m) (b : Bool) :
    TxPlacement.Wf { P with answers := b } img cfg m :=
  ⟨⟨h.canon, h.apart, h.codeNe, h.nonnull, h.align, h.deep, h.room, h.tramp⟩, h.table⟩

/-- The default placement disables in-image answers to memory syscalls. -/
theorem txPlacement_answers_eq_false {D : Nat} {m : GuestMem} {cow : Nat → Bool} :
    (txPlacement D m cow).answers = false := rfl

open Arm64MemRoutine Arm64Cold in
/-- At the memory front of a mapped call in the default placement, the first
    gate branches to the host helper. This stops before the host callback. -/
theorem txPlacement_host_dispatch {D : Nat} {m : GuestMem} {cow : Nat → Bool}
    {img : ByteArray} {ver : Version} {L : HostLayout} {mem : GuestMem}
    {F : Nat} {base : Arm64MemRoutine.Site} {z : Sy} {t : ArmState}
    (hver : base.ver = ver) (o : Arm64MemRoutine.At base 0 z t)
    (R : Arm64MemRoutine.Ready ver ((txPlacement D m cow).env img) L mem F z t) (hM : t.mem = z.M) :
    Arm64Cold.Go t (Arm64MemRoutine.Refused ver ((txPlacement D m cow).env img) L mem F base z) := by
  apply mem_run_host_dispatch hver o R hM
  exact txPlacement_answers_eq_false (D := D) (m := m) (cow := cow)

/-- On a real account both choices of the flag are well formed. The standard
    placement selects the host even when the account is copy-on-write. -/
theorem txPlacement_wf_false (ver : Version) :
    ∃ m : GuestMem, TxMem ver m ∧ m.extRegions.size = 1 ∧ (m.extRegions[0]!).data.size = 1 ∧
      let cfg := AgaveConfig.forVersion ver
      let P := txPlacement cfg.maxCallDepth m (fun _ => true)
      let img : ByteArray := ⟨#[0xc0, 0x03, 0x5f, 0xd6]⟩
      0 < img.size ∧ P.Wf img cfg m ∧ P.answers = false ∧
      ∃ Q : TxPlacement, Q = { P with answers := true } ∧ Q.Wf img cfg m ∧ Q.answers = true := by
  obtain ⟨m, hm, hc, hl⟩ := X64EntryLive.one_byte_txMem ver
  let cfg := AgaveConfig.forVersion ver
  let img : ByteArray := ⟨#[0xc0, 0x03, 0x5f, 0xd6]⟩
  have h := txPlacement_wf (cfg := cfg) (show 64 < 2 ^ 31 by decide)
    (img := img) (show 4 < 2 ^ 31 by decide) hm (fun _ => true)
  exact ⟨m, hm, hc, hl, Nat.succ_pos 3, h, txPlacement_answers_eq_false (D := cfg.maxCallDepth) (m := m) (cow := fun _ => true), _, rfl, h.answering true, rfl⟩

#trjitt_verify_axioms txPlacement_wf_false
#trjitt_verify_axioms txPlacement_answers_eq_false
#trjitt_verify_axioms txPlacement_host_dispatch
#trjitt_verify_axioms tx_mapped
#trjitt_verify_axioms txState_call
#trjitt_verify_axioms txPlacement_wf

end Trjitt.Backend.Arm64ProgramSim

/-! ## 4. Runs -/

namespace Trjitt.Backend.Arm64ProgramWitness

open Trjitt.Sbpf Trjitt.Ir Trjitt.Tactics.FrameSpec Trjitt.SvmSyscalls
open Trjitt.Emit.Arm64BranchFrames
open Trjitt.Backend Trjitt.Backend.Arm64Emit Trjitt.Backend.Arm64Driver Trjitt.Backend.Arm64Relocation
open Trjitt.Backend.Arm64ProgramSim Trjitt.Backend.Arm64HostOracle Trjitt.Backend.Arm64SlowMem Trjitt.Backend.Arm64CoverCheck
open Trjitt.Backend.Arm64Cold (cold_served)
open Trjitt.Backend.Arm64MemCallProofs (AtWord)
open Trjitt.Backend.X64HostOracle (HostSide)

/-- The start states: a transaction's memory, eleven registers. All contents are free. -/
structure TxBegins (ir : PackedIrProg) (vm : VmState) : Prop where
  entry : EntryState ir vm
  mem   : TxMem ir.version vm.mem

/-- On return the caller sees the guest's meter and halt PC (including on `outOfCompute`).
    Status agrees except that `syscallAbort` requires only a nonzero status. Only `ok` guarantees r0
    and final memory (`HostReads`). For `outOfCompute` with positive units the step bound may
    have expired and no machine return is required. In-image answers require `BuiltinMem`. -/
def TxRunsMemAt (P : TxPlacement) (ver : Version) (img : ByteArray) {sys : SyscallHandler} (hsys : MemorySyscalls sys) (hmem : P.answers = true → MemSyscalls.BuiltinMem sys) (ra : BitVec 64)
    (vm : VmState) (code : ExitCode) (vmF : VmState) : Prop :=
  ∃ hw : EnvWf (P.env img), (∃ (k : Nat) (m' : ArmState × HostSide), 1 ≤ k ∧
    StepN (oracleMachine (memoryHost ver (P.env img) hw hsys hmem)) k (txState P img ra vm, .of vm) m' ∧
    Observed (P.env img).ctx (P.frame + 192#64) ra code vmF m'.1 ∧ (code = .ok → HostReads (P.env img) vmF.mem m'.1)) ∨ (code = .outOfCompute ∧ ¬ vmF.cu ≤ 0)

/-- `TxRunsMemAt` for the image of a plan, in the placement that serves every transaction. -/
def TxRunsMem (ir : PackedIrProg) (plan : MachPlan) {sys : SyscallHandler} (hsys : MemorySyscalls sys) (cow : Nat → Bool) (ra : BitVec 64)
    (vm : VmState) (code : ExitCode) (vmF : VmState) : Prop :=
  TxRunsMemAt (txPlacement ir.cfg.maxCallDepth vm.mem cow) ir.version (compileArm64 ir plan).code hsys (by simp [txPlacement_answers_eq_false]) ra vm code vmF

variable {ir : PackedIrProg} {plan : MachPlan}

/-- A syscall that may write memory never halts with `ok`. -/
theorem memorySyscalls_notOk {sys : SyscallHandler} (hsys : MemorySyscalls sys) : SyscallsNotOk sys := fun hash vm vm' hr h => by
  have q := hsys.writes hash vm hr
  rw [h] at q
  exact q.1 rfl

/-- What the whole-program theorems ask of a placement. -/
theorem tx_setting {P : TxPlacement} {m : GuestMem} (hC : Covered ir plan) (hP : P.Wf (compileArm64 ir plan).code ir.cfg m) {sys : SyscallHandler} (hsys : MemorySyscalls sys) (hmem : P.answers = true → MemSyscalls.BuiltinMem sys)
    (hwf : TargetSyscallWf sys) (hw : EnvWf (P.env (compileArm64 ir plan).code)) :
    Setting ir plan (memoryHost ir.version (P.env (compileArm64 ir plan).code) hw hsys hmem) P.code P.frame :=
  { cov := hC, serves := memoryHost_serves _ _ _ hsys hmem, img := by rw [← compiled_image]; exact hP.image, wf := hw, room := hP.room
    deep := fun _ => hP.deep
    place := fun _ => ⟨hP.codeNe, by
      have c := hw.code_canon
      unfold Trjitt.Emit.MemAndCallSim.HostSpan.canonicalLa48 Trjitt.Emit.MemAndCallSim.la48UserLimit at c
      have c : P.code.toNat + _ < 2 ^ 47 := c
      omega⟩
    sysWf := hwf }

/-- **Every covered program, on every transaction, in every placement**, with the final memory, once its cold paths are served. -/
theorem whole_tx_run_mem_at {W : PackedIrState → ArmState → Prop} (hC : Covered ir plan)
    {sys : SyscallHandler} (hsys : MemorySyscalls sys) (hwf : TargetSyscallWf sys) (ra : BitVec 64) {P : TxPlacement} (hmem : P.answers = true → MemSyscalls.BuiltinMem sys)
    (cold : ∀ hw : EnvWf (P.env (compileArm64 ir plan).code),
      ColdTo (ObservedMem (P.env (compileArm64 ir plan).code) (P.frame + 192#64) ra) ir plan (memoryHost ir.version _ hw hsys hmem) P.code (P.frame + 192#64) ra P.frame W)
    (fuel : Nat) {vm vmF : VmState} {code : ExitCode} (hP : P.Wf (compileArm64 ir plan).code ir.cfg vm.mem) (S : TxBegins ir vm) (hF : HasFrames ir → StackIn ir vm)
    (hrun : packedSemantics.runFuel ir sys fuel vm = .halt code vmF) : TxRunsMemAt P ir.version (compileArm64 ir plan).code hsys hmem ra vm code vmF := by
  have C := txState_call (ra := ra) S.mem hP
  exact ⟨hP.env, Or.imp_left (fun ⟨k, m', h1, h2, h3, h4⟩ => ⟨k, m', h1, h2, h3, fun e => (h4 e).1⟩) (covered_run_mem (sp := P.frame + 192#64) (ra := ra) (tx_setting hC hP hsys hmem hwf hP.env) (cold hP.env) fuel
    (m := (txState P _ ra vm, .of vm)) S.entry S.entry.regsWf rfl hF C.sp (by rw [← compiled_image]; exact tx_at hP) C hrun)⟩

/-- **Every checked program, on every transaction, in every placement**, with the final memory. -/
theorem checked_tx_run_mem_at (hC : Covered ir plan)
    {sys : SyscallHandler} (hsys : MemorySyscalls sys) (hwf : TargetSyscallWf sys)
    (ra : BitVec 64) {P : TxPlacement} (hmem : P.answers = true → MemSyscalls.BuiltinMem sys) (fuel : Nat) {vm vmF : VmState} {code : ExitCode} (hP : P.Wf (compileArm64 ir plan).code ir.cfg vm.mem)
    (S : TxBegins ir vm) (hF : HasFrames ir → StackIn ir vm)
    (hrun : packedSemantics.runFuel ir sys fuel vm = .halt code vmF) : TxRunsMemAt P ir.version (compileArm64 ir plan).code hsys hmem ra vm code vmF :=
  whole_tx_run_mem_at (W := Arm64Cold.InText ir plan (P.env (compileArm64 ir plan).code) P.code (P.frame + 192#64) ra P.frame) hC hsys hwf ra hmem
    (fun hw => cold_served (tx_setting hC hP hsys hmem hwf hw) endsMem) fuel hP S hF hrun

/-- **Every checked program with a small image, on every transaction**, with the final memory. -/
theorem checked_tx_run_mem (hC : Covered ir plan)
    (hs : (compileArm64 ir plan).code.size < 2 ^ 31) {sys : SyscallHandler} (hsys : MemorySyscalls sys) (hwf : TargetSyscallWf sys)
    (ra : BitVec 64) (cow : Nat → Bool) (fuel : Nat) {vm vmF : VmState} {code : ExitCode} (S : TxBegins ir vm) (hF : HasFrames ir → StackIn ir vm)
    (hrun : packedSemantics.runFuel ir sys fuel vm = .halt code vmF) : TxRunsMem ir plan hsys cow ra vm code vmF :=
  checked_tx_run_mem_at hC hsys hwf ra (by simp [txPlacement_answers_eq_false]) fuel (txPlacement_wf hC.wf.callDepth_lt hs S.mem cow) S hF hrun

/-- **A checked program with the built-in Solana syscalls**, with the final memory, for every configuration of them. -/
theorem solana_tx_run_mem (hC : Covered ir plan)
    (hs : (compileArm64 ir plan).code.size < 2 ^ 31) (c : SyscallCfg)
    (ra : BitVec 64) (cow : Nat → Bool) (fuel : Nat) {vm vmF : VmState} {code : ExitCode} (S : TxBegins ir vm) (hF : HasFrames ir → StackIn ir vm)
    (hrun : packedSemantics.runFuel ir (solanaBuiltinSyscallHandler c) fuel vm = .halt code vmF) :
    TxRunsMem ir plan (solanaBuiltin_memorySyscalls c) cow ra vm code vmF :=
  checked_tx_run_mem hC hs _ (solanaBuiltin_targetWf c) ra cow fuel S hF hrun

/-- **Every verified program without the optimizer, on every transaction**, against the reference interpreter. No block and no instruction
    is evaluated; `arm64FitsB` is about the entry and the emitted image. -/
theorem lifted_universal_tx_run_mem {ver : Version} {text : ByteArray} {entry : Nat} {prog : VerifiedProgram}
    (verified : verifyProgramWithConfig ver text entry (.forVersion ver) = .ok prog) (hsz : text.size / 8 < 2 ^ 23)
    (hfits : arm64FitsB (liftVerifiedProgramWithRaw prog text) = true) (c : SyscallCfg) (ra : BitVec 64)
    (cow : Nat → Bool) (fuel : Nat) {vm vmF : VmState} {code : ExitCode} (S : TxBegins (liftVerifiedProgramWithRaw prog text) vm)
    (hF : HasFrames (liftVerifiedProgramWithRaw prog text) → StackIn (liftVerifiedProgramWithRaw prog text) vm)
    (hrun : Sbpf.runFuel prog (solanaBuiltinSyscallHandler c) fuel vm = .halt code vmF) :
    TxRunsMem (liftVerifiedProgramWithRaw prog text) (X64PlannerCover.planOf (liftVerifiedProgramWithRaw prog text)) (solanaBuiltin_memorySyscalls c) cow ra vm code vmF :=
  checked_tx_run_mem (lifted_covered verified hsz hfits) (image_fits (by unfold arm64FitsB at hfits; exact (Bool.and_eq_true_iff.mp hfits).2)) _ (solanaBuiltin_targetWf c) ra cow fuel S hF
    ((verifyProgramWithConfig_liftWithRaw_eq_sbpf ver text entry (.forVersion ver) prog verified (by omega) _ fuel vm).trans hrun)

/-- What an optimizer pass keeps of a run is all of it that the caller sees. -/
theorem TxRunsMemAt.congr {P : TxPlacement} {ver : Version} {img : ByteArray} {sys : SyscallHandler} {hsys : MemorySyscalls sys} {hmem : P.answers = true → MemSyscalls.BuiltinMem sys} {ra : BitVec 64} {vm vmF vmF' : VmState} {code : ExitCode}
    (h : TxRunsMemAt P ver img hsys hmem ra vm code vmF) (hpc : vmF'.pc = vmF.pc) (hcu : vmF'.cu = vmF.cu) (hm : vmF'.mem = vmF.mem) (hr : code = .ok → vmF'.getReg 0 = vmF.getReg 0) :
    TxRunsMemAt P ver img hsys hmem ra vm code vmF' := by
  obtain ⟨hw, ⟨k, m', h1, h2, h3, h4⟩ | ⟨h1, h2⟩⟩ := h
  · exact ⟨hw, .inl ⟨k, m', h1, h2, ⟨h3.err, h3.pc, h3.sp, h3.exit, h3.abort, by rw [hcu]; exact h3.cu, by rw [hpc]; exact h3.halt, fun e => by rw [hr e]; exact h3.r0 e⟩, fun e => by rw [hm]; exact h4 e⟩⟩
  · exact ⟨hw, .inr ⟨h1, by rw [hcu]; exact h2⟩⟩

#trjitt_verify_axioms whole_tx_run_mem_at
#trjitt_verify_axioms checked_tx_run_mem_at
#trjitt_verify_axioms checked_tx_run_mem
#trjitt_verify_axioms solana_tx_run_mem

end Trjitt.Backend.Arm64ProgramWitness
