import Trjitt.Decompile.HigherOrderCF
import Trjitt.Decompile.Tlv
import Trjitt.Decompile.TokenAccount
import Trjitt.Decompile.Token2022Static

/-!
# Spatial Account-Slice Framing & Compositional Token-2022 TLV Extension Algebra

Combines byte-local views with an algebra of extension handlers for use
with the certified account layouts.

1. **Spatial Byte-Slice Views & Frame Algebra**:
   * `ByteDom := Nat → Prop`, `SpanDom off len`, `Disjoint A B`.
   * `DependsOnly dom P` and `FrameInvariant touched R` formalize exact byte-level locality
     and frame preservation.
   * `SliceView off len P` and `SpatialSlice` form a separating-conjunction algebra (`★`)
     with commutativity, associativity, write-framing (`FrameInvariant.writeBytesLE`),
     CPI/syscall framing (`FrameInvariant.within_input`), and a **Higher-Order Spatial Frame
     Rule for `WP` / `WPn`** (`WPn.frame_input`, `WP.frame_input`).
   * `AccountSlice hdr dataLen` frames arbitrary-offset serialized Solana accounts without
     fixing account count or byte length.
   * **Mainnet Token-2022 CPS + Spatial-Frame Lifting**: lifts `Token2022Cert.transferChecked_ata170`
     and `Token2022Cert.transferChecked_kyc_permanent_delegate` into higher-order framed `WPn`
     with automatic framing of arbitrary disjoint slices (trailing accounts, extensions, etc.).

2. **Higher-Order Compositional Token-2022 TLV Extension Algebra (`TlvFold`)**:
   * Decodes any `[data + 166 .. data + dataLen)` region into `List TlvSpan` / `List TlvRecord`
     with an inductive specification `TlvRegion` proved deterministic (`TlvRegion.unique`) and
     sound (`parseTlvSpans_sound`).
   * **Exact Bridge to `Tlv.lean`**: proves `TlvRegion.firstFee_of_find` and
     `TlvRegion.findWithheld_agrees`, connecting the algebraic TLV fold directly to
     `Token2022.FirstFee` and `Token2022.findWithheld`.
   * **Higher-Order `tlvFold`**: proves list-append homomorphism (`tlvFold_append`), parallel
     handler product (`tlvFold_product`), and **permutation / order-independence**
     (`tlvFold_perm`) for commuting extension algebras.
   * **Modular 1-Record Handlers** for `ImmutableOwner`, `TransferFeeConfig`,
     `TransferFeeAmount`, `CpiGuard`, `MemoTransfer`, `PermanentDelegate`,
     `DefaultAccountState`, and `TransferHook`, composed into `ExtState` with machine-checked
     commutativity and order-independence.
   * **Multi-Extension Concrete Demonstration**: proves on concrete multi-extension buffers
     (`ImmutableOwner` + `TransferFeeAmount` + `CpiGuard` in two distinct permutations) that
     both orderings fold to identical `ExtState`, satisfy `Token2022.FirstFee`, and preserve
     all sibling extensions and disjoint slices when crediting withheld fees.
-/

namespace Trjitt.Decompile.TlvAlgebra
open Sbpf Layout HigherOrderCF Contract Token2022 Token2022Static SvmSyscalls

/-! ## Part 1: Spatial Byte-Slice Views, Lenses & Separating Frame Algebra -/

/-- A predicate on physical byte offsets inside a `ByteArray`. -/
abbrev ByteDom := Nat → Prop

/-- Contiguous byte span `[off, off + len)`. -/
def SpanDom (off len : Nat) : ByteDom := fun i => off ≤ i ∧ i < off + len

/-- Two byte domains have no offset in common. -/
def Disjoint (A B : ByteDom) : Prop := ∀ i, A i → ¬B i

theorem Disjoint.symm {A B : ByteDom} (h : Disjoint A B) : Disjoint B A :=
  fun i hb ha => h i ha hb

theorem Disjoint.span_of_le {o₁ l₁ o₂ l₂ : Nat} (h : o₁ + l₁ ≤ o₂ ∨ o₂ + l₂ ≤ o₁) :
    Disjoint (SpanDom o₁ l₁) (SpanDom o₂ l₂) := by
  intro i h₁ h₂
  unfold SpanDom at h₁ h₂
  omega

/-- `P` depends only on the size of the buffer and byte values within `dom`. -/
def DependsOnly (dom : ByteDom) (P : ByteArray → Prop) : Prop :=
  ∀ b₁ b₂, b₁.size = b₂.size → (∀ i, dom i → b₁.get! i = b₂.get! i) → P b₁ → P b₂

/-- `R` is invariant under arbitrary size-preserving rewrites confined to `touched`. -/
def FrameInvariant (touched : ByteDom) (R : ByteArray → Prop) : Prop :=
  ∀ b₁ b₂, b₁.size = b₂.size → (∀ i, ¬touched i → b₁.get! i = b₂.get! i) → R b₁ → R b₂

theorem DependsOnly.to_frameInvariant {dom touched : ByteDom} {R : ByteArray → Prop}
    (hloc : DependsOnly dom R) (hdisj : Disjoint dom touched) :
    FrameInvariant touched R :=
  fun b₁ b₂ hsz hkeep hr =>
    hloc b₁ b₂ hsz (fun i hd => hkeep i (hdisj i hd)) hr

theorem FrameInvariant.mono {t₁ t₂ : ByteDom} {R : ByteArray → Prop}
    (hsub : ∀ i, t₁ i → t₂ i) (h : FrameInvariant t₂ R) : FrameInvariant t₁ R :=
  fun b₁ b₂ hsz hkeep hr =>
    h b₁ b₂ hsz (fun i hnt => hkeep i (fun ht₁ => hnt (hsub i ht₁))) hr

theorem FrameInvariant.and {t : ByteDom} {R₁ R₂ : ByteArray → Prop}
    (h₁ : FrameInvariant t R₁) (h₂ : FrameInvariant t R₂) :
    FrameInvariant t (fun b => R₁ b ∧ R₂ b) :=
  fun b₁ b₂ hsz hkeep ⟨r₁, r₂⟩ => ⟨h₁ b₁ b₂ hsz hkeep r₁, h₂ b₁ b₂ hsz hkeep r₂⟩

/-- A localized view over a single contiguous byte slice `[off, off + len)`. -/
structure SliceView (off len : Nat) (P : ByteArray → Prop) : Prop where
  isLocal : DependsOnly (SpanDom off len) P

/-- A general spatial slice assertion bundling its byte domain, predicate, and locality proof. -/
structure SpatialSlice where
  dom : ByteDom
  pred : ByteArray → Prop
  isLocal : DependsOnly dom pred

namespace SpatialSlice

def emp : SpatialSlice where
  dom := fun _ => False
  pred := fun _ => True
  isLocal := fun _ _ _ _ _ => trivial

def ofSliceView {off len : Nat} {P : ByteArray → Prop} (v : SliceView off len P) : SpatialSlice where
  dom := SpanDom off len
  pred := P
  isLocal := v.isLocal

/-- Separating conjunction `A ★ B`: disjoint domains whose predicates hold simultaneously. -/
def sep (A B : SpatialSlice) : SpatialSlice where
  dom := fun i => A.dom i ∨ B.dom i
  pred := fun b => Disjoint A.dom B.dom ∧ A.pred b ∧ B.pred b
  isLocal := fun b₁ b₂ hsz heq ⟨hdisj, ha, hb⟩ =>
    ⟨hdisj,
     A.isLocal b₁ b₂ hsz (fun i hi => heq i (.inl hi)) ha,
     B.isLocal b₁ b₂ hsz (fun i hi => heq i (.inr hi)) hb⟩

theorem sep_comm_pred (A B : SpatialSlice) (b : ByteArray) :
    (sep A B).pred b ↔ (sep B A).pred b :=
  ⟨fun ⟨hd, ha, hb⟩ => ⟨hd.symm, hb, ha⟩, fun ⟨hd, hb, ha⟩ => ⟨hd.symm, ha, hb⟩⟩

theorem sep_assoc_pred (A B C : SpatialSlice) (b : ByteArray) :
    (sep (sep A B) C).pred b ↔ (sep A (sep B C)).pred b := by
  constructor
  · intro ⟨hABC, ⟨hAB, ha, hb⟩, hc⟩
    refine ⟨fun i ha' hbc => ?_, ha, ⟨fun i hb' hc' => hABC i (.inr hb') hc', hb, hc⟩⟩
    rcases hbc with hb' | hc'
    · exact hAB i ha' hb'
    · exact hABC i (.inl ha') hc'
  · intro ⟨hABC, ha, ⟨hBC, hb, hc⟩⟩
    refine ⟨fun i hab hc' => ?_, ⟨fun i ha' hb' => hABC i ha' (.inl hb'), ha, hb⟩, hc⟩
    rcases hab with ha' | hb'
    · exact hABC i ha' (.inr hc')
    · exact hBC i hb' hc'

theorem frameInvariant_of_disjoint (S : SpatialSlice) {touched : ByteDom}
    (hdisj : Disjoint S.dom touched) : FrameInvariant touched S.pred :=
  S.isLocal.to_frameInvariant hdisj

end SpatialSlice

/-! ## Framing Byte Writes, Contracts, and Higher-Order `WP` -/

theorem FrameInvariant.writeBytesLE {off : Nat} {w : MemWidth} {val : UInt64}
    {R : ByteArray → Prop}
    (hinv : FrameInvariant (SpanDom off w.bytes.toNat) R)
    {b : ByteArray} (hr : R b) :
    R (Sbpf.writeBytesLE b off w val) := by
  refine hinv b (Sbpf.writeBytesLE b off w val) (writeBytesLE_size b off w val).symm (fun i hi => ?_) hr
  have hout : i < off ∨ off + w.bytes.toNat ≤ i := by
    unfold SpanDom at hi; omega
  exact (Ir.writeBytesLE_get!_out b off i w val hout).symm

theorem FrameInvariant.within_input {e : Effects} {s t : VmState}
    (hw : Within e s t) {R : ByteArray → Prop}
    (hinv : FrameInvariant e.writes.input R) (hr : R s.mem.input.data) :
    R t.mem.input.data :=
  hinv s.mem.input.data t.mem.input.data hw.layout.2.2.2.2.1
    (fun i hi => (hw.input i hi).symm) hr

/-- **Higher-Order Spatial Frame Rule for `WPn`**: any input-buffer predicate `R` framed
outside `touched` passes straight through any `WPn` whose halting states preserve bytes outside
`touched`. -/
theorem WPn.frame_input {p : VerifiedProgram} {sys : SyscallHandler} {k : Nat}
    {touched : ByteDom} {Φ : Post} {s : VmState}
    (hwp : WPn p sys k (fun c s' =>
      s'.mem.input.data.size = s.mem.input.data.size ∧
      (∀ i, ¬touched i → s'.mem.input.data.get! i = s.mem.input.data.get! i) ∧
      Φ c s') s)
    {R : ByteArray → Prop} (hinv : FrameInvariant touched R) (hr : R s.mem.input.data) :
    WPn p sys k (fun c s' => Φ c s' ∧ R s'.mem.input.data) s :=
  hwp.mono fun _ _ ⟨hsz, hkeep, hφ⟩ =>
    ⟨hφ, hinv s.mem.input.data _ hsz.symm (fun i hi => (hkeep i hi).symm) hr⟩

/-- **Higher-Order Spatial Frame Rule for `WP`**: arbitrary frame predicates `R` outside
`touched` pass straight through the continuation `Φ`. -/
theorem WP.frame_input {p : VerifiedProgram} {sys : SyscallHandler}
    {touched : ByteDom} {Φ : Post} {s : VmState}
    (hwp : WP p sys (fun c s' =>
      s'.mem.input.data.size = s.mem.input.data.size ∧
      (∀ i, ¬touched i → s'.mem.input.data.get! i = s.mem.input.data.get! i) ∧
      Φ c s') s)
    {R : ByteArray → Prop} (hinv : FrameInvariant touched R) (hr : R s.mem.input.data) :
    WP p sys (fun c s' => Φ c s' ∧ R s'.mem.input.data) s := by
  obtain ⟨k, hwpn⟩ := hwp
  exact ⟨k, WPn.frame_input hwpn hinv hr⟩

/-! ## Arbitrary-Offset Account-Slice Lenses (Zero Hardcoded Layout) -/

/-- Byte domain of a serialized non-duplicate Solana account at arbitrary header `hdr` with
data length `dataLen`: covers its 88-byte header, `dataLen` data bytes, 10240-byte growth
allowance, alignment padding, and 8-byte rent epoch (`[hdr, Layout.after hdr dataLen)`). -/
def AccountDom (hdr dataLen : Nat) : ByteDom :=
  SpanDom hdr (Layout.after hdr dataLen - hdr)

/-- Byte domain of an account's 165-byte SPL Token base region (`[hdr + 88, hdr + 88 + 165)`). -/
def TokenBaseDom (hdr : Nat) : ByteDom :=
  SpanDom (Layout.data hdr) 165

/-- Byte domain of an account's Token-2022 TLV extension region (`[hdr + 88 + 166, hdr + 88 + dataLen)`). -/
def AccountTlvDom (hdr dataLen : Nat) : ByteDom :=
  SpanDom (Layout.data hdr + 166) (dataLen - 166)

theorem AccountDom.disjoint_of_ordered {h₁ l₁ h₂ l₂ : Nat}
    (hord : Layout.after h₁ l₁ ≤ h₂) :
    Disjoint (AccountDom h₁ l₁) (AccountDom h₂ l₂) := by
  unfold AccountDom SpanDom
  intro i hi₁ hi₂
  have h1 : h₁ ≤ Layout.after h₁ l₁ := by unfold Layout.after Layout.data; omega
  omega

theorem TokenBaseDom.disjoint_tlv (hdr dataLen : Nat) :
    Disjoint (TokenBaseDom hdr) (AccountTlvDom hdr dataLen) :=
  Disjoint.span_of_le (Or.inl (by omega))

/-- Reading `readU16LE`, `readU32LE`, `readU64LE`, or `Token.readAccount` depends only on its
exact byte span. -/
theorem readU16LE_eq_of_eq {b₁ b₂ : ByteArray} {off : Nat}
    (h : ∀ i, SpanDom off 2 i → b₁.get! i = b₂.get! i) :
    readU16LE b₁ off = readU16LE b₂ off := by
  unfold readU16LE
  rw [h off ⟨by omega, by omega⟩, h (off + 1) ⟨by omega, by omega⟩]

theorem readU32LE_eq_of_eq {b₁ b₂ : ByteArray} {off : Nat}
    (h : ∀ i, SpanDom off 4 i → b₁.get! i = b₂.get! i) :
    readU32LE b₁ off = readU32LE b₂ off := by
  unfold readU32LE
  rw [h off ⟨by omega, by omega⟩, h (off + 1) ⟨by omega, by omega⟩,
      h (off + 2) ⟨by omega, by omega⟩, h (off + 3) ⟨by omega, by omega⟩]

theorem readU64LE_eq_of_eq {b₁ b₂ : ByteArray} {off : Nat}
    (h : ∀ i, SpanDom off 8 i → b₁.get! i = b₂.get! i) :
    readU64LE b₁ off = readU64LE b₂ off := by
  unfold readU64LE
  rw [readU32LE_eq_of_eq (fun i hi => h i ⟨by unfold SpanDom at hi; omega, by unfold SpanDom at hi; omega⟩),
      readU32LE_eq_of_eq (fun i hi => h i ⟨by unfold SpanDom at hi; omega, by unfold SpanDom at hi; omega⟩)]

theorem readKey_eq_of_eq {b₁ b₂ : ByteArray} {off : Nat}
    (h : ∀ i, SpanDom off 32 i → b₁.get! i = b₂.get! i) :
    Token.readKey b₁ off = Token.readKey b₂ off := by
  unfold Token.readKey
  congr 1
  · exact readU64LE_eq_of_eq fun i hi => h i ⟨by unfold SpanDom at hi; omega, by unfold SpanDom at hi; omega⟩
  · exact readU64LE_eq_of_eq fun i hi => h i ⟨by unfold SpanDom at hi; omega, by unfold SpanDom at hi; omega⟩
  · exact readU64LE_eq_of_eq fun i hi => h i ⟨by unfold SpanDom at hi; omega, by unfold SpanDom at hi; omega⟩
  · exact readU64LE_eq_of_eq fun i hi => h i ⟨by unfold SpanDom at hi; omega, by unfold SpanDom at hi; omega⟩

theorem readAccount_eq_of_eq {b₁ b₂ : ByteArray} {off : Nat}
    (h : ∀ i, SpanDom off 165 i → b₁.get! i = b₂.get! i) :
    Token.readAccount b₁ off = Token.readAccount b₂ off := by
  unfold Token.readAccount
  have hspan : ∀ d l, d + l ≤ 165 → ∀ i, SpanDom (off + d) l i → b₁.get! i = b₂.get! i :=
    fun d l hdl i hi => h i ⟨by unfold SpanDom at hi; omega, by unfold SpanDom at hi; omega⟩
  congr 1
  · exact readKey_eq_of_eq (by simpa using hspan 0 32 (by omega))
  · exact readKey_eq_of_eq (hspan 32 32 (by omega))
  · exact readU64LE_eq_of_eq (hspan 64 8 (by omega))
  · exact readU32LE_eq_of_eq (hspan 72 4 (by omega))
  · exact readKey_eq_of_eq (hspan 76 32 (by omega))
  · exact h (off + 108) ⟨by omega, by omega⟩
  · exact readU32LE_eq_of_eq (hspan 109 4 (by omega))
  · exact readU64LE_eq_of_eq (hspan 113 8 (by omega))
  · exact readU64LE_eq_of_eq (hspan 121 8 (by omega))
  · exact readU32LE_eq_of_eq (hspan 129 4 (by omega))
  · exact readKey_eq_of_eq (hspan 133 32 (by omega))

/-- Any predicate on `Token.readAccount b (Layout.data hdr)` is a localized `SliceView`
over `TokenBaseDom hdr`, hence automatically framed against any TLV or sibling-account write. -/
theorem tokenAccountSliceView (hdr : Nat) (Q : Token.Account → Prop) :
    SliceView (Layout.data hdr) 165 (fun b => Q (Token.readAccount b (Layout.data hdr))) :=
  ⟨fun b₁ b₂ _ heq hq => by
    change Q (Token.readAccount b₂ (Layout.data hdr))
    rw [← readAccount_eq_of_eq heq]
    exact hq⟩

/-! ## Lifting Mainnet `Token2022Cert` Theorems into Higher-Order Spatial-Framed `WPn` -/

/-- Exact byte footprint touched by `Token2022.credited b 0`: the four 4-byte original-length
header stamps and the two 8-byte source/destination balance words. -/
def t22TransferTouched (b : ByteArray) : ByteDom := fun j =>
  SpanDom (first + 4) 4 j ∨
  SpanDom ((Token2022.fields b).mint + 4) 4 j ∨
  SpanDom ((Token2022.fields b).dest + 4) 4 j ∨
  SpanDom ((Token2022.fields b).auth + 4) 4 j ∨
  SpanDom Token2022.src 8 j ∨
  SpanDom (Token2022.dst (Token2022.fields b)) 8 j

theorem credited_size (b : ByteArray) (fee : UInt64) :
    (Token2022.credited b fee).size = b.size := by
  unfold Token2022.credited Token2022.settle Token2022.stamp write64
  simp only [writeBytesLE_size]

theorem credited_frame_invariant (b : ByteArray) {R : ByteArray → Prop}
    (hinv : FrameInvariant (t22TransferTouched b) R) (hr : R b) :
    R (Token2022.credited b 0) := by
  refine hinv b (Token2022.credited b 0) (credited_size b 0).symm (fun j hj => ?_) hr
  have hnot : ¬inSpan (first + 4) 4 j ∧ ¬inSpan ((Token2022.fields b).mint + 4) 4 j ∧
      ¬inSpan ((Token2022.fields b).dest + 4) 4 j ∧ ¬inSpan ((Token2022.fields b).auth + 4) 4 j ∧
      ¬within64 Token2022.src j ∧ ¬within64 (Token2022.dst (Token2022.fields b)) j := by
    unfold t22TransferTouched SpanDom at hj
    unfold inSpan within64
    omega
  exact (credited_untouched b j hnot.1 hnot.2.1 hnot.2.2.1 hnot.2.2.2.1 hnot.2.2.2.2.1
    hnot.2.2.2.2.2).symm

/-- **Higher-Order Spatial-Framed CPS Lift of `Token2022Cert.transferChecked_ata170`**:
quantified over ANY continuation `Φ` and ANY spatial frame predicate `R` outside
`t22TransferTouched b` (covering all trailing accounts, extension bytes, and untouched headers). -/
theorem transferChecked_ata170_wp {elf b : ByteArray} (c : Token2022Cert elf)
    (srcImm dstImm : Bool) (hpre : Ata170Pre srcImm dstImm b)
    {sc : SyscallCfg} (hvm : sc.vm = c.prog.cfg)
    (cu : Int64) (hbud : (ataCu srcImm dstImm : Int) ≤ cu.toInt)
    {Φ : Post} {R : ByteArray → Prop}
    (hinv : FrameInvariant (t22TransferTouched b) R) (hr : R b)
    (hcont : ∀ out, out.getReg 0 = 0 →
      out.cu.toInt = cu.toInt - (ataCu srcImm dstImm : Int) →
      Token2022.Balances b out.mem.input.data (Token2022.fields b) 0 →
      out.mem.input.data = Token2022.credited b 0 →
      R out.mem.input.data → Φ .ok out) :
    WPn c.prog (solanaBuiltinSyscallHandler sc) (ataSteps srcImm dstImm) Φ
      (MainnetBench.scenarioVm c.image c.prog b cu) := by
  obtain ⟨out, hrun, hr0, hcu, hbal, himg⟩ :=
    c.transferChecked_ata170 srcImm dstImm hpre hvm cu 0 hbud
  rw [Nat.add_zero] at hrun
  have hr' : R out.mem.input.data := by
    rw [himg]
    exact credited_frame_invariant b hinv hr
  exact WPn.of_runFuel_ok hrun (hcont out hr0 hcu hbal himg hr')

/-- **Higher-Order Spatial-Framed CPS Lift of `Token2022Cert.transferChecked_kyc_permanent_delegate`**:
automatically frames any extension / trailing-account predicate `R` outside `t22TransferTouched b`. -/
theorem transferChecked_kyc_perm_wp {elf b : ByteArray} (c : Token2022Cert elf)
    (hpre : KycAta170Pre true b)
    {sc : SyscallCfg} (hvm : sc.vm = c.prog.cfg)
    (cu : Int64) (hbud : (3011 : Int) ≤ cu.toInt)
    {Φ : Post} {R : ByteArray → Prop}
    (hinv : FrameInvariant (t22TransferTouched b) R) (hr : R b)
    (hcont : ∀ out, out.getReg 0 = 0 →
      out.cu.toInt = cu.toInt - 3011 →
      Token2022.Balances b out.mem.input.data (Token2022.fields b) 0 →
      out.mem.input.data = Token2022.credited b 0 →
      R out.mem.input.data → Φ .ok out) :
    WPn c.prog (solanaBuiltinSyscallHandler sc) 2871 Φ
      (MainnetBench.scenarioVm c.image c.prog b cu) := by
  obtain ⟨out, hrun, hr0, hcu, hbal, himg⟩ :=
    c.transferChecked_kyc_permanent_delegate hpre hvm cu 0 hbud
  rw [Nat.add_zero] at hrun
  have hr' : R out.mem.input.data := by
    rw [himg]
    exact credited_frame_invariant b hinv hr
  exact WPn.of_runFuel_ok hrun (hcont out hr0 hcu hbal himg hr')

/-! ## Part 2: Higher-Order Compositional Token-2022 TLV Extension Algebra (`TlvFold`) -/

/-- Token-2022 `ExtensionType` wire tags (`spl-token-2022`). -/
abbrev EXT_UNINITIALIZED         : UInt16 := 0
abbrev EXT_TRANSFER_FEE_CONFIG   : UInt16 := 1
abbrev EXT_TRANSFER_FEE_AMOUNT   : UInt16 := 2
abbrev EXT_DEFAULT_ACCOUNT_STATE : UInt16 := 6
abbrev EXT_IMMUTABLE_OWNER       : UInt16 := 7
abbrev EXT_MEMO_TRANSFER         : UInt16 := 8
abbrev EXT_CPI_GUARD             : UInt16 := 11
abbrev EXT_PERMANENT_DELEGATE    : UInt16 := 12
abbrev EXT_TRANSFER_HOOK         : UInt16 := 14
abbrev EXT_TRANSFER_HOOK_ACCOUNT : UInt16 := 15

/-- Pure algebraic TLV record (`type : UInt16`, `payload : ByteArray`). -/
structure TlvRecord where
  ty : UInt16
  payload : ByteArray
  deriving DecidableEq

/-- Located TLV record retaining its exact starting byte offset and payload length inside the
serialized account buffer. -/
structure TlvSpan where
  off : Nat
  ty : UInt16
  len : Nat
  payload : ByteArray
  deriving DecidableEq

def TlvSpan.toRecord (s : TlvSpan) : TlvRecord := ⟨s.ty, s.payload⟩

inductive TlvErr where
  | truncated (pos : Nat)
  | fuelExhausted (pos : Nat)
  | badLength (ty : UInt16) (expected actual : Nat)
  | duplicateExtension (ty : UInt16)
  deriving Repr, BEq, DecidableEq

/-- Inductive specification of a well-formed TLV extension region `[pos .. limit)` in buffer `b`.
Terminates when fewer than 4 bytes remain or the `Uninitialized` (`0`) tag is encountered. -/
inductive TlvRegion (b : ByteArray) (limit : Nat) : Nat → List TlvSpan → Prop where
  | nil_eof {pos : Nat} : pos + 4 > limit → TlvRegion b limit pos []
  | nil_zero {pos : Nat} : pos + 4 ≤ limit → readU16LE b pos = 0 → TlvRegion b limit pos []
  | cons {pos : Nat} {rest : List TlvSpan}
      (hfit4 : pos + 4 ≤ limit)
      (hne0 : readU16LE b pos ≠ 0)
      (hfit : pos + 4 + (readU16LE b (pos + 2)).toNat ≤ limit)
      (htail : TlvRegion b limit (pos + 4 + (readU16LE b (pos + 2)).toNat) rest) :
      TlvRegion b limit pos
        (⟨pos, readU16LE b pos, (readU16LE b (pos + 2)).toNat,
          b.extract (pos + 4) (pos + 4 + (readU16LE b (pos + 2)).toNat)⟩ :: rest)

/-- Exactness: `TlvRegion` is completely deterministic. -/
theorem TlvRegion.unique {b : ByteArray} {limit pos : Nat} {s₁ s₂ : List TlvSpan}
    (h₁ : TlvRegion b limit pos s₁) (h₂ : TlvRegion b limit pos s₂) : s₁ = s₂ := by
  induction h₁ generalizing s₂ with
  | nil_eof hgt =>
    cases h₂ with
    | nil_eof _ => rfl
    | nil_zero hle _ => omega
    | cons hle _ _ _ => omega
  | nil_zero hle hz =>
    cases h₂ with
    | nil_eof hgt => omega
    | nil_zero _ _ => rfl
    | cons _ hne _ _ => exact absurd hz hne
  | cons hfit4 hne0 hfit _ ih =>
    cases h₂ with
    | nil_eof hgt => omega
    | nil_zero _ hz => exact absurd hz hne0
    | cons _ _ _ htail₂ =>
      exact congrArg _ (ih htail₂)

/-- Executable fuel-bounded TLV span parser matching `TlvRegion`. -/
def parseTlvSpans (b : ByteArray) (limit : Nat) : Nat → Nat → Except TlvErr (List TlvSpan)
  | 0, pos =>
    if pos + 4 > limit then .ok []
    else if readU16LE b pos == 0 then .ok []
    else .error (.fuelExhausted pos)
  | n + 1, pos =>
    if pos + 4 > limit then .ok []
    else
      let ty := readU16LE b pos
      if ty == 0 then .ok []
      else
        let len := (readU16LE b (pos + 2)).toNat
        if pos + 4 + len > limit then .error (.truncated pos)
        else
          match parseTlvSpans b limit n (pos + 4 + len) with
          | .error e => .error e
          | .ok rest =>
            .ok (⟨pos, ty, len, b.extract (pos + 4) (pos + 4 + len)⟩ :: rest)

/-- Pure algebraic record parser over `[pos .. limit)`. -/
def parseTlv (b : ByteArray) (limit fuel pos : Nat) : Except TlvErr (List TlvRecord) :=
  (parseTlvSpans b limit fuel pos).map (List.map TlvSpan.toRecord)

theorem parseTlvSpans_sound {b : ByteArray} {limit fuel pos : Nat} {spans : List TlvSpan}
    (h : parseTlvSpans b limit fuel pos = .ok spans) :
    TlvRegion b limit pos spans := by
  induction fuel generalizing pos spans with
  | zero =>
    unfold parseTlvSpans at h
    split at h
    · cases h; exact .nil_eof (by assumption)
    · split at h
      · cases h; exact .nil_zero (by omega) (beq_iff_eq.mp (by assumption))
      · cases h
  | succ n ih =>
    unfold parseTlvSpans at h
    split at h
    · cases h; exact .nil_eof (by assumption)
    · dsimp only at h
      split at h
      · cases h; exact .nil_zero (by omega) (beq_iff_eq.mp (by assumption))
      · split at h
        · cases h
        · rename_i hle4 hne0 hfit
          cases hr : parseTlvSpans b limit n (pos + 4 + (readU16LE b (pos + 2)).toNat) with
          | error e => rw [hr] at h; cases h
          | ok rest =>
            rw [hr] at h
            cases h
            exact .cons (by omega) (fun hz => hne0 (beq_iff_eq.mpr hz)) (by omega) (ih hr)

/-- Helper: `ByteArray.extract` agrees when all bytes in `[lo, hi)` agree and `hi ≤ size`. -/
theorem extract_eq_of_eq {b₁ b₂ : ByteArray} {lo hi : Nat}
    (hsz₁ : hi ≤ b₁.size) (hsz₂ : hi ≤ b₂.size)
    (heq : ∀ i, lo ≤ i → i < hi → b₁.get! i = b₂.get! i) :
    b₁.extract lo hi = b₂.extract lo hi := by
  apply ByteArray.ext
  apply Array.ext
  · simp only [ByteArray.extract, ByteArray.copySlice, Nat.zero_add,
      ByteArray.data_empty, Array.size_append, Array.size_extract, Array.size_empty,
      show b₁.data.size = b₁.size from rfl, show b₂.data.size = b₂.size from rfl]
    omega
  · intro i hi₁ hi₂
    have hlen : i < hi - lo := by
      simp only [ByteArray.extract, ByteArray.copySlice, Nat.zero_add,
        ByteArray.data_empty, Array.size_append, Array.size_extract, Array.size_empty,
        show b₁.data.size = b₁.size from rfl] at hi₁
      omega
    have hg : ∀ (b : ByteArray), hi ≤ b.size → (b.extract lo hi).data[i]! = b.get! (lo + i) := by
      intro b hsb
      have hdsz : b.data.size = b.size := rfl
      simp only [ByteArray.extract, ByteArray.copySlice, Nat.zero_add,
        ByteArray.data_empty, getElem!_def, ByteArray.get!]
      rw [Array.getElem?_append_left (by simp [hdsz]; omega),
          Array.getElem?_append_right (by simp),
          Array.size_extract, Array.size_empty, Nat.min_zero, Nat.sub_zero,
          Array.getElem?_extract]
      rw [ite_eq_left (by omega)]
    have hb₁ : (b₁.extract lo hi).data[i] = (b₁.extract lo hi).data[i]! :=
      (getElem!_pos (b₁.extract lo hi).data i hi₁).symm
    have hb₂ : (b₂.extract lo hi).data[i] = (b₂.extract lo hi).data[i]! :=
      (getElem!_pos (b₂.extract lo hi).data i hi₂).symm
    rw [hb₁, hb₂, hg b₁ hsz₁, hg b₂ hsz₂]
    exact heq (lo + i) (by omega) (by omega)

/-- Spatial framing of `TlvRegion`: any size-preserving modification outside `[pos .. limit)`
preserves the exact parsed `TlvRegion` verbatim. -/
theorem TlvRegion.frame {b₁ b₂ : ByteArray} {limit pos : Nat} {spans : List TlvSpan}
    (hlim₁ : limit ≤ b₁.size) (hlim₂ : limit ≤ b₂.size)
    (heq : ∀ i, pos ≤ i → i < limit → b₁.get! i = b₂.get! i)
    (hreg : TlvRegion b₁ limit pos spans) :
    TlvRegion b₂ limit pos spans := by
  induction hreg with
  | nil_eof hgt => exact .nil_eof hgt
  | @nil_zero p hle hz =>
    have hty : readU16LE b₁ p = readU16LE b₂ p :=
      readU16LE_eq_of_eq fun i hi => heq i (by unfold SpanDom at hi; omega) (by unfold SpanDom at hi; omega)
    exact .nil_zero hle (hty.symm.trans hz)
  | @cons p rest hfit4 hne0 hfit _ ih =>
    have hty : readU16LE b₁ p = readU16LE b₂ p :=
      readU16LE_eq_of_eq fun i hi => heq i (by unfold SpanDom at hi; omega) (by unfold SpanDom at hi; omega)
    have hlen : readU16LE b₁ (p + 2) = readU16LE b₂ (p + 2) :=
      readU16LE_eq_of_eq fun i hi => heq i (by unfold SpanDom at hi; omega) (by unfold SpanDom at hi; omega)
    have hpay : b₁.extract (p + 4) (p + 4 + (readU16LE b₁ (p + 2)).toNat) =
        b₂.extract (p + 4) (p + 4 + (readU16LE b₂ (p + 2)).toNat) := by
      rw [← hlen]
      exact extract_eq_of_eq (by omega) (by omega) fun i hlo hhi => heq i (by omega) (by omega)
    rw [hty, hpay]
    have htail₂ := ih (fun i hlo hhi => heq i (by omega) hhi)
    rw [hlen] at hfit htail₂ ⊢
    exact .cons hfit4 (hty ▸ hne0) hfit htail₂

/-! ## Bridge to `Trjitt.Decompile.Tlv` (`FirstFee` & `findWithheld`) -/

/-- Algebraic scan for the first `TransferFeeAmount` (`ty = 2`, `len = 8`) span in a decoded
`List TlvSpan`. Stops with `none` if a malformed `ty = 2` record (`len ≠ 8`) appears first. -/
def findFeeSpan : List TlvSpan → Option Nat
  | [] => none
  | sp :: rest =>
    if sp.ty == EXT_TRANSFER_FEE_AMOUNT then
      if sp.len == 8 then some (sp.off + 4) else none
    else findFeeSpan rest

/-- **Exact Bridge to `Tlv.lean`'s `FirstFee`**: finding a `TransferFeeAmount` record in the
algebraic `TlvRegion` implies the inductive byte-level proof `Token2022.FirstFee`. -/
theorem TlvRegion.firstFee_of_find {b : ByteArray} {limit start pos : Nat}
    {spans : List TlvSpan}
    (hreg : TlvRegion b limit start spans)
    (hfind : findFeeSpan spans = some pos) :
    Token2022.FirstFee b limit pos start := by
  induction hreg with
  | nil_eof _ => cases hfind
  | nil_zero _ _ => cases hfind
  | @cons p rest hfit4 hne0 hfit _ ih =>
    unfold findFeeSpan at hfind
    dsimp only at hfind
    split at hfind
    · rename_i hty
      split at hfind
      · rename_i hlen
        cases hfind
        have hty' := beq_iff_eq.mp hty
        have hlen' := beq_iff_eq.mp hlen
        exact .hit hty' hlen' rfl (by omega)
      · cases hfind
    · rename_i hne2
      exact .skip hne0 (fun h => hne2 (beq_iff_eq.mpr h)) (ih hfind)

/-- **Equivalence with `Token2022.findWithheld`**: when `fuel ≥ spans.length + 1`, the raw
byte scanner `findWithheld` returns the exact same `Option Nat` as `findFeeSpan` on `TlvRegion`. -/
theorem TlvRegion.findWithheld_agrees {b : ByteArray} {limit start : Nat}
    {spans : List TlvSpan} (hreg : TlvRegion b limit start spans) :
    ∀ fuel, spans.length + 1 ≤ fuel →
      Token2022.findWithheld b limit fuel start = findFeeSpan spans := by
  induction hreg with
  | @nil_eof p hgt =>
    intro fuel hfuel
    cases fuel with
    | zero => omega
    | succ n =>
      rw [Token2022.findWithheld, ite_eq_left hgt]
      rfl
  | @nil_zero p hle hz =>
    intro fuel hfuel
    cases fuel with
    | zero => omega
    | succ n =>
      rw [Token2022.findWithheld, ite_eq_right (by omega)]
      dsimp only
      have hbad : ((readU16LE b p == 0) || decide (p + 4 + (readU16LE b (p + 2)).toNat > limit)) = true := by
        rw [hz]; rfl
      rw [hbad]
      rfl
  | @cons p rest hfit4 hne0 hfit _ ih =>
    intro fuel hfuel
    cases fuel with
    | zero => omega
    | succ n =>
      rw [Token2022.findWithheld, ite_eq_right (by omega)]
      dsimp only
      have hbad : ((readU16LE b p == 0) || decide (p + 4 + (readU16LE b (p + 2)).toNat > limit)) = false := by
        simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not]
        exact ⟨hne0, by omega⟩
      rw [hbad]
      dsimp only [findFeeSpan]
      by_cases hty : readU16LE b p == 2
      · simp only [hty, EXT_TRANSFER_FEE_AMOUNT, ↓reduceIte]
        rfl
      · simp only [hty, EXT_TRANSFER_FEE_AMOUNT, Bool.false_eq_true, ↓reduceIte]
        exact ih n (by simp only [List.length_cons] at hfuel; omega)

/-! ## Higher-Order Compositional TLV Fold Algebra -/

/-- Higher-order monadic fold / visitor over a sequence of decoded `TlvRecord`s. -/
def tlvFold {α ε : Type} (step : TlvRecord → α → Except ε α) :
    α → List TlvRecord → Except ε α
  | acc, [] => .ok acc
  | acc, r :: rs =>
    match step r acc with
    | .error e => .error e
    | .ok acc' => tlvFold step acc' rs

theorem tlvFold_nil {α ε : Type} (step : TlvRecord → α → Except ε α) (acc : α) :
    tlvFold step acc [] = .ok acc := rfl

theorem tlvFold_cons {α ε : Type} (step : TlvRecord → α → Except ε α) (acc : α)
    (r : TlvRecord) (rs : List TlvRecord) :
    tlvFold step acc (r :: rs) = (step r acc >>= fun acc' => tlvFold step acc' rs) := by
  dsimp only [tlvFold]
  cases step r acc <;> rfl

/-- **Homomorphism over extension list concatenation**: folding `xs ++ ys` equals folding `xs`
and passing the accumulated state into `ys`. -/
theorem tlvFold_append {α ε : Type} (step : TlvRecord → α → Except ε α)
    (acc : α) (xs ys : List TlvRecord) :
    tlvFold step acc (xs ++ ys) = (tlvFold step acc xs >>= fun acc' => tlvFold step acc' ys) := by
  induction xs generalizing acc with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.cons_append, tlvFold]
    cases step r acc with
    | error e => rfl
    | ok acc' => exact ih acc'

/-- Parallel product of two independent extension handlers into a single pass. -/
def prodStep {α β ε : Type}
    (step₁ : TlvRecord → α → Except ε α)
    (step₂ : TlvRecord → β → Except ε β) :
    TlvRecord → (α × β) → Except ε (α × β) :=
  fun r (a, b) => do
    let a' ← step₁ r a
    let b' ← step₂ r b
    return (a', b')

/-- **Parallel Composition Theorem**: when both independent folds succeed, their single-pass
product `prodStep step₁ step₂` produces the exact pair of results. -/
theorem tlvFold_product {α β ε : Type}
    (step₁ : TlvRecord → α → Except ε α)
    (step₂ : TlvRecord → β → Except ε β)
    (a : α) (b : β) (rs : List TlvRecord) {a' : α} {b' : β}
    (h₁ : tlvFold step₁ a rs = .ok a') (h₂ : tlvFold step₂ b rs = .ok b') :
    tlvFold (prodStep step₁ step₂) (a, b) rs = .ok (a', b') := by
  induction rs generalizing a b with
  | nil =>
    cases h₁; cases h₂; rfl
  | cons r rest ih =>
    unfold tlvFold at h₁ h₂ ⊢
    cases hs₁ : step₁ r a with
    | error e => rw [hs₁] at h₁; cases h₁
    | ok a1 =>
      rw [hs₁] at h₁
      cases hs₂ : step₂ r b with
      | error e => rw [hs₂] at h₂; cases h₂
      | ok b1 =>
        rw [hs₂] at h₂
        have hp : prodStep step₁ step₂ r (a, b) = .ok (a1, b1) := by
          simp only [prodStep, bind, Except.bind, pure, Except.pure, hs₁, hs₂]
        rw [hp]
        exact ih a1 b1 h₁ h₂

/-- A handler commutes if any adjacent records produce identical results
in either order. For handlers requiring distinct tags see `extFold_perm`. -/
def StepCommutes {α ε : Type} (step : TlvRecord → α → Except ε α) : Prop :=
  ∀ r₁ r₂ a, (step r₁ a >>= step r₂) = (step r₂ a >>= step r₁)

/-- **Order-Independence Theorem**: any commutative TLV handler produces the exact same
result under EVERY permutation of the extension list. -/
theorem tlvFold_perm {α ε : Type} {step : TlvRecord → α → Except ε α}
    (hcomm : StepCommutes step) {l₁ l₂ : List TlvRecord} (hp : List.Perm l₁ l₂) :
    ∀ acc, tlvFold step acc l₁ = tlvFold step acc l₂ := by
  induction hp with
  | nil => intro _; rfl
  | cons x _ ih =>
    intro acc
    simp only [tlvFold]
    cases step x acc with
    | error e => rfl
    | ok acc' => exact ih acc'
  | swap x y l =>
    intro acc
    have hc := hcomm y x acc
    simp only [tlvFold_cons]
    have hbind : ∀ (m₁ m₂ : Except ε α), m₁ = m₂ →
        (m₁ >>= fun a => tlvFold step a l) = (m₂ >>= fun a => tlvFold step a l) :=
      fun _ _ h => congrArg (· >>= fun a => tlvFold step a l) h
    have hassoc : ∀ (r₁ r₂ : TlvRecord),
        (step r₁ acc >>= fun a₁ => step r₂ a₁ >>= fun a₂ => tlvFold step a₂ l) =
        ((step r₁ acc >>= step r₂) >>= fun a₂ => tlvFold step a₂ l) := by
      intro r₁ r₂
      cases step r₁ acc with
      | error e => rfl
      | ok a₁ =>
        cases step r₂ a₁ <;> rfl
    rw [hassoc y x, hassoc x y]
    exact hbind _ _ hc
  | trans _ _ ih₁ ih₂ =>
    intro acc
    exact (ih₁ acc).trans (ih₂ acc)

/-! ## Modular 1-Record Token-2022 Extension Handlers & Unified `ExtState` -/

/-- Decoded `TransferFeeConfig` payload (108 bytes). -/
structure TransferFeeConfigVal where
  olderEpoch : UInt64
  olderMaxFee : UInt64
  olderBps : UInt16
  newerEpoch : UInt64
  newerMaxFee : UInt64
  newerBps : UInt16
  deriving DecidableEq, Repr

/-- Unified decoded state across all 8 core Token-2022 account & mint extensions.
Each field is populated exclusively by its own 1-record handler. -/
structure ExtState where
  immutableOwner      : Bool := false
  transferFeeConfig   : Option TransferFeeConfigVal := none
  transferFeeAmount   : Option UInt64 := none
  cpiGuard            : Option Bool := none
  memoTransfer        : Option Bool := none
  permanentDelegate   : Option Token.Key := none
  defaultAccountState : Option UInt8 := none
  transferHook        : Option Token.Key := none
  deriving DecidableEq, Repr

/-- 1-record handler for `ImmutableOwner` (`ty = 7`, `len = 0`). -/
def handleImmutableOwner (r : TlvRecord) (st : ExtState) : Except TlvErr ExtState :=
  if r.payload.size != 0 then .error (.badLength EXT_IMMUTABLE_OWNER 0 r.payload.size)
  else .ok { st with immutableOwner := true }

/-- 1-record handler for `TransferFeeConfig` (`ty = 1`, `len = 108`). -/
def handleTransferFeeConfig (r : TlvRecord) (st : ExtState) : Except TlvErr ExtState :=
  if r.payload.size != 108 then .error (.badLength EXT_TRANSFER_FEE_CONFIG 108 r.payload.size)
  else
    let cfg : TransferFeeConfigVal := {
      olderEpoch  := readU64LE r.payload 72
      olderMaxFee := readU64LE r.payload 80
      olderBps    := readU16LE r.payload 88
      newerEpoch  := readU64LE r.payload 90
      newerMaxFee := readU64LE r.payload 98
      newerBps    := readU16LE r.payload 106
    }
    .ok { st with transferFeeConfig := some cfg }

/-- 1-record handler for `TransferFeeAmount` (`ty = 2`, `len = 8`). -/
def handleTransferFeeAmount (r : TlvRecord) (st : ExtState) : Except TlvErr ExtState :=
  if r.payload.size != 8 then .error (.badLength EXT_TRANSFER_FEE_AMOUNT 8 r.payload.size)
  else .ok { st with transferFeeAmount := some (readU64LE r.payload 0) }

/-- 1-record handler for `CpiGuard` (`ty = 11`, `len = 1`). -/
def handleCpiGuard (r : TlvRecord) (st : ExtState) : Except TlvErr ExtState :=
  if r.payload.size != 1 then .error (.badLength EXT_CPI_GUARD 1 r.payload.size)
  else .ok { st with cpiGuard := some (r.payload.get! 0 != 0) }

/-- 1-record handler for `MemoTransfer` (`ty = 8`, `len = 1`). -/
def handleMemoTransfer (r : TlvRecord) (st : ExtState) : Except TlvErr ExtState :=
  if r.payload.size != 1 then .error (.badLength EXT_MEMO_TRANSFER 1 r.payload.size)
  else .ok { st with memoTransfer := some (r.payload.get! 0 != 0) }

/-- 1-record handler for `PermanentDelegate` (`ty = 12`, `len = 32`). -/
def handlePermanentDelegate (r : TlvRecord) (st : ExtState) : Except TlvErr ExtState :=
  if r.payload.size != 32 then .error (.badLength EXT_PERMANENT_DELEGATE 32 r.payload.size)
  else .ok { st with permanentDelegate := some (Token.readKey r.payload 0) }

/-- 1-record handler for `DefaultAccountState` (`ty = 6`, `len = 1`). -/
def handleDefaultAccountState (r : TlvRecord) (st : ExtState) : Except TlvErr ExtState :=
  if r.payload.size != 1 then .error (.badLength EXT_DEFAULT_ACCOUNT_STATE 1 r.payload.size)
  else .ok { st with defaultAccountState := some (r.payload.get! 0) }

/-- 1-record handler for `TransferHook` (`ty = 14`, `len = 64`: authority + programId). -/
def handleTransferHook (r : TlvRecord) (st : ExtState) : Except TlvErr ExtState :=
  if r.payload.size != 64 then .error (.badLength EXT_TRANSFER_HOOK 64 r.payload.size)
  else .ok { st with transferHook := some (Token.readKey r.payload 32) }

/-- Modular composition of all 8 1-record handlers into a single TLV visitor algebra.
Unknown extension types are safely ignored (forward-compatible framing). -/
def extStep (r : TlvRecord) (st : ExtState) : Except TlvErr ExtState :=
  if r.ty == EXT_IMMUTABLE_OWNER then handleImmutableOwner r st
  else if r.ty == EXT_TRANSFER_FEE_CONFIG then handleTransferFeeConfig r st
  else if r.ty == EXT_TRANSFER_FEE_AMOUNT then handleTransferFeeAmount r st
  else if r.ty == EXT_CPI_GUARD then handleCpiGuard r st
  else if r.ty == EXT_MEMO_TRANSFER then handleMemoTransfer r st
  else if r.ty == EXT_PERMANENT_DELEGATE then handlePermanentDelegate r st
  else if r.ty == EXT_DEFAULT_ACCOUNT_STATE then handleDefaultAccountState r st
  else if r.ty == EXT_TRANSFER_HOOK then handleTransferHook r st
  else .ok st

/-- Predicate: a `TlvRecord` has valid payload length for its extension type. -/
def ValidExtRecord (r : TlvRecord) : Prop :=
  (r.ty = EXT_IMMUTABLE_OWNER → r.payload.size = 0) ∧
  (r.ty = EXT_TRANSFER_FEE_CONFIG → r.payload.size = 108) ∧
  (r.ty = EXT_TRANSFER_FEE_AMOUNT → r.payload.size = 8) ∧
  (r.ty = EXT_CPI_GUARD → r.payload.size = 1) ∧
  (r.ty = EXT_MEMO_TRANSFER → r.payload.size = 1) ∧
  (r.ty = EXT_PERMANENT_DELEGATE → r.payload.size = 32) ∧
  (r.ty = EXT_DEFAULT_ACCOUNT_STATE → r.payload.size = 1) ∧
  (r.ty = EXT_TRANSFER_HOOK → r.payload.size = 64)

/-- Total pure step function on valid records (used for algebraic commutativity). -/
def extApply (r : TlvRecord) (st : ExtState) : ExtState :=
  match extStep r st with
  | .ok st' => st'
  | .error _ => st

theorem extStep_valid {r : TlvRecord} (hv : ValidExtRecord r) (st : ExtState) :
    extStep r st = .ok (extApply r st) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hv
  unfold extApply extStep
  by_cases c1 : r.ty == EXT_IMMUTABLE_OWNER
  · simp [c1, handleImmutableOwner, h1 (beq_iff_eq.mp c1)]
  by_cases c2 : r.ty == EXT_TRANSFER_FEE_CONFIG
  · simp [c1, c2, handleTransferFeeConfig, h2 (beq_iff_eq.mp c2)]
  by_cases c3 : r.ty == EXT_TRANSFER_FEE_AMOUNT
  · simp [c1, c2, c3, handleTransferFeeAmount, h3 (beq_iff_eq.mp c3)]
  by_cases c4 : r.ty == EXT_CPI_GUARD
  · simp [c1, c2, c3, c4, handleCpiGuard, h4 (beq_iff_eq.mp c4)]
  by_cases c5 : r.ty == EXT_MEMO_TRANSFER
  · simp [c1, c2, c3, c4, c5, handleMemoTransfer, h5 (beq_iff_eq.mp c5)]
  by_cases c6 : r.ty == EXT_PERMANENT_DELEGATE
  · simp [c1, c2, c3, c4, c5, c6, handlePermanentDelegate, h6 (beq_iff_eq.mp c6)]
  by_cases c7 : r.ty == EXT_DEFAULT_ACCOUNT_STATE
  · simp [c1, c2, c3, c4, c5, c6, c7, handleDefaultAccountState, h7 (beq_iff_eq.mp c7)]
  by_cases c8 : r.ty == EXT_TRANSFER_HOOK
  · simp [c1, c2, c3, c4, c5, c6, c7, c8, handleTransferHook, h8 (beq_iff_eq.mp c8)]
  simp [c1, c2, c3, c4, c5, c6, c7, c8]

/-- Each of the 8 extension handlers writes exclusively to its own field of `ExtState`. -/
private theorem extApply_imm {r : TlvRecord} (hv : ValidExtRecord r) (st : ExtState) :
    (extApply r st).immutableOwner =
      if r.ty == EXT_IMMUTABLE_OWNER then true else st.immutableOwner := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hv
  unfold extApply extStep
  by_cases c1 : r.ty == EXT_IMMUTABLE_OWNER
  · simp [c1, handleImmutableOwner, h1 (beq_iff_eq.mp c1)]
  by_cases c2 : r.ty == EXT_TRANSFER_FEE_CONFIG
  · simp [c1, c2, handleTransferFeeConfig, h2 (beq_iff_eq.mp c2)]
  by_cases c3 : r.ty == EXT_TRANSFER_FEE_AMOUNT
  · simp [c1, c2, c3, handleTransferFeeAmount, h3 (beq_iff_eq.mp c3)]
  by_cases c4 : r.ty == EXT_CPI_GUARD
  · simp [c1, c2, c3, c4, handleCpiGuard, h4 (beq_iff_eq.mp c4)]
  by_cases c5 : r.ty == EXT_MEMO_TRANSFER
  · simp [c1, c2, c3, c4, c5, handleMemoTransfer, h5 (beq_iff_eq.mp c5)]
  by_cases c6 : r.ty == EXT_PERMANENT_DELEGATE
  · simp [c1, c2, c3, c4, c5, c6, handlePermanentDelegate, h6 (beq_iff_eq.mp c6)]
  by_cases c7 : r.ty == EXT_DEFAULT_ACCOUNT_STATE
  · simp [c1, c2, c3, c4, c5, c6, c7, handleDefaultAccountState, h7 (beq_iff_eq.mp c7)]
  by_cases c8 : r.ty == EXT_TRANSFER_HOOK
  · simp [c1, c2, c3, c4, c5, c6, c7, c8, handleTransferHook, h8 (beq_iff_eq.mp c8)]
  simp [c1, c2, c3, c4, c5, c6, c7, c8]

private theorem extApply_feeCfg {r : TlvRecord} (hv : ValidExtRecord r) (st : ExtState) :
    (extApply r st).transferFeeConfig =
      if r.ty == EXT_TRANSFER_FEE_CONFIG then
        some ⟨readU64LE r.payload 72, readU64LE r.payload 80, readU16LE r.payload 88,
              readU64LE r.payload 90, readU64LE r.payload 98, readU16LE r.payload 106⟩
      else st.transferFeeConfig := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hv
  unfold extApply extStep
  by_cases c1 : r.ty == EXT_IMMUTABLE_OWNER
  · have n2 : (r.ty == EXT_TRANSFER_FEE_CONFIG) = false := by rw [beq_iff_eq.mp c1]; rfl
    simp [c1, n2, handleImmutableOwner, h1 (beq_iff_eq.mp c1)]
  by_cases c2 : r.ty == EXT_TRANSFER_FEE_CONFIG
  · simp [c1, c2, handleTransferFeeConfig, h2 (beq_iff_eq.mp c2)]
  by_cases c3 : r.ty == EXT_TRANSFER_FEE_AMOUNT
  · simp [c1, c2, c3, handleTransferFeeAmount, h3 (beq_iff_eq.mp c3)]
  by_cases c4 : r.ty == EXT_CPI_GUARD
  · simp [c1, c2, c3, c4, handleCpiGuard, h4 (beq_iff_eq.mp c4)]
  by_cases c5 : r.ty == EXT_MEMO_TRANSFER
  · simp [c1, c2, c3, c4, c5, handleMemoTransfer, h5 (beq_iff_eq.mp c5)]
  by_cases c6 : r.ty == EXT_PERMANENT_DELEGATE
  · simp [c1, c2, c3, c4, c5, c6, handlePermanentDelegate, h6 (beq_iff_eq.mp c6)]
  by_cases c7 : r.ty == EXT_DEFAULT_ACCOUNT_STATE
  · simp [c1, c2, c3, c4, c5, c6, c7, handleDefaultAccountState, h7 (beq_iff_eq.mp c7)]
  by_cases c8 : r.ty == EXT_TRANSFER_HOOK
  · simp [c1, c2, c3, c4, c5, c6, c7, c8, handleTransferHook, h8 (beq_iff_eq.mp c8)]
  simp [c1, c2, c3, c4, c5, c6, c7, c8]

private theorem extApply_feeAmt {r : TlvRecord} (hv : ValidExtRecord r) (st : ExtState) :
    (extApply r st).transferFeeAmount =
      if r.ty == EXT_TRANSFER_FEE_AMOUNT then some (readU64LE r.payload 0)
      else st.transferFeeAmount := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hv
  unfold extApply extStep
  by_cases c1 : r.ty == EXT_IMMUTABLE_OWNER
  · have n3 : (r.ty == EXT_TRANSFER_FEE_AMOUNT) = false := by rw [beq_iff_eq.mp c1]; rfl
    simp [c1, n3, handleImmutableOwner, h1 (beq_iff_eq.mp c1)]
  by_cases c2 : r.ty == EXT_TRANSFER_FEE_CONFIG
  · have n3 : (r.ty == EXT_TRANSFER_FEE_AMOUNT) = false := by rw [beq_iff_eq.mp c2]; rfl
    simp [c1, c2, n3, handleTransferFeeConfig, h2 (beq_iff_eq.mp c2)]
  by_cases c3 : r.ty == EXT_TRANSFER_FEE_AMOUNT
  · simp [c1, c2, c3, handleTransferFeeAmount, h3 (beq_iff_eq.mp c3)]
  by_cases c4 : r.ty == EXT_CPI_GUARD
  · simp [c1, c2, c3, c4, handleCpiGuard, h4 (beq_iff_eq.mp c4)]
  by_cases c5 : r.ty == EXT_MEMO_TRANSFER
  · simp [c1, c2, c3, c4, c5, handleMemoTransfer, h5 (beq_iff_eq.mp c5)]
  by_cases c6 : r.ty == EXT_PERMANENT_DELEGATE
  · simp [c1, c2, c3, c4, c5, c6, handlePermanentDelegate, h6 (beq_iff_eq.mp c6)]
  by_cases c7 : r.ty == EXT_DEFAULT_ACCOUNT_STATE
  · simp [c1, c2, c3, c4, c5, c6, c7, handleDefaultAccountState, h7 (beq_iff_eq.mp c7)]
  by_cases c8 : r.ty == EXT_TRANSFER_HOOK
  · simp [c1, c2, c3, c4, c5, c6, c7, c8, handleTransferHook, h8 (beq_iff_eq.mp c8)]
  simp [c1, c2, c3, c4, c5, c6, c7, c8]

private theorem extApply_cpi {r : TlvRecord} (hv : ValidExtRecord r) (st : ExtState) :
    (extApply r st).cpiGuard =
      if r.ty == EXT_CPI_GUARD then some (r.payload.get! 0 != 0) else st.cpiGuard := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hv
  unfold extApply extStep
  by_cases c1 : r.ty == EXT_IMMUTABLE_OWNER
  · have n4 : (r.ty == EXT_CPI_GUARD) = false := by rw [beq_iff_eq.mp c1]; rfl
    simp [c1, n4, handleImmutableOwner, h1 (beq_iff_eq.mp c1)]
  by_cases c2 : r.ty == EXT_TRANSFER_FEE_CONFIG
  · have n4 : (r.ty == EXT_CPI_GUARD) = false := by rw [beq_iff_eq.mp c2]; rfl
    simp [c1, c2, n4, handleTransferFeeConfig, h2 (beq_iff_eq.mp c2)]
  by_cases c3 : r.ty == EXT_TRANSFER_FEE_AMOUNT
  · have n4 : (r.ty == EXT_CPI_GUARD) = false := by rw [beq_iff_eq.mp c3]; rfl
    simp [c1, c2, c3, n4, handleTransferFeeAmount, h3 (beq_iff_eq.mp c3)]
  by_cases c4 : r.ty == EXT_CPI_GUARD
  · simp [c1, c2, c3, c4, handleCpiGuard, h4 (beq_iff_eq.mp c4)]
  by_cases c5 : r.ty == EXT_MEMO_TRANSFER
  · simp [c1, c2, c3, c4, c5, handleMemoTransfer, h5 (beq_iff_eq.mp c5)]
  by_cases c6 : r.ty == EXT_PERMANENT_DELEGATE
  · simp [c1, c2, c3, c4, c5, c6, handlePermanentDelegate, h6 (beq_iff_eq.mp c6)]
  by_cases c7 : r.ty == EXT_DEFAULT_ACCOUNT_STATE
  · simp [c1, c2, c3, c4, c5, c6, c7, handleDefaultAccountState, h7 (beq_iff_eq.mp c7)]
  by_cases c8 : r.ty == EXT_TRANSFER_HOOK
  · simp [c1, c2, c3, c4, c5, c6, c7, c8, handleTransferHook, h8 (beq_iff_eq.mp c8)]
  simp [c1, c2, c3, c4, c5, c6, c7, c8]

private theorem extApply_memo {r : TlvRecord} (hv : ValidExtRecord r) (st : ExtState) :
    (extApply r st).memoTransfer =
      if r.ty == EXT_MEMO_TRANSFER then some (r.payload.get! 0 != 0) else st.memoTransfer := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hv
  unfold extApply extStep
  by_cases c1 : r.ty == EXT_IMMUTABLE_OWNER
  · have n5 : (r.ty == EXT_MEMO_TRANSFER) = false := by rw [beq_iff_eq.mp c1]; rfl
    simp [c1, n5, handleImmutableOwner, h1 (beq_iff_eq.mp c1)]
  by_cases c2 : r.ty == EXT_TRANSFER_FEE_CONFIG
  · have n5 : (r.ty == EXT_MEMO_TRANSFER) = false := by rw [beq_iff_eq.mp c2]; rfl
    simp [c1, c2, n5, handleTransferFeeConfig, h2 (beq_iff_eq.mp c2)]
  by_cases c3 : r.ty == EXT_TRANSFER_FEE_AMOUNT
  · have n5 : (r.ty == EXT_MEMO_TRANSFER) = false := by rw [beq_iff_eq.mp c3]; rfl
    simp [c1, c2, c3, n5, handleTransferFeeAmount, h3 (beq_iff_eq.mp c3)]
  by_cases c4 : r.ty == EXT_CPI_GUARD
  · have n5 : (r.ty == EXT_MEMO_TRANSFER) = false := by rw [beq_iff_eq.mp c4]; rfl
    simp [c1, c2, c3, c4, n5, handleCpiGuard, h4 (beq_iff_eq.mp c4)]
  by_cases c5 : r.ty == EXT_MEMO_TRANSFER
  · simp [c1, c2, c3, c4, c5, handleMemoTransfer, h5 (beq_iff_eq.mp c5)]
  by_cases c6 : r.ty == EXT_PERMANENT_DELEGATE
  · simp [c1, c2, c3, c4, c5, c6, handlePermanentDelegate, h6 (beq_iff_eq.mp c6)]
  by_cases c7 : r.ty == EXT_DEFAULT_ACCOUNT_STATE
  · simp [c1, c2, c3, c4, c5, c6, c7, handleDefaultAccountState, h7 (beq_iff_eq.mp c7)]
  by_cases c8 : r.ty == EXT_TRANSFER_HOOK
  · simp [c1, c2, c3, c4, c5, c6, c7, c8, handleTransferHook, h8 (beq_iff_eq.mp c8)]
  simp [c1, c2, c3, c4, c5, c6, c7, c8]

private theorem extApply_perm {r : TlvRecord} (hv : ValidExtRecord r) (st : ExtState) :
    (extApply r st).permanentDelegate =
      if r.ty == EXT_PERMANENT_DELEGATE then some (Token.readKey r.payload 0)
      else st.permanentDelegate := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hv
  unfold extApply extStep
  by_cases c1 : r.ty == EXT_IMMUTABLE_OWNER
  · have n6 : (r.ty == EXT_PERMANENT_DELEGATE) = false := by rw [beq_iff_eq.mp c1]; rfl
    simp [c1, n6, handleImmutableOwner, h1 (beq_iff_eq.mp c1)]
  by_cases c2 : r.ty == EXT_TRANSFER_FEE_CONFIG
  · have n6 : (r.ty == EXT_PERMANENT_DELEGATE) = false := by rw [beq_iff_eq.mp c2]; rfl
    simp [c1, c2, n6, handleTransferFeeConfig, h2 (beq_iff_eq.mp c2)]
  by_cases c3 : r.ty == EXT_TRANSFER_FEE_AMOUNT
  · have n6 : (r.ty == EXT_PERMANENT_DELEGATE) = false := by rw [beq_iff_eq.mp c3]; rfl
    simp [c1, c2, c3, n6, handleTransferFeeAmount, h3 (beq_iff_eq.mp c3)]
  by_cases c4 : r.ty == EXT_CPI_GUARD
  · have n6 : (r.ty == EXT_PERMANENT_DELEGATE) = false := by rw [beq_iff_eq.mp c4]; rfl
    simp [c1, c2, c3, c4, n6, handleCpiGuard, h4 (beq_iff_eq.mp c4)]
  by_cases c5 : r.ty == EXT_MEMO_TRANSFER
  · have n6 : (r.ty == EXT_PERMANENT_DELEGATE) = false := by rw [beq_iff_eq.mp c5]; rfl
    simp [c1, c2, c3, c4, c5, n6, handleMemoTransfer, h5 (beq_iff_eq.mp c5)]
  by_cases c6 : r.ty == EXT_PERMANENT_DELEGATE
  · simp [c1, c2, c3, c4, c5, c6, handlePermanentDelegate, h6 (beq_iff_eq.mp c6)]
  by_cases c7 : r.ty == EXT_DEFAULT_ACCOUNT_STATE
  · simp [c1, c2, c3, c4, c5, c6, c7, handleDefaultAccountState, h7 (beq_iff_eq.mp c7)]
  by_cases c8 : r.ty == EXT_TRANSFER_HOOK
  · simp [c1, c2, c3, c4, c5, c6, c7, c8, handleTransferHook, h8 (beq_iff_eq.mp c8)]
  simp [c1, c2, c3, c4, c5, c6, c7, c8]

private theorem extApply_defState {r : TlvRecord} (hv : ValidExtRecord r) (st : ExtState) :
    (extApply r st).defaultAccountState =
      if r.ty == EXT_DEFAULT_ACCOUNT_STATE then some (r.payload.get! 0)
      else st.defaultAccountState := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hv
  unfold extApply extStep
  by_cases c1 : r.ty == EXT_IMMUTABLE_OWNER
  · have n7 : (r.ty == EXT_DEFAULT_ACCOUNT_STATE) = false := by rw [beq_iff_eq.mp c1]; rfl
    simp [c1, n7, handleImmutableOwner, h1 (beq_iff_eq.mp c1)]
  by_cases c2 : r.ty == EXT_TRANSFER_FEE_CONFIG
  · have n7 : (r.ty == EXT_DEFAULT_ACCOUNT_STATE) = false := by rw [beq_iff_eq.mp c2]; rfl
    simp [c1, c2, n7, handleTransferFeeConfig, h2 (beq_iff_eq.mp c2)]
  by_cases c3 : r.ty == EXT_TRANSFER_FEE_AMOUNT
  · have n7 : (r.ty == EXT_DEFAULT_ACCOUNT_STATE) = false := by rw [beq_iff_eq.mp c3]; rfl
    simp [c1, c2, c3, n7, handleTransferFeeAmount, h3 (beq_iff_eq.mp c3)]
  by_cases c4 : r.ty == EXT_CPI_GUARD
  · have n7 : (r.ty == EXT_DEFAULT_ACCOUNT_STATE) = false := by rw [beq_iff_eq.mp c4]; rfl
    simp [c1, c2, c3, c4, n7, handleCpiGuard, h4 (beq_iff_eq.mp c4)]
  by_cases c5 : r.ty == EXT_MEMO_TRANSFER
  · have n7 : (r.ty == EXT_DEFAULT_ACCOUNT_STATE) = false := by rw [beq_iff_eq.mp c5]; rfl
    simp [c1, c2, c3, c4, c5, n7, handleMemoTransfer, h5 (beq_iff_eq.mp c5)]
  by_cases c6 : r.ty == EXT_PERMANENT_DELEGATE
  · have n7 : (r.ty == EXT_DEFAULT_ACCOUNT_STATE) = false := by rw [beq_iff_eq.mp c6]; rfl
    simp [c1, c2, c3, c4, c5, c6, n7, handlePermanentDelegate, h6 (beq_iff_eq.mp c6)]
  by_cases c7 : r.ty == EXT_DEFAULT_ACCOUNT_STATE
  · simp [c1, c2, c3, c4, c5, c6, c7, handleDefaultAccountState, h7 (beq_iff_eq.mp c7)]
  by_cases c8 : r.ty == EXT_TRANSFER_HOOK
  · simp [c1, c2, c3, c4, c5, c6, c7, c8, handleTransferHook, h8 (beq_iff_eq.mp c8)]
  simp [c1, c2, c3, c4, c5, c6, c7, c8]

private theorem extApply_hook {r : TlvRecord} (hv : ValidExtRecord r) (st : ExtState) :
    (extApply r st).transferHook =
      if r.ty == EXT_TRANSFER_HOOK then some (Token.readKey r.payload 32)
      else st.transferHook := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hv
  unfold extApply extStep
  by_cases c1 : r.ty == EXT_IMMUTABLE_OWNER
  · have n8 : (r.ty == EXT_TRANSFER_HOOK) = false := by rw [beq_iff_eq.mp c1]; rfl
    simp [c1, n8, handleImmutableOwner, h1 (beq_iff_eq.mp c1)]
  by_cases c2 : r.ty == EXT_TRANSFER_FEE_CONFIG
  · have n8 : (r.ty == EXT_TRANSFER_HOOK) = false := by rw [beq_iff_eq.mp c2]; rfl
    simp [c1, c2, n8, handleTransferFeeConfig, h2 (beq_iff_eq.mp c2)]
  by_cases c3 : r.ty == EXT_TRANSFER_FEE_AMOUNT
  · have n8 : (r.ty == EXT_TRANSFER_HOOK) = false := by rw [beq_iff_eq.mp c3]; rfl
    simp [c1, c2, c3, n8, handleTransferFeeAmount, h3 (beq_iff_eq.mp c3)]
  by_cases c4 : r.ty == EXT_CPI_GUARD
  · have n8 : (r.ty == EXT_TRANSFER_HOOK) = false := by rw [beq_iff_eq.mp c4]; rfl
    simp [c1, c2, c3, c4, n8, handleCpiGuard, h4 (beq_iff_eq.mp c4)]
  by_cases c5 : r.ty == EXT_MEMO_TRANSFER
  · have n8 : (r.ty == EXT_TRANSFER_HOOK) = false := by rw [beq_iff_eq.mp c5]; rfl
    simp [c1, c2, c3, c4, c5, n8, handleMemoTransfer, h5 (beq_iff_eq.mp c5)]
  by_cases c6 : r.ty == EXT_PERMANENT_DELEGATE
  · have n8 : (r.ty == EXT_TRANSFER_HOOK) = false := by rw [beq_iff_eq.mp c6]; rfl
    simp [c1, c2, c3, c4, c5, c6, n8, handlePermanentDelegate, h6 (beq_iff_eq.mp c6)]
  by_cases c7 : r.ty == EXT_DEFAULT_ACCOUNT_STATE
  · have n8 : (r.ty == EXT_TRANSFER_HOOK) = false := by rw [beq_iff_eq.mp c7]; rfl
    simp [c1, c2, c3, c4, c5, c6, c7, n8, handleDefaultAccountState, h7 (beq_iff_eq.mp c7)]
  by_cases c8 : r.ty == EXT_TRANSFER_HOOK
  · simp [c1, c2, c3, c4, c5, c6, c7, c8, handleTransferHook, h8 (beq_iff_eq.mp c8)]
  simp [c1, c2, c3, c4, c5, c6, c7, c8]

private theorem ite_field_comm {α : Type} {t₁ t₂ tag : UInt16} (hne : t₁ ≠ t₂) (v₁ v₂ cur : α) :
    (if t₂ == tag then v₂ else if t₁ == tag then v₁ else cur) =
    (if t₁ == tag then v₁ else if t₂ == tag then v₂ else cur) := by
  by_cases h1 : t₁ == tag
  · have h2 : (t₂ == tag) = false := beq_false_of_ne (fun h => hne ((beq_iff_eq.mp h1).trans h.symm))
    simp [h1, h2]
  · simp [h1]

/-- **Pairwise Commutativity of Token-2022 Extension Handlers**: any two valid extension records
with distinct type tags commute on `ExtState`! -/
theorem extStep_commute {r₁ r₂ : TlvRecord} (hne : r₁.ty ≠ r₂.ty)
    (hv₁ : ValidExtRecord r₁) (hv₂ : ValidExtRecord r₂) (st : ExtState) :
    (extStep r₁ st >>= extStep r₂) = (extStep r₂ st >>= extStep r₁) := by
  have hs₁ := fun s => extStep_valid hv₁ s
  have hs₂ := fun s => extStep_valid hv₂ s
  rw [hs₁ st, hs₂ st]
  simp only [bind, Except.bind, hs₂, hs₁]
  congr 1
  cases hA : extApply r₂ (extApply r₁ st)
  cases hB : extApply r₁ (extApply r₂ st)
  have eq1 : (extApply r₂ (extApply r₁ st)).immutableOwner = (extApply r₁ (extApply r₂ st)).immutableOwner := by
    rw [extApply_imm hv₂, extApply_imm hv₁, extApply_imm hv₁, extApply_imm hv₂]
    exact ite_field_comm hne _ _ _
  have eq2 : (extApply r₂ (extApply r₁ st)).transferFeeConfig = (extApply r₁ (extApply r₂ st)).transferFeeConfig := by
    rw [extApply_feeCfg hv₂, extApply_feeCfg hv₁, extApply_feeCfg hv₁, extApply_feeCfg hv₂]
    exact ite_field_comm hne _ _ _
  have eq3 : (extApply r₂ (extApply r₁ st)).transferFeeAmount = (extApply r₁ (extApply r₂ st)).transferFeeAmount := by
    rw [extApply_feeAmt hv₂, extApply_feeAmt hv₁, extApply_feeAmt hv₁, extApply_feeAmt hv₂]
    exact ite_field_comm hne _ _ _
  have eq4 : (extApply r₂ (extApply r₁ st)).cpiGuard = (extApply r₁ (extApply r₂ st)).cpiGuard := by
    rw [extApply_cpi hv₂, extApply_cpi hv₁, extApply_cpi hv₁, extApply_cpi hv₂]
    exact ite_field_comm hne _ _ _
  have eq5 : (extApply r₂ (extApply r₁ st)).memoTransfer = (extApply r₁ (extApply r₂ st)).memoTransfer := by
    rw [extApply_memo hv₂, extApply_memo hv₁, extApply_memo hv₁, extApply_memo hv₂]
    exact ite_field_comm hne _ _ _
  have eq6 : (extApply r₂ (extApply r₁ st)).permanentDelegate = (extApply r₁ (extApply r₂ st)).permanentDelegate := by
    rw [extApply_perm hv₂, extApply_perm hv₁, extApply_perm hv₁, extApply_perm hv₂]
    exact ite_field_comm hne _ _ _
  have eq7 : (extApply r₂ (extApply r₁ st)).defaultAccountState = (extApply r₁ (extApply r₂ st)).defaultAccountState := by
    rw [extApply_defState hv₂, extApply_defState hv₁, extApply_defState hv₁, extApply_defState hv₂]
    exact ite_field_comm hne _ _ _
  have eq8 : (extApply r₂ (extApply r₁ st)).transferHook = (extApply r₁ (extApply r₂ st)).transferHook := by
    rw [extApply_hook hv₂, extApply_hook hv₁, extApply_hook hv₁, extApply_hook hv₂]
    exact ite_field_comm hne _ _ _
  rw [hA, hB] at eq1 eq2 eq3 eq4 eq5 eq6 eq7 eq8
  simp only at eq1 eq2 eq3 eq4 eq5 eq6 eq7 eq8
  subst eq1 eq2 eq3 eq4 eq5 eq6 eq7 eq8
  rfl

/-- All records in `rs` are valid and have pairwise distinct extension type tags. -/
def ValidDistinctExts : List TlvRecord → Prop
  | [] => True
  | r :: rs => ValidExtRecord r ∧ (∀ r' ∈ rs, r.ty ≠ r'.ty) ∧ ValidDistinctExts rs

theorem ValidDistinctExts.perm {l₁ l₂ : List TlvRecord} (hp : List.Perm l₁ l₂)
    (h : ValidDistinctExts l₁) : ValidDistinctExts l₂ := by
  induction hp with
  | nil => exact h
  | cons x hp' ih =>
    obtain ⟨hv, hne, hrest⟩ := h
    exact ⟨hv, fun r' hr' => hne r' (hp'.mem_iff.mpr hr'), ih hrest⟩
  | swap x y l =>
    obtain ⟨hvy, hney, hvx, hnex, hl⟩ := h
    refine ⟨hvx, fun r' hr' => ?_, hvy, fun r' hr' => hney r' (List.mem_cons_of_mem x hr'), hl⟩
    rcases List.mem_cons.mp hr' with rfl | hmem
    · exact Ne.symm (hney x (List.mem_cons_self ..))
    · exact hnex r' hmem
  | trans _ _ ih₁ ih₂ => exact ih₂ (ih₁ h)

/-- **Order-Independence of Token-2022 Extension Folding**: ANY permutation of valid
distinct-type Token-2022 extensions folds via `tlvFold extStep` to the exact same `ExtState`. -/
theorem extFold_perm {l₁ l₂ : List TlvRecord} (hp : List.Perm l₁ l₂)
    (hv : ValidDistinctExts l₁) (st : ExtState) :
    tlvFold extStep st l₁ = tlvFold extStep st l₂ := by
  induction hp generalizing st with
  | nil => rfl
  | cons x hp' ih =>
    obtain ⟨_, _, hrest⟩ := hv
    simp only [tlvFold]
    cases extStep x st with
    | error e => rfl
    | ok st' => exact ih hrest st'
  | swap x y l =>
    obtain ⟨hvy, hney, hvx, _, _⟩ := hv
    have hne : y.ty ≠ x.ty := hney x (List.mem_cons_self ..)
    have hc := extStep_commute hne hvy hvx st
    simp only [tlvFold_cons]
    have hassoc : ∀ (r₁ r₂ : TlvRecord),
        (extStep r₁ st >>= fun a₁ => extStep r₂ a₁ >>= fun a₂ => tlvFold extStep a₂ l) =
        ((extStep r₁ st >>= extStep r₂) >>= fun a₂ => tlvFold extStep a₂ l) := by
      intro r₁ r₂
      cases extStep r₁ st with
      | error e => rfl
      | ok a₁ =>
        cases extStep r₂ a₁ <;> rfl
    rw [hassoc y x, hassoc x y, hc]
  | trans hp₁ _ ih₁ ih₂ =>
    exact (ih₁ hv st).trans (ih₂ (hv.perm hp₁) st)

/-! ## Concrete Multi-Extension Demonstration (`ImmutableOwner` + `TransferFeeAmount` + `CpiGuard`) -/

private theorem byteArray_append_data (a b : ByteArray) :
    (a ++ b).data = a.data ++ b.data := by
  apply Array.toList_inj.mp
  rw [Array.toList_append]
  exact List.append_eq

/-- ByteArray append indexing: bytes past `a.size` read directly from `b`. -/
theorem append_get!_right (a b : ByteArray) (i : Nat) :
    (a ++ b).get! (a.size + i) = b.get! i := by
  simp only [ByteArray.get!, getElem!_def, byteArray_append_data]
  rw [Array.getElem?_append_right (by change a.size ≤ a.size + i; omega)]
  have hsub : a.size + i - a.data.size = i := by change a.size + i - a.size = i; omega
  rw [hsub]

theorem append_get!_left (a b : ByteArray) (i : Nat) (hi : i < a.size) :
    (a ++ b).get! i = a.get! i := by
  simp only [ByteArray.get!, getElem!_def, byteArray_append_data]
  rw [Array.getElem?_append_left hi]

theorem append_extract_right (a b : ByteArray) (lo hi : Nat) (hhi : hi ≤ b.size) :
    (a ++ b).extract (a.size + lo) (a.size + hi) = b.extract lo hi := by
  apply ByteArray.ext
  apply Array.ext
  · have hsz : (a ++ b).size = a.size + b.size := ByteArray.size_append
    simp only [ByteArray.extract, ByteArray.copySlice, Nat.zero_add, ByteArray.data_empty,
      Array.size_append, Array.size_extract, Array.size_empty,
      show (a ++ b).data.size = (a ++ b).size from rfl,
      show b.data.size = b.size from rfl, hsz]
    omega
  · intro i hi₁ hi₂
    have hsz : (a ++ b).size = a.size + b.size := ByteArray.size_append
    have hlen : i < hi - lo := by
      simp only [ByteArray.extract, ByteArray.copySlice, Nat.zero_add, ByteArray.data_empty,
        Array.size_append, Array.size_extract, Array.size_empty,
        show b.data.size = b.size from rfl] at hi₂
      omega
    have hg : ∀ (x : ByteArray) (l h : Nat), h ≤ x.size → i < h - l →
        (x.extract l h).data[i]! = x.get! (l + i) := by
      intro x l h hs hl
      have hdsz : x.data.size = x.size := rfl
      simp only [ByteArray.extract, ByteArray.copySlice, Nat.zero_add, ByteArray.data_empty,
        getElem!_def, ByteArray.get!]
      rw [Array.getElem?_append_left (by simp [hdsz]; omega),
          Array.getElem?_append_right (by simp),
          Array.size_extract, Array.size_empty, Nat.min_zero, Nat.sub_zero,
          Array.getElem?_extract, ite_eq_left (by omega)]
    have h1 : ((a ++ b).extract (a.size + lo) (a.size + hi)).data[i] =
        ((a ++ b).extract (a.size + lo) (a.size + hi)).data[i]! :=
      (getElem!_pos ((a ++ b).extract (a.size + lo) (a.size + hi)).data i hi₁).symm
    have h2 : (b.extract lo hi).data[i] = (b.extract lo hi).data[i]! :=
      (getElem!_pos (b.extract lo hi).data i hi₂).symm
    rw [h1, h2, hg (a ++ b) (a.size + lo) (a.size + hi) (by omega) (by omega),
        hg b lo hi hhi hlen, Nat.add_assoc, append_get!_right]

/-- Shift every span offset by a constant prefix length `d`. -/
def TlvSpan.shift (d : Nat) (s : TlvSpan) : TlvSpan :=
  { s with off := d + s.off }

/-- **Spatial Prefix Shift for `TlvRegion`**: prepending ANY base account buffer `pref`
(arbitrary mint, owner, balance, delegate, close authority!) shifts every `TlvSpan` by
`pref.size` while preserving all extension records verbatim. -/
theorem TlvRegion.append_prefix (pref : ByteArray) {tlv : ByteArray} {limit pos : Nat}
    {spans : List TlvSpan} (hlim : limit ≤ tlv.size) (hreg : TlvRegion tlv limit pos spans) :
    TlvRegion (pref ++ tlv) (pref.size + limit) (pref.size + pos)
      (spans.map (TlvSpan.shift pref.size)) := by
  induction hreg with
  | nil_eof hgt => exact .nil_eof (by omega)
  | @nil_zero p hle hz =>
    have hty : readU16LE (pref ++ tlv) (pref.size + p) = 0 := by
      unfold readU16LE at hz ⊢
      rw [append_get!_right, show pref.size + p + 1 = pref.size + (p + 1) by omega,
          append_get!_right]
      exact hz
    exact .nil_zero (by omega) hty
  | @cons p rest hfit4 hne0 hfit _ ih =>
    have hty : readU16LE (pref ++ tlv) (pref.size + p) = readU16LE tlv p := by
      unfold readU16LE
      rw [append_get!_right, show pref.size + p + 1 = pref.size + (p + 1) by omega,
          append_get!_right]
    have hlen : readU16LE (pref ++ tlv) (pref.size + p + 2) = readU16LE tlv (p + 2) := by
      unfold readU16LE
      rw [show pref.size + p + 2 = pref.size + (p + 2) by omega, append_get!_right,
          show pref.size + (p + 2) + 1 = pref.size + (p + 2 + 1) by omega, append_get!_right]
    have hpay : (pref ++ tlv).extract (pref.size + p + 4)
        (pref.size + p + 4 + (readU16LE (pref ++ tlv) (pref.size + p + 2)).toNat) =
        tlv.extract (p + 4) (p + 4 + (readU16LE tlv (p + 2)).toNat) := by
      rw [hlen, show pref.size + p + 4 = pref.size + (p + 4) by omega,
          show pref.size + (p + 4) + (readU16LE tlv (p + 2)).toNat =
            pref.size + (p + 4 + (readU16LE tlv (p + 2)).toNat) by omega]
      exact append_extract_right pref tlv _ _ (by omega)
    have hstep := TlvRegion.cons (b := pref ++ tlv) (limit := pref.size + limit)
      (pos := pref.size + p) (rest := rest.map (TlvSpan.shift pref.size))
      (by omega) (by rw [hty]; exact hne0) (by rw [hlen]; omega)
      (by rw [hlen, show pref.size + p + 4 + (readU16LE tlv (p + 2)).toNat =
            pref.size + (p + 4 + (readU16LE tlv (p + 2)).toNat) by omega]; exact ih)
    rw [hpay, hty, hlen] at hstep
    exact hstep

def u16Bytes (v : UInt16) : ByteArray :=
  ByteArray.mk #[(v &&& 0xFF).toUInt8, ((v >>> 8) &&& 0xFF).toUInt8]

def u64Bytes (v : UInt64) : ByteArray :=
  ByteArray.mk #[
    (v &&& 0xFF).toUInt8, ((v >>> 8) &&& 0xFF).toUInt8,
    ((v >>> 16) &&& 0xFF).toUInt8, ((v >>> 24) &&& 0xFF).toUInt8,
    ((v >>> 32) &&& 0xFF).toUInt8, ((v >>> 40) &&& 0xFF).toUInt8,
    ((v >>> 48) &&& 0xFF).toUInt8, ((v >>> 56) &&& 0xFF).toUInt8]

def encodeTlvRecord (ty : UInt16) (payload : ByteArray) : ByteArray :=
  u16Bytes ty ++ u16Bytes payload.size.toUInt16 ++ payload

/-- Three concrete Token-2022 extension records:
`ImmutableOwner` (type 7, 0B), `TransferFeeAmount` (type 2, 8B, withheld = 500),
and `CpiGuard` (type 11, 1B, lockCpi = 1). -/
def recImmOwner : TlvRecord := ⟨EXT_IMMUTABLE_OWNER, ByteArray.empty⟩
def recFeeAmt500 : TlvRecord := ⟨EXT_TRANSFER_FEE_AMOUNT, u64Bytes 500⟩
def recCpiGuardOn : TlvRecord := ⟨EXT_CPI_GUARD, ByteArray.mk #[1]⟩

/-- 21-byte TLV payload in Order A: `[ImmutableOwner, TransferFeeAmount(500), CpiGuard(true)]`. -/
def tlvBytesA : ByteArray :=
  encodeTlvRecord EXT_IMMUTABLE_OWNER ByteArray.empty ++
    encodeTlvRecord EXT_TRANSFER_FEE_AMOUNT (u64Bytes 500) ++
    encodeTlvRecord EXT_CPI_GUARD (ByteArray.mk #[1])

/-- 21-byte TLV payload in Order B (permuted!): `[CpiGuard(true), ImmutableOwner, TransferFeeAmount(500)]`. -/
def tlvBytesB : ByteArray :=
  encodeTlvRecord EXT_CPI_GUARD (ByteArray.mk #[1]) ++
    encodeTlvRecord EXT_IMMUTABLE_OWNER ByteArray.empty ++
    encodeTlvRecord EXT_TRANSFER_FEE_AMOUNT (u64Bytes 500)

/-- Both permuted extension byte slices parse cleanly by kernel reduction (`rfl`)! -/
theorem tlvBytesA_parse :
    parseTlvSpans tlvBytesA tlvBytesA.size 4 0 =
      .ok [⟨0, EXT_IMMUTABLE_OWNER, 0, ByteArray.empty⟩,
           ⟨4, EXT_TRANSFER_FEE_AMOUNT, 8, u64Bytes 500⟩,
           ⟨16, EXT_CPI_GUARD, 1, ByteArray.mk #[1]⟩] := rfl

theorem tlvBytesB_parse :
    parseTlvSpans tlvBytesB tlvBytesB.size 4 0 =
      .ok [⟨0, EXT_CPI_GUARD, 1, ByteArray.mk #[1]⟩,
           ⟨5, EXT_IMMUTABLE_OWNER, 0, ByteArray.empty⟩,
           ⟨9, EXT_TRANSFER_FEE_AMOUNT, 8, u64Bytes 500⟩] := rfl

/-- Expected unified `ExtState` for the 3-extension account regardless of record order. -/
def expectedMultiExtState : ExtState :=
  { immutableOwner := true
    transferFeeAmount := some 500
    cpiGuard := some true }

/-- **Multi-Extension Order-Independence Witness (Universal over ANY 166-byte Base Account Prefix)**:
for ANY 166-byte base SPL Token account prefix `base166`, attaching Order A or Order B produces
buffers whose TLV regions satisfy `Token2022.FirstFee` at their exact shifted `TransferFeeAmount`
offsets (`174` vs `179`) AND fold via `tlvFold extStep` to the exact same `ExtState`! -/
theorem multiExt_order_independent_and_firstFee (base166 : ByteArray) (hsz : base166.size = 166) :
    let bufA := base166 ++ tlvBytesA
    let bufB := base166 ++ tlvBytesB
    tlvFold extStep {} [recImmOwner, recFeeAmt500, recCpiGuardOn] = .ok expectedMultiExtState ∧
    tlvFold extStep {} [recCpiGuardOn, recImmOwner, recFeeAmt500] = .ok expectedMultiExtState ∧
    Token2022.FirstFee bufA bufA.size 174 166 ∧
    Token2022.FirstFee bufB bufB.size 179 166 := by
  have hregA0 := parseTlvSpans_sound tlvBytesA_parse
  have hregB0 := parseTlvSpans_sound tlvBytesB_parse
  have hregA := hregA0.append_prefix base166 (Nat.le_refl _)
  have hregB := hregB0.append_prefix base166 (Nat.le_refl _)
  have hszA : (base166 ++ tlvBytesA).size = base166.size + tlvBytesA.size := ByteArray.size_append
  have hszB : (base166 ++ tlvBytesB).size = base166.size + tlvBytesB.size := ByteArray.size_append
  rw [← hszA, hsz] at hregA
  rw [← hszB, hsz] at hregB
  have hfeeA : Token2022.FirstFee (base166 ++ tlvBytesA) (base166 ++ tlvBytesA).size 174 166 :=
    hregA.firstFee_of_find rfl
  have hfeeB : Token2022.FirstFee (base166 ++ tlvBytesB) (base166 ++ tlvBytesB).size 179 166 :=
    hregB.firstFee_of_find rfl
  have hperm : List.Perm [recImmOwner, recFeeAmt500, recCpiGuardOn]
      [recCpiGuardOn, recImmOwner, recFeeAmt500] :=
    List.Perm.trans (List.Perm.cons recImmOwner (List.Perm.swap recCpiGuardOn recFeeAmt500 []))
      (List.Perm.swap recCpiGuardOn recImmOwner [recFeeAmt500])
  have hval : ValidDistinctExts [recImmOwner, recFeeAmt500, recCpiGuardOn] := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
    · refine ⟨fun _ => rfl, fun h => absurd h (by decide), fun h => absurd h (by decide),
        fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide),
        fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
    · intro r' hr'
      rcases List.mem_cons.mp hr' with rfl | hr'
      · decide
      · rcases List.mem_cons.mp hr' with rfl | hr'
        · decide
        · cases hr'
    · refine ⟨fun h => absurd h (by decide), fun h => absurd h (by decide), fun _ => rfl,
        fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide),
        fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
    · intro r' hr'
      rcases List.mem_cons.mp hr' with rfl | hr'
      · decide
      · cases hr'
    · refine ⟨fun h => absurd h (by decide), fun h => absurd h (by decide),
        fun h => absurd h (by decide), fun _ => rfl, fun h => absurd h (by decide),
        fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
    · intro r' hr'; cases hr'
  have hfoldA : tlvFold extStep {} [recImmOwner, recFeeAmt500, recCpiGuardOn] =
      .ok expectedMultiExtState := rfl
  have hfoldB : tlvFold extStep {} [recCpiGuardOn, recImmOwner, recFeeAmt500] =
      .ok expectedMultiExtState := by
    rw [← extFold_perm hperm hval {}]
    exact hfoldA
  exact ⟨hfoldA, hfoldB, hfeeA, hfeeB⟩

/-- **Spatial Framing of Crediting `TransferFeeAmount`**: updating the 8-byte withheld fee at
offset `8` inside `tlvBytesA` (which sits at `166 + 8 = 174` in `base166 ++ tlvBytesA`) from
`500` to `600` updates ONLY `transferFeeAmount` in the re-parsed `ExtState` while framing
`ImmutableOwner`, `CpiGuard`, and every base SPL Token account field (`Token.readAccount`). -/
theorem multiExtA_credit_frames_siblings_and_base (base166 : ByteArray) (hsz : base166.size = 166) :
    let tlv' := writeBytesLE tlvBytesA 8 .b8 600
    let bufA := base166 ++ tlvBytesA
    let buf' := base166 ++ tlv'
    (parseTlv tlv' tlv'.size 4 0 >>= tlvFold extStep {}) =
      .ok { expectedMultiExtState with transferFeeAmount := some 600 } ∧
    Token.readAccount buf' 0 = Token.readAccount bufA 0 := by
  constructor
  · rfl
  · exact readAccount_eq_of_eq fun i hi => by
      unfold SpanDom at hi
      rw [append_get!_left _ _ i (by omega), append_get!_left _ _ i (by omega)]

#trjitt_verify_axioms DependsOnly.to_frameInvariant
#trjitt_verify_axioms SpatialSlice.sep_comm_pred
#trjitt_verify_axioms SpatialSlice.sep_assoc_pred
#trjitt_verify_axioms FrameInvariant.writeBytesLE
#trjitt_verify_axioms FrameInvariant.within_input
#trjitt_verify_axioms WPn.frame_input
#trjitt_verify_axioms WP.frame_input
#trjitt_verify_axioms AccountDom.disjoint_of_ordered
#trjitt_verify_axioms TokenBaseDom.disjoint_tlv
#trjitt_verify_axioms transferChecked_ata170_wp
#trjitt_verify_axioms transferChecked_kyc_perm_wp
#trjitt_verify_axioms TlvRegion.unique
#trjitt_verify_axioms parseTlvSpans_sound
#trjitt_verify_axioms TlvRegion.frame
#trjitt_verify_axioms TlvRegion.firstFee_of_find
#trjitt_verify_axioms TlvRegion.findWithheld_agrees
#trjitt_verify_axioms tlvFold_append
#trjitt_verify_axioms tlvFold_product
#trjitt_verify_axioms tlvFold_perm
#trjitt_verify_axioms extStep_commute
#trjitt_verify_axioms extFold_perm
#trjitt_verify_axioms multiExt_order_independent_and_firstFee
#trjitt_verify_axioms multiExtA_credit_frames_siblings_and_base


scoped infixr:65 " ★ " => SpatialSlice.sep

/-- The two TLV payloads of the certified permanent-delegate mint. -/
abbrev mintBase := data kycMintH
def mintSpans (b : ByteArray) : List TlvSpan :=
  [⟨mintBase + 166, 6, 1, b.extract (mintBase + 170) (mintBase + 171)⟩,
   ⟨mintBase + 171, 12, 32, b.extract (mintBase + 175) (mintBase + 207)⟩]

private theorem mint_region {b : ByteArray} (h : KycAta170Pre true b) :
    TlvRegion b (mintBase + 207) (mintBase + 166) (mintSpans b) := by
  obtain ⟨_, _, ht, hl, ht', hl'⟩ := h.kycMint
  have last := TlvRegion.cons (b := b) (pos := mintBase + 171) (limit := mintBase + 207)
    (rest := []) (by decide) (by rw [ht']; decide)
    (by rw [show mintBase + 171 + 2 = data kycMintH + 173 from rfl, hl']; decide)
    (.nil_eof (by rw [show mintBase + 171 + 2 = data kycMintH + 173 from rfl, hl']; decide))
  rw [show mintBase + 171 + 2 = data kycMintH + 173 from rfl, hl', ht'] at last
  have both := TlvRegion.cons (b := b) (pos := mintBase + 166) (limit := mintBase + 207)
    (rest := (mintSpans b).tail) (by decide) (by rw [ht]; decide)
    (by rw [show mintBase + 166 + 2 = data kycMintH + 168 from rfl, hl]; decide)
    (by rw [show mintBase + 166 + 2 = data kycMintH + 168 from rfl, hl]; exact last)
  rw [show mintBase + 166 + 2 = data kycMintH + 168 from rfl, hl, ht] at both
  exact both

private theorem mint_valid {b : ByteArray} (h : KycAta170Pre true b) :
    ValidDistinctExts ((mintSpans b).map TlvSpan.toRecord) := by
  simp only [mintSpans, List.map_cons, List.map_nil, TlvSpan.toRecord, ValidDistinctExts,
    ValidExtRecord, ByteArray.size_extract, h.common.size, List.mem_singleton, List.not_mem_nil]
  simp (config := { decide := true })

private theorem mint_disjoint {b : ByteArray} (h : KycAta170Pre true b) :
    Disjoint (SpanDom (mintBase + 166) 41) (t22TransferTouched b) := by
  have hs : next b first = kycMintH := by
    change after first (Token.readMeta b first).dataLen.toNat = _
    rw [h.common.srcLenEq]; rfl
  have hm : next b kycMintH = kycDstH := by
    change after kycMintH (Token.readMeta b kycMintH).dataLen.toNat = _
    rw [h.common.mintLenEq]; rfl
  have hd : next b kycDstH = kycAuthH := by
    change after kycDstH (Token.readMeta b kycDstH).dataLen.toNat = _
    rw [h.common.dstLenEq]; rfl
  intro i hi hj
  simp only [t22TransferTouched, Token2022.fields, hs, hm, hd] at hj
  simp only [SpanDom, Token2022.src,
    Token2022.dst, amountField, mintBase, data, kycAuthH, kycDstH, kycMintH, Layout.after, first,
    aligned] at hi hj
  omega

/-- A caller can carry a disjoint account assertion through the real KYC
transfer, retain the exact extension spans and consume their fold in either
order. No symbolic execution facts are required of the caller. -/
theorem kyc_extensions_wp {elf b : ByteArray} (c : Token2022Cert elf)
    (h : KycAta170Pre true b) (cu : Int64) (hc : (3011 : Int) ≤ cu.toInt)
    (frame : SpatialSlice) (hf : frame.pred b)
    (hd : Disjoint frame.dom (t22TransferTouched b))
    (hm : Disjoint (SpanDom (mintBase + 166) 41) frame.dom)
    {Φ : Post} (k : ∀ t : VmState, t.getReg 0 = 0 → t.cu.toInt = cu.toInt - 3011 →
      Balances b t.mem.input.data (fields b) 0 → frame.pred t.mem.input.data →
      TlvRegion t.mem.input.data (mintBase + 207) (mintBase + 166) (mintSpans b) →
      (∀ order, List.Perm ((mintSpans b).map TlvSpan.toRecord) order → ∀ st,
        tlvFold extStep st ((mintSpans b).map TlvSpan.toRecord) = tlvFold extStep st order) →
      Φ .ok t) :
    WP c.prog (solanaBuiltinSyscallHandler (.ofProgram c.prog)) Φ
      (MainnetBench.scenarioVm c.image c.prog b cu) := by
  let mint : SpatialSlice := {
    dom := SpanDom (mintBase + 166) 41
    pred := fun d => mintBase + 207 ≤ d.size ∧
      TlvRegion d (mintBase + 207) (mintBase + 166) (mintSpans b)
    isLocal := by
      intro d e hsz heq hp
      have hi := hp.1
      have he : mintBase + 207 ≤ e.size := by omega
      exact ⟨he, TlvRegion.frame hi he (fun i hl hu => heq i ⟨hl, by omega⟩) hp.2⟩ }
  have inv := (mint ★ frame).frameInvariant_of_disjoint
    (touched := t22TransferTouched b) (fun i hdom => hdom.elim (mint_disjoint h i) (hd i))
  have hr : (mint ★ frame).pred b :=
    ⟨hm, ⟨by rw [h.common.size]; decide, mint_region h⟩, hf⟩
  refine ⟨_, transferChecked_kyc_perm_wp c h (sc := .ofProgram c.prog) rfl cu hc inv hr ?_⟩
  intro t h0 hcu hb _ post
  exact k t h0 hcu hb post.2.2 post.2.1.2 (fun _ hp => extFold_perm hp (mint_valid h))

#trjitt_verify_axioms kyc_extensions_wp


/-- A caller reads the mint in reverse order and keeps a byte outside
both token data regions. The concrete signer differs from the owner. -/
theorem kyc_caller {elf : ByteArray} (c : Token2022Cert elf) :
    let b := Witnesses.buildKycWitness true
    let rs := (mintSpans b).map TlvSpan.toRecord
    WP c.prog (solanaBuiltinSyscallHandler (.ofProgram c.prog))
      (fun code t => code = .ok ∧ t.getReg 0 = 0 ∧ t.cu.toInt = 0 ∧
        t.mem.input.data.get! 0 = b.get! 0 ∧
        Balances b t.mem.input.data (fields b) 0 ∧
        TlvRegion t.mem.input.data (mintBase + 207) (mintBase + 166) (mintSpans b) ∧
        ∀ st, tlvFold extStep st rs = tlvFold extStep st rs.reverse)
      (MainnetBench.scenarioVm c.image c.prog b 3011) := by
  intro b rs
  let countByte : SpatialSlice := {
    dom := fun i => i = 0
    pred := fun d => d.get! 0 = b.get! 0
    isLocal := fun _ _ _ heq h => (heq 0 rfl).symm.trans h }
  have hd : Disjoint countByte.dom (t22TransferTouched b) := by
    intro i hi hj
    change i = 0 at hi
    simp only [t22TransferTouched, SpanDom, Token2022.src, Token2022.dst, amountField, data] at hj
    omega
  have hm : Disjoint (SpanDom (mintBase + 166) 41) countByte.dom := by
    intro i hi hj
    change i = 0 at hj
    unfold SpanDom at hi
    omega
  refine kyc_extensions_wp c Witnesses.kyc_perm_inhabited.1 3011 (by decide) countByte rfl hd hm ?_
  intro t h0 hc hb hf ht hperm
  exact ⟨rfl, h0, hc, hf, hb, ht, hperm rs.reverse (List.reverse_perm _).symm⟩

#trjitt_verify_axioms kyc_caller

end Trjitt.Decompile.TlvAlgebra
