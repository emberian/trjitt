import Trjitt.Backend.X64WinResolverCode
import Trjitt.Backend.X64OpSimMem

/-!
# The window resolver as a call

`ResolvesAt`: the code at an image offset, called with a guest address in `rax` and a span in `rcx`,
returns 0 or the host pointer of that window (`WinPtr`) and keeps every register but `rax`.
`resolvesAt` proves it of the resolver's label, the ext fast path and the resolver behind it.
-/

set_option linter.unusedSimpArgs false

namespace Trjitt.Backend.X64StoreFault
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

open ZellicX86 ZellicX86.Decode
open Trjitt.Sbpf Trjitt.Ir Trjitt.Tactics.ZellicX86Sim Trjitt.Emit.MemAndCallSim Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Encoder Trjitt.Emit.X64Step
open Trjitt.Backend.X64IsaLemmas Trjitt.Backend.X64HostOracle Trjitt.Backend.X64XmmProofs
open Trjitt.Backend.X64CodeBuf Trjitt.Backend.X64EmitOps Trjitt.Backend.X64Emit
open Trjitt.Backend.X64Proofs Trjitt.Backend.X64StoreFaultLayout

open Trjitt.Backend.X64OpSimMem

/-- The code at image offset `T` resolves a window that lies in one ext region. -/
def ResolvesAt (prof : Profile) (ver : Version) (env : HostEnv) (img : ByteArray) (T : Nat)
    (w : Bool) (policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop := by table_policy) : Prop :=
  ∀ (HL : HostLayout) (m : GuestMem) (s : State) (hi span : Nat) (addr : UInt64),
    FastEntry prof.feat env s hi span true → s.cpu.rip = Addr.add env.code.base T →
    s.cpu.gpr.get rax = addr.toBitVec → CodeBuf.LoadedX64 prof.feat s env.code.base img →
    GuestMapped ver prof.feat env HL m s →
    ExecReach prof s (fun s' => ∃ res, FastExit env hi s res s' ∧
      (res ≠ 0 → WinPtr HL m addr.toNat span w res))

/-- The resolver's label: the ext fast path, then the resolver. -/
def WinResolverAt (w : Bool) (img : ByteArray) (T : Nat) : Prop :=
  ExtFastAt w img T true ∧ CodeBuf.SliceAt img (T + (extFastBytes w true).length) (resolverBytes w)

section Call

variable {prof : Profile} {ver : Version} {env : HostEnv} {HL : HostLayout} {m : GuestMem}
  {s s1 s' : State} {hi span off' : Nat} {res : BitVec 64} {q : Bool} {addr : UInt64}

/-- An exit after a fall-through is an exit from the entry of the fast path. -/
theorem FastFall.fastExit {feat : Features} (h : FastFall env hi off' s s1)
    (hE : FastEntry feat env s hi span q) (hx : FastExit env hi s1 res s') :
    FastExit env hi s res s' := by
  have htop := hE.top
  obtain ⟨g', mem', cf', zf', his, hr, hsp, hk, hf⟩ := hx
  have hret : rd64 s1.proc.mm.mem (Addr.add env.stack.base hi) =
      rd64 s.proc.mm.mem (Addr.add env.stack.base hi) :=
    h.frame.rd64 (fastW_above hE.env (Nat.le_refl _) (by omega))
  rw [hret, h.vec, h.pkru, h.df] at his
  rw [h.gpr] at hk
  exact ⟨g', mem', cf', zf', his, hr, hsp, hk, h.frame.trans hf⟩

/-- Entry `i` holds the window: its host pointer. -/
theorem winPtr_ext {i : Nat} {w : Bool} (hi : i < HL.count)
    (hle : (HL.ext i).vmAddr.toNat ≤ addr.toNat)
    (hb : addr.toNat - (HL.ext i).vmAddr.toNat + span ≤ (HL.ext i).len.toNat)
    (hfl : w = true → (HL.ext i).flags &&& 3 = 1) :
    WinPtr HL m addr.toNat span w
      ((HL.ext i).hostPtr + (addr.toBitVec - (HL.ext i).vmAddr)) :=
  .ext i hi hle hb hfl (by rw [toBitVec_sub_eq hle]; rfl)

theorem resolvesAt {img : ByteArray} {T : Nat} {w : Bool} (hlen : img.size ≤ env.code.len)
    (hat : WinResolverAt w img T) : ResolvesAt prof ver env img T w := by
  intro HL m s hi span addr hE hrip hrax hload hm
  haveI := hm.policy_ok
  refine ExecReach.trans (ext_fast_loaded prof ver env HL m s img T hi span addr w hload hlen hat.1 hE
    hrip hrax hm) ?_
  rintro s1 (⟨i, hi', hle, hb, hfl, hx⟩ | ⟨hfall, hE1, hm1⟩)
  · exact ExecReach.refl ⟨_, hx, fun _ => winPtr_ext hi' hle hb hfl⟩
  obtain ⟨lo, rfl⟩ : ∃ lo, hi = lo + 40 := ⟨hi - 40, by have := hE.room; omega⟩
  have henv := hE1.env
  have htop := hE1.top
  have hrcx := hE1.rcx
  have F := fastFrame_of_entry hE1 hm1
  have C := (resolveCode_of_at (hfall.loaded hE hlen hload) hlen hat.2).imp
    (codeK_fast (hi := lo + 40) henv (by omega))
  have h0 := Run.start (W := FastW env (lo + 40)) (stack := env.stack) hE1.tf hE1.ac hE1.shstk
    henv.noalias hfall.rip hE1.rsp (by omega)
  have hne : HL.count ≠ 0 → HL.extPtr ≠ 0 := fun h =>
    hm1.owned_nonnull _ .table (by show 32 * HL.count ≠ 0; omega)
  refine (resolve_run F C hne (ext_mono hm1) h0).mono ?_
  have wrap : ∀ {s' : State} {res : BitVec 64},
      ResolveRet ⟨s1, FastW env (lo + 40), env.stack⟩ lo s1.cpu.gpr s1.cpu.vec res s' →
      FastExit env (lo + 40) s res s' := by
    rintro s' res ⟨mem', cf', zf', his, hf⟩
    refine hfall.fastExit hE ⟨_, mem', cf', zf', his, ?_, ?_, ?_, hf⟩
    · rw [gprs_get_set_ne _ (by decide), gprs_get_set_self]
    · exact gprs_get_set_self _ _ _
    · intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      rw [gprs_get_set_ne _ (Ne.symm hr.2), gprs_get_set_ne _ (Ne.symm hr.1)]
  have hrax1 : s1.cpu.gpr.get rax = addr.toBitVec := by rw [hfall.gpr]; exact hrax
  rintro s' (⟨i, hi', ⟨h1, h2⟩, hfl, hr⟩ | hr)
  · rw [hrax1] at h1 h2 hr
    rw [hrcx] at h2
    exact ⟨_, wrap hr, fun _ => winPtr_ext hi' h1 ((ext_inbounds_iff hE1.wlt h1).mp h2) hfl⟩
  · exact ⟨0, wrap hr, fun h => absurd rfl h⟩

end Call

#trjitt_verify_axioms resolvesAt

end Trjitt.Backend.X64StoreFault
