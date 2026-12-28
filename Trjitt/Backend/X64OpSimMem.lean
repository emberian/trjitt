import Trjitt.Backend.X64Machine
import Trjitt.Backend.X64StoreCallback
import Trjitt.Backend.X64OpSimTrap
import Trjitt.Backend.X64LazyWidthSteps
import Trjitt.Backend.FrameGuest
import Trjitt.Backend.X64LoadGuest

/-!
# x86-64 simulation of the memory slots

The hot code of a memory slot is one unchecked load or store through the pinned frame register
or a window register, or a call of a translation helper followed by the access.

`MemInv` is the block invariant these slots rely on and keep: `X64Rel.Inv` for the registers,
frame headers and flat regions, `GuestMapped` for all guest memory including the ext-region
table, and where `rsp` stands in the native stack. `MemInv.stored` reconstructs this invariant
after a framed write given a mapping for the updated guest memory.
-/

namespace Trjitt.Backend.X64OpSimMem
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

open ZellicX86
open Trjitt.Sbpf Trjitt.Ir
open Trjitt.Tactics Trjitt.Tactics.ZellicX86Sim Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Encoder Trjitt.Emit.X64Step Trjitt.Emit.X64Stepper Trjitt.Emit.MemAndCallSim
open Trjitt.Backend Trjitt.Backend.BitVecBridges Trjitt.Backend.X64IsaLemmas
open Trjitt.Backend.X64CodeBuf Trjitt.Backend.X64EmitOps Trjitt.Backend.X64Emit
open Trjitt.Backend.X64Proofs Trjitt.Backend.TargetCfgSim Trjitt.Backend.CodeSep
open Trjitt.Backend.X64Rel Trjitt.Backend.X64SliceSim Trjitt.Backend.X64XmmProofs
open Trjitt.Backend.X64HostOracle
open Trjitt.Backend.X64BranchSites (wf_of_ext_count)
open Trjitt.Backend.X64StoreFault (Is St wr64 wr32 Keep Translated Returned LoadTranslated
  StoreTranslated MemFrame)
open Trjitt.Backend.X64Lazy (memLoadWidth memStoreWidth emitMemLoadWidth_bytes
  emitMemStoreWidth_bytes)
open Trjitt.Backend.Arm64SliceSim (wrote charged stepPackedIr_hot)

/-! ## 1. Tracked one-step rules for the narrow accesses -/

section Steps

variable {prof : Profile} {pk : BitVec 32} {df : Bool} {s : State} {r : Addr}
  {g : Gprs} {mem : ZellicX86.Memory} {vec : VecRegs} {cf zf : Bool}

/-- A `w`-byte load, zero-extended into `dst`. -/
theorem step_loadW (h : Is pk df s ⟨r, g, mem, vec, cf, zf⟩) (w : MemWidth) (dst base : X64Reg)
    (disp : Int32) (sp : HostSpan) (off : Nat)
    (hc : BytesAt prof.feat s r (memLoadWidth w dst base disp))
    (hperm : X86SpanPerm prof.feat s sp .read) (hin : off + w.bytes.toNat ≤ sp.len)
    (hea : g.get base + disp.toBitVec.signExtend 64 = Addr.add sp.base off) :
    ExecSteps prof 1 s (fun s' => StateAt s s' (r.add (memLoadWidth w dst base disp).length)
        (g.set dst ((ofBytesLE (8 * w.bytes.toNat)
          (readBytes mem (Addr.add sp.base off) w.bytes.toNat)).setWidth 64)) ∧
      Is pk df s' ⟨r.add (memLoadWidth w dst base disp).length,
        g.set dst ((ofBytesLE (8 * w.bytes.toNat)
          (readBytes mem (Addr.add sp.base off) w.bytes.toNat)).setWidth 64), mem, vec, cf, zf⟩) := by
  obtain ⟨hrip, hg, hmem, hvec, hcf, hzf, htf, hac, hdf, hpk, hss⟩ := h
  dsimp only at hrip hg hmem hvec hcf hzf
  subst hrip hg hmem hvec hcf hzf hdf hpk
  refine (X64Lazy.step_memLoadWidth_ac prof s w dst base disp sp off htf hac hperm hin hea hc).mono ?_
  rintro s' ⟨hb, hf⟩
  exact ⟨hb, hb.rip_eq, hb.gprs_eq, by rw [hb.proc_eq], hb.vec_eq, by rw [hf], by rw [hf],
    hb.tf_false, hb.ac_eq.trans hac, by rw [hf], hb.pkru_eq, by rw [hb.thread_eq]; exact hss⟩

/-- `MOV [base + disp], r8`. -/
private theorem step_mov8mr_of_decode {bs : List Byte} (h : Is pk df s ⟨r, g, mem, vec, cf, zf⟩) (base : X64Reg) (disp : Int32)
    (src : X64Reg) (sp : HostSpan) (off : Nat) (hc : BytesAt prof.feat s r bs)
    (hperm : X86SpanPerm prof.feat s sp .write) (hin : off + 1 ≤ sp.len)
    (hea : g.get base + disp.toBitVec.signExtend 64 = Addr.add sp.base off)
    (hdec : ∀ f, FetchMatches f bs → Decode.decode prof.feat f = .ok ⟨.mov, 8,
      [.mem ⟨none, some base.val, none, 1, Decode.sext 32 64 disp.toUInt32.toNat, false, false, 8⟩,
       .reg ⟨8, src.val, false⟩], bs.length, none, false, none, false, 0⟩) :
    ExecSteps prof 1 s (fun s' => Is pk df s' ⟨r.add bs.length, g,
      writeBytes mem (Addr.add sp.base off) (toBytesLE ((g.get src).setWidth 8) 1), vec, cf, zf⟩) := by
  obtain ⟨hrip, hg, hmem, hvec, hcf, hzf, htf, hac, hdf, hpk, hss⟩ := h
  dsimp only at hrip hg hmem hvec hcf hzf
  subst hrip hg hmem hvec hcf hzf hdf hpk
  refine ExecSteps.one_of_bytesAt htf hc hdec ?_
  have hsext := decode_sext32_64_toNat disp.toUInt32
  have heq : disp.toUInt32.toBitVec = disp.toBitVec := rfl
  dsimp only [exec, Sem.mov, readOp, writeOp, memRef, effOffset, Prog.write]
  trjitt_x86_req
  have haddr : s.cpu.gpr.get base + 0 * BitVec.ofNat 64 1 +
      BitVec.ofNat 64 (Decode.sext 32 64 disp.toUInt32.toNat) = Addr.add sp.base off := by
    simpa [hsext, heq] using hea
  rw [haddr, show (8 / 8 : Nat) = 1 by decide,
      X64Lazy.x86_checkAccess_rip_rf_w prof.feat s sp .write _ off 1 _ false hac hperm hin]
  trjitt_x86_req
  exact ⟨_, rfl, ⟨rfl, rfl, by simp [State.withMem], rfl, rfl, rfl, htf, hac, rfl, rfl, hss⟩⟩

theorem step_mov8mr (h : Is pk df s ⟨r, g, mem, vec, cf, zf⟩) (base : X64Reg) (disp : Int32)
    (src : X64Reg) (sp : HostSpan) (off : Nat) (hc : BytesAt prof.feat s r (mov8mr base disp src))
    (hperm : X86SpanPerm prof.feat s sp .write) (hin : off + 1 ≤ sp.len)
    (hea : g.get base + disp.toBitVec.signExtend 64 = Addr.add sp.base off) :
    ExecSteps prof 1 s (fun s' => Is pk df s' ⟨r.add (mov8mr base disp src).length, g,
      writeBytes mem (Addr.add sp.base off) (toBytesLE ((g.get src).setWidth 8) 1), vec, cf, zf⟩) := by
  exact step_mov8mr_of_decode h base disp src sp off hc hperm hin hea
    (fun f => decode_mov8mr prof.feat f base disp src)

theorem step_mov8mrCompact (h : Is pk df s ⟨r, g, mem, vec, cf, zf⟩) (base : X64Reg) (disp : Int32)
    (src : X64Reg) (sp : HostSpan) (off : Nat) (hc : BytesAt prof.feat s r (mov8mrCompact base disp src))
    (hperm : X86SpanPerm prof.feat s sp .write) (hin : off + 1 ≤ sp.len)
    (hea : g.get base + disp.toBitVec.signExtend 64 = Addr.add sp.base off) :
    ExecSteps prof 1 s (fun s' => Is pk df s' ⟨r.add (mov8mrCompact base disp src).length, g,
      writeBytes mem (Addr.add sp.base off) (toBytesLE ((g.get src).setWidth 8) 1), vec, cf, zf⟩) := by
  exact step_mov8mr_of_decode h base disp src sp off hc hperm hin hea
    (fun f => decode_mov8mrCompact prof.feat f base disp src)

theorem step_mov8mrCompact_nonvacuous :
    ∃ s : State, Is s.cpu.pkru s.cpu.rflags.df s
        ⟨s.cpu.rip, s.cpu.gpr, s.proc.mm.mem, s.cpu.vec, s.cpu.rflags.cf, s.cpu.rflags.zf⟩ ∧
      BytesAt X64Machine.zellicBaseProfile.feat s s.cpu.rip (mov8mrCompact rdi 0 rbx) ∧
      X86SpanPerm X64Machine.zellicBaseProfile.feat s ⟨s.cpu.gpr.get rdi, 1⟩ .write := by
  refine ⟨X64Machine.loadImage (emitMov8mr {} rdi 0 rbx).bytes .empty .empty, Is.of_state rfl rfl rfl, ?_, ?_⟩
  · unfold BytesAt
    decide +kernel
  · unfold X86SpanPerm
    decide +kernel

theorem step_movzx8_64_nonvacuous :
    ∃ s : State, s.cpu.rflags.tf = false ∧
      BytesAt X64Machine.zellicBaseProfile.feat s s.cpu.rip (movzx8_64 rbx rbx) := by
  refine ⟨X64Machine.loadImage (emitMovzx8_64 {} rbx rbx).bytes .empty .empty, rfl, ?_⟩
  unfold BytesAt
  decide +kernel

theorem step_movzx16_64_nonvacuous :
    ∃ s : State, s.cpu.rflags.tf = false ∧
      BytesAt X64Machine.zellicBaseProfile.feat s s.cpu.rip (movzx16_64 rbx rbx) := by
  refine ⟨X64Machine.loadImage (emitMovzx16_64 {} rbx rbx).bytes .empty .empty, rfl, ?_⟩
  unfold BytesAt
  decide +kernel

/-- `MOV [base + disp], r16`. -/
theorem step_mov16mr (h : Is pk df s ⟨r, g, mem, vec, cf, zf⟩) (base : X64Reg) (disp : Int32)
    (src : X64Reg) (sp : HostSpan) (off : Nat) (hc : BytesAt prof.feat s r (mov16mr base disp src))
    (hperm : X86SpanPerm prof.feat s sp .write) (hin : off + 2 ≤ sp.len)
    (hea : g.get base + disp.toBitVec.signExtend 64 = Addr.add sp.base off) :
    ExecSteps prof 1 s (fun s' => Is pk df s' ⟨r.add (mov16mr base disp src).length, g,
      writeBytes mem (Addr.add sp.base off) (toBytesLE ((g.get src).setWidth 16) 2), vec, cf, zf⟩) := by
  obtain ⟨hrip, hg, hmem, hvec, hcf, hzf, htf, hac, hdf, hpk, hss⟩ := h
  dsimp only at hrip hg hmem hvec hcf hzf
  subst hrip hg hmem hvec hcf hzf hdf hpk
  refine ExecSteps.one_of_bytesAt htf hc (fun f => X64Lazy.decode_mov16mr prof.feat f base disp src) ?_
  have hsext := decode_sext32_64_toNat disp.toUInt32
  have heq : disp.toUInt32.toBitVec = disp.toBitVec := rfl
  dsimp only [exec, Sem.mov, readOp, writeOp, memRef, effOffset, Prog.write]
  trjitt_x86_req
  have haddr : s.cpu.gpr.get base + 0 * BitVec.ofNat 64 1 +
      BitVec.ofNat 64 (Decode.sext 32 64 disp.toUInt32.toNat) = Addr.add sp.base off := by
    simpa [hsext, heq] using hea
  rw [haddr, show (16 / 8 : Nat) = 2 by decide,
      X64Lazy.x86_checkAccess_rip_rf_w prof.feat s sp .write _ off 2 _ false hac hperm hin]
  trjitt_x86_req
  exact ⟨_, rfl, ⟨rfl, rfl, by simp [State.withMem], rfl, rfl, rfl, htf, hac, rfl, rfl, hss⟩⟩

/-- `MOV dword [base + disp], imm32`. -/
theorem step_mov32mi (h : Is pk df s ⟨r, g, mem, vec, cf, zf⟩) (base : X64Reg) (disp : Int32)
    (imm : UInt32) (sp : HostSpan) (off : Nat) (hc : BytesAt prof.feat s r (mov32mi base disp imm))
    (hperm : X86SpanPerm prof.feat s sp .write) (hin : off + 4 ≤ sp.len)
    (hea : g.get base + disp.toBitVec.signExtend 64 = Addr.add sp.base off) :
    ExecSteps prof 1 s (fun s' => Is pk df s' ⟨r.add (mov32mi base disp imm).length, g,
      writeBytes mem (Addr.add sp.base off) (toBytesLE imm.toBitVec 4), vec, cf, zf⟩) := by
  obtain ⟨hrip, hg, hmem, hvec, hcf, hzf, htf, hac, hdf, hpk, hss⟩ := h
  dsimp only at hrip hg hmem hvec hcf hzf
  subst hrip hg hmem hvec hcf hzf hdf hpk
  refine ExecSteps.one_of_bytesAt htf hc (fun f => X64Lazy.decode_mov32mi prof.feat f base disp imm) ?_
  have hsext := decode_sext32_64_toNat disp.toUInt32
  have heq : disp.toUInt32.toBitVec = disp.toBitVec := rfl
  dsimp only [exec, Sem.mov, readOp, writeOp, memRef, effOffset, Prog.write]
  trjitt_x86_req
  have haddr : s.cpu.gpr.get base + 0 * BitVec.ofNat 64 1 +
      BitVec.ofNat 64 (Decode.sext 32 64 disp.toUInt32.toNat) = Addr.add sp.base off := by
    simpa [hsext, heq] using hea
  rw [haddr, show (32 / 8 : Nat) = 4 by decide,
      X64Lazy.x86_checkAccess_rip_rf_w prof.feat s sp .write _ off 4 _ false hac hperm hin]
  trjitt_x86_req
  exact ⟨_, rfl, ⟨rfl, rfl, by simp [State.withMem], rfl, rfl, rfl, htf, hac, rfl, rfl, hss⟩⟩

theorem step_mov64mi (h : Is pk df s ⟨r, g, mem, vec, cf, zf⟩) (base : X64Reg) (disp : Int32)
    (imm : Int32) (sp : HostSpan) (off : Nat) (hc : BytesAt prof.feat s r (mov64mi base disp imm))
    (hperm : X86SpanPerm prof.feat s sp .write) (hin : off + 8 ≤ sp.len)
    (hea : g.get base + disp.toBitVec.signExtend 64 = Addr.add sp.base off) :
    ExecSteps prof 1 s (fun s' => Is pk df s' ⟨r.add (mov64mi base disp imm).length, g,
      writeBytes mem (Addr.add sp.base off) (toBytesLE (sext32To64 imm).toBitVec 8), vec, cf, zf⟩) := by
  obtain ⟨hrip, hg, hmem, hvec, hcf, hzf, htf, hac, hdf, hpk, hss⟩ := h
  dsimp only at hrip hg hmem hvec hcf hzf
  subst hrip hg hmem hvec hcf hzf hdf hpk
  refine ExecSteps.one_of_bytesAt htf hc (fun f => X64Lazy.decode_mov64mi prof.feat f base disp imm) ?_
  have hsext := decode_sext32_64_toNat disp.toUInt32
  have heq : disp.toUInt32.toBitVec = disp.toBitVec := rfl
  dsimp only [exec, Sem.mov, readOp, writeOp, memRef, effOffset, Prog.write]
  trjitt_x86_req
  have haddr : s.cpu.gpr.get base + 0 * BitVec.ofNat 64 1 +
      BitVec.ofNat 64 (Decode.sext 32 64 disp.toUInt32.toNat) = Addr.add sp.base off := by
    simpa [hsext, heq] using hea
  rw [haddr, show (64 / 8 : Nat) = 8 by decide,
      X64Lazy.x86_checkAccess_rip_rf_w prof.feat s sp .write _ off 8 _ false hac hperm hin]
  trjitt_x86_req
  have hu := decode_sext32_64_toNat imm.toUInt32
  have he : imm.toUInt32.toBitVec = imm.toBitVec := rfl
  rw [sext32To64_toBitVec]
  exact ⟨_, rfl, ⟨rfl, rfl, by simp [State.withMem, hu, he, setWidth_64_self], rfl, rfl, rfl, htf, hac, rfl, rfl, hss⟩⟩

theorem step_mov64mi_nonvacuous :
    ∃ s : State, Is s.cpu.pkru s.cpu.rflags.df s
        ⟨s.cpu.rip, s.cpu.gpr, s.proc.mm.mem, s.cpu.vec, s.cpu.rflags.cf, s.cpu.rflags.zf⟩ ∧
      BytesAt X64Machine.zellicBaseProfile.feat s s.cpu.rip (mov64mi rdi 0 (-1)) ∧
      X86SpanPerm X64Machine.zellicBaseProfile.feat s ⟨s.cpu.gpr.get rdi, 8⟩ .write := by
  refine ⟨X64Machine.loadImage (emitMov64mi {} rdi 0 (-1)).bytes .empty .empty, Is.of_state rfl rfl rfl, ?_, ?_⟩
  · unfold BytesAt
    decide +kernel
  · unfold X86SpanPerm
    decide +kernel

/-- A `w`-byte store of the low bytes of `src`. -/
theorem step_storeW (h : Is pk df s ⟨r, g, mem, vec, cf, zf⟩) (w : MemWidth) (base : X64Reg)
    (disp : Int32) (src : X64Reg) (sp : HostSpan) (off : Nat)
    (hc : BytesAt prof.feat s r (memStoreWidth w base disp src))
    (hperm : X86SpanPerm prof.feat s sp .write) (hin : off + w.bytes.toNat ≤ sp.len)
    (hea : g.get base + disp.toBitVec.signExtend 64 = Addr.add sp.base off) :
    ExecSteps prof 1 s (fun s' => Is pk df s' ⟨r.add (memStoreWidth w base disp src).length, g,
      writeBytes mem (Addr.add sp.base off)
        (toBytesLE ((g.get src).setWidth (8 * w.bytes.toNat)) w.bytes.toNat), vec, cf, zf⟩) := by
  have h0 : Is pk df s ⟨Addr.add r 0, g, mem, vec, cf, zf⟩ := by rw [addr_add_zero]; exact h
  have hc0 : BytesAt prof.feat s (Addr.add r 0) (memStoreWidth w base disp src) := by
    rw [addr_add_zero]; exact hc
  cases w
  · exact step_mov8mrCompact h base disp src sp off hc hperm hin hea
  · exact step_mov16mr h base disp src sp off hc hperm hin hea
  · refine (X64StoreFault.K.mov32mr h0 base disp src _ sp off hc0 hperm hin hea (Nat.zero_add _)).mono
      fun s' hs => hs
  · refine (X64StoreFault.K.mov64mr h0 base disp src _ sp off hc0 hperm hin hea (Nat.zero_add _)).mono
      fun s' hs => ?_
    have e : (g.get src).setWidth (8 * MemWidth.b8.bytes.toNat) = g.get src :=
      BitVec.setWidth_eq _
    rw [e]; exact hs

/-- The bytes a `w`-byte store writes for the guest value `v`. -/
theorem storeBytes_eq (w : MemWidth) (v : UInt64) :
    toBytesLE (v.toBitVec.setWidth (8 * w.bytes.toNat)) w.bytes.toNat =
      toBytesLE v.toBitVec w.bytes.toNat := by
  apply List.ext_getElem
  · simp [toBytesLE]
  · intro k h1 h2
    have hk : k < w.bytes.toNat := by simpa [toBytesLE] using h1
    have hw : w.bytes.toNat ≤ 8 := by cases w <;> decide
    rw [X64Lazy.zellicX86_toBytesLE_setWidth_eq_u64ByteLE v _ k hw hk]
    exact (X64StoreFaultGuest.toBytesLE_getElem_u64 v _ k hk hw).symm

end Steps

/-! ## 2. The block invariant of the memory slots -/

/-- Native-stack bytes a slow access may use below the block's `rsp`: the saved address, the
    return address and the translation helper with its host callback. -/
abbrev helperRoom : Nat := 304

/-- What a memory slot relies on and keeps. `env` is the host's view of the same activation as
    the site `L`; the entry frame's `rsp` is `stack.base + top`, the block's `stack.base + hi`.
    `HL` is the layout in force, whose flat regions are the arena's. The two window tables of the
    entry frame hold what the refresh helper computes from the context for `cfg`. `saved`, `codeR`
    and `calls` are what a return to the C caller and the next call need of the state: the registers
    the prologue saved, the image readable as data, and a call depth the guest can reach. -/
structure MemInv (ver : Version) (cfg : AgaveConfig) (feat : Features) (env : HostEnv)
    (HL : HostLayout) (L : X64Site) (top : Nat) (st : PackedIrState) (s : State)
    (policy : HostLayout → GuestMem → Prop := by table_policy) : Prop where
  inv    : X64Rel.Inv feat L st s
  ctx    : env.ctx = L.arena.ctxBase
  code   : env.code = L.arena.codeSpan
  stack  : env.stack = L.arena.hostSpSpan
  env_ok : EnvOk feat env s
  df     : s.cpu.rflags.df = false
  entry  : L.entryRsp = Addr.add env.stack.base top
  topIn  : top + 272 ≤ env.stack.len
  rsp    : ∃ hi, s.cpu.gpr.get rsp = Addr.add env.stack.base hi ∧ helperRoom ≤ hi ∧ hi ≤ top ∧
             (env.stack.base.toNat + hi) % 16 = 0
  depth  : 112 * st.vm.frames.size ≤ top
  flat   : HL.flatPtr = L.arena.regionPtr
  serv   : HL.Servable feat env st.vm.mem s
  mapped : GuestMapped ver feat env HL st.vm.mem s policy
  tables : X64StoreFault.TablesHold ver cfg env top s.proc.mm.mem
  tramp  : TrampOk feat env s.proc.mm.mem
  saved  : ∀ i, i < 7 →
             rd64 s.proc.mm.mem (Addr.add env.stack.base (top + (216 + 8 * i))) = L.caller i
  codeR  : X86SpanPerm feat s env.code .read
  calls  : st.vm.frames.size ≤ cfg.maxCallDepth

section Inv

variable {ver : Version} {cfg : AgaveConfig} {feat : Features} {env : HostEnv} {HL : HostLayout}
  {L : X64Site} {top : Nat} {st st' : PackedIrState} {s t : State}

/-- The flat regions of a mapped guest memory, as the arena describes them. -/
theorem gmem_of_mapped {policy : HostLayout → GuestMem → Prop} {m m' : GuestMem}
    (hf : HL.flatPtr = L.arena.regionPtr) (hm : GuestMapped ver feat env HL m' t policy)
    {mem : ZellicX86.Memory} (h : X86GuestMemMapped L.arena m mem)
    (hlay : ∀ rid, (getRegion m' rid).data.size = (getRegion m rid).data.size ∧
      (getRegion m' rid).writable = (getRegion m rid).writable) :
    X86GuestMemMapped L.arena m' t.proc.mm.mem := by
  obtain ⟨g1, _, _, g4, g5, _, g7, g8, _, g10, g11, _⟩ := h
  have hs : ∀ rid, X86RegionBytesSynced (L.arena.regionPtr rid) (getRegion m' rid)
      t.proc.mm.mem := fun rid => by rw [← hf]; exact hm.flat_sync rid
  exact ⟨(hlay .rodata).1.trans g1, hm.rodata_ro, hs .rodata,
    (hlay .stack).1.trans g4, (hlay .stack).2.trans g5, hs .stack,
    (hlay .heap).1.trans g7, (hlay .heap).2.trans g8, hs .heap,
    (hlay .input).1.trans g10, (hlay .input).2.trans g11, hs .input⟩

theorem gmem_writable {m : GuestMem} {mem : ZellicX86.Memory} (h : X86GuestMemMapped L.arena m mem)
    (rid : MemRegionId) : (getRegion m rid).writable = L.arena.regionWritable rid := by
  obtain ⟨_, g2, _, _, g5, _, _, g8, _, _, g11, _⟩ := h
  cases rid <;> assumption

/-- The context words `X64CtxMeta` names are among those `GuestMapped` fixes. -/
theorem ctxMeta_of_mapped {policy : HostLayout → GuestMem → Prop} {m : GuestMem} (hc : env.ctx = L.arena.ctxBase)
    (hf : HL.flatPtr = L.arena.regionPtr) (hm : GuestMapped ver feat env HL m t policy)
    (hg : X86GuestMemMapped L.arena m t.proc.mm.mem) : X64CtxMeta L.arena t := by
  have hp : ∀ rid, rd64 t.proc.mm.mem (L.arena.ctxBase.add (flatPtrOff rid)) =
      L.arena.regionPtr rid := fun rid => by rw [← hc, ← hf]; exact hm.flat_ptr rid
  have hl : ∀ rid, rd64 t.proc.mm.mem (L.arena.ctxBase.add (flatLenOff rid)) =
      BitVec.ofNat 64 (L.arena.regionLen rid) := fun rid => by
    rw [← hc, ← (hg.region_synced rid).1]; exact hm.flat_len rid
  have hwp : ∀ rid, rid ≠ .rodata → rd64 t.proc.mm.mem (L.arena.ctxBase.add (flatWptrOff rid)) =
      L.arena.regionPtr rid := fun rid hr => by rw [← hc, ← hf]; exact hm.flat_wptr rid hr
  exact ⟨hp .rodata, hl .rodata, hp .stack, hl .stack, hp .heap, hl .heap, hp .input, hl .input,
    hwp .stack (by decide), hwp .heap (by decide), hwp .input (by decide)⟩

theorem perms_of_mapped {policy : HostLayout → GuestMem → Prop} {m : GuestMem} (hctx : env.ctx = L.arena.ctxBase)
    (hst : env.stack = L.arena.hostSpSpan) (henv : EnvOk feat env t)
    (hf : HL.flatPtr = L.arena.regionPtr) (hm : GuestMapped ver feat env HL m t policy)
    (hg : X86GuestMemMapped L.arena m t.proc.mm.mem) : X64Perms feat L.arena t := by
  have hsp : ∀ rid, (⟨HL.flatPtr rid, (getRegion m rid).data.size⟩ : HostSpan) =
      L.arena.regionSpan rid := fun rid => by
    rw [hf, (hg.region_synced rid).1]; rfl
  have hcs : env.ctxSpan = L.arena.ctxSpan := by
    show HostSpan.mk _ _ = HostSpan.mk _ _; rw [hctx]
  exact ⟨fun rid => hsp rid ▸ hm.owned_read _ (.flat rid),
    fun rid hw => hsp rid ▸ hm.flat_write rid ((gmem_writable hg rid).trans hw),
    hst ▸ henv.stack_read, hst ▸ henv.stack_write, hcs ▸ henv.ctx_read, hcs ▸ henv.ctx_write⟩

/-- **How the invariant survives a memory change.** The new state has the same `rsp`, `rbp` and
    native-stack bytes from `rsp` up to the return address, the window tables excepted, and holds a
    guest memory of the same flat layout under some layout with the same flat regions. -/
theorem MemInv.rebuild {policy : HostLayout → GuestMem → Prop} (hI : MemInv ver cfg feat env HL L top st s policy)
    (hrsp : t.cpu.gpr.get Trjitt.Emit.X64Encoder.rsp = s.cpu.gpr.get Trjitt.Emit.X64Encoder.rsp)
    (hrbp : t.cpu.gpr.get Trjitt.Emit.X64Encoder.rbp = s.cpu.gpr.get Trjitt.Emit.X64Encoder.rbp)
    (hac : t.cpu.rflags.ac = false) (hdf : t.cpu.rflags.df = false)
    (hss : t.thread.shstk = none) (henv : EnvOk feat env t)
    (hfr : st'.vm.frames = st.vm.frames) (h10 : st'.vm.getReg 10 = st.vm.getReg 10)
    (hstk : ∀ a : Addr, (s.cpu.gpr.get Trjitt.Emit.X64Encoder.rsp).toNat ≤ a.toNat →
      a.toNat < env.stack.base.toNat + top + 272 → ¬ X64StoreFault.TableBytes env top a →
      t.proc.mm.mem.readByte a = s.proc.mm.mem.readByte a)
    (hcode : X86SpanPerm feat t env.code .read)
    (hlay : ∀ rid, (getRegion st'.vm.mem rid).data.size = (getRegion st.vm.mem rid).data.size ∧
      (getRegion st'.vm.mem rid).writable = (getRegion st.vm.mem rid).writable)
    {HL' : HostLayout} (hf : HL'.flatPtr = L.arena.regionPtr) (hserv : HL'.Servable feat env st'.vm.mem t)
    (hm : GuestMapped ver feat env HL' st'.vm.mem t policy)
    (htab : X64StoreFault.TablesHold ver cfg env top t.proc.mm.mem)
    (htr : TrampOk feat env t.proc.mm.mem) : MemInv ver cfg feat env HL' L top st' t policy := by
  have hg := gmem_of_mapped hf hm hI.inv.gmem hlay
  refine ⟨?_, hI.ctx, hI.code, hI.stack, henv, hdf, hI.entry, hI.topIn, ?_,
    by rw [hfr]; exact hI.depth, hf, hserv, hm, htab, htr, fun i hi => ?_, hcode, by rw [hfr]; exact hI.calls⟩
  · unfold X64Rel.Inv
    rw [hfr, h10]
    have hc := hI.env_ok.stack_canon
    have hin := hI.topIn
    have he : L.entryRsp.toNat = env.stack.base.toNat + top := by
      rw [hI.entry]; exact span_add_toNat hc (by omega)
    unfold HostSpan.canonicalLa48 la48UserLimit at hc
    have hd := hI.depth
    refine ⟨hrbp.trans hI.inv.top, ?_, hg, ctxMeta_of_mapped hI.ctx hf hm hg,
      perms_of_mapped hI.ctx hI.stack henv hf hm hg, hac, hss, henv.noalias⟩
    rw [hrsp]
    exact hI.inv.frames.congr (by omega) (by omega) (fun a h1 h2 => hstk a h1 (by omega)
      (by unfold X64StoreFault.TableBytes; omega))
  · obtain ⟨hi, h1, h2⟩ := hI.rsp
    exact ⟨hi, hrsp.trans h1, h2⟩
  · rw [← hI.saved i hi]
    obtain ⟨o, h1, _, h3, _⟩ := hI.rsp
    have hc := hI.env_ok.stack_canon
    have hin := hI.topIn
    refine rd64_congr fun j hj => ?_
    rw [addr_add_add]
    have e := span_add_toNat hc (i := top + (216 + 8 * i) + j) (by omega)
    have eo := span_add_toNat hc (i := o) (by omega)
    exact hstk _ (by rw [h1, e, eo]; omega) (by rw [e]; omega)
      (by unfold X64StoreFault.TableBytes; rw [e]; omega)

/-- `EnvOk` reads the host state through memory and `PKRU` only. -/
theorem envOk_of_sameMem (h : EnvOk feat env s) (hm : t.proc.mm.mem = s.proc.mm.mem)
    (hpk : t.cpu.pkru = s.cpu.pkru) : EnvOk feat env t := by
  have hc : ∀ (feat : Features) (pk : BitVec 32) (acc : Access) (a : Addr),
      t.proc.mm.mem.check feat pk acc a = s.proc.mm.mem.check feat pk acc a :=
    fun _ _ _ _ => by rw [hm]
  exact { h with
    ctx_read := spanPerm_frame hpk hc h.ctx_read
    ctx_write := spanPerm_frame hpk hc h.ctx_write
    stack_read := spanPerm_frame hpk hc h.stack_read
    stack_write := spanPerm_frame hpk hc h.stack_write
    noalias := by rw [hm]; exact h.noalias }

/-- A step that writes no memory and keeps `rsp` and `rbp`. -/
theorem MemInv.sameMem {policy : HostLayout → GuestMem → Prop} (hI : MemInv ver cfg feat env HL L top st s policy)
    (hmem : t.proc.mm.mem = s.proc.mm.mem) (hpk : t.cpu.pkru = s.cpu.pkru)
    (hrsp : t.cpu.gpr.get Trjitt.Emit.X64Encoder.rsp = s.cpu.gpr.get Trjitt.Emit.X64Encoder.rsp)
    (hrbp : t.cpu.gpr.get Trjitt.Emit.X64Encoder.rbp = s.cpu.gpr.get Trjitt.Emit.X64Encoder.rbp)
    (hac : t.cpu.rflags.ac = false) (hdf : t.cpu.rflags.df = false)
    (hss : t.thread.shstk = none) (hm : st'.vm.mem = st.vm.mem)
    (hfr : st'.vm.frames = st.vm.frames) (h10 : st'.vm.getReg 10 = st.vm.getReg 10) :
    MemInv ver cfg feat env HL L top st' t policy := by
  have h1 := hI.flat
  have h2 : HL.Servable feat env st.vm.mem t :=
    hI.serv.frame hpk (fun _ _ _ _ => by rw [hmem]) (fun _ => rfl) rfl
  have h3 := hI.mapped
  refine hI.rebuild hrsp hrbp hac hdf hss (envOk_of_sameMem hI.env_ok hmem hpk) hfr h10
    (fun a _ _ _ => by rw [hmem]) (spanPerm_frame hpk (fun _ _ _ _ => by rw [hmem]) hI.codeR) (fun rid => by rw [hm]; exact ⟨rfl, rfl⟩) h1 (by rw [hm]; exact h2)
    (by rw [hm]; exact h3.frame hI.env_ok hpk (fun _ _ _ _ => by rw [hmem]) (fun _ _ => by rw [hmem]))
    (by rw [hmem]; exact hI.tables) (by rw [hmem]; exact hI.tramp)

/-- The code image survives a write inside a span that holds guest data. -/
theorem loaded_of_wrote {m : GuestMem} {sp : HostSpan} {o : Nat} {bs : List Byte}
    {img : ByteArray} (hm : GuestMapped ver feat env HL m s) (henv : EnvOk feat env s)
    (hsp : HL.Owns m sp) (hw : X64StoreFaultGuest.WroteIn s t sp o bs)
    (hlen : img.size ≤ env.code.len)
    (h : CodeBuf.LoadedX64 feat s env.code.base img) :
    CodeBuf.LoadedX64 feat t env.code.base img := by
  intro i hi
  obtain ⟨h1, h2, h3⟩ := h i hi
  refine ⟨h1, ?_, ?_⟩
  · rw [hw.pkru, hw.check henv.noalias]; exact h2
  · rw [hw.other henv.noalias (hm.owned_canon sp hsp) henv.code_canon (hm.owned_sep sp hsp).2.2 i
      (by omega)]
    exact h3

/-- A write outside the context and outside the window tables keeps the tables right and the
    trampoline usable. -/
theorem slow_of_wrote {sp : HostSpan} {o : Nat} {bs : List Byte} (henv : EnvOk feat env s)
    (hw : X64StoreFaultGuest.WroteIn s t sp o bs) (hcan : sp.canonicalLa48)
    (hd : sp.disjoint env.ctxSpan)
    (hb : ∀ i, top + 56 ≤ i → i < top + 216 →
      t.proc.mm.mem.readByte (Addr.add env.stack.base i) =
        s.proc.mm.mem.readByte (Addr.add env.stack.base i))
    (htab : X64StoreFault.TablesHold ver cfg env top s.proc.mm.mem)
    (htr : TrampOk feat env s.proc.mm.mem) :
    X64StoreFault.TablesHold ver cfg env top t.proc.mm.mem ∧
      TrampOk feat env t.proc.mm.mem := by
  have hf : ∀ k, k ≤ 30 → env.field64 t.proc.mm.mem (8 * k) = env.field64 s.proc.mm.mem (8 * k) :=
    fun k hk => hw.field64 henv hcan hd _ (by omega)
  have e : env.tramp t.proc.mm.mem = env.tramp s.proc.mm.mem := hf 22 (by decide)
  refine ⟨fun j hj => ?_, by rw [e]; exact htr.ne, by rw [e]; exact htr.canon,
    by rw [e]; exact htr.out⟩
  rw [X64StoreFault.tblWords_congr ver cfg (fun k hk => hf k (by omega)) (fun _ => hf 21 (by decide)),
    ← htab j hj]
  refine rd64_congr fun i hi => ?_
  rw [addr_add_add]
  exact hb _ (by omega) (by omega)

/-- The accounts are as many and as long as before. -/
def SameExts (m m' : GuestMem) : Prop :=
  m'.extRegions.size = m.extRegions.size ∧ ∀ i, i < m.extRegions.size → (m'.extRegions[i]!).data.size = (m.extRegions[i]!).data.size

theorem SameExts.of_layout {m m' : GuestMem} (h : ExtMemLayoutEq m m') : SameExts m m' :=
  ⟨h.2.1.symm, fun i hi => by
    have := h.2.2 i hi (by rw [← h.2.1]; exact hi)
    rw [getElem!_pos m.extRegions i hi, getElem!_pos m'.extRegions i (by rw [← h.2.1]; exact hi)]
    exact this.2.1.symm⟩

/-- Rebuild `MemInv` after writing the list `bs` into an owned span.
    The caller supplies the post-write guest mapping and the region, frame
    and register facts. In `slot_stored`, the store site and the machine step
    connect these bytes to the low bytes of a particular value. -/
theorem MemInv.stored {sp : HostSpan} {o : Nat} {bs : List Byte}
    (hI : MemInv ver cfg feat env HL L top st s)
    (hexts : SameExts st.vm.mem st'.vm.mem) (hsp : HL.Owns st.vm.mem sp) (hw : X64StoreFaultGuest.WroteIn s t sp o bs)
    (hm' : GuestMapped ver feat env HL st'.vm.mem t)
    (hrsp : t.cpu.gpr.get Trjitt.Emit.X64Encoder.rsp = s.cpu.gpr.get Trjitt.Emit.X64Encoder.rsp)
    (hrbp : t.cpu.gpr.get Trjitt.Emit.X64Encoder.rbp = s.cpu.gpr.get Trjitt.Emit.X64Encoder.rbp)
    (hac : t.cpu.rflags.ac = false) (hdf : t.cpu.rflags.df = false)
    (hss : t.thread.shstk = none) (hfr : st'.vm.frames = st.vm.frames)
    (h10 : st'.vm.getReg 10 = st.vm.getReg 10)
    (hlay : ∀ rid, (getRegion st'.vm.mem rid).data.size = (getRegion st.vm.mem rid).data.size ∧
      (getRegion st'.vm.mem rid).writable = (getRegion st.vm.mem rid).writable) :
    MemInv ver cfg feat env HL L top st' t := by
  have henv := hI.env_ok
  have hm := hI.mapped
  have hf := hI.flat
  have hcan := hm.owned_canon sp hsp
  obtain ⟨hdc, hds, _⟩ := hm.owned_sep sp hsp
  obtain ⟨ht1, ht2⟩ := slow_of_wrote henv hw hcan hdc
    (fun i _ h2 => hw.other henv.noalias hcan henv.stack_canon hds i (by have := hI.topIn; omega))
    hI.tables hI.tramp
  refine hI.rebuild hrsp hrbp hac hdf hss (hw.envOk henv) hfr h10 (fun a h1 h2 _ => ?_)
    (spanPerm_frame hw.pkru (hw.check henv.noalias) hI.codeR) hlay hf
    (hI.serv.frame hw.pkru (hw.check henv.noalias) (fun rid => (hlay rid).1) hexts.1 hexts.2)
    hm' ht1 ht2
  obtain ⟨hi, hr, _, hle, _⟩ := hI.rsp
  have htop := hI.topIn
  have hc := henv.stack_canon
  have e1 := span_add_toNat hc (i := hi) (by omega)
  rw [hr, e1] at h1
  have e2 := span_add_toNat hc (i := a.toNat - env.stack.base.toNat) (by omega)
  have ea : a = Addr.add env.stack.base (a.toNat - env.stack.base.toNat) :=
    BitVec.eq_of_toNat_eq (by rw [e2]; omega)
  rw [ea]
  exact hw.other henv.noalias hcan hc hds _ (by omega)

end Inv

/-! ## 3. One access as a slot -/

/-- The effect of a memory slot: the invariant holds again, every general register outside `rs`
    and every vector register keeps its value. -/
def MemEff (ver : Version) (cfg : AgaveConfig) (feat : Features) (env : HostEnv)
    (HL : HostLayout) (L : X64Site) (top : Nat) (rs : List X64Reg) (policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop := by table_policy) : Effect := fun _ s st' t =>
  MemInv ver cfg feat env HL L top st' t ∧ Keep rs s.cpu.gpr t.cpu.gpr ∧ t.cpu.vec = s.cpu.vec

/-- One CU charged, the guest memory replaced by `m'`, control at the next slot. -/
def storedTo (st : PackedIrState) (m' : GuestMem) : PackedIrState :=
  { st with
    vm := { st.vm with cu := st.vm.cu - 1, mem := m', pc := st.vm.pc + 1 }
    coldMidBlock := false }

theorem writeRegion_ext (m : GuestMem) (rid : MemRegionId) (o : Nat) (w : MemWidth) (v : UInt64) :
    (writeRegionBytes m rid o w v).extRegions = m.extRegions := by cases rid <;> rfl

theorem keep_set (g : Gprs) (r : X64Reg) (v : BitVec 64) : Keep [r] g (g.set r v) :=
  fun r' h => gprs_get_set_ne _ (fun e => h (by rw [e]; exact List.mem_singleton.mpr rfl)) _

/-- Where a guest store lands: the `w` bytes at `sp.base + o` lie in a host span that holds guest
    data, may be written, and writing the low bytes of `v` there turns the mapping of `m` into a
    mapping of `m'`, a memory of the same layout. -/
structure StoreSite (ver : Version) (feat : Features) (env : HostEnv) (HL : HostLayout)
    (m m' : GuestMem) (sp : HostSpan) (o : Nat) (w : MemWidth) (v : UInt64) (s : State) (policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop := by table_policy) : Prop where
  owns : HL.Owns m sp
  fits : o + w.bytes.toNat ≤ sp.len
  perm : X86SpanPerm feat s ⟨Addr.add sp.base o, w.bytes.toNat⟩ .write
  done : ∀ s'' : State, s''.proc.mm.mem = writeBytes s.proc.mm.mem (Addr.add sp.base o)
           (toBytesLE v.toBitVec w.bytes.toNat) → s''.cpu.pkru = s.cpu.pkru →
           GuestMapped ver feat env HL m' s''
  layout : ExtMemLayoutEq m m'

theorem extLayout_flat {m m' : GuestMem} (h : ExtMemLayoutEq m m') (rid : MemRegionId) :
    (getRegion m' rid).vaddr = (getRegion m rid).vaddr ∧
    (getRegion m' rid).data.size = (getRegion m rid).data.size ∧
    (getRegion m' rid).writable = (getRegion m rid).writable := by
  obtain ⟨⟨v1, s1, w1, v2, s2, w2, v3, s3, w3, v4, s4, w4⟩, _⟩ := h
  cases rid <;> refine ⟨?_, ?_, ?_⟩ <;> (symm; assumption)

theorem writeRegion_layoutEq (m : GuestMem) (rid : MemRegionId) (o : Nat) (w : MemWidth)
    (v : UInt64) : ExtMemLayoutEq m (writeRegionBytes m rid o w v) := by
  refine ⟨?_, by rw [writeRegion_ext]; exact extRegionsLayoutEq_refl _⟩
  cases rid <;> simp [MemLayoutEq, writeRegionBytes, writeBytesLE_size]

theorem StoreSite.lay {ver : Version} {feat : Features} {env : HostEnv} {HL : HostLayout}
    {m m' : GuestMem} {sp : HostSpan} {o : Nat} {w : MemWidth} {v : UInt64} {s : State}
    (S : StoreSite ver feat env HL m m' sp o w v s) (rid : MemRegionId) :
    (getRegion m' rid).data.size = (getRegion m rid).data.size ∧
      (getRegion m' rid).writable = (getRegion m rid).writable :=
  (extLayout_flat S.layout rid).2

theorem StoreSite.exts {ver : Version} {feat : Features} {env : HostEnv} {HL : HostLayout}
    {m m' : GuestMem} {sp : HostSpan} {o : Nat} {w : MemWidth} {v : UInt64} {s : State}
    (S : StoreSite ver feat env HL m m' sp o w v s) :
    SameExts m m' := .of_layout S.layout

/-- A store inside a writable flat region. -/
theorem StoreSite.flat {ver : Version} {feat : Features} {env : HostEnv} {HL : HostLayout}
    {m : GuestMem} {s : State} {rid : MemRegionId} {o : Nat} {w : MemWidth}
    (hm : GuestMapped ver feat env HL m s) (henv : EnvOk feat env s) (hrid : rid ≠ .rodata)
    (hwr : (getRegion m rid).writable = true)
    (hin : o + w.bytes.toNat ≤ (getRegion m rid).data.size) (v : UInt64) :
    StoreSite ver feat env HL m (writeRegionBytes m rid o w v)
      ⟨HL.flatPtr rid, (getRegion m rid).data.size⟩ o w v s :=
  ⟨.flat rid, hin, X64StoreFault.subspan_perm (hm.flat_write rid hwr) hin,
    fun _ h1 h2 => (X64StoreFaultGuest.guestMapped_store_flat hm henv hrid v hin h1 h2).1,
    writeRegion_layoutEq _ _ _ _ _⟩

/-- The site a store helper's non-null result names. -/
theorem StoreSite.of_translated {ver : Version} {feat : Features} {cfg : AgaveConfig}
    {env : HostEnv} {HL : HostLayout} {m m' : GuestMem} {s : State} {w : MemWidth}
    {addr v : UInt64} {res : BitVec 64} (h : Translated ver feat cfg env HL m w addr v res s)
    (hs : m.storeWithCfg cfg w addr v = some m') :
    ∃ sp o, res = Addr.add sp.base o ∧ StoreSite ver feat env HL m m' sp o w v s := by
  obtain ⟨_, hp, ⟨sp, o, ho, he, hb⟩, hd⟩ := h.hit m' hs
  subst he
  exact ⟨sp, o, rfl, ho, hb, hp, fun s'' h1 h2 => (hd s'' h1 h2).1,
    extMemLayoutEq_guestMem_storeWithCfg hs⟩

section Slot

variable {ver : Version} {cfg : AgaveConfig} {env : HostEnv} {HL : HostLayout} {L : X64Site} {top : Nat}
  {st : PackedIrState} {a : X64Arch} {ms : X64Arch.MachineState} {img : ByteArray} {ir : PackedIrProg}
  {sys : SyscallHandler} {n : Int} {off : Nat}

/-- **A load slot of one instruction** `dst := zext (w bytes at [base + disp])`. -/
theorem slot_load {policy : HostLayout → GuestMem → Prop} {w : MemWidth} {d : Fin 10} {base : X64Reg} {disp : Int32} {sp : HostSpan}
    {o : Nat} {v : UInt64}
    (hI : MemInv ver cfg a.profile.feat env HL L top st ms.1 policy) (hrel : X64Boundary ms.1 st (n + 1))
    (hat : X64At a.profile.feat env.code.base img off ms.1)
    (hc : BytesAt a.profile.feat ms.1 (Addr.add env.code.base off)
      (memLoadWidth w (hostReg d) base disp))
    (hperm : X86SpanPerm a.profile.feat ms.1 sp .read) (hin : o + w.bytes.toNat ≤ sp.len)
    (hea : ms.1.cpu.gpr.get base + disp.toBitVec.signExtend 64 = Addr.add sp.base o)
    (hv : (ofBytesLE (8 * w.bytes.toNat)
      (readBytes ms.1.proc.mm.mem (Addr.add sp.base o) w.bytes.toNat)).setWidth 64 = v.toBitVec)
    (guest : stepPackedIr ir sys st = .cont (wrote st d.val.toUInt8 v (st.vm.pc + 1))) :
    SlotStep a (fun _ s st' t => MemInv ver cfg a.profile.feat env HL L top st' t policy ∧
      Keep [hostReg d] s.cpu.gpr t.cpu.gpr ∧ t.cpu.vec = s.cpu.vec) env.code.base img ir sys st ms n
      (st.vm.pc + 1) (off + (memLoadWidth w (hostReg d) base disp).length) := by
  have hp := hI.inv.proc
  have h0 := Is.of_state hrel.1.1 hp.ac hp.shstk
  rw [hat.1] at h0
  obtain ⟨mt, hrun, hb, hs⟩ := a.of_execSteps
    (step_loadW h0 w (hostReg d) base disp sp o hc hperm hin hea) ms.2
  rw [hv] at hb hs
  have h10 : (wrote st d.val.toUInt8 v (st.vm.pc + 1)).vm.getReg 10 = st.vm.getReg 10 :=
    vmState_getReg_setReg_ne _ _ 10 v (fun h => fin10_ne10 d (by rw [← h]; rfl))
  have hd : (⟨d.val.toUInt8.toNat, fin10_lt10 d⟩ : Fin 10) = d := Fin.ext (fin10_toUInt8_toNat d)
  have hsim : X64SimRel (st.vm.setReg d.val.toUInt8 v) mt.1 :=
    x64SimRel_setReg hrel.1 (fin10_lt10 d) v hs.tf (by rw [hs.gpr, hd]; exact gprs_get_set_self _ _ _)
      (fun i hi => by
        rw [hs.gpr]
        exact gprs_get_set_ne _ (hostReg_ne_of_ne (fun e => hi (by
          rw [fin10_toUInt8_toNat, e]))) _)
  refine ⟨_, mt, 1, guest, rfl, rfl, by simp [wrote, PackedIrState.setReg, VmState.setReg], rfl,
    hrun, boundary_wrote hrel hsim (by rw [hs.gpr]; exact gprs_get_set_ne _ (hostReg_ne_x64Cu d) _),
    ⟨by rw [hs.rip, addr_add_add], loadedX64_of_same_mem_pkru hat.2 hs.mem hs.pkru⟩, ?_, ?_, hs.vec⟩
  · exact hI.sameMem hs.mem hs.pkru
      (by rw [hs.gpr]; exact gprs_get_set_ne _ (X64IsaLemmas.hostReg_ne_rsp d) _)
      (by rw [hs.gpr]; exact gprs_get_set_ne _ (X64IsaLemmas.hostReg_ne_rbp d) _)
      hs.ac (hs.df.trans hI.df) hs.shstk rfl rfl h10
  · rw [hs.gpr]; exact keep_set _ _ _

/-- **A store slot, done.** From `ms` the host reached `mt` keeping the vector registers and every
    general register outside `rs ⊆ {rax, rcx, rdx}`; the only memory change is the guest store at
    the site. -/
theorem slot_stored {m' : GuestMem} {sp : HostSpan} {w : MemWidth}
    {o k off' : Nat} {v : UInt64} {rs : List X64Reg} {g : Gprs} {cf zf : Bool}
    {mt : X64Arch.MachineState}
    (hI : MemInv ver cfg a.profile.feat env HL L top st ms.1) (hrel : X64Boundary ms.1 st (n + 1))
    (hlen : img.size ≤ env.code.len)
    (hat : X64At a.profile.feat env.code.base img off ms.1)
    (S : StoreSite ver a.profile.feat env HL st.vm.mem m' sp o w v ms.1)
    (hkeep : Keep rs ms.1.cpu.gpr g) (hrs : ∀ r ∈ rs, r = rax ∨ r = rcx ∨ r = rdx)
    (hrun : StepN a.machine k ms mt)
    (hs : Is ms.1.cpu.pkru ms.1.cpu.rflags.df mt.1 ⟨Addr.add env.code.base off', g,
      writeBytes ms.1.proc.mm.mem (Addr.add sp.base o) (toBytesLE v.toBitVec w.bytes.toNat),
      ms.1.cpu.vec, cf, zf⟩)
    (guest : stepPackedIr ir sys st = .cont (storedTo st m')) :
    SlotStep a (MemEff ver cfg a.profile.feat env HL L top rs) env.code.base img ir sys st ms n
      (st.vm.pc + 1) off' := by
  have hw : X64StoreFaultGuest.WroteIn ms.1 mt.1 sp o (toBytesLE v.toBitVec w.bytes.toNat) :=
    ⟨hs.mem, hs.pkru, by rw [zellicX86_toBytesLE_length]; exact S.fits⟩
  have hreg : ∀ r, r ≠ rax → r ≠ rcx → r ≠ rdx → mt.1.cpu.gpr.get r = ms.1.cpu.gpr.get r :=
    fun r h1 h2 h3 => by
      rw [hs.gpr]
      exact hkeep r (fun h => by rcases hrs r h with e | e | e <;> contradiction)
  refine ⟨_, mt, k, guest, rfl, rfl, rfl, rfl, hrun, ?_, ⟨hs.rip,
    loaded_of_wrote hI.mapped hI.env_ok S.owns hw hlen hat.2⟩, ?_, by rw [hs.gpr]; exact hkeep, hs.vec⟩
  · refine ⟨⟨hs.tf, hrel.1.2.1, fun i => ?_⟩, ?_⟩
    · rw [hreg _ (hostReg_ne_rax i) (hostReg_ne_rcx i) (hostReg_ne_rdx i)]; exact hrel.1.2.2 i
    · rw [hreg x64Cu (by decide) (by decide) (by decide), hrel.2]
      exact cu_debit_step st.vm.cu n
  · exact hI.stored S.exts S.owns hw
      (S.done mt.1 hs.mem hs.pkru)
      (hreg _ (by decide) (by decide) (by decide)) (hreg _ (by decide) (by decide) (by decide))
      hs.ac (hs.df.trans hI.df) hs.shstk rfl rfl S.lay

end Slot

/-! ## 4. The frame family -/

open Trjitt.Backend.FrameGuest (stackBase frameFits offsetOf_frame load_stack
  store_stack guest_frameLoad guest_frameStoreReg guest_frameStoreImm guest_frameBump)

/-- Where `r10` stands for an unchecked frame access: at least one whole frame of size `F` above
    the base of a writable guest stack, and not past its end. -/
structure FramePos (F : Nat) (st : PackedIrState) : Prop where
  writable : st.vm.mem.stack.writable = true
  lo : stackBase.toNat + F ≤ (st.vm.getReg 10).toNat
  hi : (st.vm.getReg 10).toNat ≤ stackBase.toNat + st.vm.mem.stack.data.size

theorem fits_bounds {F : Nat} {w : MemWidth} {off : Int16} (h : frameFits F w off = true) :
    off.toInt ≤ 0 := by
  simp only [frameFits, Bool.and_eq_true, decide_eq_true_eq] at h
  omega

/-- The displacement the emitter uses, added to the pinned register, is the host address of the
    guest frame byte. -/
theorem frame_ea {arena : NativeArena} {bias : Nat} {r10 : UInt64} {off : Int16} {o : Nat}
    (hb : bias ≤ 3968) (hoff : off.toInt ≤ 0)
    (ho : BitVec.ofNat 64 o = (r10 + sextInt64 off.toInt).toBitVec - stackBase.toBitVec) :
    x64HostFrameTop arena bias r10 +
      (Int32.ofInt (x64FrameDisp bias off).toInt).toBitVec.signExtend 64 =
        Addr.add arena.stackPtr o := by
  have h1 := off.le_toInt
  rw [int32_ofInt16_sext64]
  unfold x64FrameDisp x64HostFrameTop Addr.add
  rw [Int16.toInt_ofInt_of_le (by omega) (by omega), BitVec.ofInt_add, BitVec.ofInt_natCast, ho,
    UInt64.toBitVec_add]
  change _ = arena.stackPtr + (r10.toBitVec + BitVec.ofInt 64 off.toInt - 0x200000000#64)
  rw [BitVec.add_comm (BitVec.ofInt 64 off.toInt), ← BitVec.add_assoc, BitVec.sub_add_cancel]
  simp only [BitVec.sub_eq_add_neg]
  ac_rfl

section FrameSlots

variable {ver : Version} {cfg : AgaveConfig} {env : HostEnv} {HL : HostLayout} {L : X64Site} {top F : Nat}
  {st : PackedIrState} {a : X64Arch} {ms : X64Arch.MachineState} {ir : PackedIrProg}
  {sys : SyscallHandler} {n : Int} {b b' cb : CodeBuf} {offs : Array UInt32} {tid : UInt32}

/-- An in-frame access hits the stack region, and the emitted address is its host byte. -/
theorem frame_access {w : MemWidth} {off : Int16}
    (hI : MemInv ver cfg a.profile.feat env HL L top st ms.1) (hF : FramePos F st)
    (hb : L.bias ≤ 3968) (hfit : frameFits F w off = true) :
    ∃ o, st.vm.mem.stack.offsetOf (st.vm.getReg 10 + sextInt64 off.toInt) w.bytes = some o ∧
      o + w.bytes.toNat ≤ st.vm.mem.stack.data.size ∧
      ms.1.cpu.gpr.get x64FrameTop +
        (Int32.ofInt (x64FrameDisp L.bias off).toInt).toBitVec.signExtend 64 =
          Addr.add (L.arena.regionPtr .stack) o := by
  have hm := hI.mapped
  have hv : st.vm.mem.stack.vaddr = stackBase := hm.flat_vaddr .stack (by decide)
  obtain ⟨o, ho⟩ := offsetOf_frame hfit hv hF.lo hF.hi
  obtain ⟨h1, h2⟩ := FrameGuest.offsetOf_some ho
  exact ⟨o, ho, h2, by rw [hI.inv.top]; exact frame_ea hb (fits_bounds hfit) (hv ▸ h1)⟩

/-- **`fastFrameLoad`**, every width. -/
theorem sim_fastFrameLoad {w : MemWidth} {d : Fin 10} {off : Int16}
    (hop : ir.getSlot st.vm.pc = .fastFrameLoad w d.val.toUInt8 off)
    (hg : ir.cfg.enableStackFrameGaps = false) (hfit : frameFits F w off = true)
    (hb : L.bias ≤ 3968) (hF : FramePos F st)
    (hI : MemInv ver cfg a.profile.feat env HL L top st ms.1)
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hrel : X64Boundary ms.1 st (n + 1)) (hw : CodeBufFixupsWf b) (wf : X64RelaxFixupsWf cb)
    (ext : X64Ext (emitX64FastFrameLoad b w d.val.toUInt8 (x64FrameDisp L.bias off)) cb)
    (hat : X64At a.profile.feat env.code.base (finalizeX64CodeBuf cb offs tid).1
      (x64RemapOff cb offs b.bytes.size) ms.1) :
    SlotStep a (MemEff ver cfg a.profile.feat env HL L top [hostReg d]) env.code.base
      (finalizeX64CodeBuf cb offs tid).1 ir sys st ms n (st.vm.pc + 1)
      (x64RemapOff cb offs
        (emitX64FastFrameLoad b w d.val.toUInt8 (x64FrameDisp L.bias off)).bytes.size) := by
  obtain ⟨o, ho, hin, hea⟩ := frame_access hI hF hb hfit
  have hbytes : (emitX64FastFrameLoad b w d.val.toUInt8 (x64FrameDisp L.bias off)).bytes =
      CodeBuf.pushBytes b.bytes ((memLoadWidth w (hostReg d) x64FrameTop
        (Int32.ofInt (x64FrameDisp L.bias off).toInt)).map byteToU8) := by
    unfold emitX64FastFrameLoad
    simp only [fin10_lt10 d, ↓reduceIte, hostRegOf_fin10]
    exact emitMemLoadWidth_bytes _ _ _ _ _
  have hfix : (emitX64FastFrameLoad b w d.val.toUInt8 (x64FrameDisp L.bias off)).fixups =
      b.fixups := by
    unfold emitX64FastFrameLoad
    simp only [fin10_lt10 d, ↓reduceIte]
    cases w <;> rfl
  obtain ⟨hem, hoff⟩ := emittedAt_final offs tid hw hfix
    (by rw [hbytes, CodeBuf.pushBytes_size]; omega) ext wf
  obtain ⟨hc, hsz⟩ := hem.to_bytesAt hat.2 hbytes
  have hg0 := hI.inv.gmem.region_synced .stack
  have h := slot_load (sys := sys) (n := n) hI hrel hat hc (hI.inv.perms.regionR .stack)
    (by show o + _ ≤ L.arena.regionLen .stack; rw [← hg0.1]; exact hin) hea
    (X64Lazy.readBytesW_of_regionSynced _ _ _ w o hg0.2 hin)
    (guest_frameLoad hcu hpc hcold hop hg ho)
  rw [hoff, hsz]
  exact h

/-! ### Stores: the value, then the access -/

/-- The value of a store is ready: from `ms` the host reached `m1` at image offset `off1` with
    memory, vector registers and every general register but `sc` untouched, and `h` holds `v`. -/
def ValReady (a : X64Arch) (base : Addr) (off1 : Nat) (ms m1 : X64Arch.MachineState)
    (sc h : X64Reg) (v : BitVec 64) : Prop :=
  ∃ k g cf zf, StepN a.machine k ms m1 ∧
    Is ms.1.cpu.pkru ms.1.cpu.rflags.df m1.1
      ⟨base.add off1, g, ms.1.proc.mm.mem, ms.1.cpu.vec, cf, zf⟩ ∧
    Keep [sc] ms.1.cpu.gpr g ∧ g.get h = v

/-- The stored operand is `r0..r9` in place or `r10` from the frame header. -/
theorem val_src {r : Sbpf.Reg} (hr : r.toNat < 11)
    (hI : MemInv ver cfg a.profile.feat env HL L top st ms.1) (hrel : X64Boundary ms.1 st (n + 1))
    (hw : CodeBufFixupsWf b) (wf : X64RelaxFixupsWf cb)
    (ext : X64Ext (resolveGuestSrc b r rax).1 cb)
    (hat : X64At a.profile.feat env.code.base (finalizeX64CodeBuf cb offs tid).1
      (x64RemapOff cb offs b.bytes.size) ms.1) :
    ∃ m1, ValReady a env.code.base (x64RemapOff cb offs (resolveGuestSrc b r rax).1.bytes.size)
      ms m1 rax (resolveGuestSrc b r rax).2 (st.vm.getReg r).toBitVec := by
  have hp := hI.inv.proc
  have h0 := Is.of_state hrel.1.1 hp.ac hp.shstk
  rw [hat.1] at h0
  by_cases hlt : r.toNat < 10
  · have e : resolveGuestSrc b r rax = (b, hostRegOf r) := by
      unfold resolveGuestSrc; simp only [hlt, ↓reduceIte]
    rw [e]
    refine ⟨ms, 0, _, _, _, .zero _, h0, Keep.refl _ _, ?_⟩
    unfold hostRegOf
    simp only [hlt, ↓reduceDIte]
    rw [boundaryReg hrel]
    exact congrArg (fun x => (st.vm.getReg x).toBitVec) (UInt8.toNat_inj.mp (by
      rw [fin10_toUInt8_toNat]))
  · have e : resolveGuestSrc b r rax =
        (emitMov64rm b rax Trjitt.Emit.X64Encoder.rsp frameOffGuestR10, rax) := by
      unfold resolveGuestSrc; simp only [hlt, ↓reduceIte]
    rw [e] at ext ⊢
    have h10 : r = 10 := UInt8.toNat_inj.mp (by show r.toNat = 10; omega)
    subst h10
    obtain ⟨hem, hoff⟩ := emittedAt_final offs tid hw (b := b)
      (b' := emitMov64rm b rax Trjitt.Emit.X64Encoder.rsp frameOffGuestR10) rfl
      (by rw [emitMov64rm_bytes, CodeBuf.pushBytes_size]; omega) ext wf
    obtain ⟨hc, hsz⟩ := hem.to_bytesAt hat.2 (emitMov64rm_bytes b rax _ frameOffGuestR10)
    obtain ⟨hi, hr, _, hle, _⟩ := hI.rsp
    have htop := hI.topIn
    have h0' : Is ms.1.cpu.pkru ms.1.cpu.rflags.df ms.1
        ⟨Addr.add (Addr.add env.code.base (x64RemapOff cb offs b.bytes.size)) 0, ms.1.cpu.gpr,
          ms.1.proc.mm.mem, ms.1.cpu.vec, ms.1.cpu.rflags.cf, ms.1.cpu.rflags.zf⟩ := by
      rw [addr_add_zero]; exact h0
    obtain ⟨m1, hrun, hs⟩ := a.of_execSteps (X64StoreFault.K.mov64rm h0' rax
      Trjitt.Emit.X64Encoder.rsp frameOffGuestR10 _ env.stack (hi + 32)
      (by rw [addr_add_zero]; exact hc) hI.env_ok.stack_read (by omega)
      (X64StoreFault.ea_off hr X64StoreFault.sext_i32_32) (Nat.zero_add _)) ms.2
    refine ⟨m1, 1, _, _, _, hrun, (?_ : Is _ _ m1.1 ⟨_, ms.1.cpu.gpr.set rax
      (rd64 ms.1.proc.mm.mem (Addr.add env.stack.base (hi + 32))), _, _, ms.1.cpu.rflags.cf,
      ms.1.cpu.rflags.zf⟩), keep_set _ _ _, ?_⟩
    · rw [hoff, hsz, ← addr_add_add]; exact hs
    · rw [gprs_get_set_self, ← addr_add_add, ← hr]
      exact hI.inv.header.r10

/-- The sign-extended immediate, in `rax`. -/
theorem val_imm {imm : Int32}
    (hI : MemInv ver cfg a.profile.feat env HL L top st ms.1) (hrel : X64Boundary ms.1 st (n + 1))
    (hw : CodeBufFixupsWf b) (wf : X64RelaxFixupsWf cb)
    (ext : X64Ext (emitSext32Compact b rax imm) cb)
    (hat : X64At a.profile.feat env.code.base (finalizeX64CodeBuf cb offs tid).1
      (x64RemapOff cb offs b.bytes.size) ms.1) :
    ∃ m1, ValReady a env.code.base (x64RemapOff cb offs (emitSext32Compact b rax imm).bytes.size)
      ms m1 rax rax (sext32To64 imm).toBitVec := by
  have hp := hI.inv.proc
  obtain ⟨hem, hoff⟩ := emittedAt_final offs tid hw (pure_sext32 b rax imm).1
    (pure_sext32 b rax imm).2 ext wf
  obtain ⟨m1, hrun, hf, hrip, _, hval⟩ := a.of_execSteps
    ((x64Spec_emitSext32Compact a.profile defaultZoneMap b _ env.code.base _ rax imm hem).sound
      ms.1 hrel.1.1 hat) ms.2
  refine ⟨m1, 1, m1.1.cpu.gpr, m1.1.cpu.rflags.cf, m1.1.cpu.rflags.zf, hrun,
    ⟨by rw [hoff]; exact hrip, rfl, by rw [hf.proc_eq], hf.vec (by decide), rfl, rfl, hf.tf,
      hf.ac_false hp.ac, hf.df, hf.pkru, hf.shstk_none hp.shstk⟩, fun r hr => ?_, hval⟩
  refine hf.gpr r ?_
  have hr' : r ≠ rax := fun h => hr (by rw [h]; exact List.mem_singleton.mpr rfl)
  revert hr'; revert r; decide

/-- **The access of a store slot**, once its value is ready in `h`, from the bytes of the image. -/
theorem slot_storeAt {m' : GuestMem} {sp : HostSpan} {img : ByteArray} {w : MemWidth}
    {base h sc : X64Reg} {disp : Int32} {o off off1 : Nat} {v : UInt64}
    {m1 : X64Arch.MachineState}
    (hI : MemInv ver cfg a.profile.feat env HL L top st ms.1) (hrel : X64Boundary ms.1 st (n + 1))
    (hlen : img.size ≤ env.code.len) (hat : X64At a.profile.feat env.code.base img off ms.1)
    (hrdy : ValReady a env.code.base off1 ms m1 sc h v.toBitVec)
    (hsc : sc = rax ∨ sc = rcx ∨ sc = rdx)
    (hc : BytesAt a.profile.feat ms.1 (Addr.add env.code.base off1) (memStoreWidth w base disp h))
    (S : StoreSite ver a.profile.feat env HL st.vm.mem m' sp o w v ms.1) (hbase : base ≠ sc)
    (hea : ms.1.cpu.gpr.get base + disp.toBitVec.signExtend 64 = Addr.add sp.base o)
    (guest : stepPackedIr ir sys st = .cont (storedTo st m')) :
    SlotStep a (MemEff ver cfg a.profile.feat env HL L top [sc]) env.code.base img ir sys st ms n
      (st.vm.pc + 1) (off1 + (memStoreWidth w base disp h).length) := by
  obtain ⟨k, g, cf, zf, hrun, hs, hk, hv⟩ := hrdy
  have hperm : X86SpanPerm a.profile.feat m1.1 ⟨Addr.add sp.base o, w.bytes.toNat⟩ .write :=
    spanPerm_frame hs.pkru (fun _ _ _ _ => by rw [hs.mem]) S.perm
  obtain ⟨mt, hrun2, ht⟩ := a.of_execSteps (step_storeW hs w base disp h _ 0
    (hc.of_same_mem_pkru hs.mem hs.pkru) hperm (Nat.le_of_eq (Nat.zero_add _))
    (by rw [hk base (fun hm => hbase (List.mem_singleton.mp hm)), addr_add_zero]; exact hea)) m1.2
  rw [hv, storeBytes_eq, addr_add_add, addr_add_zero] at ht
  exact slot_stored hI hrel hlen hat S hk
    (fun r hr => by rw [List.mem_singleton.mp hr]; exact hsc) (hrun.trans hrun2) ht guest

/-- **The access of a store slot**, once its value is ready in `h`. -/
theorem slot_storeVia {m' : GuestMem} {sp : HostSpan} {w : MemWidth}
    {base h : X64Reg} {disp : Int32} {o : Nat} {v : UInt64} {m1 : X64Arch.MachineState}
    (hI : MemInv ver cfg a.profile.feat env HL L top st ms.1) (hrel : X64Boundary ms.1 st (n + 1))
    (hw : CodeBufFixupsWf b) (wf : X64RelaxFixupsWf cb)
    (hlen : (finalizeX64CodeBuf cb offs tid).1.size ≤ env.code.len)
    (hloc : X64Ext b b' ∧ b'.fixups.size = b.fixups.size)
    (ext : X64Ext (emitMemStoreWidth b' w base disp h) cb)
    (hat : X64At a.profile.feat env.code.base (finalizeX64CodeBuf cb offs tid).1
      (x64RemapOff cb offs b.bytes.size) ms.1)
    (hrdy : ValReady a env.code.base (x64RemapOff cb offs b'.bytes.size) ms m1 rax h v.toBitVec)
    (S : StoreSite ver a.profile.feat env HL st.vm.mem m' sp o w v ms.1) (hbase : base ≠ rax)
    (hea : ms.1.cpu.gpr.get base + disp.toBitVec.signExtend 64 = Addr.add sp.base o)
    (guest : stepPackedIr ir sys st = .cont (storedTo st m')) :
    SlotStep a (MemEff ver cfg a.profile.feat env HL L top [rax]) env.code.base
      (finalizeX64CodeBuf cb offs tid).1 ir sys st ms n (st.vm.pc + 1)
      (x64RemapOff cb offs (emitMemStoreWidth b' w base disp h).bytes.size) := by
  have hw' := wf_of_ext_count hw hloc.1 hloc.2
  have hbytes := emitMemStoreWidth_bytes b' w base disp h
  have hfix : (emitMemStoreWidth b' w base disp h).fixups = b'.fixups := by cases w <;> rfl
  obtain ⟨hem, hoff⟩ := emittedAt_final offs tid hw' hfix
    (by rw [hbytes, CodeBuf.pushBytes_size]; omega) ext wf
  obtain ⟨hc, hsz⟩ := hem.to_bytesAt hat.2 hbytes
  rw [hoff, hsz]
  exact slot_storeAt hI hrel hlen hat hrdy (Or.inl rfl) hc S hbase hea guest

theorem sext_low32 (x : BitVec 32) : (x.signExtend 64).setWidth 32 = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_signExtend]
  simp [hi, show i < 64 by omega]

/-- A 4-byte immediate store is one instruction. -/
theorem slot_store32mi {m' : GuestMem} {sp : HostSpan} {base : X64Reg}
    {disp : Int32} {o : Nat} {imm : Int32}
    (hI : MemInv ver cfg a.profile.feat env HL L top st ms.1) (hrel : X64Boundary ms.1 st (n + 1))
    (hw : CodeBufFixupsWf b) (wf : X64RelaxFixupsWf cb)
    (hlen : (finalizeX64CodeBuf cb offs tid).1.size ≤ env.code.len)
    (ext : X64Ext (emitMov32mi b base disp imm.toUInt32) cb)
    (hat : X64At a.profile.feat env.code.base (finalizeX64CodeBuf cb offs tid).1
      (x64RemapOff cb offs b.bytes.size) ms.1)
    (S : StoreSite ver a.profile.feat env HL st.vm.mem m' sp o .b4 (sext32To64 imm) ms.1)
    (hea : ms.1.cpu.gpr.get base + disp.toBitVec.signExtend 64 = Addr.add sp.base o)
    (guest : stepPackedIr ir sys st = .cont (storedTo st m')) :
    SlotStep a (MemEff ver cfg a.profile.feat env HL L top [rax]) env.code.base
      (finalizeX64CodeBuf cb offs tid).1 ir sys st ms n (st.vm.pc + 1)
      (x64RemapOff cb offs (emitMov32mi b base disp imm.toUInt32).bytes.size) := by
  have hbytes := X64Lazy.emitMov32mi_bytes b base disp imm.toUInt32
  obtain ⟨hem, hoff⟩ := emittedAt_final offs tid hw (b := b)
    (b' := emitMov32mi b base disp imm.toUInt32) rfl
    (by rw [hbytes, CodeBuf.pushBytes_size]; omega) ext wf
  obtain ⟨hc, hsz⟩ := hem.to_bytesAt hat.2 hbytes
  have hp := hI.inv.proc
  have h0 := Is.of_state hrel.1.1 hp.ac hp.shstk
  rw [hat.1] at h0
  obtain ⟨mt, hrun, ht⟩ := a.of_execSteps (step_mov32mi h0 base disp imm.toUInt32 _ 0 hc S.perm
    (Nat.le_of_eq (Nat.zero_add _)) (by rw [addr_add_zero]; exact hea)) ms.2
  have ev : toBytesLE imm.toUInt32.toBitVec 4 = toBytesLE (sext32To64 imm).toBitVec 4 := by
    have h := storeBytes_eq .b4 (sext32To64 imm)
    change toBytesLE _ 4 = toBytesLE _ 4 at h
    rw [← h, sext32To64_toBitVec]
    exact congrArg (fun x => toBytesLE x 4) (sext_low32 imm.toBitVec).symm
  rw [ev, addr_add_add, addr_add_zero] at ht
  rw [hoff, hsz]
  exact slot_stored (w := .b4) hI hrel hlen hat S (Keep.refl _ _)
    (fun r hr => Or.inl (List.mem_singleton.mp hr)) hrun ht guest

theorem slot_store64mi {m' : GuestMem} {sp : HostSpan} {base : X64Reg}
    {disp : Int32} {o : Nat} {imm : Int32}
    (hI : MemInv ver cfg a.profile.feat env HL L top st ms.1) (hrel : X64Boundary ms.1 st (n + 1))
    (hw : CodeBufFixupsWf b) (wf : X64RelaxFixupsWf cb)
    (hlen : (finalizeX64CodeBuf cb offs tid).1.size ≤ env.code.len)
    (ext : X64Ext (emitMov64mi b base disp imm) cb)
    (hat : X64At a.profile.feat env.code.base (finalizeX64CodeBuf cb offs tid).1
      (x64RemapOff cb offs b.bytes.size) ms.1)
    (S : StoreSite ver a.profile.feat env HL st.vm.mem m' sp o .b8 (sext32To64 imm) ms.1)
    (hea : ms.1.cpu.gpr.get base + disp.toBitVec.signExtend 64 = Addr.add sp.base o)
    (guest : stepPackedIr ir sys st = .cont (storedTo st m')) :
    SlotStep a (MemEff ver cfg a.profile.feat env HL L top [rax]) env.code.base
      (finalizeX64CodeBuf cb offs tid).1 ir sys st ms n (st.vm.pc + 1)
      (x64RemapOff cb offs (emitMov64mi b base disp imm).bytes.size) := by
  have hbytes := X64Lazy.emitMov64mi_bytes b base disp imm
  obtain ⟨hem, hoff⟩ := emittedAt_final offs tid hw (b := b)
    (b' := emitMov64mi b base disp imm) rfl
    (by rw [hbytes, CodeBuf.pushBytes_size]; omega) ext wf
  obtain ⟨hc, hsz⟩ := hem.to_bytesAt hat.2 hbytes
  have hp := hI.inv.proc
  have h0 := Is.of_state hrel.1.1 hp.ac hp.shstk
  rw [hat.1] at h0
  obtain ⟨mt, hrun, ht⟩ := a.of_execSteps (step_mov64mi h0 base disp imm _ 0 hc S.perm
    (Nat.le_of_eq (Nat.zero_add _)) (by rw [addr_add_zero]; exact hea)) ms.2
  rw [addr_add_add, addr_add_zero] at ht
  rw [hoff, hsz]
  exact slot_stored (w := .b8) hI hrel hlen hat S (Keep.refl _ _)
    (fun r hr => Or.inl (List.mem_singleton.mp hr)) hrun ht guest

/-- `r0..r10`: the emitted value step before a register store records no fixup. -/
theorem src_ext (b : CodeBuf) (r : Sbpf.Reg) :
    X64Ext b (resolveGuestSrc b r rax).1 ∧
      (resolveGuestSrc b r rax).1.fixups.size = b.fixups.size := by
  unfold resolveGuestSrc
  split
  · exact ⟨X64Ext.refl _, rfl⟩
  · exact ⟨X64Ext.of_pure (by
      show CodeBuf.IsPrefix b.bytes (emitMov64rm b rax _ frameOffGuestR10).bytes
      rw [emitMov64rm_bytes]; exact CodeBuf.isPrefix_pushBytes _ _) rfl, rfl⟩

theorem sext_prefix (b : CodeBuf) (imm : Int32) :
    CodeBuf.IsPrefix b.bytes (emitSext32Compact b rax imm).bytes := by
  unfold emitSext32Compact
  split
  · rw [emitAlu32rr_bytes]; exact CodeBuf.isPrefix_pushBytes _ _
  · split
    · rw [emitMov32ri_bytes]; exact CodeBuf.isPrefix_pushBytes _ _
    · rw [emitMov64ri32_bytes]; exact CodeBuf.isPrefix_pushBytes _ _

theorem sext_ext (b : CodeBuf) (imm : Int32) :
    X64Ext b (emitSext32Compact b rax imm) ∧
      (emitSext32Compact b rax imm).fixups.size = b.fixups.size :=
  ⟨X64Ext.of_pure (sext_prefix b imm) (pure_sext32 b rax imm).1, by rw [(pure_sext32 b rax imm).1]⟩

theorem storeW_ext (b : CodeBuf) (w : MemWidth) (base h : X64Reg) (disp : Int32) :
    X64Ext b (emitMemStoreWidth b w base disp h) :=
  X64Ext.of_pure (by rw [emitMemStoreWidth_bytes]; exact CodeBuf.isPrefix_pushBytes _ _)
    (by cases w <;> rfl)

/-- **A register store slot**: the operand is any of `r0..r10`. -/
theorem slot_storeReg {m' : GuestMem} {sp : HostSpan} {w : MemWidth}
    {base : X64Reg} {disp : Int32} {o : Nat} {r : Sbpf.Reg} (hr : r.toNat < 11)
    (hI : MemInv ver cfg a.profile.feat env HL L top st ms.1) (hrel : X64Boundary ms.1 st (n + 1))
    (hw : CodeBufFixupsWf b) (wf : X64RelaxFixupsWf cb)
    (hlen : (finalizeX64CodeBuf cb offs tid).1.size ≤ env.code.len)
    (ext : X64Ext (emitMemStoreWidth (resolveGuestSrc b r rax).1 w base disp
      (resolveGuestSrc b r rax).2) cb)
    (hat : X64At a.profile.feat env.code.base (finalizeX64CodeBuf cb offs tid).1
      (x64RemapOff cb offs b.bytes.size) ms.1)
    (S : StoreSite ver a.profile.feat env HL st.vm.mem m' sp o w (st.vm.getReg r) ms.1)
    (hbase : base ≠ rax)
    (hea : ms.1.cpu.gpr.get base + disp.toBitVec.signExtend 64 = Addr.add sp.base o)
    (guest : stepPackedIr ir sys st = .cont (storedTo st m')) :
    SlotStep a (MemEff ver cfg a.profile.feat env HL L top [rax]) env.code.base
      (finalizeX64CodeBuf cb offs tid).1 ir sys st ms n (st.vm.pc + 1)
      (x64RemapOff cb offs (emitMemStoreWidth (resolveGuestSrc b r rax).1 w base disp
        (resolveGuestSrc b r rax).2).bytes.size) := by
  obtain ⟨m1, hrdy⟩ := val_src hr hI hrel hw wf ((storeW_ext _ _ _ _ _).trans ext) hat
  exact slot_storeVia hI hrel hw wf hlen (src_ext b r) ext hat hrdy S hbase hea guest

/-- What the emitter writes for an immediate store at `[base + disp]`. -/
def emitStoreImmAt (b : CodeBuf) (w : MemWidth) (base : X64Reg) (disp imm : Int32) : CodeBuf :=
  emitFastStoreImmAt b w base disp imm

/-- **An immediate store slot.** -/
theorem slot_storeImm {m' : GuestMem} {sp : HostSpan} {w : MemWidth}
    {base : X64Reg} {disp : Int32} {o : Nat} {imm : Int32}
    (hI : MemInv ver cfg a.profile.feat env HL L top st ms.1) (hrel : X64Boundary ms.1 st (n + 1))
    (hw : CodeBufFixupsWf b) (wf : X64RelaxFixupsWf cb)
    (hlen : (finalizeX64CodeBuf cb offs tid).1.size ≤ env.code.len)
    (ext : X64Ext (emitStoreImmAt b w base disp imm) cb)
    (hat : X64At a.profile.feat env.code.base (finalizeX64CodeBuf cb offs tid).1
      (x64RemapOff cb offs b.bytes.size) ms.1)
    (S : StoreSite ver a.profile.feat env HL st.vm.mem m' sp o w (sext32To64 imm) ms.1)
    (hbase : base ≠ rax)
    (hea : ms.1.cpu.gpr.get base + disp.toBitVec.signExtend 64 = Addr.add sp.base o)
    (guest : stepPackedIr ir sys st = .cont (storedTo st m')) :
    SlotStep a (MemEff ver cfg a.profile.feat env HL L top [rax]) env.code.base
      (finalizeX64CodeBuf cb offs tid).1 ir sys st ms n (st.vm.pc + 1)
      (x64RemapOff cb offs (emitStoreImmAt b w base disp imm).bytes.size) := by
  have gen : ∀ {w' : MemWidth}, X64Ext (emitMemStoreWidth (emitSext32Compact b rax imm) w' base disp
        rax) cb →
      StoreSite ver a.profile.feat env HL st.vm.mem m' sp o w' (sext32To64 imm) ms.1 →
      SlotStep a (MemEff ver cfg a.profile.feat env HL L top [rax]) env.code.base
        (finalizeX64CodeBuf cb offs tid).1 ir sys st ms n (st.vm.pc + 1)
        (x64RemapOff cb offs
          (emitMemStoreWidth (emitSext32Compact b rax imm) w' base disp rax).bytes.size) := by
    intro w' ext' S'
    obtain ⟨m1, hrdy⟩ := val_imm hI hrel hw wf ((storeW_ext _ _ _ _ _).trans ext') hat
    exact slot_storeVia hI hrel hw wf hlen (sext_ext b imm) ext' hat hrdy S' hbase hea
      guest
  cases w
  · exact gen ext S
  · exact gen ext S
  · exact slot_store32mi hI hrel hw wf hlen ext hat S hea guest
  · by_cases hz : (imm == 0) = true
    · simp only [emitStoreImmAt, emitFastStoreImmAt, hz, ↓reduceIte] at ext ⊢
      exact gen ext S
    · simp only [emitStoreImmAt, emitFastStoreImmAt, hz, ↓reduceIte] at ext ⊢
      exact slot_store64mi hI hrel hw wf hlen ext hat S hea guest

/-- **`fastFrameStoreReg`** from any of `r0..r10`, every width. -/
theorem sim_fastFrameStoreReg {w : MemWidth} {r : Sbpf.Reg} {off : Int16} (hr : r.toNat < 11)
    (hop : ir.getSlot st.vm.pc = .fastFrameStoreReg w r off)
    (hg : ir.cfg.enableStackFrameGaps = false) (hfit : frameFits F w off = true)
    (hb : L.bias ≤ 3968) (hF : FramePos F st)
    (hI : MemInv ver cfg a.profile.feat env HL L top st ms.1)
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hrel : X64Boundary ms.1 st (n + 1)) (hw : CodeBufFixupsWf b) (wf : X64RelaxFixupsWf cb)
    (hlen : (finalizeX64CodeBuf cb offs tid).1.size ≤ env.code.len)
    (ext : X64Ext (emitX64FastFrameStoreReg b w r (x64FrameDisp L.bias off)) cb)
    (hat : X64At a.profile.feat env.code.base (finalizeX64CodeBuf cb offs tid).1
      (x64RemapOff cb offs b.bytes.size) ms.1) :
    SlotStep a (MemEff ver cfg a.profile.feat env HL L top [rax]) env.code.base
      (finalizeX64CodeBuf cb offs tid).1 ir sys st ms n (st.vm.pc + 1)
      (x64RemapOff cb offs
        (emitX64FastFrameStoreReg b w r (x64FrameDisp L.bias off)).bytes.size) := by
  obtain ⟨o, ho, hin, hea⟩ := frame_access hI hF hb hfit
  exact slot_storeReg hr hI hrel hw wf hlen ext hat
    (StoreSite.flat (rid := .stack) hI.mapped hI.env_ok (by decide) hF.writable hin _) (by decide)
    (by rw [hea, hI.flat]) (guest_frameStoreReg hcu hpc hcold hop hg hF.writable ho)

theorem emitX64FastFrameStoreImm_eq (b : CodeBuf) (w : MemWidth) (off : Int16) (imm : Int32) :
    emitX64FastFrameStoreImm b w off imm =
      emitStoreImmAt b w x64FrameTop (Int32.ofInt off.toInt) imm := by cases w <;> rfl

/-- **`fastFrameStoreImm`**, every width. -/
theorem sim_fastFrameStoreImm {w : MemWidth} {off : Int16} {imm : Int32}
    (hop : ir.getSlot st.vm.pc = .fastFrameStoreImm w off imm)
    (hg : ir.cfg.enableStackFrameGaps = false) (hfit : frameFits F w off = true)
    (hb : L.bias ≤ 3968) (hF : FramePos F st)
    (hI : MemInv ver cfg a.profile.feat env HL L top st ms.1)
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hrel : X64Boundary ms.1 st (n + 1)) (hw : CodeBufFixupsWf b) (wf : X64RelaxFixupsWf cb)
    (hlen : (finalizeX64CodeBuf cb offs tid).1.size ≤ env.code.len)
    (ext : X64Ext (emitX64FastFrameStoreImm b w (x64FrameDisp L.bias off) imm) cb)
    (hat : X64At a.profile.feat env.code.base (finalizeX64CodeBuf cb offs tid).1
      (x64RemapOff cb offs b.bytes.size) ms.1) :
    SlotStep a (MemEff ver cfg a.profile.feat env HL L top [rax]) env.code.base
      (finalizeX64CodeBuf cb offs tid).1 ir sys st ms n (st.vm.pc + 1)
      (x64RemapOff cb offs
        (emitX64FastFrameStoreImm b w (x64FrameDisp L.bias off) imm).bytes.size) := by
  obtain ⟨o, ho, hin, hea⟩ := frame_access hI hF hb hfit
  rw [emitX64FastFrameStoreImm_eq] at ext ⊢
  exact slot_storeImm hI hrel hw wf hlen ext hat
    (StoreSite.flat (rid := .stack) hI.mapped hI.env_ok (by decide) hF.writable hin _) (by decide)
    (by rw [hea, hI.flat]) (guest_frameStoreImm hcu hpc hcold hop hg hF.writable ho)

/-! ### The manual stack bump -/

theorem stack_add_nat (q : Addr) (i : Nat) (h : q.toNat + i < 2 ^ 64) :
    (Addr.add q i).toNat = q.toNat + i := by
  rw [Addr.add, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := i) (by omega),
    Nat.mod_eq_of_lt h]

/-- Replacing the `r10` word of the current header changes only the current frame pointer. -/
theorem framesMapped_setR10 {m m' : ZellicX86.Memory} {frames : Array CallFrame} {p : Addr}
    {r10 v : UInt64} (h : FramesMapped L m frames p r10)
    (hroom : 112 * frames.size ≤ L.entryRsp.toNat) (htop : L.entryRsp.toNat + 56 ≤ 2 ^ 64)
    (hv : X64Adequacy.load64 m' (Addr.add p 32) = v.toBitVec)
    (hs : ∀ x : Addr, p.toNat ≤ x.toNat → x.toNat < L.entryRsp.toNat + 56 →
      ¬ (p.toNat + 32 ≤ x.toNat ∧ x.toNat < p.toNat + 40) → m'.readByte x = m.readByte x) :
    FramesMapped L m' frames p v := by
  -- a word of `[p, entry end)` that misses the `r10` slot
  have word : ∀ o, p.toNat + o + 8 ≤ L.entryRsp.toNat + 56 → (o + 8 ≤ 32 ∨ 40 ≤ o) →
      X64Adequacy.load64 m' (Addr.add p o) = X64Adequacy.load64 m (Addr.add p o) := by
    intro o h1 h2
    refine X64Adequacy.load64_congr fun k hk => ?_
    rw [addr_add_add]
    have e := stack_add_nat p (o + k) (by omega)
    exact hs _ (by omega) (by omega) (by omega)
  have hle := (h.offset_nat hroom).1
  have head : ∀ {d : Nat}, X64Header m p L.arena.ctxBase r10 d L.entryRsp →
      X64Header m' p L.arena.ctxBase v d L.entryRsp := fun hh =>
    ⟨(word 8 (by omega) (by omega)).trans hh.ctx, hv, (word 40 (by omega) (by omega)).trans hh.depth,
      (word 48 (by omega) (by omega)).trans hh.entry⟩
  cases h with
  | entry hh => exact .entry (head hh)
  | @push frames q cf _ k caller hh saved =>
    rw [Array.size_push] at hroom
    obtain ⟨b1, b2⟩ := caller.offset_nat (by omega)
    have hk := k.bytes_le
    have hk' := k.le_bytes
    have e : (q - BitVec.ofNat 64 k.bytes).toNat = q.toNat - k.bytes := by
      rw [BitVec.toNat_sub_of_le (by
        rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega),
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [e] at word hs
    have w0 : X64Adequacy.load64 m' (q - BitVec.ofNat 64 k.bytes) =
        X64Adequacy.load64 m (q - BitVec.ofNat 64 k.bytes) := by
      have := word 0 (by omega) (by omega)
      rwa [addr_add_zero] at this
    exact .push k (caller.congr (by omega) htop fun x h1 h2 => hs x (by omega) h2 (by omega))
      (head hh) (saved.of_words w0 fun o h1 h2 => word o (by omega) (.inr h1))

/-- What the emitter writes for `frameBump`. -/
def emitBump (b : CodeBuf) (delta : Int32) : CodeBuf :=
  emitMov64mr (emitAlu64ri32 (emitMov64rm (emitAlu64ri32 b .add x64FrameTop delta) rax
    Trjitt.Emit.X64Encoder.rsp frameOffGuestR10) .add rax delta)
    Trjitt.Emit.X64Encoder.rsp frameOffGuestR10 rax

/-- **`r10` moved by a constant**: the pinned register and the `r10` word of the frame header move together.
    The bounds of `FramePos` are not among the conclusions: nothing bounds a manual bump. -/
theorem sim_bump {delta : Int32}
    (hguest : stepPackedIr ir sys st = .cont (wrote st 10 (st.vm.getReg 10 + sext32To64 delta) (st.vm.pc + 1)))
    (hI : MemInv ver cfg a.profile.feat env HL L top st ms.1)
    (hrel : X64Boundary ms.1 st (n + 1)) (hw : CodeBufFixupsWf b) (wf : X64RelaxFixupsWf cb)
    (hlen : (finalizeX64CodeBuf cb offs tid).1.size ≤ env.code.len)
    (ext : X64Ext (emitBump b delta) cb)
    (hat : X64At a.profile.feat env.code.base (finalizeX64CodeBuf cb offs tid).1
      (x64RemapOff cb offs b.bytes.size) ms.1) :
    SlotStep a (MemEff ver cfg a.profile.feat env HL L top [rax, x64FrameTop]) env.code.base
      (finalizeX64CodeBuf cb offs tid).1 ir sys st ms n (st.vm.pc + 1)
      (x64RemapOff cb offs (emitBump b delta).bytes.size) := by
  let i1 := alu64ri32 .add x64FrameTop delta
  let i2 := mov64rm rax Trjitt.Emit.X64Encoder.rsp frameOffGuestR10
  let i3 := alu64ri32 .add rax delta
  let i4 := mov64mr Trjitt.Emit.X64Encoder.rsp frameOffGuestR10 rax
  have hbytes : (emitBump b delta).bytes =
      CodeBuf.pushBytes b.bytes ((i1 ++ (i2 ++ (i3 ++ i4))).map byteToU8) := by
    unfold emitBump
    rw [emitMov64mr_bytes, emitAlu64ri32_bytes, emitMov64rm_bytes, emitAlu64ri32_bytes]
    simp only [i1, i2, i3, i4, List.map_append, CodeBuf.pushBytes_append]
  obtain ⟨hem, hoff⟩ := emittedAt_final offs tid hw (b := b) (b' := emitBump b delta) rfl
    (by rw [hbytes, CodeBuf.pushBytes_size]; omega) ext wf
  obtain ⟨hc, hsz⟩ := hem.to_bytesAt hat.2 hbytes
  generalize x64RemapOff cb offs b.bytes.size = off0 at hat hc hoff
  have c1 := hc.append_left
  have c2' := hc.append_right
  have c2 := c2'.append_left
  have c3' := c2'.append_right
  have c3 := c3'.append_left
  have c4 := c3'.append_right
  have hp := hI.inv.proc
  have henv := hI.env_ok
  obtain ⟨hi, hr, hroom, hle, hal⟩ := hI.rsp
  have htop := hI.topIn
  have hcs := henv.stack_canon
  have ehi := span_add_toNat hcs (i := hi) (by omega)
  have etop := span_add_toNat hcs (i := top) (by omega)
  have h0 := Is.of_state hrel.1.1 hp.ac hp.shstk
  rw [hat.1] at h0
  replace h0 : Is ms.1.cpu.pkru ms.1.cpu.rflags.df ms.1
      ⟨Addr.add (Addr.add env.code.base off0) 0, ms.1.cpu.gpr, ms.1.proc.mm.mem, ms.1.cpu.vec,
        ms.1.cpu.rflags.cf, ms.1.cpu.rflags.zf⟩ := by rw [addr_add_zero]; exact h0
  have hr10 : rd64 ms.1.proc.mm.mem (Addr.add env.stack.base (hi + 32)) =
      (st.vm.getReg 10).toBitVec := by
    rw [← addr_add_add, ← hr]; exact hI.inv.header.r10
  have hrun := ExecSteps.trans (X64StoreFault.K.add64ri h0 x64FrameTop delta _
      (by rw [addr_add_zero]; exact c1) (Nat.zero_add _)) (fun s1 h1 =>
    ExecSteps.trans (X64StoreFault.K.mov64rm h1 rax Trjitt.Emit.X64Encoder.rsp frameOffGuestR10 _
        env.stack (hi + 32) (c2.of_same_mem_pkru h1.mem h1.pkru)
        (spanPerm_frame h1.pkru (fun _ _ _ _ => by rw [h1.mem]) henv.stack_read) (by omega)
        (X64StoreFault.ea_off ((gprs_get_set_ne _ (by decide) _).trans hr) X64StoreFault.sext_i32_32)
        rfl) (fun s2 h2 =>
      ExecSteps.trans (X64StoreFault.K.add64ri h2 rax delta _
          (by have := c3.of_same_mem_pkru h2.mem h2.pkru; rw [addr_add_add] at this; exact this) rfl)
        (fun s3 h3 => X64StoreFault.K.mov64mr h3 Trjitt.Emit.X64Encoder.rsp frameOffGuestR10 rax _
          env.stack (hi + 32)
          (by have := c4.of_same_mem_pkru h3.mem h3.pkru; simpa only [addr_add_add, Nat.add_assoc, i1, i2, i3] using this)
          (spanPerm_frame h3.pkru (fun _ _ _ _ => by rw [h3.mem]) henv.stack_write) (by omega)
          (X64StoreFault.ea_off (by
            rw [gprs_get_set_ne _ (by decide), gprs_get_set_ne _ (by decide),
              gprs_get_set_ne _ (by decide)]; exact hr) X64StoreFault.sext_i32_32) rfl)))
  obtain ⟨mt, hstep, hs⟩ := a.of_execSteps hrun ms.2
  have hv : ((((ms.1.cpu.gpr.set x64FrameTop
      (ms.1.cpu.gpr.get x64FrameTop + delta.toBitVec.signExtend 64)).set rax
      (rd64 ms.1.proc.mm.mem (Addr.add env.stack.base (hi + 32)))).set rax
      (((ms.1.cpu.gpr.set x64FrameTop
        (ms.1.cpu.gpr.get x64FrameTop + delta.toBitVec.signExtend 64)).set rax
        (rd64 ms.1.proc.mm.mem (Addr.add env.stack.base (hi + 32)))).get rax +
        delta.toBitVec.signExtend 64)).get rax) =
      (st.vm.getReg 10 + sext32To64 delta).toBitVec := by
    rw [gprs_get_set_self, gprs_get_set_self, hr10, UInt64.toBitVec_add, sext32To64_toBitVec]
  rw [hv] at hs
  have hg : ∀ r, r ≠ rax → r ≠ x64FrameTop → mt.1.cpu.gpr.get r = ms.1.cpu.gpr.get r := by
    intro r h1 h2
    rw [hs.gpr, gprs_get_set_ne _ (Ne.symm h1), gprs_get_set_ne _ (Ne.symm h1),
      gprs_get_set_ne _ (Ne.symm h2)]
  have hw' : X64StoreFaultGuest.WroteIn ms.1 mt.1 env.stack (hi + 32)
      (toBytesLE (st.vm.getReg 10 + sext32To64 delta).toBitVec 8) :=
    ⟨hs.mem, hs.pkru, by rw [zellicX86_toBytesLE_length]; omega⟩
  have hother : ∀ x : Addr, ¬ (env.stack.base.toNat + (hi + 32) ≤ x.toNat ∧
      x.toNat < env.stack.base.toNat + (hi + 40)) →
      mt.1.proc.mm.mem.readByte x = ms.1.proc.mm.mem.readByte x := by
    intro x hx
    rw [hw'.mem]
    refine x86_readByte_writeBytes_other _ _ _ _ henv.noalias (fun i hi' heq => hx ?_)
    rw [zellicX86_toBytesLE_length] at hi'
    rw [heq, addr_add_add, span_add_toNat hcs (by omega)]
    omega
  have henv' := hw'.envOk henv
  have hregs : st.vm.regs.size = st.vm.regs.size := rfl
  have h10 : (wrote st 10 (st.vm.getReg 10 + sext32To64 delta) (st.vm.pc + 1)).vm.getReg 10 =
      st.vm.getReg 10 + sext32To64 delta :=
    vmState_getReg_setReg_self _ 10 _ (by
      have := hrel.1.2.1
      show 10 < st.vm.regs.size
      omega)
  have hf := hI.flat
  have hm := hI.mapped
  have hm' : GuestMapped ver a.profile.feat env HL st.vm.mem mt.1 :=
    hm.frame henv hs.pkru (hw'.check henv.noalias) (fun x hx => hother x (fun h => by
      have := (mappedBytes_not_scratch hm henv hx).2.2
      omega))
  have hgm := gmem_of_mapped hf hm' hI.inv.gmem (fun _ => ⟨rfl, rfl⟩)
  obtain ⟨ht1, ht2⟩ := slow_of_wrote henv hw' hcs (HostSpan.disjoint_symm henv.ctx_stack)
    (fun i h1 h2 => hother _ (by rw [span_add_toNat hcs (by omega)]; omega)) hI.tables hI.tramp
  have hsp' : mt.1.cpu.gpr.get Trjitt.Emit.X64Encoder.rsp =
      ms.1.cpu.gpr.get Trjitt.Emit.X64Encoder.rsp := hg _ (by decide) (by decide)
  refine ⟨_, mt, _, hguest, rfl, rfl,
    by simp [wrote, PackedIrState.setReg, VmState.setReg], rfl, hstep, ⟨⟨hs.tf, ?_, fun i => ?_⟩, ?_⟩,
    ⟨?_, ?_⟩, ⟨⟨?_, ?_, hgm, ctxMeta_of_mapped hI.ctx hf hm' hgm,
      perms_of_mapped hI.ctx hI.stack henv' hf hm' hgm, hs.ac, hs.shstk, henv'.noalias⟩, hI.ctx,
      hI.code, hI.stack, henv', hs.df.trans hI.df, hI.entry, htop, ⟨hi, hsp'.trans hr, hroom, hle, hal⟩,
      hI.depth, hf,
      hI.serv.frame hs.pkru (hw'.check henv.noalias) (fun _ => rfl) rfl, hm', ht1, ht2,
      fun i hi' => (rd64_congr fun j hj => by
        rw [addr_add_add]; exact hother _ (by rw [span_add_toNat hcs (by omega)]; omega)).trans (hI.saved i hi'),
      spanPerm_frame hs.pkru (hw'.check henv.noalias) hI.codeR, hI.calls⟩, ?_, hs.vec⟩
  · exact setReg_preserves_regsWf _ _ _ hrel.1.2.1
  · rw [hg _ (hostReg_ne_rax i) (X64IsaLemmas.hostReg_ne_rbp i), hrel.1.2.2 i]
    exact congrArg UInt64.toBitVec (vmState_getReg_setReg_ne _ 10 _ _ (by
      revert i; decide)).symm
  · rw [hg x64Cu (by decide) (by decide), hrel.2]
    exact cu_debit_step st.vm.cu n
  · rw [hs.rip, hoff, hsz, addr_add_add]
    simp only [List.length_append, i1, i2, i3, i4, Nat.add_assoc]
  · intro i hil
    obtain ⟨g1, g2, g3⟩ := hat.2 i hil
    refine ⟨g1, by rw [hs.pkru, hw'.check henv.noalias]; exact g2, ?_⟩
    rw [hw'.other henv.noalias hcs henv.code_canon henv.stack_code i (by omega)]
    exact g3
  · rw [h10, hs.gpr, gprs_get_set_ne _ (by decide), gprs_get_set_ne _ (by decide), gprs_get_set_self,
      hI.inv.top]
    unfold x64HostFrameTop
    rw [UInt64.toBitVec_add, sext32To64_toBitVec]
    simp only [BitVec.sub_eq_add_neg]
    ac_rfl
  · rw [h10, hsp']
    unfold HostSpan.canonicalLa48 la48UserLimit at hcs
    have hd := hI.depth
    refine framesMapped_setR10 hI.inv.frames (by rw [hI.entry, etop]; exact Nat.le_trans hd (by omega))
      (by rw [hI.entry, etop]; omega) ?_ (fun x h1 h2 h3 => hother x (by
        rw [hr, ehi] at h1 h3; omega))
    rw [hr, addr_add_add]
    show rd64 mt.1.proc.mm.mem _ = _
    rw [hs.mem]
    exact X64StoreFault.rd64_wr64_same henv.noalias (by rw [span_add_toNat henv.stack_canon (by omega)]; omega)
      (X64StoreFault.mapped_of_spanPerm henv.stack_write (by omega))
  · intro r hrs
    exact hg r (fun h => hrs (by simp [h])) (fun h => hrs (by simp [h]))

end FrameSlots

/-! ## 5. The window family -/

open Trjitt.Backend.X64StoreFaultGuest (Within)

/-- A guest store keeps every window pointer: it changes bytes, not places. -/
theorem WinPtr.layout {HL : HostLayout} {m m' : GuestMem} {va span : Nat} {wr : Bool} {p : Addr}
    (h : WinPtr HL m va span wr p) (hl : ExtMemLayoutEq m m') : WinPtr HL m' va span wr p := by
  cases h with
  | flat rid lo hi hwr hp =>
    obtain ⟨e1, e2, e3⟩ := extLayout_flat hl rid
    exact .flat rid (by rw [e1]; exact lo) (by rw [e1, e2]; exact hi)
      (fun h => by rw [e3]; exact hwr h) (by rw [e1]; exact hp)
  | ext i hi lo hb hwr hp => exact .ext i hi lo hb hwr hp

/-- A part of a window has its pointer at the same distance. -/
theorem WinPtr.sub {HL : HostLayout} {m : GuestMem} {va span : Nat} {wr : Bool} {p : Addr} (h : WinPtr HL m va span wr p)
    {δ span' : Nat} {wr' : Bool} {q : Addr} (hs : δ + span' ≤ span) (hw : wr' = true → wr = true) (hq : Addr.add p δ = q) :
    WinPtr HL m (va + δ) span' wr' q := by
  subst hq
  cases h with
  | flat rid lo hi hwr hp =>
    subst hp
    exact .flat rid (by omega) (by omega) (fun h => hwr (hw h)) (by
      rw [addr_add_add, show va + δ - (getRegion m rid).vaddr.toNat = va - (getRegion m rid).vaddr.toNat + δ by omega])
  | ext i hi lo hb hwr hp =>
    subst hp
    exact .ext i hi (by omega) (by omega) (fun h => hwr (hw h)) (by
      rw [addr_add_add, show va + δ - (HL.ext i).vmAddr.toNat = va - (HL.ext i).vmAddr.toNat + δ by omega])

section Win

variable {ver : Version} {feat : Features} {cfg : AgaveConfig} {env : HostEnv} {HL : HostLayout}
  {m : GuestMem} {s : State} {va span : Nat} {wr : Bool} {p : Addr} {w : MemWidth}
  {addr : UInt64} {δ : Nat}

/-- The bytes at a window offset are a guest load. -/
theorem WinPtr.load {policy : HostLayout → GuestMem → Prop}
    (h : WinPtr HL m va span wr p) (hm : GuestMapped ver feat env HL m s policy)
    (hcfg : cfg.enableStackFrameGaps = false) (hδ : δ + w.bytes.toNat ≤ span)
    (ha : addr.toNat = va + δ) :
    ∃ v, m.loadWithCfg cfg w addr = some v ∧
      X86SpanPerm feat s ⟨Addr.add p δ, w.bytes.toNat⟩ .read ∧
      (ofBytesLE (8 * w.bytes.toNat) (readBytes s.proc.mm.mem (Addr.add p δ) w.bytes.toNat)).setWidth
        64 = v.toBitVec := by
  haveI := hm.policy_ok.toReadableTable
  cases h with
  | flat rid lo hi hwr hp =>
    subst hp
    have hin : Within (getRegion m rid) addr w.bytes.toNat := ⟨by omega, by omega⟩
    refine ⟨_, X64StoreFaultGuest.load_flat hm hcfg hin, ?_, ?_⟩
    · rw [addr_add_add]
      exact X64StoreFault.subspan_perm (hm.owned_read _ (.flat rid)) (by omega)
    · rw [addr_add_add, show va - (getRegion m rid).vaddr.toNat + δ =
        addr.toNat - (getRegion m rid).vaddr.toNat by omega]
      exact X64Lazy.readBytesW_of_regionSynced _ _ _ w _ (hm.flat_sync rid) (by omega)
  | ext i hi lo hb hwr hp =>
    subst hp
    have hle : (HL.ext i).vmAddr.toNat ≤ addr.toNat := by omega
    have hb' : addr.toNat - (HL.ext i).vmAddr.toNat + w.bytes.toNat ≤ (HL.ext i).len.toNat := by omega
    have hin : Within (regionOf m (HL.home i)) addr w.bytes.toNat := by
      have p := ReadableTable.piece hm.ext_ok i hi
      have := p.lo
      have := p.hi
      unfold Within
      omega
    have hh := (X64HostOracle.ReadableTable.home hm.ext_ok) i hi
    obtain ⟨how, hat, hfit⟩ := (X64HostOracle.ReadableTable.owned hm.ext_ok) hi hle hb'
    refine ⟨_, X64StoreFaultGuest.load_owner hm hcfg hh.1 hh.2.1 hin, ?_⟩
    have hp : X86SpanPerm feat s ⟨Addr.add (X64HostOracle.span HL m (HL.home i)).base (addr.toNat - (regionOf m (HL.home i)).vaddr.toNat), w.bytes.toNat⟩ .read :=
      X64StoreFault.subspan_perm (hm.owned_read _ how) hfit
    rw [← hat] at hp
    rw [addr_add_add, show va - (HL.ext i).vmAddr.toNat + δ = addr.toNat - (HL.ext i).vmAddr.toNat by omega]
    refine ⟨hp, ?_⟩
    rw [((X64HostOracle.ReadableTable.piece hm.ext_ok) i hi).at_ hle]
    exact X64Lazy.readBytesW_of_regionSynced _ _ _ w _ (X64StoreFaultGuest.owner_sync hm hh.1) hin.2

/-- A guest store at an offset of a writable window lands at the same offset of the pointer. -/
theorem WinPtr.store (h : WinPtr HL m va span true p) (hm : GuestMapped ver feat env HL m s)
    (henv : EnvOk feat env s) (hcfg : cfg.enableStackFrameGaps = false)
    (hδ : δ + w.bytes.toNat ≤ span) (ha : addr.toNat = va + δ) (v : UInt64) :
    ∃ m' sp o, m.storeWithCfg cfg w addr v = some m' ∧ Addr.add p δ = Addr.add sp.base o ∧
      StoreSite ver feat env HL m m' sp o w v s := by
  cases h with
  | flat rid lo hi hwr hp =>
    subst hp
    have hrid : rid ≠ .rodata := fun e => by
      subst e; have := hwr rfl; have h2 := hm.rodata_ro; exact absurd (this.symm.trans h2) (by decide)
    have hin : Within (getRegion m rid) addr w.bytes.toNat := ⟨by omega, by omega⟩
    have hs := X64StoreFaultGuest.store_flat hm hcfg hrid v hin
    rw [hwr rfl, ite_eq_left rfl] at hs
    refine ⟨_, _, _, hs, ?_, StoreSite.flat hm henv hrid (hwr rfl) hin.2 v⟩
    rw [addr_add_add]
    exact congrArg (Addr.add _) (by omega)
  | ext i hi lo hb hwr hp =>
    subst hp
    have hle : (HL.ext i).vmAddr.toNat ≤ addr.toNat := by omega
    have hb' : addr.toNat - (HL.ext i).vmAddr.toNat + w.bytes.toNat ≤ (HL.ext i).len.toNat := by omega
    have hs := X64StoreFaultGuest.entry_writable hm hcfg hi hle v hb' (Or.inl (hwr rfl))
    haveI := hm.policy_ok
    obtain ⟨how, hat, hfit⟩ := ReadableTable.owned hm.ext_ok hi hle hb'
    have hp := X64StoreFault.subspan_perm (hm.ext_write i hi (hwr rfl)) hb'
    refine ⟨_, X64HostOracle.span HL m (HL.home i), _, hs, ?_, how, hfit, by rw [← hat]; exact hp,
      fun s'' h1 h2 => (X64StoreFaultGuest.guestMapped_store_home hm henv hi v hle hb' (by rw [hat]; exact h1) h2).1,
      extMemLayoutEq_guestMem_storeWithCfg hs⟩
    rw [addr_add_add, show va - (HL.ext i).vmAddr.toNat + δ = addr.toNat - (HL.ext i).vmAddr.toNat by omega]
    exact hat

end Win

/-- The window register `reg` holds the host pointer of the `span` guest bytes at
    `r[base] + minOff`. -/
def WinAt (HL : HostLayout) (st : PackedIrState) (s : State) (reg : X64Reg) (base : Sbpf.Reg)
    (minOff : Int) (span : Nat) (wr : Bool) : Prop :=
  (st.vm.getReg base + sextInt64 minOff).toNat + span ≤ 2 ^ 64 ∧
  WinPtr HL st.vm.mem (st.vm.getReg base + sextInt64 minOff).toNat span wr (s.cpu.gpr.get reg)

/-- A window outlives any step that keeps its register, its base register, the layout and the
    guest memory's layout. A host callback changes `HL`, so no window outlives one. -/
theorem WinAt.keep {HL : HostLayout} {st st' : PackedIrState} {s t : State} {reg : X64Reg}
    {base : Sbpf.Reg} {minOff : Int} {span : Nat} {wr : Bool}
    (h : WinAt HL st s reg base minOff span wr) (hr : t.cpu.gpr.get reg = s.cpu.gpr.get reg)
    (hb : st'.vm.getReg base = st.vm.getReg base) (hl : ExtMemLayoutEq st.vm.mem st'.vm.mem) :
    WinAt HL st' t reg base minOff span wr := by
  unfold WinAt at h ⊢
  rw [hr, hb]
  exact ⟨h.1, h.2.layout hl⟩

/-- `r[base] + origOff` as an offset into the window. -/
theorem win_offset {x : UInt64} {minOff : Int} {origOff : Int16} {δ span : Nat}
    (hnw : (x + sextInt64 minOff).toNat + span ≤ 2 ^ 64) (hδ : δ < span)
    (he : minOff + (δ : Int) = origOff.toInt) :
    (x + sextInt64 origOff.toInt).toNat = (x + sextInt64 minOff).toNat + δ := by
  have e : x + sextInt64 origOff.toInt = x + sextInt64 minOff + UInt64.ofNat δ := by
    apply UInt64.toBitVec_inj.mp
    rw [UInt64.toBitVec_add, UInt64.toBitVec_add, UInt64.toBitVec_add]
    show x.toBitVec + BitVec.ofInt 64 origOff.toInt =
      x.toBitVec + BitVec.ofInt 64 minOff + BitVec.ofNat 64 δ
    rw [← he, BitVec.ofInt_add, BitVec.ofInt_natCast, BitVec.add_assoc]
  rw [e, UInt64.toNat_add]
  have : (UInt64.ofNat δ).toNat = δ := by
    rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
  rw [this]
  exact Nat.mod_eq_of_lt (by omega)

theorem win_disp {p : Addr} (delta : UInt16) :
    p + (Int32.ofInt delta.toNat).toBitVec.signExtend 64 = Addr.add p delta.toNat := by
  rw [int32_ofNat_lt31_sext64 delta.toNat (by have := u16_toNat_lt delta; omega)]; rfl

section WinGuest

variable {ir : PackedIrProg} {sys : SyscallHandler} {st : PackedIrState}

theorem winValid_charged (hv : PackedIrStateValid st) (ws : UInt8) :
    ∀ lw, st.getWin ws = some lw → WinValid { st.vm with cu := st.vm.cu - 1 } lw := by
  intro lw hw
  unfold PackedIrState.getWin at hw
  have hv0 : WinValid st.vm lw := by
    split at hw
    · exact hv.1 lw hw
    · exact hv.2 lw hw
  exact winValid_of_memLayoutEq hv0 rfl
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem guest_fastWinLoad {ws : UInt8} {w : MemWidth} {dst base : Sbpf.Reg} {origOff : Int16}
    {delta : UInt16} {v : UInt64}
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hop : ir.getSlot st.vm.pc = .fastWinLoad ws w dst base origOff delta)
    (hg : ir.cfg.enableStackFrameGaps = false) (hv : PackedIrStateValid st)
    (hl : st.vm.mem.loadWithCfg ir.cfg w (st.vm.getReg base + sextInt64 origOff.toInt) = some v) :
    stepPackedIr ir sys st = .cont (wrote st dst v (st.vm.pc + 1)) := by
  have h := execFastWinLoad_eq_load { st.vm with cu := st.vm.cu - 1 } (st.getWin ws)
    (winValid_charged hv ws) w base origOff delta
  have hl' : st.vm.mem.load w (st.vm.getReg base + sextInt64 origOff.toInt) = some v := by
    unfold GuestMem.loadWithCfg at hl
    simpa only [hg, Bool.not_false, ↓reduceIte] using hl
  have h' : execFastWinLoad { st.vm with cu := st.vm.cu - 1 }
      (PackedIrState.getWin { st with coldMidBlock := false } ws) w base origOff delta = some v :=
    h.trans hl'
  rw [stepPackedIr_hot hcu hpc hcold hop]
  simp only [stepOpView, hg, Bool.false_eq_true, ↓reduceIte, h', IrOpView.slotSpan, Bool.false_and]
  rfl

theorem store_of_cfg {m : GuestMem} {w : MemWidth} {addr v : UInt64} {r : Option GuestMem}
    (hg : ir.cfg.enableStackFrameGaps = false) (h : m.storeWithCfg ir.cfg w addr v = r) :
    m.store w addr v = r := by
  unfold GuestMem.storeWithCfg at h
  simpa only [hg, Bool.not_false, ↓reduceIte] using h

theorem guest_fastWinStoreReg {ws : UInt8} {w : MemWidth} {src base : Sbpf.Reg} {origOff : Int16}
    {delta : UInt16} {m' : GuestMem}
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hop : ir.getSlot st.vm.pc = .fastWinStoreReg ws w base src origOff delta)
    (hg : ir.cfg.enableStackFrameGaps = false) (hv : PackedIrStateValid st)
    (hs : st.vm.mem.storeWithCfg ir.cfg w (st.vm.getReg base + sextInt64 origOff.toInt)
      (st.vm.getReg src) = some m') :
    stepPackedIr ir sys st = .cont (storedTo st m') := by
  have h' : execFastWinStore { st.vm with cu := st.vm.cu - 1 }
      (PackedIrState.getWin { st with coldMidBlock := false } ws) w base origOff delta
      (VmState.getReg { st.vm with cu := st.vm.cu - 1 } src) = some m' :=
    (execFastWinStore_eq_store { st.vm with cu := st.vm.cu - 1 } (st.getWin ws)
      (winValid_charged hv ws) w base origOff delta _).trans (store_of_cfg hg hs)
  rw [stepPackedIr_hot hcu hpc hcold hop]
  simp only [stepOpView, hg, Bool.false_eq_true, ↓reduceIte, h', IrOpView.slotSpan, Bool.false_and]
  rfl

theorem guest_fastWinStoreImm {ws : UInt8} {w : MemWidth} {base : Sbpf.Reg} {origOff : Int16}
    {delta : UInt16} {imm : Int32} {m' : GuestMem}
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hop : ir.getSlot st.vm.pc = .fastWinStoreImm ws w base origOff delta imm)
    (hg : ir.cfg.enableStackFrameGaps = false) (hv : PackedIrStateValid st)
    (hs : st.vm.mem.storeWithCfg ir.cfg w (st.vm.getReg base + sextInt64 origOff.toInt)
      (sext32To64 imm) = some m') :
    stepPackedIr ir sys st = .cont (storedTo st m') := by
  have h' : execFastWinStore { st.vm with cu := st.vm.cu - 1 }
      (PackedIrState.getWin { st with coldMidBlock := false } ws) w base origOff delta
      (sext32To64 imm) = some m' :=
    (execFastWinStore_eq_store { st.vm with cu := st.vm.cu - 1 } (st.getWin ws)
      (winValid_charged hv ws) w base origOff delta _).trans (store_of_cfg hg hs)
  rw [stepPackedIr_hot hcu hpc hcold hop]
  simp only [stepOpView, hg, Bool.false_eq_true, ↓reduceIte, h', IrOpView.slotSpan, Bool.false_and]
  rfl

end WinGuest

section WinSlots

variable {ver : Version} {cfg : AgaveConfig} {env : HostEnv} {HL : HostLayout} {L : X64Site} {top : Nat}
  {st : PackedIrState} {a : X64Arch} {ms : X64Arch.MachineState} {ir : PackedIrProg}
  {sys : SyscallHandler} {n : Int} {b cb : CodeBuf} {offs : Array UInt32} {tid : UInt32}
  {ws : UInt8} {w : MemWidth} {base : Sbpf.Reg} {origOff : Int16} {delta : UInt16}
  {minOff : Int} {span : Nat} {wr : Bool}

theorem winHostReg_ne_rax (ws : UInt8) : winHostReg ws ≠ rax := by
  unfold winHostReg; split
  · decide
  · split <;> decide

/-- **`fastWinLoad`**: one load off the window register, every width. -/
theorem sim_fastWinLoad {d : Fin 10}
    (hop : ir.getSlot st.vm.pc = .fastWinLoad ws w d.val.toUInt8 base origOff delta)
    (hg : ir.cfg.enableStackFrameGaps = false) (hv : PackedIrStateValid st)
    (hW : WinAt HL st ms.1 (winHostReg ws) base minOff span wr)
    (hoffs : minOff + (delta.toNat : Int) = origOff.toInt)
    (hspan : delta.toNat + w.bytes.toNat ≤ span)
    (hI : MemInv ver cfg a.profile.feat env HL L top st ms.1)
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hrel : X64Boundary ms.1 st (n + 1)) (hw : CodeBufFixupsWf b) (wf : X64RelaxFixupsWf cb)
    (ext : X64Ext (emitX64FastWinLoad b ws w d.val.toUInt8 delta) cb)
    (hat : X64At a.profile.feat env.code.base (finalizeX64CodeBuf cb offs tid).1
      (x64RemapOff cb offs b.bytes.size) ms.1) :
    SlotStep a (MemEff ver cfg a.profile.feat env HL L top [hostReg d]) env.code.base
      (finalizeX64CodeBuf cb offs tid).1 ir sys st ms n (st.vm.pc + 1)
      (x64RemapOff cb offs (emitX64FastWinLoad b ws w d.val.toUInt8 delta).bytes.size) := by
  have hpos := X64StoreFaultGuest.memWidth_bytes_pos w
  haveI := hI.mapped.policy_ok
  obtain ⟨v, hl, hperm, hval⟩ := hW.2.load (cfg := ir.cfg) hI.mapped hg hspan
    (win_offset hW.1 (by omega) hoffs)
  have hbytes : (emitX64FastWinLoad b ws w d.val.toUInt8 delta).bytes =
      CodeBuf.pushBytes b.bytes ((memLoadWidth w (hostReg d) (winHostReg ws)
        (Int32.ofInt delta.toNat)).map byteToU8) := by
    unfold emitX64FastWinLoad
    simp only [fin10_lt10 d, ↓reduceIte, hostRegOf_fin10]
    exact emitMemLoadWidth_bytes _ _ _ _ _
  have hfix : (emitX64FastWinLoad b ws w d.val.toUInt8 delta).fixups = b.fixups := by
    unfold emitX64FastWinLoad
    simp only [fin10_lt10 d, ↓reduceIte]
    cases w <;> rfl
  obtain ⟨hem, hoff⟩ := emittedAt_final offs tid hw hfix
    (by rw [hbytes, CodeBuf.pushBytes_size]; omega) ext wf
  obtain ⟨hc, hsz⟩ := hem.to_bytesAt hat.2 hbytes
  rw [hoff, hsz]
  exact slot_load hI hrel hat hc hperm (Nat.le_of_eq (Nat.zero_add _))
    (by rw [addr_add_zero]; exact win_disp delta) (by rw [addr_add_zero]; exact hval)
    (guest_fastWinLoad hcu hpc hcold hop hg hv hl)

/-- **`fastWinStoreReg`**: one store off a writable window, from any of `r0..r10`. -/
theorem sim_fastWinStoreReg {r : Sbpf.Reg} (hr : r.toNat < 11)
    (hop : ir.getSlot st.vm.pc = .fastWinStoreReg ws w base r origOff delta)
    (hg : ir.cfg.enableStackFrameGaps = false) (hv : PackedIrStateValid st)
    (hW : WinAt HL st ms.1 (winHostReg ws) base minOff span true)
    (hoffs : minOff + (delta.toNat : Int) = origOff.toInt)
    (hspan : delta.toNat + w.bytes.toNat ≤ span)
    (hI : MemInv ver cfg a.profile.feat env HL L top st ms.1)
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hrel : X64Boundary ms.1 st (n + 1)) (hw : CodeBufFixupsWf b) (wf : X64RelaxFixupsWf cb)
    (hlen : (finalizeX64CodeBuf cb offs tid).1.size ≤ env.code.len)
    (ext : X64Ext (emitX64FastWinStoreReg b ws w r delta) cb)
    (hat : X64At a.profile.feat env.code.base (finalizeX64CodeBuf cb offs tid).1
      (x64RemapOff cb offs b.bytes.size) ms.1) :
    SlotStep a (MemEff ver cfg a.profile.feat env HL L top [rax]) env.code.base
      (finalizeX64CodeBuf cb offs tid).1 ir sys st ms n (st.vm.pc + 1)
      (x64RemapOff cb offs (emitX64FastWinStoreReg b ws w r delta).bytes.size) := by
  have hpos := X64StoreFaultGuest.memWidth_bytes_pos w
  obtain ⟨m', sp, o, hs, he, S⟩ := hW.2.store (cfg := ir.cfg) hI.mapped hI.env_ok hg hspan
    (win_offset hW.1 (by omega) hoffs) (st.vm.getReg r)
  exact slot_storeReg hr hI hrel hw wf hlen ext hat S (winHostReg_ne_rax ws)
    ((win_disp delta).trans he) (guest_fastWinStoreReg hcu hpc hcold hop hg hv hs)

theorem emitX64FastWinStoreImm_eq (b : CodeBuf) (ws : UInt8) (w : MemWidth) (delta : UInt16)
    (imm : Int32) : emitX64FastWinStoreImm b ws w delta imm =
      emitStoreImmAt b w (winHostReg ws) (Int32.ofInt delta.toNat) imm := by cases w <;> rfl

/-- **`fastWinStoreImm`**. -/
theorem sim_fastWinStoreImm {imm : Int32}
    (hop : ir.getSlot st.vm.pc = .fastWinStoreImm ws w base origOff delta imm)
    (hg : ir.cfg.enableStackFrameGaps = false) (hv : PackedIrStateValid st)
    (hW : WinAt HL st ms.1 (winHostReg ws) base minOff span true)
    (hoffs : minOff + (delta.toNat : Int) = origOff.toInt)
    (hspan : delta.toNat + w.bytes.toNat ≤ span)
    (hI : MemInv ver cfg a.profile.feat env HL L top st ms.1)
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hrel : X64Boundary ms.1 st (n + 1)) (hw : CodeBufFixupsWf b) (wf : X64RelaxFixupsWf cb)
    (hlen : (finalizeX64CodeBuf cb offs tid).1.size ≤ env.code.len)
    (ext : X64Ext (emitX64FastWinStoreImm b ws w delta imm) cb)
    (hat : X64At a.profile.feat env.code.base (finalizeX64CodeBuf cb offs tid).1
      (x64RemapOff cb offs b.bytes.size) ms.1) :
    SlotStep a (MemEff ver cfg a.profile.feat env HL L top [rax]) env.code.base
      (finalizeX64CodeBuf cb offs tid).1 ir sys st ms n (st.vm.pc + 1)
      (x64RemapOff cb offs (emitX64FastWinStoreImm b ws w delta imm).bytes.size) := by
  have hpos := X64StoreFaultGuest.memWidth_bytes_pos w
  obtain ⟨m', sp, o, hs, he, S⟩ := hW.2.store (cfg := ir.cfg) hI.mapped hI.env_ok hg hspan
    (win_offset hW.1 (by omega) hoffs) (sext32To64 imm)
  rw [emitX64FastWinStoreImm_eq] at ext ⊢
  exact slot_storeImm hI hrel hw wf hlen ext hat S (winHostReg_ne_rax ws)
    ((win_disp delta).trans he) (guest_fastWinStoreImm hcu hpc hcold hop hg hv hs)

end WinSlots

#trjitt_verify_axioms step_loadW
#trjitt_verify_axioms step_mov8mr
#trjitt_verify_axioms step_mov8mrCompact
#trjitt_verify_axioms step_mov8mrCompact_nonvacuous
#trjitt_verify_axioms step_movzx8_64_nonvacuous
#trjitt_verify_axioms step_movzx16_64_nonvacuous
#trjitt_verify_axioms step_mov16mr
#trjitt_verify_axioms step_mov32mi
#trjitt_verify_axioms step_mov64mi
#trjitt_verify_axioms step_mov64mi_nonvacuous
#trjitt_verify_axioms step_storeW
#trjitt_verify_axioms storeBytes_eq
#trjitt_verify_axioms gmem_of_mapped
#trjitt_verify_axioms gmem_writable
#trjitt_verify_axioms ctxMeta_of_mapped
#trjitt_verify_axioms perms_of_mapped
#trjitt_verify_axioms MemInv.rebuild
#trjitt_verify_axioms envOk_of_sameMem
#trjitt_verify_axioms MemInv.sameMem
#trjitt_verify_axioms loaded_of_wrote
#trjitt_verify_axioms slow_of_wrote
#trjitt_verify_axioms MemInv.stored
#trjitt_verify_axioms writeRegion_ext
#trjitt_verify_axioms keep_set
#trjitt_verify_axioms extLayout_flat
#trjitt_verify_axioms writeRegion_layoutEq
#trjitt_verify_axioms StoreSite.lay
#trjitt_verify_axioms StoreSite.exts
#trjitt_verify_axioms StoreSite.flat
#trjitt_verify_axioms StoreSite.of_translated
#trjitt_verify_axioms slot_load
#trjitt_verify_axioms slot_stored
#trjitt_verify_axioms fits_bounds
#trjitt_verify_axioms frame_ea
#trjitt_verify_axioms frame_access
#trjitt_verify_axioms sim_fastFrameLoad
#trjitt_verify_axioms val_src
#trjitt_verify_axioms val_imm
#trjitt_verify_axioms slot_storeAt
#trjitt_verify_axioms slot_storeVia
#trjitt_verify_axioms sext_low32
#trjitt_verify_axioms slot_store32mi
#trjitt_verify_axioms slot_store64mi
#trjitt_verify_axioms src_ext
#trjitt_verify_axioms sext_prefix
#trjitt_verify_axioms sext_ext
#trjitt_verify_axioms storeW_ext
#trjitt_verify_axioms slot_storeReg
#trjitt_verify_axioms slot_storeImm
#trjitt_verify_axioms sim_fastFrameStoreReg
#trjitt_verify_axioms emitX64FastFrameStoreImm_eq
#trjitt_verify_axioms sim_fastFrameStoreImm
#trjitt_verify_axioms stack_add_nat
#trjitt_verify_axioms framesMapped_setR10
#trjitt_verify_axioms sim_bump
#trjitt_verify_axioms WinPtr.layout
#trjitt_verify_axioms WinPtr.load
#trjitt_verify_axioms WinPtr.store
#trjitt_verify_axioms WinAt.keep
#trjitt_verify_axioms win_offset
#trjitt_verify_axioms win_disp
#trjitt_verify_axioms winValid_charged
#trjitt_verify_axioms guest_fastWinLoad
#trjitt_verify_axioms store_of_cfg
#trjitt_verify_axioms guest_fastWinStoreReg
#trjitt_verify_axioms guest_fastWinStoreImm
#trjitt_verify_axioms winHostReg_ne_rax
#trjitt_verify_axioms sim_fastWinLoad
#trjitt_verify_axioms sim_fastWinStoreReg
#trjitt_verify_axioms emitX64FastWinStoreImm_eq
#trjitt_verify_axioms sim_fastWinStoreImm

end Trjitt.Backend.X64OpSimMem
