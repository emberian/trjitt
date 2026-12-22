import Trjitt.Backend.X64OpSimMem
import Trjitt.Backend.X64SyscallHost

/-!
# The memory invariant with a new frame pointer

`MemInv.reframe` is `MemInv.rebuild` for a run that may have changed guest `r10`: the header word and the
pinned frame pointer hold the new value, and the rest of the call stack is as it was.
-/

namespace Trjitt.Backend.X64ColdSim

open BitVec ZellicX86 ZellicX86.Decode Trjitt.Sbpf Trjitt.Ir
open Trjitt.Tactics Trjitt.Tactics.ZellicX86Sim Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Encoder Trjitt.Emit.X64Step Trjitt.Emit.X64Stepper
open Trjitt.Emit.MemAndCallSim
open Trjitt.Backend Trjitt.Backend.BitVecBridges Trjitt.Backend.X64IsaLemmas
open Trjitt.Backend.X64HostOracle Trjitt.Backend.X64Rel Trjitt.Backend.X64OpSimMem
open Trjitt.Backend.X64Adequacy (load64 load64_congr)
open Trjitt.Backend.X64Proofs Trjitt.Backend.X64CodeBuf Trjitt.Backend.X64SliceSim

set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

/-- The host call stack with another `r10` in the current header. -/
theorem framesMapped_rehead {L : X64Site} {m m' : ZellicX86.Memory} {frames : Array CallFrame} {p : Addr} {r10 r10' : UInt64}
    (h : FramesMapped L m frames p r10) (hroom : 112 * frames.size ≤ L.entryRsp.toNat) (htop : L.entryRsp.toNat + 56 ≤ 2 ^ 64)
    (w0 : load64 m' p = load64 m p) (w8 : load64 m' (p.add 8) = load64 m (p.add 8)) (w32 : load64 m' (p.add 32) = r10'.toBitVec)
    (hs : ∀ x : Addr, p.toNat + 40 ≤ x.toNat → x.toNat < L.entryRsp.toNat + 56 → m'.readByte x = m.readByte x) :
    FramesMapped L m' frames p r10' := by
  have at_ : ∀ (q : Addr) (i : Nat), q.toNat + i < 2 ^ 64 → (q.add i).toNat = q.toNat + i := by
    intro q i hq
    rw [Addr.add, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := i) (by omega), Nat.mod_eq_of_lt hq]
  have head : ∀ {q : Addr} {d : Nat}, (∀ x : Addr, q.toNat + 40 ≤ x.toNat → x.toNat < q.toNat + 56 → m'.readByte x = m.readByte x) →
      q.toNat + 56 ≤ 2 ^ 64 → load64 m' (q.add 8) = load64 m (q.add 8) → load64 m' (q.add 32) = r10'.toBitVec →
      X64Header m q L.arena.ctxBase r10 d L.entryRsp → X64Header m' q L.arena.ctxBase r10' d L.entryRsp := by
    intro q d hq hl h8 h32 h
    have w : ∀ o, 40 ≤ o → o + 8 ≤ 56 → load64 m' (q.add o) = load64 m (q.add o) := fun o h1 h2 =>
      load64_congr fun i hi => by
        rw [addr_add_add]
        exact hq _ (by rw [at_ _ _ (by omega)]; omega) (by rw [at_ _ _ (by omega)]; omega)
    exact ⟨h8.trans h.ctx, h32, (w 40 (by omega) (by omega)).trans h.depth, (w 48 (by omega) (by omega)).trans h.entry⟩
  cases h with
  | entry h => exact .entry (head (fun x h1 h2 => hs x h1 h2) (by omega) w8 w32 h)
  | @push frames p cf _ k caller h saved =>
    rw [Array.size_push] at hroom
    obtain ⟨b1, b2⟩ := caller.offset_nat (by omega)
    have hk := k.bytes_le
    have hk' : 96 ≤ k.bytes := by cases k <;> decide
    have hsv : 56 ≤ k.save ∧ k.save ≤ 64 := by cases k <;> decide
    have hsb : k.save + 40 ≤ k.bytes := by cases k <;> decide
    have e : (p - BitVec.ofNat 64 k.bytes).toNat = p.toNat - k.bytes := by
      rw [BitVec.toNat_sub_of_le (by
        rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega),
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    generalize hq : p - BitVec.ofNat 64 k.bytes = q at *
    have hs' : ∀ o, 40 ≤ o → o + 8 ≤ 120 → load64 m' (q.add o) = load64 m (q.add o) := fun o h1 h2 =>
      load64_congr fun i hi => by
        rw [addr_add_add]
        exact hs _ (by rw [at_ _ _ (by omega)]; omega) (by rw [at_ _ _ (by omega)]; omega)
    have hres : k.resume m' q = k.resume m q := by
      cases k
      · exact hs' 104 (by omega) (by omega)
      · exact congrArg (fun x => Addr.add x _) w0
      · exact congrArg (fun x => Addr.add x _) w0
    subst hq
    refine .push k (caller.congr (by omega) htop fun x h1 h2 => hs x (by omega) h2)
      (head (fun x h1 h2 => hs x h1 (by omega)) (by omega) w8 w32 h)
      ⟨by rw [w0]; exact saved.thunk, (hs' _ (by omega) (by omega)).trans saved.top, (hs' _ (by omega) (by omega)).trans saved.r9,
        (hs' _ (by omega) (by omega)).trans saved.r8, (hs' _ (by omega) (by omega)).trans saved.r7,
        (hs' _ (by omega) (by omega)).trans saved.r6, by rw [hres]; exact saved.site,
        fun hm => (hs' _ (by omega) (by omega)).trans (saved.mid hm)⟩

/-- **The invariant with a new `r10`.** `s` is the state the invariant holds in; `t` has the same `rsp`, the header words
    of the frame with the new `r10`, and every native-stack byte from the depth word up, the window tables excepted. -/
theorem _root_.Trjitt.Backend.X64OpSimMem.MemInv.reframe {ver : Version} {cfg : AgaveConfig} {feat : Features} {env : HostEnv}
    {HL HL' : HostLayout} {L : X64Site} {top : Nat} {st st' : PackedIrState} {s t : State}
    (hI : MemInv ver cfg feat env HL L top st s)
    (hrsp : t.cpu.gpr.get Trjitt.Emit.X64Encoder.rsp = s.cpu.gpr.get Trjitt.Emit.X64Encoder.rsp)
    (hrbp : t.cpu.gpr.get Trjitt.Emit.X64Encoder.rbp = x64HostFrameTop L.arena L.bias (st'.vm.getReg 10))
    (hac : t.cpu.rflags.ac = false) (hdf : t.cpu.rflags.df = false) (hss : t.thread.shstk = none) (henv : EnvOk feat env t)
    (hfr : st'.vm.frames = st.vm.frames)
    (w0 : load64 t.proc.mm.mem (s.cpu.gpr.get Trjitt.Emit.X64Encoder.rsp) =
      load64 s.proc.mm.mem (s.cpu.gpr.get Trjitt.Emit.X64Encoder.rsp))
    (w8 : load64 t.proc.mm.mem (Addr.add (s.cpu.gpr.get Trjitt.Emit.X64Encoder.rsp) 8) =
      load64 s.proc.mm.mem (Addr.add (s.cpu.gpr.get Trjitt.Emit.X64Encoder.rsp) 8))
    (w32 : load64 t.proc.mm.mem (Addr.add (s.cpu.gpr.get Trjitt.Emit.X64Encoder.rsp) 32) = (st'.vm.getReg 10).toBitVec)
    (hstk : ∀ a : Addr, (s.cpu.gpr.get Trjitt.Emit.X64Encoder.rsp).toNat + 40 ≤ a.toNat →
      a.toNat < env.stack.base.toNat + top + 272 → ¬ X64StoreFault.TableBytes env top a →
      t.proc.mm.mem.readByte a = s.proc.mm.mem.readByte a)
    (hcode : X86SpanPerm feat t env.code .read)
    (hlay : ∀ rid, (getRegion st'.vm.mem rid).data.size = (getRegion st.vm.mem rid).data.size ∧
      (getRegion st'.vm.mem rid).writable = (getRegion st.vm.mem rid).writable)
    (hf : HL'.flatPtr = L.arena.regionPtr) (hserv : HL'.Servable feat env st'.vm.mem t)
    (hm : GuestMapped ver feat env HL' st'.vm.mem t) (htab : X64StoreFault.TablesHold ver cfg env top t.proc.mm.mem)
    (htr : TrampOk feat env t.proc.mm.mem) : MemInv ver cfg feat env HL' L top st' t := by
  have hg := gmem_of_mapped hf hm hI.inv.gmem hlay
  refine ⟨?_, hI.ctx, hI.code, hI.stack, henv, hdf, hI.entry, hI.topIn, ?_,
    by rw [hfr]; exact hI.depth, hf, hserv, hm, htab, htr, fun i hi => ?_, hcode, by rw [hfr]; exact hI.calls⟩
  · unfold X64Rel.Inv
    rw [hfr]
    have hc := hI.env_ok.stack_canon
    have hin := hI.topIn
    have he : L.entryRsp.toNat = env.stack.base.toNat + top := by
      rw [hI.entry]; exact span_add_toNat hc (by omega)
    unfold HostSpan.canonicalLa48 la48UserLimit at hc
    have hd := hI.depth
    refine ⟨hrbp, ?_, hg, ctxMeta_of_mapped hI.ctx hf hm hg,
      perms_of_mapped hI.ctx hI.stack henv hf hm hg, hac, hss, henv.noalias⟩
    rw [hrsp]
    exact framesMapped_rehead hI.inv.frames (by omega) (by omega) w0 w8 w32 (fun a h1 h2 => hstk a h1 (by omega)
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

#trjitt_verify_axioms framesMapped_rehead
#trjitt_verify_axioms MemInv.reframe

end Trjitt.Backend.X64ColdSim
