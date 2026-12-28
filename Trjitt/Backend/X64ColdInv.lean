import Trjitt.Backend.X64ColdWord
import Trjitt.Backend.X64SyscallFar

/-!
# The loop invariant of the cold stepper

`Cold` is the host between two words of a cold run: the guest registers are in the context, the guest
memory is mapped, the stepper's own registers name the slot, the mode, the meter and the stream, and
every native-stack byte above the frame header's `r10` slot is as at entry. `Cold.run` starts a tracked run
from it and `Cold.of_cs` ends one.
-/

namespace Trjitt.Backend.X64ColdSim
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

open BitVec ZellicX86 ZellicX86.Decode Trjitt.Sbpf Trjitt.Ir
open Trjitt.Tactics Trjitt.Tactics.ZellicX86Sim Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Encoder Trjitt.Emit.X64Step Trjitt.Emit.X64Stepper
open Trjitt.Emit.MemAndCallSim
open Trjitt.Backend Trjitt.Backend.BitVecBridges Trjitt.Backend.X64IsaLemmas
open Trjitt.Backend.X64CodeBuf Trjitt.Backend.X64EmitOps Trjitt.Backend.X64Emit
open Trjitt.Backend.X64Proofs Trjitt.Backend.X64ColdStepper Trjitt.Backend.ColdOp
open Trjitt.Backend.X64HostOracle (GuestMapped HostLayout TrampOk flatPtrOff mappedBytes_not_scratch MappedBytes)
open Trjitt.Backend.X64StoreFault Trjitt.Backend.X64Adequacy
open Trjitt.Backend.X64CallKit Trjitt.Backend.X64OpSimCall

set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

/-- Offset of the entry frame in the native stack. -/
abbrev topOff (a : X64Abi) : Nat := a.stackDepth - 264

/-- Guest memory `m`, held by the host under layout `HL`, with what the store helper asks. -/
structure ColdMem (ver : Version) (cfg : AgaveConfig) (prof : Profile) (a : X64Abi) (HL : HostLayout) (m : GuestMem)
    (s : State)
    (policy : HostLayout → GuestMem → Prop := by table_policy) : Prop where
  mapped : GuestMapped ver prof.feat (oracleEnv a) HL m s policy
  serv   : HL.Servable prof.feat (oracleEnv a) m s
  tables : TablesHold ver cfg (oracleEnv a) (topOff a) s.proc.mm.mem
  tramp  : TrampOk prof.feat (oracleEnv a) s.proc.mm.mem

/-- The guest registers as known words of the context. -/
def ctxRegs (R : Nat → UInt64) : List Fact := (List.range 11).map fun i => .w64 (.ctx (8 * i)) (R i).toBitVec

theorem ctxRegs_facts (R : Nat → UInt64) (G : List Fact) : RegFacts R (G ++ ctxRegs R) := fun i hi =>
  List.mem_append_right _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)

/-- Words of the native stack a cold run keeps: at or above the mode word, below the `r10` slot. -/
def StackFacts (p : Nat) (G : List Fact) : Prop := ∀ f ∈ G, ∃ o v, f = .w64 (.stk o) v ∧ p - 8 ≤ o ∧ o + 8 ≤ p + 32

/-- **Between two words.** `E` is the state at entry; `G` lists known words of the frame. -/
structure Cold (ver : Version) (cfg : AgaveConfig) (prof : Profile) (a : X64Abi) (img : ByteArray) (p : Nat)
    (G : List Fact) (E : State) (HL : HostLayout) (m : GuestMem) (R : Nat → UInt64) (pc : Nat) (md rf cu rd : BitVec 64)
    (k : Nat) (s : State)
    (policy : HostLayout → GuestMem → Prop := by table_policy) : Prop where
  env   : HostEnv prof a img s
  codeR : X86SpanPerm prof.feat s a.codeSpan .read
  df    : s.cpu.rflags.df = false
  rip   : s.cpu.rip = a.codeBase.add k
  regs  : LoopRegs a (p - 8) s.cpu.gpr pc md rf cu rd
  held  : Held a s.proc.mm.mem (.w64 (.ctx 0x78) (HL.flatPtr .stack) :: (G ++ ctxRegs R))
  mem   : ColdMem ver cfg prof a HL m s policy
  keep  : ∀ x : Addr, a.stackBase.toNat + (p + 40) ≤ x.toNat → x.toNat < a.stackBase.toNat + (a.stackDepth + 8) →
            ¬ TableBytes (oracleEnv a) (topOff a) x → s.proc.mm.mem.readByte x = E.proc.mm.mem.readByte x

/-- The placement a cold run needs: the frame at `p` is a frame of the activation, with room below it for
    the helpers. -/
structure ColdPlace (a : X64Abi) (p : Nat) : Prop where
  wf    : AbiWf a
  room  : 304 ≤ p
  top   : p + 264 ≤ a.stackDepth
  align : (a.stackBase.toNat + p) % 16 = 0

section

variable {ver : Version} {cfg : AgaveConfig} {prof : Profile} {a : X64Abi} {img : ByteArray} {p : Nat} {G : List Fact}
  {E : State} {HL : HostLayout} {m : GuestMem} {R : Nat → UInt64} {pc : Nat} {md rf cu rd : BitVec 64} {k : Nat} {s s' : State}

theorem ColdPlace.runIn (P : ColdPlace a p) (he : HostEnv prof a img s) : RunIn prof a img (p + 40) s :=
  ⟨P.wf, he, by have := P.top; omega⟩

theorem Cold.run {policy : HostLayout → GuestMem → Prop} (P : ColdPlace a p) (h : Cold ver cfg prof a img p G E HL m R pc md rf cu rd k s policy) :
    CS a 0 (p + 40) true s k s.cpu.gpr (.w64 (.ctx 0x78) (HL.flatPtr .stack) :: (G ++ ctxRegs R)) s :=
  CS.start (P.runIn h.env) h.rip h.held

/-- Guest memory is outside the zone of a cold run. -/
theorem ColdMem.of_wrote {policy : HostLayout → GuestMem → Prop} (P : ColdPlace a p) (he : HostEnv prof a img s) (h : ColdMem ver cfg prof a HL m s policy)
    (hw : Wrote (Zone a 0 (p + 40) true) s s') : ColdMem ver cfg prof a HL m s' policy := by
  have hwf := P.wf
  have ho := envOk_of_hostEnv hwf he
  have hst := hwf.stack_lt
  have hct := hwf.ctx_lt
  have hcs := hwf.ctx_stack_nat
  have htop := P.top
  have hm : GuestMapped ver prof.feat (oracleEnv a) HL m s' policy := h.mapped.frame ho hw.pkru hw.frame.check fun x hx =>
    hw.frame.read x fun hz => by
      obtain ⟨n1, n2, n3⟩ := mappedBytes_not_scratch h.mapped ho hx
      have n1' : ¬ (a.ctx.toNat ≤ x.toNat ∧ x.toNat < a.ctx.toNat + 0x68) := n1
      have n2' : ¬ (a.ctx.toNat + 0xF8 ≤ x.toNat ∧ x.toNat < a.ctx.toNat + 0x108) := n2
      have n3' : ¬ (a.stackBase.toNat ≤ x.toNat ∧ x.toNat < a.stackBase.toNat + (a.stackDepth + 8)) := n3
      unfold Zone at hz
      omega
  have hT : (oracleEnv a).tramp s'.proc.mm.mem = (oracleEnv a).tramp s.proc.mm.mem := by
    refine hw.load64 (x := a.ctx.add 0xB0) fun i hi hx => ?_
    rw [show ((a.ctx.add 0xB0).add i) = a.ctx.add (0xB0 + i) from addr_add_add _ _ _] at hx
    unfold Zone at hx
    rw [addr_add_toNat _ _ (by omega)] at hx
    omega
  refine ⟨hm, h.serv.frame hw.pkru hw.frame.check (fun _ => rfl) rfl, ?_, ?_⟩
  · refine TablesHold.of_bytes ho (by show a.stackDepth - 264 + 272 ≤ a.stackDepth + 8; omega) h.mapped hm rfl rfl
      (fun x hx => hw.frame.read x fun hz => ?_) h.tables
    have hx' : a.stackBase.toNat + (a.stackDepth - 264) + 56 ≤ x.toNat := hx.1
    have hx2 : x.toNat < a.stackBase.toNat + (a.stackDepth - 264) + 216 := hx.2
    unfold Zone at hz
    omega
  · exact ⟨by rw [hT]; exact h.tramp.ne, by rw [hT]; exact h.tramp.canon, by rw [hT]; exact h.tramp.out⟩

/-- **The end of a tracked run.** -/
theorem Cold.of_cs {policy : HostLayout → GuestMem → Prop} (P : ColdPlace a p) (hG : StackFacts p G)
    (h : Cold ver cfg prof a img p G E HL m R pc md rf cu rd k s policy) {k' pc' : Nat} {md' rf' cu' rd' : BitVec 64} {R' : Nat → UInt64}
    {g : Gprs} {F' : List Fact} (hc : CS a 0 (p + 40) true s k' g F' s') (L : LoopRegs a (p - 8) g pc' md' rf' cu' rd')
    (hR : RegFacts R' F') (hF : Stable (.w64 (.ctx 0x78) (HL.flatPtr .stack) :: (G ++ ctxRegs R)) F') :
    Cold ver cfg prof a img p G E HL m R' pc' md' rf' cu' rd' k' s' policy := by
  have z := P.runIn h.env
  have hw := hc.wrote
  have htop := P.top
  refine ⟨hc.env z, hw.perm h.codeR, hc.df.trans h.df, hc.rip, by rw [hc.gpr]; exact L, ?_, h.mem.of_wrote P h.env hw, ?_⟩
  · refine hc.held.sub fun f hf => ?_
    rcases List.mem_cons.mp hf with rfl | hf
    · exact hF _ List.mem_cons_self fun o ho => by cases ho; decide
    rcases List.mem_append.mp hf with hf | hf
    · obtain ⟨o, v, rfl, _, _⟩ := hG f hf
      exact hF _ (List.mem_cons_of_mem _ (List.mem_append_left _ hf)) fun o ho => by cases ho
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hf
      exact hR i (List.mem_range.mp hi)
  · intro x h1 h2 h3
    refine (hw.frame.read x fun hz => ?_).trans (h.keep x h1 h2 h3)
    have hcs := P.wf.ctx_stack_nat
    unfold Zone at hz
    omega

#trjitt_verify_axioms Cold.of_cs

end

end Trjitt.Backend.X64ColdSim
