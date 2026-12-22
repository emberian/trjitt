import Trjitt.AxiomGate
import Trjitt.Backend.X64LazyResolverProofs

/-!
# The resolver's miss path: saving guest registers around the host call

On a miss `X64Lazy.resolver` pushes the eight guest caller-saved registers, loads the SysV
arguments `(owner, pc, slow)` and calls the host. The host function is not part of the ISA
model. Its effect enters only through `LazyResolveReturn`, a predicate on the state at the
return address; from such a state the pops restore the guest registers and control either
enters the freshly published entry or leaves through the common epilogue.
-/

namespace Trjitt.Backend.X64Lazy

open BitVec
open ZellicX86 ZellicX86.Decode
open Trjitt.Sbpf Trjitt.Ir
open Trjitt.Tactics Trjitt.Tactics.ZellicX86Sim Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Encoder Trjitt.Emit.X64Step Trjitt.Emit.X64Stepper Trjitt.Emit.MemAndCallSim
open Trjitt.Backend Trjitt.Backend.X64CodeBuf Trjitt.Backend.X64Proofs
open Trjitt.Backend.IndexedWinGuard
open X64IsaLemmas X64Emit X64EmitOps

/-! ## Stack writes -/

theorem readBytes_writeBytes_disjoint (mem : ZellicX86.Memory) (sp : HostSpan) (k k' n : Nat)
    (bs : List Byte) (hna : X86PrivNoAlias mem) (hcan : sp.canonicalLa48)
    (hk : k + bs.length ≤ sp.len) (hk' : k' + n ≤ sp.len)
    (hd : k' + n ≤ k ∨ k + bs.length ≤ k') :
    readBytes (writeBytes mem (Addr.add sp.base k) bs) (Addr.add sp.base k') n =
      readBytes mem (Addr.add sp.base k') n := by
  unfold HostSpan.canonicalLa48 la48UserLimit at hcan
  unfold readBytes byteAddrs
  rw [List.map_map, List.map_map]
  apply List.map_congr_left
  intro j hj
  have hjn : j < n := List.mem_range.mp hj
  dsimp only [Function.comp]
  apply x86_readByte_writeBytes_other mem _ _ bs hna
  intro i hi heq
  rw [addr_add_add, addr_add_add] at heq
  have hnat := congrArg BitVec.toNat heq
  simp only [Addr.add, BitVec.toNat_add, BitVec.toNat_ofNat] at hnat
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hnat
  omega

/-- `mem'` agrees with `mem` everywhere except inside `[sp.base + lo, sp.base + hi)`: on the
    rest of the stack span and on every canonical span disjoint from it. -/
structure StackWrites (sp : HostSpan) (lo hi : Nat) (mem mem' : ZellicX86.Memory) : Prop where
  inside  : ∀ k n, k + n ≤ lo ∨ hi ≤ k → k + n ≤ sp.len →
              readBytes mem' (Addr.add sp.base k) n = readBytes mem (Addr.add sp.base k) n
  outside : ∀ o : HostSpan, o.canonicalLa48 → sp.disjoint o → ∀ i, i < o.len →
              mem'.readByte (Addr.add o.base i) = mem.readByte (Addr.add o.base i)

theorem StackWrites.refl (sp : HostSpan) (lo hi : Nat) (mem : ZellicX86.Memory) :
    StackWrites sp lo hi mem mem :=
  ⟨fun _ _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩

theorem StackWrites.trans {sp : HostSpan} {lo1 hi1 lo2 hi2 : Nat} {m m1 m2 : ZellicX86.Memory}
    (h1 : StackWrites sp lo1 hi1 m m1) (h2 : StackWrites sp lo2 hi2 m1 m2)
    (hlo : lo2 ≤ lo1) (hhi : hi2 ≤ hi1) : StackWrites sp lo2 hi1 m m2 :=
  ⟨fun k n hkn hlen => by
      rw [h2.inside k n (by omega) hlen, h1.inside k n (by omega) hlen],
   fun o hc hd i hi => by rw [h2.outside o hc hd i hi, h1.outside o hc hd i hi]⟩

theorem StackWrites.of_write (mem : ZellicX86.Memory) (sp : HostSpan) (k : Nat) (bs : List Byte)
    (hna : X86PrivNoAlias mem) (hcan : sp.canonicalLa48) (hk : k + bs.length ≤ sp.len) :
    StackWrites sp k (k + bs.length) mem (writeBytes mem (Addr.add sp.base k) bs) :=
  ⟨fun k' n hd hlen => readBytes_writeBytes_disjoint mem sp k k' n bs hna hcan hk hlen hd,
   fun o hc hd i hi => x86_writeBytes_preserves_disjoint_span mem sp o k bs hna hcan hc hd hk i hi⟩

theorem execSteps_trans_eq {prof : Profile} {n n1 n2 : Nat} {s : State} {P Q : State → Prop}
    (hn : n = n1 + n2) (h1 : ExecSteps prof n1 s P) (h2 : ∀ s', P s' → ExecSteps prof n2 s' Q) :
    ExecSteps prof n s Q := hn ▸ ExecSteps.trans h1 h2

/-! ## `PUSH`/`POP` runs -/

theorem push_step (prof : Profile) (s : State) (code sp : HostSpan) (buf : ByteArray)
    (r : X64Reg) (off spOff : Nat)
    (hctx : StackCtx prof.feat s code sp buf spOff) (hsp : 8 ≤ spOff)
    (hcode : BytesAt prof.feat s (Addr.add code.base off) (Trjitt.Emit.X64Encoder.push64 r))
    (hrip : s.cpu.rip = Addr.add code.base off) :
    ExecSteps prof 1 s (fun s' =>
      s'.cpu.rip = Addr.add code.base (off + (Trjitt.Emit.X64Encoder.push64 r).length) ∧
      s'.cpu.gpr = s.cpu.gpr.set rsp (Addr.add sp.base (spOff - 8)) ∧
      StackCtx prof.feat s' code sp buf (spOff - 8) ∧
      StackWrites sp (spOff - 8) spOff s.proc.mm.mem s'.proc.mm.mem ∧
      ZellicX86.ofBytesLE 64 (readBytes s'.proc.mm.mem (Addr.add sp.base (spOff - 8)) 8) =
        s.cpu.gpr.get r) := by
  have hhi := hctx.spHi
  refine (rstep_push64 prof s r sp spOff hctx.tf hctx.ac hctx.permW hsp hctx.spHi hctx.rspAt
    (by rw [hrip]; exact hcode)).mono fun s' ⟨hproc, hthr, hpkru, hrip', htf, hac, hgpr⟩ => ?_
  have hmem : s'.proc.mm.mem = writeBytes s.proc.mm.mem (Addr.add sp.base (spOff - 8))
      (ZellicX86.toBytesLE (s.cpu.gpr.get r) 8) := by rw [hproc]; rfl
  have hlen : (ZellicX86.toBytesLE (s.cpu.gpr.get r) 8).length = 8 := zellicX86_toBytesLE_length _ _
  refine ⟨by rw [hrip', hrip, addr_add_add], hgpr,
    hctx.write hproc (by rw [hlen]; omega) hthr hpkru htf hac (by rw [hgpr, gprs_get_set_self])
      (by omega), ?_, ?_⟩
  · have hw := StackWrites.of_write s.proc.mm.mem sp (spOff - 8) _ hctx.noAlias hctx.spCan
      (by rw [hlen]; omega)
    rw [hlen, Nat.sub_add_cancel hsp, ← hmem] at hw
    exact hw
  · rw [hmem]
    exact readBytes8_writeBytes8_roundtrip prof.feat s sp (spOff - 8) _ hctx.noAlias hctx.spCan
      hctx.permW (by omega)

theorem isPrefix_foldl_push : ∀ (rs : List X64Reg) (b : CodeBuf),
    CodeBuf.IsPrefix b.bytes (rs.foldl emitPush64 b).bytes
  | [], b => CodeBuf.IsPrefix.refl _
  | r :: rs, b => (isPrefix_emitPush64 b r).trans (isPrefix_foldl_push rs (emitPush64 b r))

theorem isPrefix_foldl_pop : ∀ (rs : List X64Reg) (b : CodeBuf),
    CodeBuf.IsPrefix b.bytes (rs.foldl emitPop64 b).bytes
  | [], b => CodeBuf.IsPrefix.refl _
  | r :: rs, b => (isPrefix_emitPop64 b r).trans (isPrefix_foldl_pop rs (emitPop64 b r))

/-- A run of pushes: `rsp` drops by 8 per register, the registers are otherwise untouched,
    and slot `i` below the entry `rsp` holds the `i`-th register. -/
theorem pushes_sound (prof : Profile) (code sp : HostSpan) (buf : ByteArray) :
    ∀ (regs : List X64Reg) (s : State) (b : CodeBuf) (off spOff : Nat),
      StackCtx prof.feat s code sp buf spOff → 8 * regs.length ≤ spOff →
      EmittedAt b (regs.foldl emitPush64 b) buf off →
      s.cpu.rip = Addr.add code.base off →
      (∀ r ∈ regs, r ≠ rsp) →
      ExecSteps prof regs.length s (fun s' =>
        s'.cpu.rip = Addr.add code.base
          (off + ((regs.foldl emitPush64 b).bytes.size - b.bytes.size)) ∧
        s'.cpu.gpr = s.cpu.gpr.set rsp (Addr.add sp.base (spOff - 8 * regs.length)) ∧
        StackCtx prof.feat s' code sp buf (spOff - 8 * regs.length) ∧
        StackWrites sp (spOff - 8 * regs.length) spOff s.proc.mm.mem s'.proc.mm.mem ∧
        ∀ (i : Nat) (hi : i < regs.length),
          ZellicX86.ofBytesLE 64
            (readBytes s'.proc.mm.mem (Addr.add sp.base (spOff - 8 * (i + 1))) 8) =
            s.cpu.gpr.get (regs[i]'hi))
  | [], s, b, off, spOff, hctx, _, _, hrip, _ => by
    refine ExecSteps.zero ⟨by rw [hrip]; simp, ?_, by simpa using hctx,
      by simpa using StackWrites.refl sp spOff spOff s.proc.mm.mem, fun i hi => absurd hi (by simp)⟩
    simp only [List.length_nil, Nat.mul_zero, Nat.sub_zero]
    rw [← hctx.rspAt, gprs_set_get_self]
  | r :: rs, s, b, off, spOff, hctx, hlen, hem, hrip, hne => by
    have hlen' : 8 * rs.length + 8 ≤ spOff := by
      simpa [List.length_cons, Nat.mul_add] using hlen
    have hhi := hctx.spHi
    have hpre1 := isPrefix_emitPush64 b r
    have hpre2 := isPrefix_foldl_push rs (emitPush64 b r)
    obtain ⟨hem1, hem2⟩ := emittedAt_split hpre1.1 hpre2 hem
    obtain ⟨hB, hsz⟩ := hem1.to_bytesAt hctx.loaded (emitPush64_bytes b r)
    refine execSteps_trans_eq (n1 := 1) (n2 := rs.length) (by rw [List.length_cons, Nat.add_comm])
      (push_step prof s code sp buf r off spOff hctx (by omega) hB hrip)
      fun s1 ⟨hrip1, hg1, hctx1, hw1, hslot1⟩ => ?_
    refine (pushes_sound prof code sp buf rs s1 (emitPush64 b r)
      (off + ((emitPush64 b r).bytes.size - b.bytes.size)) (spOff - 8) hctx1 (by omega) hem2
      (by rw [hrip1, hsz]) (fun x hx => hne x (List.mem_cons_of_mem _ hx))).mono
      fun s' ⟨hrip', hg', hctx', hw', hslots'⟩ => ?_
    have e1 : spOff - 8 - 8 * rs.length = spOff - 8 * (rs.length + 1) := by omega
    have hsz1 := hpre1.1
    have hsz2 := hpre2.1
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [hrip']; congr 1; simp only [List.foldl_cons]; omega
    · rw [hg', hg1, gprs_set_set_self, e1]; rfl
    · simpa only [List.length_cons, e1] using hctx'
    · simpa only [List.length_cons, e1] using hw1.trans hw' (by omega) (by omega)
    · intro i hi
      cases i with
      | zero =>
        have hk := hw'.inside (spOff - 8) 8 (Or.inr (Nat.le_refl _)) (by omega)
        simp only [Nat.zero_add, Nat.mul_one, List.getElem_cons_zero]
        rw [hk]; exact hslot1
      | succ j =>
        have hj : j < rs.length := by simpa using hi
        have hs := hslots' j hj
        have e2 : spOff - 8 - 8 * (j + 1) = spOff - 8 * (j + 1 + 1) := by omega
        rw [e2] at hs
        simp only [List.getElem_cons_succ]
        rw [hs, hg1, gprs_get_set_ne _ (Ne.symm (hne _ (List.mem_cons_of_mem _ (List.getElem_mem hj))))]

/-- A run of pops: register `i` of the list receives stack slot `i` above the entry `rsp`,
    `rsp` rises by 8 per register, memory and all other registers are untouched. -/
theorem pops_sound (prof : Profile) (code sp : HostSpan) (buf : ByteArray) :
    ∀ (regs : List X64Reg) (s : State) (b : CodeBuf) (off spOff : Nat),
      StackCtx prof.feat s code sp buf spOff → spOff + 8 * regs.length ≤ sp.len →
      EmittedAt b (regs.foldl emitPop64 b) buf off →
      s.cpu.rip = Addr.add code.base off →
      (∀ r ∈ regs, r ≠ rsp) → regs.Nodup →
      ExecSteps prof regs.length s (fun s' => ∃ g : Gprs,
        RegStep s s' (Addr.add code.base
          (off + ((regs.foldl emitPop64 b).bytes.size - b.bytes.size))) g ∧
        g.get rsp = Addr.add sp.base (spOff + 8 * regs.length) ∧
        (∀ r, r ≠ rsp → r ∉ regs → g.get r = s.cpu.gpr.get r) ∧
        ∀ (i : Nat) (hi : i < regs.length),
          g.get (regs[i]'hi) = ZellicX86.ofBytesLE 64
            (readBytes s.proc.mm.mem (Addr.add sp.base (spOff + 8 * i)) 8))
  | [], s, b, off, spOff, hctx, _, _, hrip, _, _ => by
    refine ExecSteps.zero ⟨s.cpu.gpr, ⟨rfl, rfl, rfl, by rw [hrip]; simp, hctx.tf, rfl, rfl⟩,
      by simpa using hctx.rspAt, fun _ _ _ => rfl, fun i hi => absurd hi (by simp)⟩
  | r :: rs, s, b, off, spOff, hctx, hlen, hem, hrip, hne, hnd => by
    have hlen' : spOff + (8 * rs.length + 8) ≤ sp.len := by
      simpa [List.length_cons, Nat.mul_add] using hlen
    have hr : r ≠ rsp := hne r (List.mem_cons_self ..)
    have hpre1 := isPrefix_emitPop64 b r
    have hpre2 := isPrefix_foldl_pop rs (emitPop64 b r)
    obtain ⟨hem1, hem2⟩ := emittedAt_split hpre1.1 hpre2 hem
    obtain ⟨hB, hsz⟩ := hem1.to_bytesAt hctx.loaded (emitPop64_bytes b r)
    refine execSteps_trans_eq (n1 := 1) (n2 := rs.length) (by rw [List.length_cons, Nat.add_comm])
      (rstep_pop64 prof s r sp spOff hctx.tf hctx.ac hctx.permR (by omega) hctx.rspAt
        (by rw [hrip]; exact hB)) fun s1 h1 => ?_
    have hrip1 : s1.cpu.rip = Addr.add code.base (off + ((emitPop64 b r).bytes.size - b.bytes.size)) := by
      rw [h1.rip, hrip, addr_add_add, hsz]
    have hctx1 : StackCtx prof.feat s1 code sp buf (spOff + 8) :=
      hctx.regStep h1 (by rw [gprs_get_set_ne _ hr, gprs_get_set_self]) (by omega)
    refine (pops_sound prof code sp buf rs s1 (emitPop64 b r) _ (spOff + 8) hctx1 (by omega) hem2
      hrip1 (fun x hx => hne x (List.mem_cons_of_mem _ hx)) (List.nodup_cons.mp hnd).2).mono
      fun s' ⟨g, hstep, hgsp, hgo, hgi⟩ => ?_
    have hsz1 := hpre1.1
    have hsz2 := hpre2.1
    refine ⟨g, (h1.trans hstep).rip_eq (by congr 1; simp only [List.foldl_cons]; omega), ?_, ?_, ?_⟩
    · rw [hgsp]; congr 1; simp only [List.length_cons]; omega
    · intro x hx hxn
      have hxr : x ≠ r := fun h => hxn (h ▸ List.mem_cons_self ..)
      rw [hgo x hx (fun h => hxn (List.mem_cons_of_mem _ h)), h1.gpr,
          gprs_get_set_ne _ hxr.symm, gprs_get_set_ne _ hx.symm]
    · intro i hi
      cases i with
      | zero =>
        simp only [List.getElem_cons_zero, Nat.mul_zero, Nat.add_zero]
        rw [hgo r hr (List.nodup_cons.mp hnd).1, h1.gpr, gprs_get_set_self]
      | succ j =>
        have hj : j < rs.length := by simpa using hi
        simp only [List.getElem_cons_succ]
        rw [hgi j hj, h1.proc]
        congr 3
        omega

/-! ## Miss path: emission checkpoints -/

/-- The guest caller-saved registers the miss path saves, in push order. -/
def missRegs : List X64Reg := [rdi, rsi, r8, r9, r10, r11, rdx, rcx]

def missPushed (b : CodeBuf) : CodeBuf := missRegs.foldl emitPush64 b

def missCall (owner callback : UInt64) (slow : Bool) (b : CodeBuf) : CodeBuf :=
  emitCallReg
    (emitMov64ri
      (emitMov32ri (emitMov32rr (emitMov64ri (missPushed b) rdi owner) rsi rdx) rdx
        (if slow then 1 else 0))
      rax callback)
    rax

def missPopped (owner callback : UInt64) (slow : Bool) (b : CodeBuf) : CodeBuf :=
  missRegs.reverse.foldl emitPop64 (missCall owner callback slow b)

/-- The fixup-free part of the miss path, through `test rax, rax`. -/
def resolverMissRun (owner callback : UInt64) (slow : Bool) (b : CodeBuf) : CodeBuf :=
  emitTest64rr (missPopped owner callback slow b) rax rax

/-- The miss path exactly as `X64Lazy.resolver` emits it after `markTargetHere miss`. -/
def resolverMissEmit (owner callback : UInt64) (slow : Bool) (failed : UInt32) :
    CodeBuf → CodeBuf := fun b =>
  let regs := [rdi, rsi, r8, r9, r10, r11, rdx, rcx]
  let b := regs.foldl emitPush64 b
  let b := emitMov64ri b rdi owner
  let b := emitMov32rr b rsi rdx
  let b := emitMov32ri b rdx (if slow then 1 else 0)
  let b := emitCallReg (emitMov64ri b rax callback) rax
  let b := regs.reverse.foldl emitPop64 b
  let b := emitJccFixup (emitTest64rr b rax rax) .e failed
  emitJmpReg b rax

theorem resolverMissEmit_eq (owner callback : UInt64) (slow : Bool) (failed : UInt32)
    (b : CodeBuf) :
    resolverMissEmit owner callback slow failed b =
      emitJmpReg (emitJccFixup (resolverMissRun owner callback slow b) .e failed) rax := rfl

/-- The `failed` tail as `X64Lazy.resolver` emits it. -/
def resolverFailedEmit (ep : UInt32) : CodeBuf → CodeBuf := fun b =>
  emitJmpFixup (emitMov32ri (emitMov32rr b rcx rdx) rax 0xffffffff) ep

theorem missCall_bytes (owner callback : UInt64) (slow : Bool) (b : CodeBuf) :
    (missCall owner callback slow b).bytes = CodeBuf.pushBytes (missPushed b).bytes
      ((mov64ri rdi owner ++ (mov32rr rsi rdx ++ (mov32ri rdx (if slow then 1 else 0) ++
        (mov64ri rax callback ++ callReg rax)))).map byteToU8) := by
  unfold missCall
  rw [emitCallReg_bytes, emitMov64ri_bytes, emitMov32ri_bytes, emitMov32rr_bytes, emitMov64ri_bytes]
  simp only [CodeBuf.pushBytes_append, List.map_append]

theorem missPushed_size (b : CodeBuf) : (missPushed b).bytes.size = b.bytes.size + 12 := by
  simp only [missPushed, missRegs, List.foldl, emitPush64_bytes, CodeBuf.pushBytes_size,
    List.length_map]
  rfl

theorem missCall_size (owner callback : UInt64) (slow : Bool) (b : CodeBuf) :
    (missCall owner callback slow b).bytes.size = b.bytes.size + 41 := by
  rw [missCall_bytes, CodeBuf.pushBytes_size, missPushed_size, List.length_map]
  simp only [List.length_append, mov32ri_low_length rdx (by decide)]
  rfl

theorem missPopped_size (owner callback : UInt64) (slow : Bool) (b : CodeBuf) :
    (missPopped owner callback slow b).bytes.size = b.bytes.size + 53 := by
  simp only [missPopped, missRegs, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.cons_append, List.foldl, emitPop64_bytes, CodeBuf.pushBytes_size, List.length_map,
    missCall_size]
  rfl

/-- Placement of the miss path in a linked image. The offsets are the sizes
    `missPushed_size`, `missCall_size`, `missPopped_size` give. -/
structure ResolverMissLoaded (buf : ByteArray) (base : Addr) (feat : Features)
    (b : CodeBuf) (owner callback : UInt64) (slow : Bool) (failed : UInt32)
    (off jccLen failedOff : Nat) : Prop where
  pushes : EmittedAt b (missPushed b) buf off
  args   : EmittedAt (missPushed b) (missCall owner callback slow b) buf (off + 12)
  pops   : EmittedAt (missCall owner callback slow b) (missPopped owner callback slow b) buf
             (off + 41)
  test   : EmittedAt (missPopped owner callback slow b) (resolverMissRun owner callback slow b)
             buf (off + 53)
  jcc    : X64JccResolved buf base feat (off + 56) jccLen failedOff .e
  jmp    : EmittedAt (emitJccFixup (resolverMissRun owner callback slow b) .e failed)
             (resolverMissEmit owner callback slow failed b) buf (off + 56 + jccLen)

/-- Placement of the `failed` tail: `mov ecx, edx` then `mov eax, -1; jmp epilogueCommon`. -/
structure ResolverFailedLoaded (buf : ByteArray) (base : Addr) (feat : Features)
    (bf : CodeBuf) (failedOff : Nat) (epilogue : Addr) : Prop where
  mov  : EmittedAt bf (emitMov32rr bf rcx rdx) buf failedOff
  tail : MovJmpLoaded buf base feat (emitMov32rr bf rcx rdx) rax 0xffffffff (failedOff + 2) epilogue

/-! ## Up to the host call -/

/-- **Miss, up to `call rax`.** Thirteen instructions arrive at the host function with the
    SysV arguments `rdi = owner`, `esi = pc`, `edx = slow`, the eight guest caller-saved
    registers in the eight slots below the entry `rsp`, and the return address (the first
    `pop`) on top of the stack. Nothing outside those 72 stack bytes is written. -/
theorem resolver_miss_call (prof : Profile) (s : State) (code sp : HostSpan) (buf : ByteArray)
    (b : CodeBuf) (owner callback : UInt64) (slow : Bool) (failed : UInt32)
    (off jccLen failedOff spOff : Nat)
    (hctx : StackCtx prof.feat s code sp buf spOff) (hsp : 72 ≤ spOff)
    (hL : ResolverMissLoaded buf code.base prof.feat b owner callback slow failed off jccLen
      failedOff)
    (hrip : s.cpu.rip = Addr.add code.base off)
    (hcb : Addr.canonical prof.feat.la57 callback.toBitVec = true) :
    ExecSteps prof 13 s (fun s' =>
      s'.cpu.rip = callback.toBitVec ∧
      s'.cpu.gpr = ((((s.cpu.gpr.set rdi owner.toBitVec).set rsi
        (((s.cpu.gpr.get rdx).setWidth 32).setWidth 64)).set rdx
          ((if slow then (1 : UInt32) else 0).toBitVec.setWidth 64)).set rax
            callback.toBitVec).set rsp (Addr.add sp.base (spOff - 72)) ∧
      StackCtx prof.feat s' code sp buf (spOff - 72) ∧
      StackWrites sp (spOff - 72) spOff s.proc.mm.mem s'.proc.mm.mem ∧
      ZellicX86.ofBytesLE 64 (readBytes s'.proc.mm.mem (Addr.add sp.base (spOff - 72)) 8) =
        Addr.add code.base (off + 41) ∧
      ∀ (i : Nat) (hi : i < missRegs.length),
        ZellicX86.ofBytesLE 64
          (readBytes s'.proc.mm.mem (Addr.add sp.base (spOff - 8 * (i + 1))) 8) =
          s.cpu.gpr.get (missRegs[i]'hi)) := by
  have hhi := hctx.spHi
  have hlen8 : missRegs.length = 8 := rfl
  refine ExecSteps.trans (n1 := 8) (n2 := 5)
    (pushes_sound prof code sp buf missRegs s b off spOff hctx (by rw [hlen8]; omega) hL.pushes
      hrip (by decide +kernel)) fun s8 ⟨hrip8, hg8, hctx8, hw8, hslots8⟩ => ?_
  rw [hlen8] at hg8 hctx8 hw8
  have hrip8' : s8.cpu.rip = Addr.add code.base (off + 12) := by
    have := missPushed_size b
    unfold missPushed at this
    rw [hrip8]
    exact congrArg (Addr.add code.base) (by omega)
  obtain ⟨hB, -⟩ := hL.args.to_bytesAt hctx8.loaded (missCall_bytes owner callback slow b)
  have hB1 := hB.next (n := 10) rfl
  have hB2 := hB1.next (n := 2) rfl
  have hB3 := hB2.next (mov32ri_low_length rdx (by decide) _)
  have hB4 := hB3.next (n := 10) rfl
  refine ExecSteps.trans (n1 := 1) (n2 := 4)
    (rstep_mov64ri prof s8 rdi owner hctx8.tf (by rw [hrip8']; exact hB.append_left))
    fun s9 h9 => ?_
  have hrip9 := rip_next (n := 10) h9.rip hrip8' rfl
  refine ExecSteps.trans (n1 := 1) (n2 := 3)
    (rstep_mov32rr prof s9 rsi rdx h9.tf (by rw [hrip9]; exact h9.bytesAt hB1.append_left))
    fun s10 h10 => ?_
  have h9_10 := h9.trans h10
  have hrip10 := rip_next (n := 2) h9_10.rip hrip9 rfl
  refine ExecSteps.trans (n1 := 1) (n2 := 2)
    (rstep_mov32ri prof s10 rdx (if slow then 1 else 0) h9_10.tf
      (by rw [hrip10]; exact h9_10.bytesAt hB2.append_left)) fun s11 h11 => ?_
  have h9_11 := h9_10.trans h11
  have hrip11 := rip_next h9_11.rip hrip10 (mov32ri_low_length rdx (by decide) _)
  refine ExecSteps.trans (n1 := 1) (n2 := 1)
    (rstep_mov64ri prof s11 rax callback h9_11.tf
      (by rw [hrip11]; exact h9_11.bytesAt hB3.append_left)) fun s12 h12 => ?_
  have h9_12 := h9_11.trans h12
  have hrip12 := rip_next (n := 10) h9_12.rip hrip11 rfl
  have hrdx9 : s9.cpu.gpr.get rdx = s.cpu.gpr.get rdx := by
    rw [h9.gpr, gprs_get_set_ne _ (by decide), hg8, gprs_get_set_ne _ (by decide)]
  have hg12 : s12.cpu.gpr = ((((s.cpu.gpr.set rsp (Addr.add sp.base (spOff - 8 * 8))).set rdi
      owner.toBitVec).set rsi (((s.cpu.gpr.get rdx).setWidth 32).setWidth 64)).set rdx
        ((if slow then (1 : UInt32) else 0).toBitVec.setWidth 64)).set rax callback.toBitVec := by
    rw [h9_12.gpr, h11.gpr, h10.gpr, hrdx9, h9.gpr, hg8]
  have hrsp12 : s12.cpu.gpr.get rsp = Addr.add sp.base (spOff - 8 * 8) := by
    rw [hg12, gprs_get_set_ne _ (by decide), gprs_get_set_ne _ (by decide),
        gprs_get_set_ne _ (by decide), gprs_get_set_ne _ (by decide), gprs_get_set_self]
  have hrax12 : s12.cpu.gpr.get rax = callback.toBitVec := by rw [hg12, gprs_get_set_self]
  have hctx12 : StackCtx prof.feat s12 code sp buf (spOff - 8 * 8) :=
    hctx8.regStep h9_12 (by rw [← h9_12.gpr]; exact hrsp12) (by omega)
  refine (rstep_callReg prof s12 rax (by decide) sp (spOff - 8 * 8) h9_12.tf hctx12.ac
    hctx12.shstk hctx12.permW (by omega) (by omega) hrsp12 (by rw [hrax12]; exact hcb)
    (by rw [hrip12]; exact h9_12.bytesAt hB4)).mono
    fun s13 ⟨hproc13, hthr13, hpkru13, hrip13, htf13, hac13, hgpr13⟩ => ?_
  have e72 : spOff - 8 * 8 - 8 = spOff - 72 := by omega
  have hret : Addr.add s12.cpu.rip (callReg rax).length = Addr.add code.base (off + 41) := by
    rw [hrip12, addr_add_add]; rfl
  rw [e72, hret] at hproc13
  rw [e72] at hgpr13
  have hmem13 : s13.proc.mm.mem = writeBytes s12.proc.mm.mem (Addr.add sp.base (spOff - 72))
      (ZellicX86.toBytesLE (Addr.add code.base (off + 41)) 8) := by rw [hproc13]; rfl
  have hlenB : (ZellicX86.toBytesLE (Addr.add code.base (off + 41)) 8).length = 8 :=
    zellicX86_toBytesLE_length _ _
  have hw13 : StackWrites sp (spOff - 72) (spOff - 8 * 8) s12.proc.mm.mem s13.proc.mm.mem := by
    have hw := StackWrites.of_write s12.proc.mm.mem sp (spOff - 72) _ hctx12.noAlias hctx12.spCan
      (by rw [hlenB]; omega)
    rw [hlenB, ← hmem13] at hw
    have e : spOff - 72 + 8 = spOff - 8 * 8 := by omega
    rwa [e] at hw
  rw [h9_12.proc] at hw13
  refine ⟨by rw [hrip13, hrax12], ?_,
    hctx12.write hproc13 (by rw [hlenB]; omega) hthr13 hpkru13 htf13 hac13
      (by rw [hgpr13, gprs_get_set_self]) (by omega),
    hw8.trans hw13 (by omega) (by omega), ?_, ?_⟩
  · rw [hgpr13, hg12]
    gprs_eq
  · rw [hmem13]
    exact readBytes8_writeBytes8_roundtrip prof.feat s12 sp (spOff - 72) _ hctx12.noAlias
      hctx12.spCan hctx12.permW (by omega)
  · intro i hi
    have hi8 : i < 8 := hi
    rw [hw13.inside (spOff - 8 * (i + 1)) 8 (Or.inr (by omega)) (by omega)]
    exact hslots8 i hi

/-! ## Back from the host -/

/-- **The host callback's contract at the return address.** `s0` is the state at the miss
    label, `t` a state at the instruction after `call rax`. The callee may have changed any
    memory outside the save area and any caller-saved register; it must have restored `rsp`,
    left the eight saved slots and the SysV callee-saved registers alone, and returned its
    result `e` in `rax`. -/
structure LazyResolveReturn (feat : Features) (s0 t : State) (code sp : HostSpan)
    (buf : ByteArray) (spOff retOff : Nat) (e : BitVec 64) : Prop where
  ctx    : StackCtx feat t code sp buf (spOff - 64)
  rip    : t.cpu.rip = Addr.add code.base retOff
  result : t.cpu.gpr.get rax = e
  saved  : ∀ (i : Nat) (hi : i < missRegs.length),
             ZellicX86.ofBytesLE 64
               (readBytes t.proc.mm.mem (Addr.add sp.base (spOff - 8 * (i + 1))) 8) =
               s0.cpu.gpr.get (missRegs[i]'hi)
  callee : ∀ r : X64Reg, r = rbx ∨ r = rbp ∨ r = r12 ∨ r = r13 ∨ r = r14 ∨ r = r15 →
             t.cpu.gpr.get r = s0.cpu.gpr.get r

/-- `missRegs` in pop order. -/
def missRegsRev : List X64Reg := [rcx, rdx, r11, r10, r9, r8, rsi, rdi]

theorem missRegs_reverse : missRegs.reverse = missRegsRev := rfl

private theorem reg_cases : ∀ r : X64Reg,
    r = rax ∨ r = rsp ∨ r ∈ missRegs ∨
      (r = rbx ∨ r = rbp ∨ r = r12 ∨ r = r13 ∨ r = r14 ∨ r = r15) := by decide +kernel

private theorem resolverReturn_restore (prof : Profile) (s0 t : State) (code sp : HostSpan)
    (buf : ByteArray) (b : CodeBuf) (owner callback : UInt64) (slow : Bool) (failed : UInt32)
    (off jccLen failedOff spOff : Nat) (e : BitVec 64)
    (hsp : 64 ≤ spOff) (hhi : spOff ≤ sp.len)
    (hsp0 : s0.cpu.gpr.get rsp = Addr.add sp.base spOff)
    (hL : ResolverMissLoaded buf code.base prof.feat b owner callback slow failed off jccLen
      failedOff)
    (hR : LazyResolveReturn prof.feat s0 t code sp buf spOff (off + 41) e) :
    ExecSteps prof 9 t (fun t9 => ∃ g : Gprs,
      RegStep t t9 (Addr.add code.base (off + 56)) g ∧
      g.get rax = e ∧ (∀ r, r ≠ rax → g.get r = s0.cpu.gpr.get r) ∧
      ({ t9.cpu.rflags with rf := false } : Rflags).cond X64Cond.e.code = (e == 0#64)) := by
  have hlen8 : missRegsRev.length = 8 := rfl
  have hpops : EmittedAt (missCall owner callback slow b)
      (missRegsRev.foldl emitPop64 (missCall owner callback slow b)) buf (off + 41) := hL.pops
  have hnsp : ∀ r ∈ missRegsRev, r ≠ rsp := by decide +kernel
  have hnd : missRegsRev.Nodup := by decide +kernel
  refine ExecSteps.trans (n1 := 8) (n2 := 1)
    (pops_sound prof code sp buf missRegsRev t (missCall owner callback slow b) (off + 41)
      (spOff - 64) hR.ctx (by rw [hlen8]; omega) hpops hR.rip hnsp hnd)
    fun t8 ⟨g, hstep, hgsp, hgo, hpop⟩ => ?_
  have hrip8 : t8.cpu.rip = Addr.add code.base (off + 53) := by
    have h1 := missPopped_size owner callback slow b
    have h2 := missCall_size owner callback slow b
    unfold missPopped at h1
    rw [missRegs_reverse] at h1
    rw [hstep.rip]
    exact congrArg (Addr.add code.base) (by omega)
  have hsaved : ∀ (j : Nat) (hj : j < missRegs.length),
      g.get (missRegs[j]'hj) = s0.cpu.gpr.get (missRegs[j]'hj) := fun j hj =>
    match j, hj with
    | 0, _ => by
      have h := hpop 7 (by decide)
      have e : spOff - 64 + 8 * 7 = spOff - 8 * (0 + 1) := by omega
      rw [e] at h
      exact h.trans (hR.saved 0 (by decide))
    | 1, _ => by
      have h := hpop 6 (by decide)
      have e : spOff - 64 + 8 * 6 = spOff - 8 * (1 + 1) := by omega
      rw [e] at h
      exact h.trans (hR.saved 1 (by decide))
    | 2, _ => by
      have h := hpop 5 (by decide)
      have e : spOff - 64 + 8 * 5 = spOff - 8 * (2 + 1) := by omega
      rw [e] at h
      exact h.trans (hR.saved 2 (by decide))
    | 3, _ => by
      have h := hpop 4 (by decide)
      have e : spOff - 64 + 8 * 4 = spOff - 8 * (3 + 1) := by omega
      rw [e] at h
      exact h.trans (hR.saved 3 (by decide))
    | 4, _ => by
      have h := hpop 3 (by decide)
      have e : spOff - 64 + 8 * 3 = spOff - 8 * (4 + 1) := by omega
      rw [e] at h
      exact h.trans (hR.saved 4 (by decide))
    | 5, _ => by
      have h := hpop 2 (by decide)
      have e : spOff - 64 + 8 * 2 = spOff - 8 * (5 + 1) := by omega
      rw [e] at h
      exact h.trans (hR.saved 5 (by decide))
    | 6, _ => by
      have h := hpop 1 (by decide)
      have e : spOff - 64 + 8 * 1 = spOff - 8 * (6 + 1) := by omega
      rw [e] at h
      exact h.trans (hR.saved 6 (by decide))
    | 7, _ => by
      have h := hpop 0 (by decide)
      have e : spOff - 64 + 8 * 0 = spOff - 8 * (7 + 1) := by omega
      rw [e] at h
      exact h.trans (hR.saved 7 (by decide))
    | n + 8, h => absurd h (by simp [missRegs])
  have hall : ∀ r, r ≠ rax → g.get r = s0.cpu.gpr.get r := by
    intro r hr
    rcases reg_cases r with h | h | h | h
    · exact absurd h hr
    · subst h
      rw [hgsp, hlen8, hsp0]; congr 1; omega
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem h
      exact hsaved j hj
    · rw [hgo r (by rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
        (by rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)]
      exact hR.callee r h
  have hrax : g.get rax = e := by
    rw [hgo rax (by decide) (by decide)]; exact hR.result
  obtain ⟨hBt, -⟩ := hL.test.to_bytesAt (hstep.loaded hR.ctx.loaded)
    (emitTest64rr_bytes (missPopped owner callback slow b) rax rax)
  refine (rstep_test64rr prof t8 rax rax hstep.tf (by rw [hrip8]; exact hBt)).mono
    fun t9 ⟨h9, af, hfl9⟩ => ?_
  refine ⟨g, ((hstep.trans h9).rip_eq (by rw [hrip8, addr_add_add])).gpr_eq hstep.gpr, hrax, hall, ?_⟩
  rw [rflags_cond_rf_false, hfl9]
  change (Rflags.arith _ _ _ _ _).cond 4 = _
  rw [rflags_cond_e_test, BitVec.and_self, hstep.gpr, hrax]

/-- **Return with a published entry.** `e ≠ 0`: the pops restore every saved register and
    `jmp rax` enters `e`. Relative to the miss label's state `s0`, every register but `rax`
    is restored, including `rsp`; `rax = e`. -/
theorem resolver_return_enter (prof : Profile) (s0 t : State) (code sp : HostSpan)
    (buf : ByteArray) (b : CodeBuf) (owner callback : UInt64) (slow : Bool) (failed : UInt32)
    (off jccLen failedOff spOff : Nat) (e : BitVec 64)
    (hsp : 64 ≤ spOff) (hhi : spOff ≤ sp.len)
    (hsp0 : s0.cpu.gpr.get rsp = Addr.add sp.base spOff)
    (hL : ResolverMissLoaded buf code.base prof.feat b owner callback slow failed off jccLen
      failedOff)
    (hR : LazyResolveReturn prof.feat s0 t code sp buf spOff (off + 41) e)
    (he : e ≠ 0#64) (hcan : Addr.canonical prof.feat.la57 e = true) :
    ExecSteps prof 11 t (fun t' => ∃ g : Gprs,
      RegStep t t' e g ∧ g.get rax = e ∧ ∀ r, r ≠ rax → g.get r = s0.cpu.gpr.get r) := by
  refine ExecSteps.trans (n1 := 9) (n2 := 2)
    (resolverReturn_restore prof s0 t code sp buf b owner callback slow failed off jccLen
      failedOff spOff e hsp hhi hsp0 hL hR) fun t9 ⟨g, h9, hrax, hall, hcond⟩ => ?_
  have hne : ({ t9.cpu.rflags with rf := false } : Rflags).cond X64Cond.e.code = false := by
    rw [hcond]; exact beq_eq_false_iff_ne.mpr he
  have hload9 := h9.loaded hR.ctx.loaded
  refine ExecSteps.trans (n1 := 1) (n2 := 1)
    (rstep_jccResolved prof t9 buf code.base _ jccLen failedOff .e hload9 h9.tf h9.rip hL.jcc)
    fun t10 h10 => ?_
  have h10' : RegStep t9 t10 (Addr.add code.base (off + 56 + jccLen)) t9.cpu.gpr := by
    simpa only [hne, Bool.false_eq_true, ↓reduceIte] using h10
  have h1_10 := h9.trans h10'
  obtain ⟨hBj, -⟩ := hL.jmp.to_bytesAt (h1_10.loaded hR.ctx.loaded)
    (by rw [resolverMissEmit_eq]; exact emitJmpReg_bytes _ rax)
  have hrax10 : t10.cpu.gpr.get rax = e := by rw [h1_10.gpr, h9.gpr, hrax]
  refine (rstep_jmpReg prof t10 rax h1_10.tf (by rw [hrax10]; exact hcan)
    (by rw [h1_10.rip]; exact hBj)).mono fun t11 h11 => ?_
  exact ⟨g, ((h1_10.trans h11).rip_eq hrax10).gpr_eq (by rw [h1_10.gpr, h9.gpr]), hrax, hall⟩

/-- **Return without an entry.** `e = 0`: the pops restore the saved registers and control
    leaves through `failed`: `ecx` carries the pc, `eax = 0xffffffff`, and the common
    epilogue is entered. Every other register is as at the miss label. -/
theorem resolver_return_failed (prof : Profile) (s0 t : State) (code sp : HostSpan)
    (buf : ByteArray) (b bf : CodeBuf) (owner callback : UInt64) (slow : Bool) (failed : UInt32)
    (off jccLen failedOff spOff : Nat) (epilogue : Addr)
    (hsp : 64 ≤ spOff) (hhi : spOff ≤ sp.len)
    (hsp0 : s0.cpu.gpr.get rsp = Addr.add sp.base spOff)
    (hL : ResolverMissLoaded buf code.base prof.feat b owner callback slow failed off jccLen
      failedOff)
    (hF : ResolverFailedLoaded buf code.base prof.feat bf failedOff epilogue)
    (hR : LazyResolveReturn prof.feat s0 t code sp buf spOff (off + 41) 0#64) :
    ExecSteps prof 13 t (fun t' => ∃ g : Gprs,
      RegStep t t' epilogue g ∧
      g.get rax = (0xffffffff : UInt32).toBitVec.setWidth 64 ∧
      g.get rcx = ((s0.cpu.gpr.get rdx).setWidth 32).setWidth 64 ∧
      ∀ r, r ≠ rax → r ≠ rcx → g.get r = s0.cpu.gpr.get r) := by
  refine ExecSteps.trans (n1 := 9) (n2 := 4)
    (resolverReturn_restore prof s0 t code sp buf b owner callback slow failed off jccLen
      failedOff spOff 0#64 hsp hhi hsp0 hL hR) fun t9 ⟨g, h9, hrax, hall, hcond⟩ => ?_
  have heq : ({ t9.cpu.rflags with rf := false } : Rflags).cond X64Cond.e.code = true := by
    rw [hcond]; rfl
  have hload9 := h9.loaded hR.ctx.loaded
  refine ExecSteps.trans (n1 := 1) (n2 := 3)
    (rstep_jccResolved prof t9 buf code.base _ jccLen failedOff .e hload9 h9.tf h9.rip hL.jcc)
    fun t10 h10 => ?_
  have h10' : RegStep t9 t10 (Addr.add code.base failedOff) t9.cpu.gpr := by
    simpa only [heq, ↓reduceIte] using h10
  have h1_10 := h9.trans h10'
  have hload10 := h1_10.loaded hR.ctx.loaded
  obtain ⟨hBm, -⟩ := hF.mov.to_bytesAt hload10 (emitMov32rr_bytes bf rcx rdx)
  refine ExecSteps.trans (n1 := 1) (n2 := 2)
    (rstep_mov32rr prof t10 rcx rdx h1_10.tf (by rw [h1_10.rip]; exact hBm)) fun t11 h11 => ?_
  have h1_11 := h1_10.trans h11
  have hrip11 := rip_next (n := 2) h11.rip h1_10.rip rfl
  refine (movJmp_sound prof t11 buf code.base _ rax 0xffffffff (failedOff + 2) epilogue
    (h1_11.loaded hR.ctx.loaded) hF.tail h1_11.tf hrip11).mono fun t13 h13 => ?_
  have hg10 : t10.cpu.gpr = g := by rw [h1_10.gpr, h9.gpr]
  refine ⟨_, h1_11.trans h13, ?_, ?_, ?_⟩
  · rw [gprs_get_set_self]
  · rw [gprs_get_set_ne _ (by decide), h11.gpr, gprs_get_set_self, hg10, hall rdx (by decide)]
  · intro r hr1 hr2
    rw [gprs_get_set_ne _ hr1.symm, h11.gpr, gprs_get_set_ne _ hr2.symm, hg10, hall r hr1]

#trjitt_verify_axioms pushes_sound
#trjitt_verify_axioms pops_sound
#trjitt_verify_axioms resolver_miss_call
#trjitt_verify_axioms resolver_return_enter
#trjitt_verify_axioms resolver_return_failed

end Trjitt.Backend.X64Lazy
