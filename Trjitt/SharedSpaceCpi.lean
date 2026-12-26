-- SPDX-License-Identifier: Apache-2.0
import Trjitt.CpiNative

/-!
# Nested CPI in one address space

The two `compose` theorems start with the caller at the trampoline. The child
enters with exactly that memory, executes native steps and shows its result.
We keep the caller's registers aside, take the child's *final* memory, undo
the loans of account bytes, and apply the transaction host to publish
`Runtime.settle`. The same return is a callback step of `CpiNative.machine`.

The additional premise on the native trace is important. An ordinary
`CpiNative.answers` constrains the active image but permits an unrelated byte
to change. `bounded` records store addresses (or existing instruction frame
proofs) for the selected steps, including host actions. Erasing that evidence
gives ordinary `StepN`. `isolate` applies to every such prefix. `compose`
takes ordinary `StepN` and the accumulated store evidence, so a block frame
can also be used directly. The existential whole-image simulations alone
do not provide this evidence.

Depth indexes live stack slots, increasing on entry. The separate recursion
budget in `CpiNative` decreases. A slot may include more than the ABI stack,
e.g. the 64-byte control block at the top of a 64 KiB x86 owned stack.
-/

namespace Trjitt.SharedSpaceCpi

open Trjitt.Sbpf Trjitt.Ir Trjitt.Backend Trjitt.Cpi Trjitt.CpiNative
open Trjitt.Emit.MemAndCallSim Trjitt.Tactics.FrameSpec
open Trjitt.Backend.X64HostOracle (HostLayout HostSide Owner span)
open ZellicX86 (Addr Byte)

set_option autoImplicit false

abbrev Bytes := Addr → Byte

def InSpan (p : HostSpan) (x : Addr) : Prop :=
  p.base.toNat ≤ x.toNat ∧ x.toNat < p.base.toNat + p.len

def Inside (p q : HostSpan) : Prop :=
  q.base.toNat ≤ p.base.toNat ∧ p.base.toNat + p.len ≤ q.base.toNat + q.len

def InArea (w : List HostSpan) (x : Addr) : Prop := ∃ p ∈ w, InSpan p x

def Off (w : List HostSpan) (b b' : Bytes) : Prop :=
  ∀ x, ¬ InArea w x → b' x = b x

theorem Off.trans {w : List HostSpan} {a b c : Bytes} (h : Off w a b) (j : Off w b c) :
    Off w a c := fun x hx => (j x hx).trans (h x hx)

/-- Per-thread slots for active depths of `OwnStacks`. -/
structure OwnStacks where
  slot : Nat → HostSpan
  apart : ∀ i j, i < j → j < 32 → (slot i).disjoint (slot j)

/-- A suspension uses the live layout at the callback. In particular the
    guest heap and the account table may have moved since image entry. -/
structure Suspension where
  code : HostSpan
  ctx : HostSpan
  native : HostSpan
  layout : HostLayout
  guest : GuestMem

namespace Suspension

def fixed (s : Suspension) : List HostSpan :=
  [s.code, s.ctx, span s.layout s.guest (.flat .stack), span s.layout s.guest (.flat .heap),
    span s.layout s.guest (.flat .input), span s.layout s.guest (.flat .rodata),
    span s.layout s.guest .table]

def Private (s : Suspension) (p : HostSpan) : Prop := p = s.native ∨ p ∈ s.fixed

/-- Byte equality over the entire suspended frame, including the guest
    stack, heap, input, rodata and region table. -/
def Preserved (s : Suspension) (b b' : Bytes) : Prop :=
  ∀ p, s.Private p → ∀ x, InSpan p x → b' x = b x

theorem flat (s : Suspension) (rid : MemRegionId) : s.Private (span s.layout s.guest (.flat rid)) := by
  cases rid <;> simp [Private, fixed]

theorem table (s : Suspension) : s.Private (span s.layout s.guest .table) := by simp [Private, fixed]

theorem image (s : Suspension) : s.Private s.code := .inr List.mem_cons_self

theorem context (s : Suspension) : s.Private s.ctx := .inr (by simp [fixed])

theorem stack (s : Suspension) : s.Private s.native := .inl rfl

end Suspension

/-- When two account views name the same host byte, both guests see the
    same value, also for partial aliases with different virtual addresses. -/
def Agree (L : HostLayout) (m : GuestMem) (Q : TxPlaces) (v : GuestMem) : Prop :=
  ∀ i, i < m.extRegions.size → ∀ j, j < v.extRegions.size →
    ∀ a, a < (m.extRegions[i]!).data.size → ∀ b, b < (v.extRegions[j]!).data.size →
      (L.acct i).add a = (Q.account j).add b →
        ((m.extRegions[i]!).data.get! a).toBitVec = ((v.extRegions[j]!).data.get! b).toBitVec

/-- Read-only child accounts may share backing without borrowing write
    permission. Any copies that become writable must be in remap space. -/
def writeAreas (Q : TxPlaces) (m : GuestMem) : List HostSpan :=
  ((owners m).filter fun o => match o with
    | .ext i => (m.extRegions[i]!).writable
    | _ => true).map (Q.span m)

/-- `other` comprises the child's non-stack placement, its remap space
    and any storage delegated to descendants. `loan` is a byte journal
    restricted to writable caller accounts. No private byte can be loaned. -/
structure Nested (pool : OwnStacks) (depth : Nat) (s : Suspension) (childStack : HostSpan)
    (other : List HostSpan) (loan : List Addr) : Prop where
  room : depth + 1 < 32
  parent : Inside s.native (pool.slot depth)
  child : Inside childStack (pool.slot (depth + 1))
  next : ∀ p ∈ s.fixed, p.disjoint (pool.slot (depth + 1))
  data : ∀ p, (p = pool.slot depth ∨ p ∈ s.fixed) → ∀ q ∈ other, p.disjoint q
  lend : ∀ x ∈ loan, ∃ i, i < s.guest.extRegions.size ∧ (s.guest.extRegions[i]!).writable = true ∧
    InSpan (span s.layout s.guest (.ext i)) x
  cover : ∀ i, i < s.guest.extRegions.size → ∀ x, InSpan (span s.layout s.guest (.ext i)) x →
    InArea (pool.slot (depth + 1) :: other) x → x ∈ loan ∧ (s.guest.extRegions[i]!).writable = true

section
variable {pool : OwnStacks} {depth : Nat} {s : Suspension} {childStack : HostSpan}
  {other : List HostSpan} {loan : List Addr} {b b' : Bytes}

private theorem exclude {p q : HostSpan} {x : Addr} (d : p.disjoint q) (hx : InSpan p x) :
    ¬ InSpan q x := by
  unfold HostSpan.disjoint at d
  unfold InSpan at *
  omega

theorem Nested.keep (n : Nested pool depth s childStack other loan)
    (h : Off (pool.slot (depth + 1) :: other) b b') :
    s.Preserved b b' ∧ ∀ x, InSpan (pool.slot depth) x → b' x = b x := by
  have a : ∀ p, p = pool.slot depth ∨ p ∈ s.fixed → ∀ x, InSpan p x → b' x = b x := by
    intro p hp x hx
    apply h x
    rintro ⟨q, hq, hqx⟩
    apply exclude (p := p) (q := q) _ hx hqx
    rcases List.mem_cons.mp hq with rfl | hq
    · rcases hp with rfl | hp
      · exact pool.apart _ _ (Nat.lt_succ_self _) n.room
      · exact n.next p hp
    · exact n.data p hp q hq
  refine ⟨fun p hp x hx => ?_, a _ (.inl rfl)⟩
  rcases hp with rfl | hp
  · apply a _ (.inl rfl) x
    have := n.parent
    unfold InSpan at *
    unfold Inside at this
    omega
  · exact a _ (.inr hp) _ hx

/-- `r` is the memory left by undoing only the loan. The private bytes
    were already intact *before* the undo. -/
structure Recovered (s : Suspension) (b r : Bytes) : Prop where
  privateBytes : s.Preserved b r
  owned : ∀ p, s.layout.Owns s.guest p → ∀ x, InSpan p x → r x = b x

theorem Nested.recover (n : Nested pool depth s childStack other loan)
    (h : Off (pool.slot (depth + 1) :: other) b b') {r : Bytes}
    (undo : ∀ x, r x = if x ∈ loan then b x else b' x) : Recovered s b r := by
  have stay : s.Preserved b r := by
    intro p hp x hx
    rw [undo]
    split
    · rfl
    · exact (n.keep h).1 p hp x hx
  refine ⟨stay, ?_⟩
  intro p hp x hx
  cases hp with
  | flat rid => exact stay _ (s.flat rid) x hx
  | table => exact stay _ s.table x hx
  | ext i hi =>
    rw [undo]
    split
    · rfl
    · rename_i no
      exact h x fun hw => no (n.cover i hi x hx hw).1

end

/-- The child cannot modify an unloaned account byte. Every overlapping
    account byte that changes must have been lent by a writable account. -/
structure Isolated (s : Suspension) (slot : HostSpan) (loan : List Addr) (b b' : Bytes) : Prop where
  privateBytes : s.Preserved b b'
  entireSlot : ∀ x, InSpan slot x → b' x = b x
  authorized : ∀ x ∈ loan, ∃ i, i < s.guest.extRegions.size ∧ (s.guest.extRegions[i]!).writable = true ∧
    InSpan (span s.layout s.guest (.ext i)) x
  accounts : ∀ i, i < s.guest.extRegions.size → ∀ x, InSpan (span s.layout s.guest (.ext i)) x →
    b' x ≠ b x → x ∈ loan ∧ (s.guest.extRegions[i]!).writable = true

theorem Nested.isolate {pool : OwnStacks} {depth : Nat} {s : Suspension} {childStack : HostSpan}
    {other : List HostSpan} {loan : List Addr} {b b' : Bytes}
    (n : Nested pool depth s childStack other loan)
    (h : Off (pool.slot (depth + 1) :: other) b b') :
    Isolated s (pool.slot depth) loan b b' := by
  obtain ⟨u, v⟩ := n.keep h
  refine ⟨u, v, n.lend, fun i hi x hx ne => ?_⟩
  exact n.cover i hi x hx (Classical.byContradiction fun no => ne (h x no))

/-- A byte outside the active image, context, native stack, and all guest
    spans. A suspended ancestor may own such a byte. -/
structure Outside (s : Suspension) (x : Addr) : Prop where
  frame : ∀ p, s.Private p → ¬ InSpan p x
  regions : ∀ p, s.layout.Owns s.guest p → ¬ InSpan p x

theorem Outside.recover {s : Suspension} {x : Addr} {b r : Bytes} (h : Outside s x)
    (same : ∀ y, y ≠ x → r y = b y) : Recovered s b r :=
  ⟨fun p hp y hy => same y (fun e => h.frame p hp (e ▸ hy)),
    fun p hp y hy => same y (fun e => h.regions p hp (e ▸ hy))⟩

/-- Record evidence on the actual edges, retaining their number and all
    intermediate states. -/
def bounded {α : Type} (M : HostMachine α) (act : α → α → Prop) : HostMachine α where
  step a b := M.step a b ∧ act a b

theorem erase {α : Type} {M : HostMachine α} {act : α → α → Prop} {k : Nat} {a b : α}
    (h : StepN (bounded M act) k a b) : StepN M k a b := by
  induction h with
  | zero => exact .zero _
  | succ h _ ih => exact .succ h.1 ih

/-- A range of a single store lies in the placement without wrap. -/
def Fits (w : List HostSpan) (a : Addr) (len : Nat) : Prop :=
  a.toNat + len ≤ 2 ^ 64 ∧ ∀ x, InSpan ⟨a, len⟩ x → InArea w x

/-- The upper and lower limits of a concrete machine store suffice for
    its certificate. This includes the child stack inside the next slot. -/
theorem Fits.in_span {w : List HostSpan} {a : Addr} {len : Nat} {p : HostSpan}
    (hp : p ∈ w) (hc : p.canonicalLa48) (fits : Inside ⟨a, len⟩ p) : Fits w a len := by
  rcases fits with ⟨lo, hi⟩
  change p.base.toNat ≤ a.toNat at lo
  change a.toNat + len ≤ _ at hi
  unfold HostSpan.canonicalLa48 la48UserLimit at hc
  refine ⟨by omega, fun x hx => ⟨p, hp, ?_⟩⟩
  change a.toNat ≤ x.toNat ∧ x.toNat < a.toNat + len at hx
  unfold InSpan
  omega

theorem Nested.stack_store {pool : OwnStacks} {depth : Nat} {s : Suspension} {childStack : HostSpan}
    {other : List HostSpan} {loan : List Addr} {a : Addr} {len : Nat}
    (n : Nested pool depth s childStack other loan)
    (hc : (pool.slot (depth + 1)).canonicalLa48) (fits : Inside ⟨a, len⟩ childStack) :
    Fits (pool.slot (depth + 1) :: other) a len :=
  Fits.in_span List.mem_cons_self hc ⟨Nat.le_trans n.child.1 fits.1, Nat.le_trans fits.2 n.child.2⟩

def ZonesFit (w : List HostSpan) (zones : ZoneMap) (mask : UInt8) : Prop :=
  ∀ x, ¬ InArea w x → ((mask &&& zones x) == 0) = true

namespace X86

open ZellicX86 Trjitt.Tactics.ZellicX86Sim
open Trjitt.Backend.X64HostOracle Trjitt.Backend.X64ServingHost
open Trjitt.Backend.X64Adequacy Trjitt.Backend.X64AdequacyBundle
open Trjitt.Backend.X64OpSimCall (oracleEnv)

/-- Store evidence for a processor step or for the stores of a host action.
    A frame from the instruction library can discharge a whole sequence. -/
inductive Stores (w : List HostSpan) : ZellicX86.Memory → ZellicX86.Memory → Prop
  | refl (m) : Stores w m m
  | store (m a bs) (fits : Fits w a bs.length) : Stores w m (writeBytes m a bs)
  | frame {f z regs mask s t} (fr : X64Frame f z regs mask s t) (ok : ZonesFit w z mask) :
      Stores w s.proc.mm.mem t.proc.mm.mem
  | trans {a b c} : Stores w a b → Stores w b c → Stores w a c

theorem Stores.sound {w : List HostSpan} {m m' : ZellicX86.Memory}
    (h : Stores w m m') (ha : X86PrivNoAlias m) :
    SameMap m m' ∧ Off w m.readByte m'.readByte := by
  induction h with
  | refl => exact ⟨.refl ha, fun _ _ => rfl⟩
  | store m a bs f =>
    refine ⟨(SameMap.refl ha).write _ _, fun x hx => write_other ha f.1 ?_⟩
    exact fun hit => hx (f.2 x hit)
  | frame fr ok =>
    exact ⟨⟨fr.stored.check ha, fr.stored.map, fr.stored.noAlias ha⟩, fun x hx => fr.mem x (ok x hx)⟩
  | trans _ _ i j =>
    obtain ⟨u, v⟩ := i ha
    obtain ⟨r, s⟩ := j u.noalias
    exact ⟨u.trans r, v.trans s⟩

def trace (w : List HostSpan) (M : HostMachine HostedState) : HostMachine HostedState :=
  bounded M fun a b => Stores w a.1.1.proc.mm.mem b.1.1.proc.mm.mem

theorem trace_stores {w : List HostSpan} {M : HostMachine HostedState} {k : Nat} {a b : HostedState}
    (run : StepN (trace w M) k a b) : Stores w a.1.1.proc.mm.mem b.1.1.proc.mm.mem := by
  induction run with
  | zero => exact .refl _
  | succ h _ ih => exact .trans h.2 ih

/-- A journal needs no page-map snapshot. A store to an unmapped byte is
    inert and both reads there are zero. -/
def undo (initial final : ZellicX86.Memory) : List Addr → ZellicX86.Memory
  | [] => final
  | x :: xs => (undo initial final xs).writeByte x (initial.readByte x)

theorem undo_stored (a b : ZellicX86.Memory) (xs : List Addr) : X86Stored b (undo a b xs) := by
  induction xs with
  | nil => exact .refl _
  | cons x xs ih => exact .write _ _ ih

theorem read_undo {a b : ZellicX86.Memory} (map : SameMap a b) (xs : List Addr) (x : Addr) :
    (undo a b xs).readByte x = if x ∈ xs then a.readByte x else b.readByte x := by
  induction xs with
  | nil => simp [undo]
  | cons y ys ih =>
    have st := undo_stored a b ys
    by_cases e : x = y
    · subst y
      rw [undo, ite_eq_left List.mem_cons_self]
      cases h : a.map (pageOf x) with
      | none =>
        have h' : (undo a b ys).map (pageOf x) = none := by rw [st.map, map.map, h]
        simp [Memory.writeByte, Memory.readByte, h', h]
      | some v =>
        exact x86_readByte_writeByte_self _ _ _ (st.noAlias map.noalias) (by rw [st.map, map.map, h]; rfl)
    · rw [undo, x86_readByte_writeByte_ne _ _ _ _ (st.noAlias map.noalias) e, ih]
      simp [e]

def suspended (a : X64Abi) (L : HostLayout) (m : GuestMem) : Suspension :=
  ⟨a.codeSpan, a.ctxSpan, a.stackSpan, L, m⟩

/-- The stack is covered by its slot. Include the complete table, guest
    regions, COW reserves, and any additional remaps or child allocations. -/
def areas (p : X64EntryLive.TxPlacement) (m : GuestMem) (extra : List HostSpan) : List HostSpan :=
  p.codeSpan :: p.ctxSpan :: (writeAreas p.places m ++ p.spares m ++ extra)

section
variable {a : X64Abi} {L : HostLayout} {vm : VmState} {hash : UInt32} {s : State}
  {mem : ZellicX86.Memory} {feat : Features} {ver : Version}

/-- Re-establish the full callback entry on the memory in which the child
    ran. The caller's register file comes from the suspension. -/
theorem restore (he : SyscallEntry ver feat (oracleEnv a) L vm hash s)
    (hm : SameMap s.proc.mm.mem mem)
    (hr : Recovered (suspended a L vm.mem) s.proc.mm.mem.readByte mem.readByte) :
    SyscallEntry ver feat (oracleEnv a) L vm hash (s.withMem mem) ∧ Quiet (oracleEnv a) s mem := by
  let f := suspended a L vm.mem
  have ctx : ∀ x : Addr, a.ctx.toNat ≤ x.toNat → x.toNat < a.ctx.toNat + 0x918 →
      mem.readByte x = s.proc.mm.mem.readByte x :=
    fun x lo hi => hr.privateBytes _ f.context x ⟨lo, hi⟩
  have atCtx : ∀ i, i < 0x918 → mem.readByte (a.ctx.add i) = s.proc.mm.mem.readByte (a.ctx.add i) := by
    intro i hi
    have e : (a.ctx.add i).toNat = a.ctx.toNat + i := ctx_add_toNat he.env_ok (by omega)
    exact ctx _ (by omega) (by omega)
  have w32 : ∀ i, i + 4 ≤ 0x918 → (oracleEnv a).field32 mem i = (oracleEnv a).field32 s.proc.mm.mem i := by
    intro i hi
    apply rd32_congr
    intro j hj
    rw [addr_add_add]
    exact atCtx _ (by omega)
  have w64 : ∀ i, i + 8 ≤ 0x918 → (oracleEnv a).field64 mem i = (oracleEnv a).field64 s.proc.mm.mem i := by
    intro i hi
    apply rd64_congr
    intro j hj
    rw [addr_add_add]
    exact atCtx _ (by omega)
  refine ⟨⟨⟨he.abi.rdi, he.abi.align, he.abi.ret_slot, he.abi.df⟩, SameMap.envOk he.env_ok rfl hm,
    (w32 0x104 (by decide)).trans he.kind, (w32 0x64 (by decide)).trans he.id,
    (w32 0x60 (by decide)).trans he.exit0, he.regs,
    ⟨fun i hi => (w64 (8 * i) (by omega)).trans (he.holds.1 i hi), (w64 0x58 (by decide)).trans he.holds.2⟩,
    he.mapped.frame he.env_ok rfl hm.check ?_, he.room.frame rfl hm.check (fun _ => rfl) rfl⟩,
    ⟨hm, fun x lo hi _ => ctx x lo hi, fun x lo hi => hr.privateBytes _ f.stack x ⟨lo, hi⟩,
      fun x lo hi => hr.privateBytes _ f.image x ⟨lo, hi⟩⟩⟩
  intro x hx
  rcases hx with ⟨p, hp, lo, hi⟩ | hx
  · exact hr.owned p hp x ⟨lo, hi⟩
  · simp only [oracleEnv] at hx
    exact ctx x (by omega) (by omega)

end

section
variable {γ : Type} {arch : X64Arch} {X : γ → CpiNative.Program} {K : Runtime γ} {c c' : γ}
  {a : X64Abi} {L : HostLayout} {vm v : VmState} {hash : UInt32} {s : State}

private theorem publish (wf : K.Wf) (ask : K.ask c hash vm = .run c' v)
    (he : SyscallEntry (X c).text.ver arch.profile.feat (oracleEnv a) L vm hash s) (e : Ended) :
    ∃ t g, X64.Gives arch X c a L vm hash (K.settle c hash vm c' e) s t g := by
  have keep := settle_kept wf ask e
  cases h : K.settle c hash vm c' e with
  | cont u =>
    rw [h] at keep
    obtain ⟨t, L', abi, exit, holds, kind, flat, mapped, room⟩ :=
      answer_exists (vm' := u) he keep.1.mem 0
    refine ⟨t, .of u, abi, ⟨exit, holds, .inl kind, L', mapped, fun _ => room,
      congrFun flat _, fun bad => ?_⟩, ?_⟩
    · exact absurd (kind.symm.trans bad) (by decide)
    · intro u' hu
      cases hu
      rfl
  | halt code u =>
    rw [h] at keep
    obtain ⟨rfl, cu, rfl⟩ := keep
    obtain ⟨t, L', abi, exit, holds, _, _, mapped, _⟩ :=
      answer_exists (vm' := { vm with cu := cu }) he (.refl _) 1
    exact ⟨t, .of vm, abi, ⟨by rw [exit]; decide, fun bad => absurd rfl bad, holds, L', mapped⟩,
      fun _ impossible => by cases impossible⟩

/-- Starting the host return on the recovered memory gives the very same
    SysV return and syscall result relative to the original callback. -/
private theorem give_original {mem : ZellicX86.Memory} {t : State} {g : HostSide} {o : StepOutcome}
    (he : SyscallEntry (X c).text.ver arch.profile.feat (oracleEnv a) L vm hash s)
    (hr : SyscallEntry (X c).text.ver arch.profile.feat (oracleEnv a) L vm hash (s.withMem mem))
    (q : Quiet (oracleEnv a) s mem)
    (give : X64.Gives arch X c a L vm hash o (s.withMem mem) t g) :
    X64.Gives arch X c a L vm hash o s t g := by
  refine ⟨sysv_of_quiet he.env_ok he.abi q give.1, ?_, give.2.2⟩
  have r := give.2.1
  cases o with
  | halt => exact r
  | cont u =>
    obtain ⟨exit, holds, kind, L', mapped, room, stack, hint⟩ := r
    exact ⟨exit, holds, kind, L', mapped, fun _ => room hr.room, stack, hint⟩

variable {pool : OwnStacks} {depth fuel k : Nat} {extra : List HostSpan} {loan : List Addr}
  {p : X64EntryLive.TxPlacement} {m₀ m₁ : HostedState} {R : X64.Hosts arch X K}

private theorem frame
    (n : Nested pool depth (suspended a L vm.mem) p.stackSpan (areas p v.mem extra) loan)
    (same : m₀.1.1.proc.mm.mem = s.proc.mm.mem) (ha : X86PrivNoAlias s.proc.mm.mem)
    (h : Stores (pool.slot (depth + 1) :: areas p v.mem extra) m₀.1.1.proc.mm.mem m₁.1.1.proc.mm.mem) :
    SameMap s.proc.mm.mem m₁.1.1.proc.mm.mem ∧
    Isolated (suspended a L vm.mem) (pool.slot depth) loan s.proc.mm.mem.readByte m₁.1.1.proc.mm.mem.readByte ∧
    Recovered (suspended a L vm.mem) s.proc.mm.mem.readByte (undo s.proc.mm.mem m₁.1.1.proc.mm.mem loan).readByte := by
  rw [same] at h
  have ⟨map, off⟩ := h.sound ha
  exact ⟨map, n.isolate off, n.recover off (read_undo map loan)⟩

/-- For any prefix of the run, including failure paths, all suspended
    bytes and access permissions still hold in the same page map. -/
theorem isolate
    (n : Nested pool depth (suspended a L vm.mem) p.stackSpan (areas p v.mem extra) loan)
    (same : m₀.1.1.proc.mm.mem = s.proc.mm.mem)
    (ha : X86PrivNoAlias s.proc.mm.mem)
    (run : StepN (trace (pool.slot (depth + 1) :: areas p v.mem extra)
      (X64.machine arch X K R fuel c' p.toX64Abi)) k m₀ m₁) :
    StepN (X64.machine arch X K R fuel c' p.toX64Abi) k m₀ m₁ ∧
    SameMap s.proc.mm.mem m₁.1.1.proc.mm.mem ∧
    Isolated (suspended a L vm.mem) (pool.slot depth) loan s.proc.mm.mem.readByte m₁.1.1.proc.mm.mem.readByte ∧
    Recovered (suspended a L vm.mem) s.proc.mm.mem.readByte (undo s.proc.mm.mem m₁.1.1.proc.mm.mem loan).readByte := by
  exact ⟨erase run, frame n same ha (trace_stores run)⟩

/-- A child at the specified transaction placement, on the shared map.
    Use the actual guest mapping, even if another table could serve the guest. -/
structure PlacedChild (arch : X64Arch) (p : X64EntryLive.TxPlacement) (prog : CpiNative.Program)
    (v : VmState) (m : HostedState) : Prop extends X64.Called arch p.toX64Abi prog v m where
  mapped : GuestMapped prog.text.ver arch.profile.feat (oracleEnv p.toX64Abi)
    (p.places.layout v.mem) v.mem m.1.1

theorem account_agreement
    (he : SyscallEntry (X c).text.ver arch.profile.feat (oracleEnv a) L vm hash s)
    (same : m₀.1.1.proc.mm.mem = s.proc.mm.mem) (child : PlacedChild arch p (X c') v m₀) :
    Agree L vm.mem p.places v.mem := by
  intro i hi j hj x hx y hy alias
  have view := child.mapped.ext_sync j hj y hy
  rw [same] at view
  rw [← he.mapped.ext_sync i hi x hx, alias]
  exact view

/-- One nested call and return. Both `Gives` judgments refer to the same
    state `t`, first from the journaled post-run memory, then as seen by
    the suspended caller. The caller's return state is constructed from the displayed child result. -/
theorem compose (wf : K.Wf) (pos : Nat)
    (he : SyscallEntry (X c).text.ver arch.profile.feat (oracleEnv a) L vm hash s)
    (cb : AtCallback (oracleEnv a) s) (call : K.calls hash = true) (ask : K.ask c hash vm = .run c' v)
    (n : Nested pool depth (suspended a L vm.mem) p.stackSpan (areas p v.mem extra) loan)
    (same : m₀.1.1.proc.mm.mem = s.proc.mm.mem) (child : PlacedChild arch p (X c') v m₀)
    (steps : StepN (X64.machine arch X K R fuel c' p.toX64Abi) k m₀ m₁)
    (writes : Stores (pool.slot (depth + 1) :: areas p v.mem extra) m₀.1.1.proc.mm.mem m₁.1.1.proc.mm.mem)
    (ret : atCleanReturn p.toX64Abi m₁.1.1) {e : Ended} (shown : X64.Shown p.toX64Abi m₁ e) :
    Agree L vm.mem p.places v.mem ∧
    Isolated (suspended a L vm.mem) (pool.slot depth) loan s.proc.mm.mem.readByte m₁.1.1.proc.mm.mem.readByte ∧
    ∃ t g, X64.Gives arch X c a L vm hash (K.settle c hash vm c' e)
        (s.withMem (undo s.proc.mm.mem m₁.1.1.proc.mm.mem loan)) t g ∧
      X64.Gives arch X c a L vm hash (K.settle c hash vm c' e) s t g ∧
      StepN (X64.machine arch X K R (fuel + 1) c a) 1 ((s, pos), .of vm) ((t, pos), g) := by
  obtain ⟨map, kept, hr⟩ := frame n same he.env_ok.noalias writes
  have st := undo_stored s.proc.mm.mem m₁.1.1.proc.mm.mem loan
  have map' := map.trans ⟨st.check map.noalias, st.map, st.noAlias map.noalias⟩
  obtain ⟨entry, quiet⟩ := restore he map' hr
  obtain ⟨t, g, gave⟩ := publish (X := X) (arch := arch) wf ask entry e
  have orig := give_original he entry quiet gave
  have invokes : X64.Invokes K a s := (X64.invokes_iff he).mpr call
  refine ⟨account_agreement he same child, kept, t, g, gave, orig, .succ (ms₁ := ((t, pos), g)) (.inr ⟨cb, ?_, rfl⟩) (.zero _)⟩
  unfold X64.answers
  refine ⟨fun no => absurd invokes no, fun _ => ⟨L, vm, hash, he, rfl, ?_⟩⟩
  rw [ask]
  exact ⟨fun no => absurd child.units no, fun _ =>
    ⟨p.toX64Abi, m₀, m₁, k, e, child.toCalled, steps, ret, shown, orig⟩⟩

/-- Why the unrestricted machine needs a footprint. On a depth-budget-zero
    CPI callback it permits *any* value in a mapped byte outside the active
    invocation, even with a fixed page map. -/
theorem callback_outside (pos : Nat)
    (he : SyscallEntry (X c).text.ver arch.profile.feat (oracleEnv a) L vm hash s)
    (cb : AtCallback (oracleEnv a) s) (call : K.calls hash = true)
    {x : Addr} (out : Outside (suspended a L vm.mem) x)
    (mapped : (s.proc.mm.mem.map (pageOf x)).isSome = true) (value : Byte) :
    ∃ t : State, StepN (X64.machine arch X K R 0 c a) 1 ((s, pos), .of vm) ((t, pos), .of vm) ∧
      t.proc.mm.mem.readByte x = value := by
  let m := s.proc.mm.mem.writeByte x value
  have ha := he.env_ok.noalias
  have st : X86Stored s.proc.mm.mem m := .write _ _ (.refl _)
  have sm : SameMap s.proc.mm.mem m := ⟨st.check ha, st.map, st.noAlias ha⟩
  have hr : Recovered (suspended a L vm.mem) s.proc.mm.mem.readByte m.readByte :=
    out.recover (fun y ne => x86_readByte_writeByte_ne _ _ _ _ ha ne)
  obtain ⟨entry, quiet⟩ := restore he sm hr
  let t := answerState (oracleEnv a) vm 1 (s.withMem m)
  have give : X64.Gives arch X c a L vm hash (.halt .syscallAbort vm) s t (.of vm) :=
    ⟨sysv_of_quiet he.env_ok he.abi quiet (answerState_sysv entry.env_ok entry.abi),
      ⟨fun eq => absurd ((answerState_exitCode entry.env_ok).symm.trans eq) (by decide),
        fun bad => absurd rfl bad, answerState_holds entry.env_ok, L, answerState_mapped entry.env_ok entry.mapped⟩,
      fun _ impossible => by cases impossible⟩
  refine ⟨t, .succ (ms₁ := ((t, pos), .of vm)) (.inr ⟨cb, ?_, rfl⟩) (.zero _), ?_⟩
  · unfold X64.answers
    exact ⟨fun no => absurd ((X64.invokes_iff he).mpr call) no, fun _ => ⟨L, vm, hash, he, rfl, give⟩⟩
  · have o := out.frame _ (suspended a L vm.mem).context
    change ¬ (a.ctx.toNat ≤ x.toNat ∧ x.toNat < a.ctx.toNat + 0x918) at o
    exact (answerState_readByte entry.env_ok x (by simp only [oracleEnv]; omega)).trans
      (x86_readByte_writeByte_self _ _ _ ha mapped)

end

#trjitt_verify_axioms isolate
#trjitt_verify_axioms compose
#trjitt_verify_axioms callback_outside

end X86

namespace AArch64

open Trjitt.Tactics.LnsymSim
open Trjitt.Backend.Arm64HostOracle Trjitt.Backend.Arm64SlowMem
open Trjitt.Backend.Arm64AdequacyBundle

inductive Stores (w : List HostSpan) : Memory → Memory → Prop
  | refl (m) : Stores w m m
  | store (m a n) (v : BitVec (n * 8)) (fits : Fits w a n) : Stores w m (m.write_bytes n a v)
  | frame {z regs mask s t} (fr : Arm64Frame z regs mask s t) (ok : ZonesFit w z mask) :
      Stores w s.mem t.mem
  | trans {a b c} : Stores w a b → Stores w b c → Stores w a c

theorem Stores.sound {w : List HostSpan} {m m' : Memory} (h : Stores w m m') : Off w m m' := by
  induction h with
  | refl => exact fun _ _ => rfl
  | store m a n v f =>
    intro x hx
    by_cases lo : x.toNat < a.toNat
    · exact Memory.write_bytes_eq_of_le lo f.1
    · have hi : a.toNat + n ≤ x.toNat := Nat.le_of_not_lt fun h => hx (f.2 x ⟨Nat.le_of_not_lt lo, h⟩)
      exact Memory.write_bytes_eq_of_ge hi f.1
  | frame fr ok => exact fun x hx => fr.mem x (ok x hx)
  | trans _ _ i j => exact i.trans j

def trace (w : List HostSpan) (M : HostMachine ArmHostedState) : HostMachine ArmHostedState :=
  bounded M fun a b => Stores w a.1.mem b.1.mem ∧ b.1.program = a.1.program

theorem trace_stores {w : List HostSpan} {M : HostMachine ArmHostedState} {k : Nat} {a b : ArmHostedState}
    (run : StepN (trace w M) k a b) : Stores w a.1.mem b.1.mem ∧ b.1.program = a.1.program := by
  induction run with
  | zero => exact ⟨.refl _, rfl⟩
  | succ h _ ih => exact ⟨.trans h.2.1 ih.1, ih.2.trans h.2.2⟩

def undo (initial final : Memory) (loan : List Addr) : Memory :=
  fun x => if x ∈ loan then initial x else final x

def suspended (env : HostEnv) (L : HostLayout) (m : GuestMem) : Suspension :=
  ⟨env.code, env.ctxSpan, env.stack, L, m⟩

def areas (p : Arm64ProgramSim.TxPlacement) (img : ByteArray) (m : GuestMem)
    (extra : List HostSpan) : List HostSpan :=
  (p.env img).code :: (p.env img).ctxSpan :: (writeAreas p.places m ++ extra)

section
variable {env : HostEnv} {L : HostLayout} {vm : VmState} {hash : UInt32} {s : ArmState}
  {mem : Memory} {ver : Version}

theorem restore (hw : EnvWf env) (he : SyscallEntry ver env L vm hash s)
    (hr : Recovered (suspended env L vm.mem) s.mem mem) :
    SyscallEntry ver env L vm hash {s with mem := mem} := by
  let f := suspended env L vm.mem
  let q := {s with mem := mem}
  have regs : ∀ i, r i q = r i s := fun i => r_with_mem i mem s
  have atCtx : ∀ i, i < 0x918 → q.mem (env.ctx + BitVec.ofNat 64 i) = s.mem (env.ctx + BitVec.ofNat 64 i) := by
    intro i hi
    apply hr.privateBytes _ f.context
    change env.ctx.toNat ≤ _ ∧ _ < env.ctx.toNat + 0x918
    rw [hw.ctx_add (by omega)]
    omega
  have w32 : ∀ i, i + 4 ≤ 0x918 → env.field32 q i = env.field32 s i := by
    intro i hi
    apply read_congr (by decide)
    intro j hj
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact atCtx _ (by omega)
  have w64 : ∀ i, i + 8 ≤ 0x918 → env.field64 q i = env.field64 s i := by
    intro i hi
    apply read_congr (by decide)
    intro j hj
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact atCtx _ (by omega)
  have abi : CallAbi env q := ⟨(regs _).trans he.abi.x0, by rw [regs]; exact he.abi.align,
    by rw [regs]; exact he.abi.sp_in, (regs _).trans he.abi.err⟩
  exact ⟨abi, (w32 0x104 (by decide)).trans he.kind, (w32 0x64 (by decide)).trans he.id,
    (w32 0x60 (by decide)).trans he.exit0, he.regs,
    ⟨fun i hi => (w64 (8 * i) (by omega)).trans (he.holds.1 i hi), (w64 0x58 (by decide)).trans he.holds.2⟩,
    he.mapped.frame (fun p hp x lo hi => hr.owned p hp x ⟨lo, hi⟩) (fun i _ => atCtx i (by omega))⟩

theorem return_original {t : ArmState} (hw : EnvWf env) (he : SyscallEntry ver env L vm hash s)
    (hr : Recovered (suspended env L vm.mem) s.mem mem)
    (abi : AapcsReturn env {s with mem := mem} t) : AapcsReturn env s t := by
  let f := suspended env L vm.mem
  let q := {s with mem := mem}
  have regs : ∀ i, r i q = r i s := fun i => r_with_mem i mem s
  refine ⟨abi.pc.trans (regs _), abi.sp.trans (regs _), fun i h j => (abi.saved i h j).trans (regs _),
    abi.err, abi.program, fun x lo hi => ?_, fun ready => abi.ready ?_⟩
  · exact (abi.frames x (by rw [r_with_mem]; exact lo) hi).trans
      (hr.privateBytes _ f.stack x ⟨Nat.le_trans he.abi.sp_in.1 lo, hi⟩)
  · apply ready.congr hw
    intro x hx
    rcases hx with h | h
    · apply hr.privateBytes _ f.context
      change env.ctx.toNat ≤ _ ∧ _ < env.ctx.toNat + 0x918
      omega
    · exact hr.privateBytes _ f.image x h

end

section
variable {γ : Type} {X : γ → CpiNative.Program} {K : Runtime γ} {c c' : γ}
  {env : HostEnv} {L : HostLayout} {vm v : VmState} {hash : UInt32} {s : ArmState}

private theorem publish (wf : K.Wf) (ask : K.ask c hash vm = .run c' v) (hw : EnvWf env)
    (he : SyscallEntry (X c).text.ver env L vm hash s) (e : Ended) :
    ∃ t g, Arm64.Gives X c env L vm hash (K.settle c hash vm c' e) s t g := by
  have keep := settle_kept wf ask e
  cases h : K.settle c hash vm c' e with
  | cont u =>
    rw [h] at keep
    obtain ⟨t, L', abi, exit, holds, flat, opened, mapped⟩ :=
      answer_exists (vm' := u) hw he keep.1.mem 0
    refine ⟨t, .of u, abi, ⟨exit, holds, L', mapped, congrFun flat _, fun _ =>
      ⟨flat, opened, fun rid => ?_⟩⟩, ?_⟩
    · have r := keep.1.mem.flat rid
      exact ⟨r.vaddr, r.size, r.writable⟩
    · intro u' hu
      cases hu
      rfl
  | halt code u =>
    rw [h] at keep
    obtain ⟨rfl, cu, rfl⟩ := keep
    obtain ⟨t, L', abi, exit, holds, _, _, mapped⟩ :=
      answer_exists (vm' := { vm with cu := cu }) hw he (.refl _) 1
    exact ⟨t, .of vm, abi, ⟨by rw [exit]; decide, fun bad => absurd rfl bad, holds, L', mapped⟩,
      fun _ impossible => by cases impossible⟩

variable {pool : OwnStacks} {depth fuel k : Nat} {extra : List HostSpan} {loan : List Addr}
  {p : Arm64ProgramSim.TxPlacement} {m₀ m₁ : ArmHostedState} {R : Arm64.Hosts X K}

private theorem frame {img : ByteArray}
    (n : Nested pool depth (suspended env L vm.mem) (p.env img).stack (areas p img v.mem extra) loan)
    (same : m₀.1.mem = s.mem)
    (writes : Stores (pool.slot (depth + 1) :: areas p img v.mem extra) m₀.1.mem m₁.1.mem) :
    Isolated (suspended env L vm.mem) (pool.slot depth) loan s.mem m₁.1.mem ∧
    Recovered (suspended env L vm.mem) s.mem (undo s.mem m₁.1.mem loan) := by
  have h := writes.sound
  rw [same] at h
  exact ⟨n.isolate h, n.recover h (fun _ => rfl)⟩

theorem isolate {img : ByteArray}
    (n : Nested pool depth (suspended env L vm.mem) (p.env img).stack (areas p img v.mem extra) loan)
    (same : m₀.1.mem = s.mem)
    (run : StepN (trace (pool.slot (depth + 1) :: areas p img v.mem extra)
      (Arm64.machine X K R fuel c' (p.env img))) k m₀ m₁) :
    StepN (Arm64.machine X K R fuel c' (p.env img)) k m₀ m₁ ∧
    Isolated (suspended env L vm.mem) (pool.slot depth) loan s.mem m₁.1.mem ∧
    Recovered (suspended env L vm.mem) s.mem (undo s.mem m₁.1.mem loan) := by
  exact ⟨erase run, frame n same (trace_stores run).1⟩

structure PlacedChild (p : Arm64ProgramSim.TxPlacement) (site : Arm64Site)
    (prog : CpiNative.Program) (v : VmState) (m : ArmHostedState) : Prop
    extends Arm64.Called site (p.env (prog.image 1).code) prog v m where
  mapped : GuestMapped prog.text.ver (p.env (prog.image 1).code) (p.places.layout v.mem) v.mem m.1

theorem account_agreement {site : Arm64Site}
    (he : SyscallEntry (X c).text.ver env L vm hash s)
    (same : m₀.1.mem = s.mem) (child : PlacedChild p site (X c') v m₀) :
    Agree L vm.mem p.places v.mem := by
  intro i hi j hj x hx y hy alias
  have view := child.mapped.ext_sync j y hj hy
  rw [same] at view
  unfold ZellicX86.Addr.add at alias
  rw [← he.mapped.ext_sync i x hi hx, alias]
  exact view

/-- One AAPCS return is both a return from the post-run journal and a
    callback of the original caller. The two images use the same data
    memory and the same LNSym instruction-fetch map at the boundaries.
    With `trace`, `trace_stores` supplies both certificates at every prefix. -/
theorem compose (wf : K.Wf) (hw : EnvWf env)
    (he : SyscallEntry (X c).text.ver env L vm hash s)
    (cb : AtCallback env s) (call : K.calls hash = true) (ask : K.ask c hash vm = .run c' v)
    (n : Nested pool depth (suspended env L vm.mem) (p.env ((X c').image 1).code).stack
      (areas p ((X c').image 1).code v.mem extra) loan)
    (same : m₀.1.mem = s.mem) (fetch : m₀.1.program = s.program) {site : Arm64Site} (child : PlacedChild p site (X c') v m₀)
    (steps : StepN (Arm64.machine X K R fuel c' (p.env ((X c').image 1).code)) k m₀ m₁)
    (writes : Stores (pool.slot (depth + 1) :: areas p ((X c').image 1).code v.mem extra) m₀.1.mem m₁.1.mem)
    (program : m₁.1.program = m₀.1.program)
    (ret : atCleanReturn site m₁) {e : Ended} (shown : Arm64.Shown site (p.env ((X c').image 1).code) m₁ e) :
    Agree L vm.mem p.places v.mem ∧ m₁.1.program = s.program ∧
    Isolated (suspended env L vm.mem) (pool.slot depth) loan s.mem m₁.1.mem ∧
    ∃ t g, Arm64.Gives X c env L vm hash (K.settle c hash vm c' e)
        {s with mem := undo s.mem m₁.1.mem loan} t g ∧
      Arm64.Gives X c env L vm hash (K.settle c hash vm c' e) s t g ∧
      StepN (Arm64.machine X K R (fuel + 1) c env) 1 (s, .of vm) (t, g) := by
  obtain ⟨kept, hr⟩ := frame n same writes
  have entry := restore hw he hr
  obtain ⟨t, g, gave⟩ := publish (X := X) wf ask hw entry e
  have orig : Arm64.Gives X c env L vm hash (K.settle c hash vm c' e) s t g :=
    ⟨return_original hw he hr gave.1, gave.2⟩
  have invokes : Arm64.Invokes K env s := (Arm64.invokes_iff he).mpr call
  refine ⟨account_agreement he same child, program.trans fetch, kept, t, g, gave, orig,
    .succ (ms₁ := (t, g)) (.inr ⟨cb, ?_⟩) (.zero _)⟩
  unfold Arm64.answers
  refine ⟨fun no => absurd invokes no, fun _ => ⟨L, vm, hash, he, rfl, ?_⟩⟩
  rw [ask]
  exact ⟨site, _, m₀, m₁, k, e, child.toCalled, steps, ret, shown, orig⟩

/-- The AAPCS callback also leaves an unrelated byte unconstrained in
    the original machine, even while retaining the instruction map. -/
theorem callback_outside (hw : EnvWf env)
    (he : SyscallEntry (X c).text.ver env L vm hash s)
    (cb : AtCallback env s) (call : K.calls hash = true)
    {x : Addr} (out : Outside (suspended env L vm.mem) x) (value : Byte) :
    ∃ t : ArmState, StepN (Arm64.machine X K R 0 c env) 1 (s, .of vm) (t, .of vm) ∧ t.mem x = value := by
  let m : Memory := fun y => if y = x then value else s.mem y
  have hr : Recovered (suspended env L vm.mem) s.mem m :=
    out.recover (fun _ ne => ite_eq_right ne)
  have entry := restore hw he hr
  let t := answerState env vm 1 {s with mem := m}
  have give : Arm64.Gives X c env L vm hash (.halt .syscallAbort vm) s t (.of vm) :=
    ⟨return_original hw he hr (answer_aapcs hw entry.abi),
      ⟨fun eq => absurd ((answer_exit hw).symm.trans eq) (by decide),
        fun bad => absurd rfl bad, answer_holds hw, L, answer_mapped hw entry.mapped⟩,
      fun _ impossible => by cases impossible⟩
  refine ⟨t, .succ (ms₁ := (t, .of vm)) (.inr ⟨cb, ?_⟩) (.zero _), ?_⟩
  · unfold Arm64.answers
    exact ⟨fun no => absurd ((Arm64.invokes_iff he).mpr call) no, fun _ => ⟨L, vm, hash, he, rfl, give⟩⟩
  · have o := out.frame _ (suspended env L vm.mem).context
    change ¬ (env.ctx.toNat ≤ x.toNat ∧ x.toNat < env.ctx.toNat + 0x918) at o
    exact (answer_mem hw (by omega)).trans (show m x = value by simp [m])

end

#trjitt_verify_axioms isolate
#trjitt_verify_axioms compose
#trjitt_verify_axioms callback_outside

end AArch64

end Trjitt.SharedSpaceCpi
