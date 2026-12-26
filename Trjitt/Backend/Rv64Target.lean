import Trjitt.Backend.Rv64Isa
import Trjitt.Ir.LowerPair
import Trjitt.Backend.SlotSimSpec
import Trjitt.ExportsProved

/-! # Verified RV64IM code generation

* `compile` builds a byte image and its hot and cold link table. `emit`
  checks the byte-offset range. `start` installs the image at zero.
* `target` implements `VerifiedTarget`. The private execution environment
  supplies external context memory, the frame stack, region services,
  and guest syscall dispatch. See `oracle` and `service` for the full ABI.
* `packed_rv64_ends` covers any admissible packed IR. The two
  `Trjitt.ExportsProved` theorems specialize this to verified source texts.
* `Loop.loop_steps` runs a full-preset example from the emitted bytes.
-/

set_option autoImplicit false

/-! A small code generator for expressions and control flow. Its only external
    storage is a context with a LIFO scratch area. ECALL has a 32-bit inline
    service number. The environment resumes at the following instruction.
    External calls receive values, never expressions or the source program. -/

namespace Trjitt.Backend.Rv64
open Trjitt.Sbpf

abbrev Words := List UInt32
abbrev ins := encodeRv64

def addr (n : Nat) := UInt64.ofNat (4*n)

theorem addr_add (n k : Nat) : addr (n+k) = addr n + addr k := by
  unfold addr
  rw [Nat.mul_add, UInt64.ofNat_add]

theorem aligned (n : Nat) : (addr n).toNat % 4 = 0 := by
  simp only [addr, UInt64.toNat_ofNat']
  omega

def bytes (l : Words) : ByteArray := ⟨(l.flatMap bytesLE).toArray⟩

theorem bytes_len (l : Words) : (l.flatMap bytesLE).length = 4*l.length := by
  induction l with
  | nil => rfl
  | cons w t ih =>
    rw [List.flatMap_cons, List.length_append, ih, List.length_cons,
      show (bytesLE w).length = 4 from rfl]
    omega

def load (a : ByteArray) : Memory := fun p => a.data[p.toNat]?.getD 0

/-- Placement in word units. -/
def At (m : Memory) (n : Nat) (l : Words) : Prop :=
  ∀ (p : Words) (w : UInt32) (t : Words), l = p ++ w :: t → fetch m (addr (n+p.length)) = w

theorem loaded (l : Words) (h : (bytes l).size < 2^64) : At (load (bytes l)) 0 l := by
  rintro p w t rfl
  have hlen : (bytesLE w).length = 4 := rfl
  let z := bytes (p ++ w :: t)
  have byte (i : Nat) (hi : i < 4) :
      load z (addr p.length + i.toUInt64) = (bytesLE w)[i]! := by
    change (List.flatMap bytesLE (p ++ w :: t)).toArray.size < 2^64 at h
    rw [List.size_toArray, bytes_len, List.length_append, List.length_cons] at h
    have e : (addr p.length + i.toUInt64).toNat = 4*p.length + i := by
      rw [addr, ← UInt64.ofNat_add, UInt64.toNat_ofNat']
      exact Nat.mod_eq_of_lt (by omega)
    simp only [load, e, z, bytes, List.flatMap_append, List.flatMap_cons, List.getElem?_toArray]
    rw [List.getElem?_append_right (by rw [bytes_len]; omega), bytes_len, Nat.add_sub_cancel_left,
      List.getElem?_append_left (by omega), List.getElem?_eq_getElem (by omega), getElem!_pos _ _ (by omega)]
    rfl
  rw [Nat.zero_add, fetch]
  have h0 := byte 0 (by decide)
  rw [show Nat.toUInt64 0 = 0 by rfl, UInt64.add_zero] at h0
  exact (congrArg (fun a => wordLE a (load z (addr p.length + 1)) (load z (addr p.length + 2))
    (load z (addr p.length + 3))) h0).trans (by
      have b1 := byte 1 (by decide)
      have b2 := byte 2 (by decide)
      have b3 := byte 3 (by decide)
      rw [show Nat.toUInt64 1 = 1 by rfl] at b1
      rw [show Nat.toUInt64 2 = 2 by rfl] at b2
      rw [show Nat.toUInt64 3 = 3 by rfl] at b3
      rw [b1, b2, b3, word_bytes])

variable {m : Memory} {n : Nat} {l t : Words} {w : UInt32}

theorem At.left (h : At m n (l ++ t)) : At m n l := by
  rintro p x q rfl
  exact h p x (q ++ t) (by simp)

theorem At.right (h : At m n (l ++ t)) : At m (n+l.length) t := by
  rintro p x q rfl
  simpa only [List.length_append, Nat.add_assoc] using h (l ++ p) x q (by simp)

theorem At.head (h : At m n (w :: t)) : fetch m (addr n) = w := h [] w t rfl
theorem At.tail (h : At m n (w :: t)) : At m (n+1) t := At.right (l := [w]) h

/-- Only the environment has a pointer to the external regions. Its table
    maps guest continuations to code offsets in words. -/
inductive Answer where
  | go (vm : VmState) (cold : Bool)
  | ok (vm : VmState)
  | stop (exit : UInt32) (cu : Int64) (pc : Nat)

structure Env where
  link : Nat → Bool → Nat
  serve : UInt32 → List UInt64 → VmState → Answer

structure Context where
  vm : VmState
  stack : List UInt64 := []
  exit : UInt32 := 0
  ra : Nat := 0

abbrev Machine := State Context

/-- Private calling convention. x16..x26 hold r0..r10, x27 holds CU,
    x1 the link and a0 the external context handle. -/
def contextAddr : UInt64 := 0x100000000

def bank (c : Context) (a b : UInt64) (i : X) : UInt64 :=
  if i = 5 then a else if i = 6 then b else if i = 1 then addr c.ra
  else if i = 10 then contextAddr else if i = 27 then c.vm.cu.toUInt64
  else if 16 ≤ i.toNat && i.toNat ≤ 26 then c.vm.getReg (i.toNat - 16).toUInt8 else 0

def mk (m : Memory) (n : Nat) (c : Context) (a b : UInt64 := 0) : Machine :=
  ⟨addr n, bank c a b, m, c⟩

def returnWord : Nat := 2^60

def finish (e : Env) (v : VmState) : Answer → Context
  | .go u cold => {vm := u, ra := e.link u.pc cold}
  | .ok u => {vm := u, ra := returnWord}
  | .stop status cu pc =>
    {vm := {v with cu, pc}, exit := status, ra := returnWord}

/-- Service 0 stores t0 in the scratch area, 1 reloads t1, 2 reads
    an extended register, 3 and up transfer to a context service.
    The handle in x10 selects the one external context. Each service
    restores the register bank from that context. Scratch calls preserve
    it, while terminal calls publish the new values and set the link in x1.
    Link offsets and service numbers are data in the compiled artifact. -/
def oracle (e : Env) (s : Machine) : Option Machine :=
  let id := fetch s.mem (s.pc + 4)
  let c := s.host
  let ret (h : Context) (a b : UInt64) : Option Machine :=
    some ⟨s.pc + 8, bank h a b, s.mem, h⟩
  if s.read 10 ≠ contextAddr then none
  else if id = 0 then ret {c with stack := s.read 5 :: c.stack} 0 0
  else if id = 1 then
    match c.stack with
    | [] => none
    | v :: vs => ret {c with stack := vs} (s.read 5) v
  else if id = 2 then ret c (c.vm.getReg (s.read 5).toUInt8) 0
  else ret (finish e c.vm (e.serve id c.stack c.vm)) 0 0

def machine (e : Env) : HostMachine Machine := ⟨fun s t => stepRv64 (oracle e) s = some t⟩

/-- Nonempty ISA execution. -/
def Runs (e : Env) (s t : Machine) := ∃ k, 1 ≤ k ∧ StepN (machine e) k s t

variable {e : Env} {s u v : Machine}

theorem Runs.trans (a : Runs e s u) (b : Runs e u v) : Runs e s v := by
  obtain ⟨_, _, h⟩ := a
  obtain ⟨_, _, g⟩ := b
  exact ⟨_, by omega, h.trans g⟩

theorem single {i : Rv64Insn} (h : At m n (ins i :: t)) (p : s.pc = addr n) (d : s.mem = m)
    (f : executeRv64 (oracle e) s i = some u) : Runs e s u := by
  refine ⟨1, Nat.le_refl _, .succ ?_ (.zero _)⟩
  exact (step_encoded _ _ i (p ▸ aligned n) (by rw [p, d, h.head])).trans f

variable {c : Context} {a b : UInt64}

@[simp] theorem read5 : (mk m n c a b).read 5 = a := rfl
@[simp] theorem read6 : (mk m n c a b).read 6 = b := rfl
@[simp] theorem read27 : (mk m n c a b).read 27 = c.vm.cu.toUInt64 := rfl

theorem write5 (x : UInt64) : (mk m n c a b).write 5 x = mk m n c x b := by
  simp only [State.write, mk, bank, State.mk.injEq]
  split
  · contradiction
  simp only [State.mk.injEq, true_and, and_true]
  funext i
  by_cases h : i = 5 <;> simp only [bank, h, ↓reduceIte]

theorem next_mk : (mk m n c a b).next = mk m (n+1) c a b := by
  unfold mk State.next
  rw [addr_add]
  rfl

theorem jump_mk (k : Nat) : (mk m n c a b).jump (addr k) = some (mk m k c a b) := by
  rw [State.jump, ite_eq_left (aligned k)]
  rfl

def literal (x : UInt64) : Words :=
  [ins (.auipc 5 0), ins (.ri .ld 5 5 12), ins (.jal 0 6),
    ⟨lo 32 32 x.toBitVec⟩, ⟨hi 32 32 x.toBitVec⟩]

theorem literal_runs (x : UInt64) (h : At m n (literal x ++ t)) :
    Runs e (mk m n c a b) (mk m (n+5) c x b) := by
  have a1 : Runs e (mk m n c a b) (mk m (n+1) c (addr n) b) := by
    apply single (i := .auipc 5 0) (t := (literal x).tail ++ t) h rfl rfl
    rw [executeRv64, next_mk, write5, show sx ((0 : BitVec 20) ++ 0#12) = 0 by decide, UInt64.add_zero]
    rfl
  have a2 : Runs e (mk m (n+1) c (addr n) b) (mk m (n+2) c x b) := by
    have g : At m (n+1) ((literal x).tail ++ t) := At.tail h
    apply single (i := .ri .ld 5 5 12) (t := (literal x |>.drop 2) ++ t) g rfl rfl
    rw [executeRv64, ite_eq_right (by decide), next_mk, write5, read5]
    have l : fetch m (addr n + 12) = ⟨lo 32 32 x.toBitVec⟩ := by
      rw [show (12 : UInt64) = addr 3 from rfl, ← addr_add]
      exact At.head (At.tail (At.tail g))
    have r : fetch m (addr n + 12 + 4) = ⟨hi 32 32 x.toBitVec⟩ := by
      rw [UInt64.add_assoc, show (12 : UInt64) + 4 = addr 4 from rfl, ← addr_add]
      exact At.head (At.tail (At.tail (At.tail g)))
    change some (mk m (n+2) c (UInt64.ofBitVec ((fetch m (addr n+12+4)).toBitVec ++
      (fetch m (addr n+12)).toBitVec)) b) = _
    rw [l, r]
    simp only [cat_parts]
  refine a1.trans (a2.trans ?_)
  have g : At m (n+2) ((literal x |>.drop 2) ++ t) := At.tail (At.tail h)
  apply single (i := .jal 0 6) (t := (literal x |>.drop 3) ++ t) g rfl rfl
  rw [executeRv64, write_zero, show sx ((6 : BitVec 20) ++ 0#1) = addr 3 from rfl]
  change (mk m (n+2) c x b).jump (addr (n+2) + addr 3) = _
  rw [← addr_add, jump_mk]

def svc (id : UInt32) : Words := [ins .ecall, id]

theorem invoke {id : UInt32} (h : At m n (svc id ++ t)) :
    stepRv64 (oracle e) (mk m n c a b) =
      (if id = 0 then some (mk m (n+2) {c with stack := a :: c.stack})
       else if id = 1 then
         match c.stack with
         | [] => none
         | x :: xs => some (mk m (n+2) {c with stack := xs} a x)
       else if id = 2 then some (mk m (n+2) c (c.vm.getReg a.toUInt8))
       else some (mk m (n+2) (finish e c.vm (e.serve id c.stack c.vm)))) := by
  rw [step_encoded (oracle e) (mk m n c a b) .ecall (aligned n) (At.head h), executeRv64, oracle]
  have hid : fetch m (addr n + 4) = id := by
    rw [show (4 : UInt64) = addr 1 from rfl, ← addr_add]
    exact At.head (At.tail h)
  rw [ite_eq_right (show ¬ (mk m n c a b).read 10 ≠ contextAddr from not_not_intro rfl)]
  simp only [read5, mk, hid, addr_add]
  rfl

theorem push (h : At m n (svc 0 ++ t)) :
    Runs e (mk m n c a b) (mk m (n+2) {c with stack := a :: c.stack}) :=
  ⟨1, by decide, .succ (invoke h) (.zero _)⟩

theorem pop {x : UInt64} (h : At m n (svc 1 ++ t)) :
    Runs e (mk m n {c with stack := x :: c.stack} a b) (mk m (n+2) c a x) :=
  ⟨1, by decide, .succ (invoke h) (.zero _)⟩

inductive E where
  | reg (r : Reg)
  | k (x : UInt64)
  | cu
  | bin (op : Rop) (l r : E)

def E.val (v : VmState) : E → UInt64
  | .reg r => v.getReg r
  | .k x => x
  | .cu => v.cu.toUInt64
  | .bin op l r => alu op (l.val v) (r.val v)

def gpr (r : Reg) : X := BitVec.ofNat 5 (16 + r.toNat)

theorem gpr_read (r : Reg) (hr : r.toNat < 11) :
    (mk m n c a b).read (gpr r) = c.vm.getReg r := by
  have g : (gpr r).toNat = 16 + r.toNat := Nat.mod_eq_of_lt (by omega)
  have ne (i : X) (hi : i.toNat < 16 ∨ 26 < i.toNat) : gpr r ≠ i := by
    intro eq
    rw [eq] at g
    omega
  simp only [State.read, mk, bank, ne 0 (by decide), ne 5 (by decide), ne 6 (by decide),
    ne 1 (by decide), ne 10 (by decide), ne 27 (by decide), g, ↓reduceIte, Nat.add_sub_cancel_left,
    decide_eq_true (show 16 ≤ 16 + r.toNat by omega), decide_eq_true (show 16 + r.toNat ≤ 26 by omega),
    Bool.and_self]
  congr 1
  exact UInt8.toNat_inj.mp (by simp)

/-- Direct operands need no spill. -/
def E.src : E → Option X
  | .cu => some 27
  | .k x => if x = 0 then some 0 else none
  | .reg r => if r.toNat < 11 then some (gpr r) else none
  | .bin .. => none

theorem E.direct {x : E} {i : X} (h : x.src = some i) :
    (mk m n c a b).read i = x.val c.vm := by
  cases x with
  | reg r =>
    rw [src] at h
    split at h
    · cases h; exact gpr_read r (by assumption)
    · cases h
  | k x =>
    rw [src] at h
    split at h
    · cases h; subst x; rfl
    · cases h
  | cu => cases h; rfl
  | bin => cases h

def li (x : UInt64) : Words :=
  let u := x.toBitVec.setWidth 12
  if sx u = x then [ins (.ri .addi 5 0 u)] else literal x

def E.emit : E → Words
  | .reg r => if r.toNat < 11 then [ins (.rr .add 5 (gpr r) 0)] else literal r.toUInt64 ++ svc 2
  | .k x => li x
  | .cu => [ins (.rr .add 5 27 0)]
  | .bin op l r =>
    match l.src, r.src with
    | some i, some j => [ins (.rr op 5 i j)]
    | some i, none => r.emit ++ [ins (.rr op 5 i 5)]
    | none, some j => l.emit ++ [ins (.rr op 5 5 j)]
    | none, none => l.emit ++ (svc 0 ++ (r.emit ++ (svc 1 ++ [ins (.rr op 5 6 5)])))

theorem copy {i : X} (h : At m n [ins (.rr .add 5 i 0)]) :
    Runs e (mk m n c a b) (mk m (n+1) c ((mk m n c a b).read i) b) := by
  apply single h rfl rfl
  rw [executeRv64, next_mk, write5, read_zero, alu, UInt64.add_zero]

theorem E.runs (x : E) (h : At m n x.emit) :
    ∃ d, Runs e (mk m n c a b) (mk m (n+x.emit.length) c (x.val c.vm) d) := by
  induction x generalizing n c a b with
  | k v =>
    simp only [emit, li, val] at h ⊢
    split at h
    · rename_i he
      rw [ite_eq_left he]
      refine ⟨b, ?_⟩
      apply single h rfl rfl
      rw [executeRv64, ite_eq_right (by decide), read_zero, next_mk, write5, calcI, UInt64.zero_add, he]
      rfl
    · rename_i he
      rw [ite_eq_right he]
      exact ⟨b, literal_runs v (t := []) (by rw [List.append_nil]; exact h)⟩
  | cu => exact ⟨b, copy h⟩
  | reg r =>
    simp only [emit, val] at h ⊢
    split at h
    · rename_i hr
      rw [ite_eq_left hr, ← gpr_read (m := m) (n := n) (a := a) (b := b) r hr]
      exact ⟨b, copy h⟩
    · rename_i hr
      rw [ite_eq_right hr]
      refine ⟨0, (literal_runs _ h).trans ?_⟩
      have hx : At m (n+5) (svc 2 ++ []) := by rw [List.append_nil]; exact h.right
      have q : stepRv64 (oracle e) (mk m (n+5) c r.toUInt64 b) =
          some (mk m (n+7) c (c.vm.getReg r.toUInt64.toUInt8)) := invoke hx
      rw [show r.toUInt64.toUInt8 = r by apply UInt8.toNat_inj.mp; simp] at q
      exact ⟨1, by decide, .succ q (.zero _)⟩
  | bin op x y ih jh =>
    rw [emit] at h ⊢
    cases hx : x.src <;> cases hy : y.src <;> simp only [hx, hy] at h ⊢
    · obtain ⟨d, l⟩ := ih (c := c) (a := a) (b := b) h.left
      let u := x.val c.vm
      let i := n+x.emit.length
      let j := i+2+y.emit.length
      have p := push (e := e) (a := u) (b := d) (c := c) h.right
      obtain ⟨f, r⟩ := jh (a := 0) (b := 0) (c := {c with stack := u :: c.stack}) h.right.right.left
      have q := pop (e := e) (a := y.val c.vm) (b := f) (c := c) (x := u) h.right.right.right
      have g : At m (j+2) [ins (.rr op 5 6 5)] := h.right.right.right.right
      simp only [List.length_append, svc, List.length_cons, List.length_nil]
      rw [show n+(x.emit.length+(0+1+1+(y.emit.length+(0+1+1+(0+1))))) = j+2+1 by unfold j i; omega]
      refine ⟨u, l.trans (p.trans (r.trans (q.trans ?_)))⟩
      apply single g rfl rfl
      rw [executeRv64, next_mk, write5, read5, read6, val]
      rfl
    · obtain ⟨d, l⟩ := ih (c := c) (a := a) (b := b) h.left
      rw [List.length_append, ← Nat.add_assoc]
      refine ⟨d, l.trans ?_⟩
      apply single h.right rfl rfl
      rw [executeRv64, next_mk, write5, read5, direct hy, val]
      rfl
    · obtain ⟨d, r⟩ := jh (c := c) (a := a) (b := b) h.left
      rw [List.length_append, ← Nat.add_assoc]
      refine ⟨d, r.trans ?_⟩
      apply single h.right rfl rfl
      rw [executeRv64, next_mk, write5, read5, direct hx, val]
      rfl
    · refine ⟨b, ?_⟩
      apply single h rfl rfl
      rw [executeRv64, next_mk, write5, direct hx, direct hy, val]
      rfl

#trjitt_verify_axioms E.runs

/-- JALR clears bit zero. All links we generate are word addresses. -/
theorem jalr {i : X} {k : Nat} (h : At m n (ins (.ri .jalr 0 i 0) :: t))
    (g : (mk m n c a b).read i = addr k) :
    Runs e (mk m n c a b) (mk m k c a b) := by
  apply single h rfl rfl
  have even : UInt64.ofNat ((addr k).toNat / 2 * 2) = addr k := by
    rw [show (addr k).toNat / 2 * 2 = (addr k).toNat by have := aligned k; omega]
    exact UInt64.ofNat_toNat
  rw [executeRv64, ite_eq_left rfl, g, show sx (0 : BitVec 12) = 0 from rfl, UInt64.add_zero,
    write_zero]
  dsimp only
  rw [even, jump_mk]

theorem write6 (x : UInt64) : (mk m n c a b).write 6 x = mk m n c a x := by
  rw [State.write, ite_eq_right (by decide)]
  simp only [mk, State.mk.injEq, true_and, and_true]
  funext i
  by_cases h : i = 6
  · subst i; rfl
  · simp only [bank, h, ↓reduceIte]

/-- Jump over any number of words. The literal is relative to AUIPC.
    Even a distant alternative needs only a short conditional branch. -/
def skipCode (k : Nat) : Words :=
  literal (addr (3+k)) ++ [ins (.auipc 6 0), ins (.rr .add 5 6 5), ins (.ri .jalr 0 5 0)]

theorem skip_runs (k : Nat) (h : At m n (skipCode k)) :
    ∃ x y, Runs e (mk m n c a b) (mk m (n+8+k) c x y) := by
  unfold skipCode at h
  let d := addr (3+k)
  let p := addr (n+5)
  have u : At m (n+5) [ins (.auipc 6 0), ins (.rr .add 5 6 5), ins (.ri .jalr 0 5 0)] := h.right
  have r : Runs e (mk m (n+5) c d b) (mk m (n+6) c d p) := by
    apply single u rfl rfl
    rw [executeRv64, next_mk, write6, show sx ((0 : BitVec 20) ++ 0#12) = 0 by decide, UInt64.add_zero]
    rfl
  have l : Runs e (mk m (n+6) c d p) (mk m (n+7) c (p+d) p) := by
    apply single u.tail rfl rfl
    rw [executeRv64, next_mk, write5, read5, read6, alu]
  refine ⟨p+d, p, (literal_runs _ h).trans (r.trans (l.trans (jalr u.tail.tail ?_)))⟩
  rw [read5, show n+8+k = n+5+(3+k) by omega, addr_add (n+5) (3+k)]

inductive Tree where
  | done (id : UInt32) (ok : 3 ≤ id)
  | arg (x : E) (t : Tree)
  | br (x : E) (yes no : Tree)

def Tree.run (e : Env) (v : VmState) (args : List UInt64) : Tree → Answer
  | .done id _ => e.serve id args v
  | .arg x t => t.run e v (x.val v :: args)
  | .br x y z => if x.val v = 0 then z.run e v args else y.run e v args

def Tree.emit : Tree → Words
  | .done id _ => svc id ++ [ins (.ri .jalr 0 1 0)]
  | .arg x q => x.emit ++ (svc 0 ++ q.emit)
  | .br x y z =>
    x.emit ++ (ins (.branch .bne 5 0 18) :: (skipCode y.emit.length ++ (y.emit ++ z.emit)))

def land (m : Memory) (c : Context) : Machine := mk m c.ra c

theorem Tree.runs (q : Tree) (h : At m n q.emit) :
    Runs e (mk m n c a b) (land m (finish e c.vm (q.run e c.vm c.stack))) := by
  induction q generalizing n c a b with
  | done id ok =>
    rw [emit] at h
    have f := invoke (c := c) (a := a) (b := b) (e := e) h
    rw [ite_eq_right (by intro u; subst id; contradiction : id ≠ 0), ite_eq_right (by intro u; subst id; contradiction : id ≠ 1),
      ite_eq_right (by intro u; subst id; contradiction : id ≠ 2)] at f
    have g : Runs e (mk m n c a b) (mk m (n+2) (finish e c.vm (e.serve id c.stack c.vm))) :=
      ⟨1, by decide, .succ f (.zero _)⟩
    exact g.trans (jalr h.right rfl)
  | arg x q ih =>
    rw [emit] at h
    obtain ⟨d, r⟩ := x.runs (e := e) (c := c) (a := a) (b := b) h.left
    exact r.trans ((push h.right).trans (ih h.right.right))
  | br x y z iy iz =>
    rw [emit] at h
    obtain ⟨d, r⟩ := x.runs (e := e) (c := c) (a := a) (b := b) h.left
    let i := n+x.emit.length
    refine r.trans ?_
    rw [run]
    split
    · rename_i hx
      have u : Runs e (mk m i c (x.val c.vm) d) (mk m (i+1) c (x.val c.vm) d) := by
        apply single h.right rfl rfl
        rw [executeRv64, read5, read_zero, test, hx, ite_eq_right (by decide), next_mk]
      obtain ⟨p, w, l⟩ := skip_runs (c := c) (e := e) (a := x.val c.vm) (b := d) _ h.right.tail.left
      exact u.trans (l.trans (iz h.right.tail.right.right))
    · rename_i hx
      have u : Runs e (mk m i c (x.val c.vm) d) (mk m (i+9) c (x.val c.vm) d) := by
        apply single h.right rfl rfl
        rw [executeRv64, read5, read_zero, test, ite_eq_left (by simpa using hx)]
        change (mk m i c (x.val c.vm) d).jump (addr i + addr 9) = _
        rw [← addr_add, jump_mk]
      exact u.trans (iy h.right.tail.right.left)

#trjitt_verify_axioms Tree.runs
end Trjitt.Backend.Rv64

/-! External context ABI. This environment receives a version, a memory
    configuration, a syscall handler and a link table. It has no program,
    instruction decoder for the source language or optimizer state.
    Scratch values and service arguments are 64-bit words. -/

namespace Trjitt.Backend.Rv64
open Trjitt.Sbpf

/-- Context fields promised by the ABI on a fault. The halt PC for a
    depleted meter is unspecified. Only a successful return exports memory. -/
def fault (code : ExitCode) (cu : Int64) (pc : Nat) : Answer :=
  .stop code.toUInt32 cu (if code = .outOfCompute then 0 else pc)

def halt (code : ExitCode) (v : VmState) : Answer :=
  if code = .ok then .ok v else fault code v.cu v.pc

def emptyBudget : Answer := fault .outOfCompute 0 0

def width (w : UInt64) : MemWidth :=
  match w.toNat with
  | 1 => .b1
  | 2 => .b2
  | 4 => .b4
  | _ => .b8

theorem width_bytes (w : MemWidth) : width w.bytes = w := by cases w <;> rfl

/-- A context switch to an internal function saves the five nonvolatile
    guest registers and allocates its stack frame. -/
def enter (cfg : AgaveConfig) (v : VmState) (dst : Nat) (fp : UInt64) (cold : Bool) : Answer :=
  if v.frames.size + 1 ≥ cfg.maxCallDepth then fault .callDepthExceeded v.cu v.pc
  else
    let f : CallFrame := ⟨v.getReg 6, v.getReg 7, v.getReg 8, v.getReg 9, v.getReg 10, v.pc+1⟩
    .go {v.setReg 10 fp with frames := v.frames.push f, pc := dst} cold

def leave (v : VmState) (cold : Bool) : Answer :=
  if v.frames.size > 0 then
    let f := v.frames.back!
    let u := v.setReg 6 f.savedR6 |>.setReg 7 f.savedR7 |>.setReg 8 f.savedR8
      |>.setReg 9 f.savedR9 |>.setReg 10 f.savedR10
    .go {u with frames := v.frames.pop, pc := f.returnPc} cold
  else halt .ok v

def av (v : VmState) (cu : Int64) (i : Nat) := fault .accessViolation cu (v.pc + i)

/-- A pair of region transactions. The first access can complete while
    the second one faults or runs out of budget. -/
def readPair (cfg : AgaveConfig) (v : VmState) (x y : UInt64) (a b : Reg) (pc : Nat)
    (cu1 cu2 : Int64) : Answer :=
  match v.mem.loadWithCfg cfg .b8 x with
  | none => av v cu1 0
  | some u =>
    if v.cu.toInt < 2 then emptyBudget
    else
      match v.mem.loadWithCfg cfg .b8 y with
      | none => av v cu2 1
      | some w => .go { (v.setReg a u).setReg b w with pc, cu := cu2 } false

def writePair (cfg : AgaveConfig) (v : VmState) (x y u w : UInt64) (pc : Nat)
    (cu1 cu2 : Int64) : Answer :=
  match v.mem.storeWithCfg cfg .b8 x u with
  | none => av v cu1 0
  | some m =>
    if v.cu.toInt < 2 then emptyBudget
    else
      match m.storeWithCfg cfg .b8 y w with
      | none => av v cu2 1
      | some m' => .go {v with mem := m', pc, cu := cu2} false

def accessAt (v : VmState) (i : Nat) : Answer :=
  if v.cu.toInt < ((i+1 : Nat) : Int) then emptyBudget
  else av v (v.cu - Int64.ofInt (i+1 : Nat)) i

/-- A 32-byte memcmp on potentially disjoint external regions. Its fault
    schedule agrees with the interleaving of the eight region reads. -/
def memCompare (cfg : AgaveConfig) (v : VmState) (x y : UInt64)
    (ne : Bool) (t f : Nat) (ct cf : Nat) (rt rf : Int64) : Answer :=
  let read (a : UInt64) (i : Nat) := v.mem.loadWithCfg cfg .b8 (a + UInt64.ofNat (8*i))
  match read x 0, read y 0, read x 1, read y 1, read x 2, read y 2, read x 3, read y 3 with
  | some a, some b, some c, some d, some g, some h, some j, some k =>
    let eq := (a == b) && (c == d) && (g == h) && (j == k)
    let take := if ne then !eq else eq
    if v.cu.toInt < (Nat.max 1 (if take then ct else cf) : Int) then emptyBudget
    else .go {v with pc := if take then t else f, cu := if take then rt else rf} false
  | none, _, _, _, _, _, _, _ => accessAt v 0
  | some _, none, _, _, _, _, _, _ => accessAt v 1
  | some _, some _, none, _, _, _, _, _ => accessAt v 3
  | some _, some _, some _, none, _, _, _, _ => accessAt v 4
  | some _, some _, some _, some _, none, _, _, _ => accessAt v 7
  | some _, some _, some _, some _, some _, none, _, _ => accessAt v 8
  | some _, some _, some _, some _, some _, some _, none, _ => accessAt v 11
  | some _, some _, some _, some _, some _, some _, some _, none => accessAt v 12

/-- Services 3..6 publish native results in the external context.
    7..8 are region operations, 9..11 manage frames, 12 calls the
    registered syscall handler, and 13..15 are batched region operations.
    A malformed request is rejected. -/
def service (cfg : AgaveConfig) (sys : SyscallHandler) (id : Nat)
    (args : List UInt64) (v : VmState) : Answer :=
  match id, args with
  | 3, [cu, pc, cold] => .go {v with cu := cu.toInt64, pc := pc.toNat} (cold != 0)
  | 4, [cu, pc, cold, d, x] => .go {v.setReg d.toUInt8 x with cu := cu.toInt64, pc := pc.toNat} (cold != 0)
  | 5, [cu, pc, a, x, b, y] =>
    .go {(v.setReg a.toUInt8 x).setReg b.toUInt8 y with cu := cu.toInt64, pc := pc.toNat} false
  | 6, [cu, status] => .stop status.toUInt32 cu.toInt64 (if status = 1 then 0 else v.pc)
  | 7, [cu, cold, w, addr, d] =>
    match v.mem.loadWithCfg cfg (width w) addr with
    | none => av v cu.toInt64 0
    | some x => .go {v.setReg d.toUInt8 x with pc := v.pc+1, cu := cu.toInt64} (cold != 0)
  | 8, [cu, cold, w, addr, x] =>
    match v.mem.storeWithCfg cfg (width w) addr x with
    | none => av v cu.toInt64 0
    | some m => .go {v with pc := v.pc+1, cu := cu.toInt64, mem := m} (cold != 0)
  | 9, [cu, cold, dst, fp] => enter cfg {v with cu := cu.toInt64} dst.toNat fp (cold != 0)
  | 10, [cu, valid, dst, fp] =>
    if v.frames.size + 1 ≥ cfg.maxCallDepth then fault .callDepthExceeded cu.toInt64 v.pc
    else if valid = 0 then fault .invalidCallTarget cu.toInt64 v.pc
    else enter cfg {v with cu := cu.toInt64} dst.toNat fp true
  | 11, [cu, cold] => leave {v with cu := cu.toInt64} (cold != 0)
  | 12, [cu, cold, hash] =>
    match sys hash.toUInt32 {v with cu := cu.toInt64, pc := v.pc+1} with
    | .cont w => .go w (cold != 0)
    | .halt k w => halt k {w with pc := v.pc}
  | 13, [u, w, x, y, a, b, pc] => readPair cfg v x y a.toUInt8 b.toUInt8 pc.toNat u.toInt64 w.toInt64
  | 14, [u, w, x, y, a, b, pc] => writePair cfg v x y a b pc.toNat u.toInt64 w.toInt64
  | 15, [x, y, ne, t, f, ct, cf, rt, rf] =>
    memCompare cfg v x y (ne != 0) t.toNat f.toNat ct.toNat cf.toNat rt.toInt64 rf.toInt64
  | _, _ => fault .invalidCallTarget v.cu v.pc

abbrev Links := Nat → Bool → Nat
def env (cfg : AgaveConfig) (sys : SyscallHandler) (link : Links) : Env :=
  ⟨link, fun i => service cfg sys i.toNat⟩

end Trjitt.Backend.Rv64

/-! Instruction selection. W operations always sign extend on RISC-V.
    Several guest operations require zero extension instead. -/

namespace Trjitt.Backend.Rv64
open Trjitt.Sbpf Trjitt.Ir BitVecBridges

def bit (b : Bool) : UInt64 := if b then 1 else 0

@[simp] theorem bit_zero (b : Bool) : bit b = 0 ↔ b = false := by cases b <;> decide

def low (x : E) := E.bin .and x (.k 0xffffffff)
def signed (x : E) := E.bin .addw x (.k 0)
def inv (x : E) := E.bin .sltu x (.k 1)
def equal (x y : E) := inv (.bin .sub x y)

theorem low_val (v : VmState) (x : E) : (low x).val v = (x.val v).toUInt32.toUInt64 := by
  change zext32 _ = _
  apply UInt64.eq_of_toBitVec_eq
  rw [zext32_toBitVec, uint32_toUInt64_toBitVec, uint64_toUInt32_toBitVec]

theorem signed_val (v : VmState) (x : E) : (signed x).val v = wx (x.val v).toUInt32 := by
  change wx ((x.val v).toUInt32 + 0) = _
  rw [UInt32.add_zero]

theorem wx_low (x : UInt32) : (wx x).toUInt32 = x := by
  change (sext32To64 (Int32.ofUInt32 x)).toUInt32 = x
  apply UInt32.eq_of_toBitVec_eq
  rw [uint64_toUInt32_toBitVec, sext32_ofUInt32_toBitVec]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_signExtend]
  simp [hi, show i < 64 by omega]

theorem wx_int (x : UInt32) : (Int64.ofUInt64 (wx x)).toInt = (Int32.ofUInt32 x).toInt := by
  change (Int64.ofInt (Int32.ofUInt32 x).toInt).toInt = _
  have := (Int32.ofUInt32 x).toInt_lt
  have := (Int32.ofUInt32 x).le_toInt
  exact Int64.toInt_ofInt_of_le (by omega) (by omega)

theorem sub_zero (x y : UInt64) : x - y = 0 ↔ x = y := by
  rw [← UInt64.toNat_inj, UInt64.toNat_sub, ← UInt64.toNat_inj (a := x)]
  change _ = (0 : Nat) ↔ _
  have := x.toNat_lt
  have := y.toNat_lt
  omega

theorem inv_val (v : VmState) (x : E) : (inv x).val v = bit (x.val v == 0) := by
  have e : x.val v < 1 ↔ x.val v = 0 := by
    rw [UInt64.lt_iff_toNat_lt, ← UInt64.toNat_inj]
    change _ < 1 ↔ _ = (0 : Nat)
    omega
  simp only [inv, E.val, alu, bit, e, beq_iff_eq]

theorem equal_val (v : VmState) (x y : E) : (equal x y).val v = bit (x.val v == y.val v) := by
  simp only [equal, inv_val, E.val, alu, bit, beq_iff_eq, sub_zero]

theorem bit_inv (x : Bool) : bit (bit x == 0) = bit (!x) := by cases x <;> decide
theorem bit_and (x y : Bool) : bit x &&& bit y = bit (x && y) := by cases x <;> cases y <;> decide
theorem bit_or (x y : Bool) : bit x ||| bit y = bit (x || y) := by cases x <;> cases y <;> decide

def cmp64 (c : JmpCond) (a b : E) : E :=
  match c with
  | .eq => equal a b
  | .ne => inv (equal a b)
  | .set => inv (inv (.bin .and a b))
  | .lt => .bin .sltu a b
  | .gt => .bin .sltu b a
  | .ge => inv (.bin .sltu a b)
  | .le => inv (.bin .sltu b a)
  | .slt => .bin .slt a b
  | .sgt => .bin .slt b a
  | .sge => inv (.bin .slt a b)
  | .sle => inv (.bin .slt b a)

theorem sltu_bit (a b : UInt64) : alu .sltu a b = bit (decide (a < b)) := by
  simp [alu, bit]

theorem slt_bit (a b : UInt64) : alu .slt a b = bit (decide (Int64.ofUInt64 a < Int64.ofUInt64 b)) := by
  simp [alu, bit]

theorem cmp64_val (v : VmState) (c : JmpCond) (x y : E) :
    (cmp64 c x y).val v = bit (evalJcc64 c (x.val v) (y.val v)) := by
  cases c <;> simp only [cmp64, inv_val, equal_val, E.val, sltu_bit, slt_bit, bit_inv, evalJcc64]
  all_goals first | rfl | (apply congrArg bit; rw [Bool.eq_iff_iff]; simp [ UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le,
    Int64.lt_iff_toInt_lt, Int64.le_iff_toInt_le])

def cmp32 (c : JmpCond) (a b : E) : E :=
  match c with
  | .set => inv (inv (low (.bin .and a b)))
  | .slt | .sgt | .sge | .sle => cmp64 c (signed a) (signed b)
  | _ => cmp64 c (low a) (low b)

theorem cmp32_val (v : VmState) (c : JmpCond) (x y : E) :
    (cmp32 c x y).val v = bit (evalJcc32 c (x.val v) (y.val v)) := by
  cases c <;> simp only [cmp32, cmp64_val, inv_val, bit_inv, low_val, signed_val, evalJcc64, evalJcc32, E.val]
  all_goals
    apply congrArg bit
    rw [Bool.eq_iff_iff]
    simp only [ UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le, UInt32.lt_iff_toNat_lt,
      UInt32.le_iff_toNat_le, Int64.lt_iff_toInt_lt, Int64.le_iff_toInt_le, Int32.lt_iff_toInt_lt,
      Int32.le_iff_toInt_le, wx_int, alu, UInt64.toUInt32_and, bne_iff_ne, beq_iff_eq, decide_eq_true_eq,
      ← UInt64.toNat_inj, ← UInt32.toNat_inj, UInt32.toNat_toUInt64, GT.gt, GE.ge, ne_eq, Bool.not_eq_true', beq_eq_false_iff_ne] <;> rfl

def compareE (w : Bool) := if w then cmp32 else cmp64

theorem compare_val (v : VmState) (w : Bool) (c : JmpCond) (x y : E) :
    (compareE w c x y).val v =
      bit (if w then evalJcc32 c (x.val v) (y.val v) else evalJcc64 c (x.val v) (y.val v)) := by
  cases w
  · exact cmp64_val ..
  · exact cmp32_val ..

/-- A div instruction can produce a hardware answer where the guest traps.
    Test the exceptional inputs before committing a result. -/
def badDiv (w : Bool) (x y : E) : E :=
  let a := if w then low x else x
  let b := if w then low y else y
  let minVal := if w then 0x80000000 else 0x8000000000000000
  let minusOne := if w then 0xffffffff else 0xffffffffffffffff
  .bin .or (inv b) (.bin .and (equal a (.k minVal)) (equal b (.k minusOne)))

theorem bad64 (v : VmState) (x y : E) :
    (badDiv false x y).val v = bit ((si (y.val v) == 0) ||
      (x.val v == 0x8000000000000000 && y.val v == 0xffffffffffffffff)) := by
  have hz (a : UInt64) : (si a == 0) = (a == 0) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
    change (Int64.ofUInt64 a).toInt = (0 : Int64).toInt ↔ _
    rw [Int64.toInt_inj]
    exact ⟨fun h => congrArg Int64.toUInt64 h, fun h => h ▸ rfl⟩
  simp only [badDiv, Bool.false_eq_true, ↓reduceIte, E.val, inv_val, equal_val, alu, bit_and, bit_or, hz]

theorem bad32 (v : VmState) (x y : E) :
    (badDiv true x y).val v = bit ((sw (y.val v).toUInt32 == 0) ||
      ((x.val v).toUInt32 == 0x80000000 && (y.val v).toUInt32 == 0xffffffff)) := by
  have hz (a : UInt32) : (sw a == 0) = (a == 0) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
    change (Int32.ofUInt32 a).toInt = (0 : Int32).toInt ↔ _
    rw [Int32.toInt_inj]
    exact ⟨fun h => congrArg Int32.toUInt32 h, fun h => h ▸ rfl⟩
  simp only [badDiv, ↓reduceIte, E.val, inv_val, equal_val, low_val, alu, bit_and, bit_or, hz]
  rfl

structure Compute where
  data : E
  fault : E := .k 0

def Compute.read (v : VmState) (q : Compute) : Option UInt64 :=
  if q.fault.val v = 0 then some (q.data.val v) else none

def word64 (ver : Version) (op : AluOp) (imm : Bool) (x y : E) : Compute :=
  let d := if imm && ver.enablePqr then low y else y
  match op with
  | .add => {data := .bin .add x y}
  | .sub => {data := if imm && ver.swapSubImm then .bin .sub y x else .bin .sub x y}
  | .mul => {data := .bin .mul x y}
  | .div => ⟨.bin .divu x d, inv d⟩
  | .mod => ⟨.bin .remu x d, inv d⟩
  | .sdiv => ⟨.bin .div x y, badDiv false x y⟩
  | .smod => ⟨.bin .rem x y, badDiv false x y⟩
  | .or => {data := .bin .or x y}
  | .and => {data := .bin .and x y}
  | .lsh => {data := .bin .sll x y}
  | .rsh => {data := .bin .srl x y}
  | .neg => {data := .bin .sub (.k 0) x}
  | .xor => {data := .bin .xor x y}
  | .mov => {data := y}
  | .arsh => {data := .bin .sra x y}
  | .uhmul => {data := .bin .mulhu x (if imm then low y else y)}
  | .shmul => {data := .bin .mulh x y}
  | .hor64 => {data := .bin .or x (.bin .sll (low y) (.k 32))}

private theorem safe {α : Type} (map : α → UInt64) (z o : Bool) (bad good : α) :
    (if (z || o) = false then some (map (if z then bad else good)) else none) =
    (if z then none else if o then none else some good).map map := by
  cases z <;> cases o <;> rfl

private theorem safe64 (z o : Bool) (bad good : UInt64) :
    (if (z || o) = false then some (if z then bad else good) else none) =
    (if z then none else if o then none else some good) := by
  cases z <;> cases o <;> rfl

theorem word64_ok (v : VmState) (ver : Version) (op : AluOp) (imm : Bool) (x y : E) :
    (word64 ver op imm x y).read v = evalAlu64 ver op imm (x.val v) (y.val v) := by
  cases op with
  | sub =>
    cases h : (imm && ver.swapSubImm) <;> simp only [word64, evalAlu64, h] <;> rfl
  | div | mod =>
    cases h : (imm && ver.enablePqr) <;>
      simp only [word64, Compute.read, evalAlu64, h, Bool.false_eq_true, ↓reduceIte, inv_val, bit_zero,
        E.val, alu, low, zext32] <;> split <;> simp_all
  | sdiv | smod =>
    simp only [word64, Compute.read, evalAlu64, bad64, bit_zero, E.val, alu, sdiv64Checked, smod64Checked, si]
    exact safe64 _ _ _ _
  | uhmul => cases imm <;> rfl
  | hor64 => simp only [word64, Compute.read, E.val, alu, evalAlu64, low, zext32, ↓reduceIte]; rfl
  | _ => rfl

def word32 (ver : Version) (op : AluOp) (imm : Bool) (x y : E) : Compute :=
  let ext (a : E) := if ver.explicitSignExt then low a else a
  match op with
  | .add => {data := ext (.bin .addw x y)}
  | .sub => {data := ext (if imm && ver.swapSubImm then .bin .subw y x else .bin .subw x y)}
  | .mul => {data := if ver.enablePqr then low (.bin .mulw x y) else ext (.bin .mulw x y)}
  | .div => ⟨low (.bin .divuw x y), inv (low y)⟩
  | .mod => ⟨low (.bin .remuw x y), inv (low y)⟩
  | .sdiv => ⟨low (.bin .divw x y), badDiv true x y⟩
  | .smod => ⟨low (.bin .remw x y), badDiv true x y⟩
  | .or => {data := low (.bin .or x y)}
  | .and => {data := low (.bin .and x y)}
  | .lsh => {data := low (.bin .sllw x y)}
  | .rsh => {data := low (.bin .srlw x y)}
  | .neg => {data := low (.bin .subw (.k 0) x)}
  | .xor => {data := low (.bin .xor x y)}
  | .mov => {data := if !imm && ver.explicitSignExt then signed y else low y}
  | .arsh => {data := low (.bin .sraw x y)}
  | .uhmul | .shmul | .hor64 => ⟨.k 0, .k 1⟩

theorem eq_zero32 (a : UInt32) : (a.toUInt64 == 0) = (a == 0) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, ← UInt64.toNat_inj, ← UInt32.toNat_inj, UInt32.toNat_toUInt64]
  rfl

theorem word32_ok (v : VmState) (ver : Version) (op : AluOp) (imm : Bool) (x y : E) :
    (word32 ver op imm x y).read v = evalAlu32 ver op imm (x.val v) (y.val v) := by
  cases op with
  | sdiv | smod =>
    simp only [word32, Compute.read, evalAlu32, bad32, bit_zero, low_val, E.val, alu,
      wx_low, sdiv32Checked, smod32Checked, sw]
    exact safe UInt32.toUInt64 _ _ _ _
  | div | mod =>
    simp only [word32, Compute.read, evalAlu32, inv_val, bit_zero, low_val, E.val, alu, wx_low, eq_zero32]
    split <;> simp_all
  | add | sub | mul | mov =>
    simp only [word32, Compute.read, evalAlu32, E.val, ↓reduceIte]
    repeat' split
    all_goals simp only [low_val, signed_val, E.val, alu, wx_low] <;> rfl
  | _ =>
    simp only [word32, Compute.read, evalAlu32, low_val, E.val, alu, wx_low, UInt64.toUInt32_and,
      UInt64.toUInt32_or, UInt64.toUInt32_xor] <;> rfl

#trjitt_verify_axioms word32_ok
#trjitt_verify_axioms word64_ok

def swap32 (x : E) : E :=
  let a := E.bin .sll (.bin .and x (.k 0xff)) (.k 24)
  let b := E.bin .sll (.bin .and x (.k 0xff00)) (.k 8)
  let c := E.bin .srl (.bin .and x (.k 0xff0000)) (.k 8)
  let d := E.bin .srl (.bin .and x (.k 0xff000000)) (.k 24)
  .bin .or (.bin .or (.bin .or a b) c) d

def endian (k : EndianKind) (x : E) : E :=
  match k with
  | .le16 => .bin .and x (.k 65535)
  | .le32 => low x
  | .le64 => x
  | .be16 => .bin .or (.bin .sll (.bin .and x (.k 255)) (.k 8))
      (.bin .srl (.bin .and x (.k 0xff00)) (.k 8))
  | .be32 => swap32 x
  | .be64 => .bin .or (.bin .sll (swap32 (low x)) (.k 32)) (swap32 (.bin .srl x (.k 32)))

theorem swap32_ok (v : VmState) (x : E) : (swap32 x).val v = bswap32 (x.val v) := by
  simp only [swap32, bswap32, E.val, alu]
  rfl

theorem endian_ok (v : VmState) (k : EndianKind) (x : E) :
    (endian k x).val v = evalEndian k (x.val v) := by
  cases k <;> simp only [endian, evalEndian, E.val, swap32_ok, alu, bswap16, bswap64, low] <;> rfl

theorem maskL (x y : UInt64) : alu .sll x y = x <<< y := by
  apply UInt64.eq_of_toBitVec_eq
  rw [alu, uint64_shl_and63_toBitVec, UInt64.toBitVec_shiftLeft, BitVec.toNat_setWidth]
  congr 1
  rw [BitVec.toNat_umod, show (64 : BitVec 64).toNat = 64 from rfl]
  omega

theorem maskR (x y : UInt64) : alu .srl x y = x >>> y := by
  apply UInt64.eq_of_toBitVec_eq
  rw [alu, uint64_shr_and63_toBitVec, UInt64.toBitVec_shiftRight, BitVec.toNat_setWidth]
  congr 1
  rw [BitVec.toNat_umod, show (64 : BitVec 64).toNat = 64 from rfl]
  omega

#trjitt_verify_axioms endian_ok

end Trjitt.Backend.Rv64

/-! Lowering a terminal operation. The proof erases only the window cache,
    the short-fuel continuation and the fields the return ABI does not read.
    Fuel truncation is handled by the shared segment simulation. -/

namespace Trjitt.Backend.Rv64
open Trjitt.Sbpf Trjitt.Ir BitVecBridges

def result : PackedStepOutcome → Answer
  | .cont s | .contSpan _ s _ => .go s.vm s.coldMidBlock
  | .halt k v | .haltSpan _ k v _ => halt k v

def norm (p : PackedIrProg) : Answer → Answer
  | .go u cold => .go u (cold && !p.isLeader u.pc)
  | a => a

def run (p : PackedIrProg) (sys : SyscallHandler) (link : Links) (v : VmState) (q : Tree) :=
  norm p (q.run (env p.cfg sys link) v [])

variable {p : PackedIrProg} {sys : SyscallHandler} {v : VmState} {link : Links}

def send (i : Nat) (xs : List E) (h : 3 ≤ i ∧ i < 2^32 := by decide) : Tree :=
  xs.foldl (fun t x => Tree.arg x t) (.done i.toUInt32 (by
    rw [UInt32.le_iff_toNat_le, Nat.toUInt32, UInt32.toNat_ofNat', Nat.mod_eq_of_lt h.2]
    exact h.1))

theorem send_run (i : Nat) (xs : List E) (h) :
    run p sys link v (send i xs h) = norm p (service p.cfg sys i (xs.map (E.val v)) v) := by
  have fold (t : Tree) (ys : List E) (l : List UInt64) (e : Env) :
      Tree.run e v l (ys.foldl (fun q x => Tree.arg x q) t) =
      Tree.run e v (ys.map (E.val v) ++ l) t := by
    induction ys generalizing t with
    | nil => rfl
    | cons x ys ih => rw [List.foldl_cons, ih]; rfl
  rw [run, send, fold, List.append_nil, Tree.run, env]
  simp only [Nat.toUInt32, UInt32.toNat_ofNat', Nat.mod_eq_of_lt h.2]

theorem branch_run (x : E) (y z : Tree) :
    run p sys link v (.br x y z) =
      if x.val v = 0 then run p sys link v z else run p sys link v y := by
  unfold run
  rw [Tree.run]
  split <;> rfl

theorem bit_branch {x : E} {b : Bool} (h : x.val v = bit b) (y z : Tree) :
    run p sys link v (.br x y z) =
      if b then run p sys link v y else run p sys link v z := by
  rw [branch_run, h]; cases b <;> rfl

theorem bool_word (b : Bool) : (bit b != 0) = b := by cases b <;> rfl
theorem reg_word (r : Reg) : r.toUInt64.toUInt8 = r := by apply UInt8.toNat_inj.mp; simp
theorem imm_word (r : UInt32) : r.toUInt64.toUInt32 = r := by
  apply UInt32.toNat_inj.mp
  rw [UInt64.toNat_toUInt32, UInt32.toNat_toUInt64]
  exact Nat.mod_eq_of_lt r.toNat_lt

theorem nat_word {i : Nat} (hi : i < 2^64) : i.toUInt64.toNat = i :=
  UInt64.toNat_ofNat'.trans (Nat.mod_eq_of_lt hi)

def debit (cost : Nat) : E := .bin .sub .cu (.k (Int64.ofInt cost).toUInt64)
def pcArg (n : Nat) := E.k n.toUInt64
def flag (c : Bool) := E.k (bit c)
def rn (d : Reg) := E.k d.toUInt64
def advance (meter : E) (n : Nat) (cold : Bool) : Tree := send 3 [meter, pcArg n, flag cold]
def save (meter : E) (n : Nat) (cold : Bool) (d : Reg) (x : E) : Tree :=
  send 4 [meter, pcArg n, flag cold, rn d, x]
def save2 (meter : E) (n : Nat) (d : Reg) (x : E) (b : Reg) (y : E) : Tree :=
  send 5 [meter, pcArg n, rn d, x, rn b, y]
def fail (meter : E) (k : ExitCode) : Tree := send 6 [meter, .k k.toUInt32.toUInt64]
def spent := fail (.k 0) .outOfCompute

theorem debit_val (i : Nat) : (debit i).val v = (v.cu - Int64.ofInt i).toUInt64 := rfl
theorem debit_one : (debit 1).val v = (v.cu - 1).toUInt64 := rfl
theorem debit_two : (debit 2).val v = (v.cu - 2).toUInt64 := rfl

theorem advance_run {n : Nat} (hn : n < 2^64) (meter : E) (cold : Bool) :
    run p sys link v (advance meter n cold) =
      .go {v with cu := (meter.val v).toInt64, pc := n} (cold && !p.isLeader n) := by
  simp only [advance, send_run, List.map_cons, List.map_nil, pcArg, flag, E.val, service, nat_word hn, bool_word, norm]

theorem save_run {n : Nat} (hn : n < 2^64) (meter : E) (cold : Bool) (d : Reg) (x : E) :
    run p sys link v (save meter n cold d x) =
      .go {v.setReg d (x.val v) with cu := (meter.val v).toInt64, pc := n} (cold && !p.isLeader n) := by
  simp only [save, send_run, List.map_cons, List.map_nil, pcArg, flag, rn, E.val, service,
    reg_word, nat_word hn, bool_word, norm]

theorem save2_run {n : Nat} (hn : n < 2^64) (meter : E) (d : Reg) (x : E) (b : Reg) (y : E) :
    run p sys link v (save2 meter n d x b y) =
      .go {(v.setReg d (x.val v)).setReg b (y.val v) with cu := (meter.val v).toInt64, pc := n} false := by
  simp only [save2, send_run, List.map_cons, List.map_nil, pcArg, rn, E.val, service,
    reg_word, nat_word hn, norm, Bool.false_and]

theorem fail_run (meter : E) (k : ExitCode) :
    run p sys link v (fail meter k) = fault k (meter.val v).toInt64 v.pc := by
  simp only [fail, send_run, List.map_cons, List.map_nil, service, E.val, imm_word, norm]
  cases k <;> rfl

def priced (cost : Nat) (body : Tree) : Tree :=
  .br (.bin .slt .cu (.k (Int64.ofInt (Nat.max 1 cost : Nat)).toUInt64)) spent body

theorem price_run {cost : Nat} (h : cost < 256) (body : Tree) :
    run p sys link v (priced cost body) =
      if v.cu.toInt < (Nat.max 1 cost : Nat) then emptyBudget else run p sys link v body := by
  let c := Nat.max 1 cost
  have i : (Int64.ofInt (c : Int)).toInt = c := Int64.toInt_ofInt_of_le (by omega) (by change ((max 1 cost : Nat) : Int) < 2^63; omega)
  have htest : (E.bin .slt .cu (.k (Int64.ofInt (c : Int)).toUInt64)).val v =
      bit (decide (v.cu.toInt < (c : Int))) := by
    rw [E.val, slt_bit]
    change bit (decide (v.cu < Int64.ofInt _)) = _
    simp only [Int64.lt_iff_toInt_lt, i]
  rw [priced, bit_branch htest, spent, fail_run]
  simp only [decide_eq_true_eq]
  rfl

theorem result_cond (s : PackedIrState) (cost : Nat) (f : Nat → Nat) (next : PackedIrState) :
    result (stepMacroCond s cost f next) =
      if s.vm.cu.toInt < (Nat.max 1 cost : Nat) then emptyBudget else .go next.vm next.coldMidBlock := by
  unfold stepMacroCond
  dsimp only
  split <;> split <;> rfl

theorem result_fault (s : PackedIrState) (i : Nat) (k : ExitCode) (u : VmState) (f : Nat → GuestMem) :
    result (stepMacroFaultAt s i k u f) =
      if s.vm.cu.toInt < ((i+1 : Nat) : Int) then emptyBudget else halt k u := by
  unfold stepMacroFaultAt
  dsimp only
  split <;> split <;> rfl

theorem cost_lt (x : UInt8) : decodeMacroCu x < 256 := by
  unfold decodeMacroCu
  split
  · decide
  · exact x.toNat_lt

theorem span_lt (x : UInt8) : macroSpan x < 256 := by
  unfold macroSpan
  split
  · decide
  · exact x.toNat_lt

def constantZero : E → Bool
  | .k x => x == 0
  | _ => false

theorem value_zero {x : E} (h : constantZero x = true) : x.val v = 0 := by
  cases x <;> simp [constantZero, E.val] at *
  assumption

def checked (q : Compute) (ok : E → Tree) : Tree :=
  if constantZero q.fault then ok q.data else .br q.fault (fail (debit 1) .divByZeroOrOverflow) (ok q.data)

theorem checked_run (q : Compute) (ok : E → Tree) (g : UInt64 → Answer)
    (hk : ∀ x, run p sys link v (ok x) = g (x.val v)) :
    run p sys link v (checked q ok) =
      match q.read v with
      | none => fault .divByZeroOrOverflow (v.cu - 1) v.pc
      | some x => g x := by
  unfold checked
  split
  · rename_i h
    rw [hk, Compute.read, ite_eq_left (value_zero h)]
  · rw [branch_run, hk, fail_run, Compute.read]
    split <;> rfl

def put (n cost : Nat) (d : Reg) (x : E) :=
  priced cost (save (debit cost) n false d x)

def put2 (n cost : Nat) (a : Reg) (x : E) (b : Reg) (y : E) :=
  priced cost (save2 (debit cost) n a x b y)

theorem put_run {n cost : Nat} (hn : n < 2^64) (hc : cost < 256) (d : Reg) (x : E) :
    run p sys link v (put n cost d x) =
      if v.cu.toInt < (Nat.max 1 cost : Nat) then emptyBudget else
      .go {v.setReg d (x.val v) with cu := v.cu - Int64.ofInt cost, pc := n} false := by
  rw [put, price_run hc, save_run hn]
  rfl

theorem put2_run {n cost : Nat} (hn : n < 2^64) (hc : cost < 256) (a : Reg) (x : E) (b : Reg) (y : E) :
    run p sys link v (put2 n cost a x b y) =
      if v.cu.toInt < (Nat.max 1 cost : Nat) then emptyBudget else
      .go {(v.setReg a (x.val v)).setReg b (y.val v) with cu := v.cu - Int64.ofInt cost, pc := n} false := by
  rw [put2, price_run hc, save2_run hn]
  rfl

def rot32 (x : E) (k : Nat) : E := low (.bin .or (.bin .sllw x (.k (k%32).toUInt64))
  (.bin .srlw x (.k ((32-k%32)%32).toUInt64)))

theorem rot32_val (x : E) (k : Nat) :
    (rot32 x k).val v = evalRotl32 (x.val v) k := by
  have m (n : Nat) : ((n%32).toUInt64.toUInt32 &&& 31) = UInt32.ofNat (n%32) := by
    apply UInt32.toNat_inj.mp
    rw [UInt32.toNat_and, UInt64.toNat_toUInt32, nat_word (by omega), UInt32.toNat_ofNat']
    change _ &&& (2 ^ 5 - 1) = _
    rw [Nat.and_two_pow_sub_one_eq_mod]
    omega
  simp only [rot32, low_val, E.val, alu, UInt64.toUInt32_or, wx_low, m, evalRotl32]

def baseAddr (r : Reg) (offset : Int) : E := .bin .add (.reg r) (.k (sextInt64 offset))

theorem base_val (r : Reg) (off : Int) :
    (baseAddr r off).val v = v.getReg r + sextInt64 off := rfl

end Trjitt.Backend.Rv64

/-! Selection for fused macro operations, including both meter prices
    of conditional forms and the addresses of paired region accesses. -/

namespace Trjitt.Backend.Rv64
open Trjitt.Sbpf Trjitt.Ir BitVecBridges

def macroTree (p : PackedIrProg) (pc : Nat) (kind : MacroKind)
    (sp ct0 cf0 d a b c : UInt8) (u w : UInt32) : Tree :=
  let n := pc + macroSpan sp
  let ct := decodeMacroCu ct0
  let cf := decodeMacroCu cf0
  let x := E.reg a
  let y := E.reg b
  let cmp (r : Reg) := cmp64 (jmpCondOfU8 (u &&& 255).toUInt8) x
    (if (u >>> 8) &&& 1 == 1 then .k (sext32To64 (Int32.ofUInt32 w)) else .reg r)
  let choose (z t f : E) := Tree.br z (put n ct d t) (put n cf d f)
  let bad := fail (debit 1) .accessViolation
  match kind with
  | .rot64Imm =>
    let k := u.toNat % 64
    put n ct d (.bin .or (.bin .sll x (.k k.toUInt64)) (.bin .srl x (.k ((64-k)%64).toUInt64)))
  | .rot32Imm => put n ct d (rot32 x u.toNat)
  | .csel64 => choose (cmp ((u >>> 16) &&& 255).toUInt8) y (.reg c)
  | .boolCset64 =>
    let invert := (u >>> 16) &&& 1 == 1
    choose (cmp b) (flag (!invert)) (flag invert)
  | .satSub64 => choose (cmp64 .ge x y) (.bin .sub x y) (.k 0)
  | .uMin64 => choose (cmp64 .lt x y) x y
  | .uMax64 => choose (cmp64 .gt x y) x y
  | .zextShift64 =>
    put n ct d (match u with
      | 8 => .bin .and x (.k 0xff)
      | 16 => .bin .and x (.k 0xffff)
      | _ => low x)
  | .sextShift64 =>
    let sh := E.k (64-u.toNat).toUInt64
    put n ct d (.bin .sra (.bin .sll x sh) sh)
  | .ubfx64 =>
    put n ct d (.bin .and (.bin .srl x (.k u.toNat.toUInt64)) (.k ((1 <<< w.toNat.toUInt64) - 1)))
  | .shiftAdd64 => put n ct d (.bin .add x (.bin .sll y (.k u.toNat.toUInt64)))
  | .leaImm64 => put n ct d (.bin .add x (.k (sext32To64 (Int32.ofUInt32 u))))
  | .u128Add =>
    let l := E.bin .add (.reg d) y
    let h := E.bin .add x (.reg c)
    .br (cmp64 .ge l y) (put2 n ct d l a (.bin .add h (.k 0))) (put2 n cf d l a (.bin .add h (.k 1)))
  | .u128Sub =>
    let l := E.bin .sub (.reg d) y
    let h := E.bin .sub x (.reg c)
    .br (cmp64 .ge (.reg d) y) (put2 n ct d l a (.bin .sub h (.k 0))) (put2 n cf d l a (.bin .sub h (.k 1)))
  | .constUdiv64 =>
    let den := if ((u >>> 1) &&& 1) == 1 then w.toUInt64 else sext32To64 (Int32.ofUInt32 w)
    if den == 0 then fail (debit 1) .divByZeroOrOverflow
    else put n ct d (if u &&& 1 == 1 then .bin .remu (.reg d) (.k den) else .bin .divu (.reg d) (.k den))
  | .constUdiv32 =>
    if w == 0 then fail (debit 1) .divByZeroOrOverflow
    else put n ct d (low (if u &&& 1 == 1 then .bin .remuw (.reg d) (.k w.toUInt64)
      else .bin .divuw (.reg d) (.k w.toUInt64)))
  | .winLoadPair64 =>
    match p.getSlot (pc+1) with
    | .fastWinLoad _ .b8 _ r o _ =>
      send 13 [debit 1, debit 2, baseAddr r (o.toInt - 8), baseAddr r o.toInt, rn a, rn b, pcArg n]
    | _ => bad
  | .winStorePair64 =>
    match p.getSlot (pc+1) with
    | .fastWinStoreReg _ .b8 r _ o _ =>
      send 14 [debit 1, debit 2, baseAddr r (o.toInt - 8), baseAddr r o.toInt, x, y, pcArg n]
    | _ => bad
  | .pubkeyEqBranch =>
    match p.getSlot (pc+3), p.getSlot (pc+1) with
    | .fastWinLoad _ .b8 _ ra oa _, .fastWinLoad _ .b8 _ rb ob _ =>
      let tgt := ((pc : Int) + (macroSpan sp : Int) + (Int16.ofUInt16 w.toUInt16).toInt).toNat
      send 15 [baseAddr ra (oa.toInt - 8), baseAddr rb ob.toInt, flag (b != 0),
        pcArg tgt, pcArg n, pcArg ct, pcArg cf, debit ct, debit cf]
    | _, _ => bad

variable {p : PackedIrProg} {sys : SyscallHandler} {v : VmState} {link : Links}

theorem cmp_run (cond : JmpCond) (x y : E) (t f : Tree) :
    run p sys link v (.br (cmp64 cond x y) t f) =
    if evalJcc64 cond (x.val v) (y.val v) then run p sys link v t else run p sys link v f :=
  bit_branch (cmp64_val ..) _ _

theorem get_none (i : UInt8) : PackedIrState.getWin {vm := v} i = none := by
  unfold PackedIrState.getWin; split <;> rfl

theorem norm_fault (k : ExitCode) (c : Int64) (i : Nat) : norm p (fault k c i) = fault k c i := rfl
theorem norm_go (u : VmState) : norm p (.go u false) = .go u false := rfl

theorem pair_read_ok {d a b c sp ct cf : UInt8} {u w : UInt32}
    (hn : v.pc + macroSpan sp < 2^64)
    (ht : TailOk p v.pc (.macroOp .winLoadPair64 sp ct cf d a b c u w)) :
    run p sys link v (macroTree p v.pc .winLoadPair64 sp ct cf d a b c u w) =
    result (stepMacroOp p {vm := v} .winLoadPair64 sp ct cf d a b c u w) := by
  obtain ⟨⟨rfl, rfl, rfl⟩, r, o, g, h, _⟩ := ht
  simp only [macroTree, h, send_run, List.map_cons, List.map_nil, base_val, rn, pcArg, E.val, reg_word,
    debit_one, debit_two, service, nat_word hn, readPair, stepMacroOp, get_none, ite_self,
    result_fault]
  split <;> simp only [*]
  · rfl
  · split
    · rfl
    · rename_i hcu
      split <;> simp only [*, result_fault]
      · rw [ite_eq_right (show ¬v.cu.toInt < ((1 + 1 : Nat) : Int) from hcu)]; rfl
      · rfl

theorem pair_write_ok {d a b c sp ct cf : UInt8} {u w : UInt32}
    (hn : v.pc + macroSpan sp < 2^64)
    (ht : TailOk p v.pc (.macroOp .winStorePair64 sp ct cf d a b c u w)) :
    run p sys link v (macroTree p v.pc .winStorePair64 sp ct cf d a b c u w) =
    result (stepMacroOp p {vm := v} .winStorePair64 sp ct cf d a b c u w) := by
  obtain ⟨⟨rfl, rfl, rfl⟩, r, o, g, h, _⟩ := ht
  simp only [macroTree, h, send_run, List.map_cons, List.map_nil, base_val, pcArg, E.val, debit_one, debit_two,
    service, nat_word hn, writePair, stepMacroOp, get_none, ite_self, stepWinStorePairCold, result_fault]
  split <;> simp only [*]
  · rfl
  · split
    · rfl
    · rename_i hcu
      split <;> simp only [*, result_fault]
      · rw [ite_eq_right (show ¬v.cu.toInt < ((1 + 1 : Nat) : Int) from hcu)]; rfl
      · rfl

theorem pub_ok {d a b c sp ct cf : UInt8} {u w : UInt32}
    (hpc : v.pc < 2^23) (hn : v.pc + macroSpan sp < 2^64)
    (ht : TailOk p v.pc (.macroOp .pubkeyEqBranch sp ct cf d a b c u w)) :
    run p sys link v (macroTree p v.pc .pubkeyEqBranch sp ct cf d a b c u w) =
    result (stepMacroOp p {vm := v} .pubkeyEqBranch sp ct cf d a b c u w) := by
  obtain ⟨_, ra, rb, _, _, _, _, _, oa, ob, _, _, h1, _, h3, _⟩ := ht
  have target : ((v.pc : Int) + (macroSpan sp : Int) + (Int16.ofUInt16 w.toUInt16).toInt).toNat < 2^64 := by
    have := (Int16.ofUInt16 w.toUInt16).toInt_lt
    have := span_lt sp
    omega
  have small (i : UInt8) : decodeMacroCu i < 2^64 := Nat.lt_trans (cost_lt i) (by decide)
  simp only [macroTree, h1, h3, send_run, List.map_cons, List.map_nil, base_val, flag, pcArg, E.val, bool_word,
    debit_val, service, nat_word target, nat_word hn, nat_word (small ct), nat_word (small cf), memCompare,
    stepMacroOp, get_none, ite_self, result_fault, result_cond]
  split <;> simp only [*, result_cond, result_fault]
  · repeat' first | rfl | split
  all_goals unfold accessAt; split <;> rfl

set_option maxHeartbeats 1000000 in
theorem macro_ok {d a b c sp ct cf : UInt8} {u w : UInt32} (kind : MacroKind)
    (hpc : v.pc < 2^23)
    (ht : TailOk p v.pc (.macroOp kind sp ct cf d a b c u w)) :
    run p sys link v (macroTree p v.pc kind sp ct cf d a b c u w) =
    result (stepMacroOp p {vm := v} kind sp ct cf d a b c u w) := by
  have hn : v.pc + macroSpan sp < 2^64 := by have := span_lt sp; omega
  cases kind with
  | winLoadPair64 => exact pair_read_ok hn ht
  | winStorePair64 => exact pair_write_ok hn ht
  | pubkeyEqBranch => exact pub_ok hpc hn ht
  | rot64Imm | sextShift64 | ubfx64 | shiftAdd64 =>
    simp only [macroTree, put_run hn (cost_lt ct), stepMacroOp, stepMacroFixed, result_cond, E.val, maskL, maskR]
    rfl
  | rot32Imm =>
    simp only [macroTree, put_run hn (cost_lt ct), stepMacroOp, stepMacroFixed, result_cond, rot32_val, E.val]
    rfl
  | leaImm64 =>
    simp only [macroTree, put_run hn (cost_lt ct), stepMacroOp, stepMacroFixed, result_cond]
    rfl
  | zextShift64 =>
    simp only [macroTree, put_run hn (cost_lt ct), stepMacroOp, stepMacroFixed, result_cond]
    split <;> (try simp only [*]) <;> first | rfl | (split <;> first | rfl | contradiction | (split <;> first | rfl | contradiction))
  | constUdiv64 | constUdiv32 =>
    simp only [macroTree, stepMacroOp, stepMacroFixed]
    all_goals
      try (cases he : ((u >>> 1) &&& 1 == 1) <;> simp only [Bool.false_eq_true, ↓reduceIte])
    all_goals
      split
      · rw [fail_run]; rfl
      · rename_i hd
        rw [put_run hn (cost_lt ct), result_cond]
        cases hm : (u &&& 1 == 1) <;>
          simp only [Bool.false_eq_true, ↓reduceIte, low_val, E.val, alu, wx_low, imm_word, hd] <;> rfl
  | csel64 | boolCset64 =>
    simp only [macroTree, cmp_run, put_run hn (cost_lt ct), put_run hn (cost_lt cf),
      stepMacroOp, result_cond, E.val]
    split <;> simp only [E.val] <;> split
    all_goals
      rename_i h
      first
      | (simp only [h, ↓reduceIte]; first | rfl | (cases ((u >>> 16) &&& 1 == 1) <;> rfl))
      | (have hb := Bool.eq_false_iff.mpr h
         simp only [hb, Bool.false_eq_true, ↓reduceIte]
         first | rfl | (cases ((u >>> 16) &&& 1 == 1) <;> rfl))
  | satSub64 | uMin64 | uMax64 | u128Add | u128Sub =>
    simp only [macroTree, cmp_run, put_run hn (cost_lt ct), put_run hn (cost_lt cf),
      put2_run hn (cost_lt ct), put2_run hn (cost_lt cf), stepMacroOp, result_cond,
      E.val, evalJcc64, evalSatSub64, alu, decide_eq_true_eq]
    split <;> rename_i h
    all_goals
      first
      | (have g := of_decide_eq_true h; simp only [g, ↓reduceIte] <;> rfl)
      | (have g := mt decide_eq_true h; simp only [g, ↓reduceIte] <;> rfl)
      | (simp only [h, ↓reduceIte]; rfl)
      | (have g := Bool.eq_false_iff.mpr h; simp only [g, Bool.false_eq_true, ↓reduceIte]; rfl)

#trjitt_verify_axioms macro_ok
end Trjitt.Backend.Rv64

/-! Single slot lowering. A cold copy can be entered by an indirect call
    inside an optimized region. Its source word is decoded at compile time. -/

namespace Trjitt.Backend.Rv64
open Trjitt.Sbpf Trjitt.Ir

def condTree (w : Bool) (cond : JmpCond) (x y : E) (t f : Nat) (k : Nat → Tree) : Tree :=
  .br (compareE w cond x y) (k t) (k f)

def aluTree (w : Bool) (ver : Version) (op : AluOp) (imm : Bool) (d : Reg) (y : E) : Compute :=
  if w then word32 ver op imm (.reg d) y else word64 ver op imm (.reg d) y

def immE (i : Int32) := E.k (sext32To64 i)

def fusedTree (p : PackedIrProg) (pc : Nat) (w imm : Bool) (op : AluOp) (cond : JmpCond)
    (d r : Reg) (off : Int16) (i j : Int32) : Tree :=
  checked (aluTree w p.version op imm d (if imm then immE i else .reg r)) fun x =>
    priced 2 (condTree w cond x (immE j) (jumpTargetPc (pc+1) off) (pc+2) fun n =>
      if fusedWritesDst op then save (debit 2) n false d x else advance (debit 2) n false)

def loadTree (cold : Bool) (w : MemWidth) (d r : Reg) (o : Int16) :=
  send 7 [debit 1, flag cold, .k w.bytes, baseAddr r o.toInt, rn d]
def storeTree (cold : Bool) (w : MemWidth) (r : Reg) (o : Int16) (x : E) :=
  send 8 [debit 1, flag cold, .k w.bytes, baseAddr r o.toInt, x]

def framePtr (p : PackedIrProg) := E.bin .add (.reg 10) (.k (callFrameBump p.version p.cfg))

def indirect (p : PackedIrProg) (r : Reg) :=
  let base := E.k p.cfg.textVaddr
  let dst := E.bin .divu (.bin .sub (.reg r) base) (.k 8)
  let valid := E.bin .and (cmp64 .ge (.reg r) base) (cmp64 .lt dst (pcArg p.numSlots))
  send 10 [debit 1, valid, dst, framePtr p]

def select (p : PackedIrProg) (pc : Nat) (cold : Bool) : IrOpView → Tree
  | .empty | .checkedWindow .. => fail (debit 1) .invalidCallTarget
  | .alu64Imm op d i => checked (word64 p.version op true (.reg d) (immE i)) (save (debit 1) (pc+1) cold d)
  | .alu64Reg op d r => checked (word64 p.version op false (.reg d) (.reg r)) (save (debit 1) (pc+1) cold d)
  | .alu32Imm op d i => checked (word32 p.version op true (.reg d) (immE i)) (save (debit 1) (pc+1) cold d)
  | .alu32Reg op d r => checked (word32 p.version op false (.reg d) (.reg r)) (save (debit 1) (pc+1) cold d)
  | .endian k d => save (debit 1) (pc+1) cold d (endian k (.reg d))
  | .lddw d i => save (debit 1) (pc+2) cold d (.k i)
  | .ldx w d r o | .fastWinLoad _ w d r o _ => loadTree cold w d r o
  | .fastFrameLoad w d o => loadTree cold w d 10 o
  | .stx w r s o | .fastWinStoreReg _ w r s o _ => storeTree cold w r o (.reg s)
  | .stImm w r o i | .fastWinStoreImm _ w r o _ i => storeTree cold w r o (immE i)
  | .fastFrameStoreReg w s o => storeTree cold w 10 o (.reg s)
  | .fastFrameStoreImm w o i => storeTree cold w 10 o (immE i)
  | .ja o => advance (debit 1) (jumpTargetPc pc o) cold
  | .jcc64Imm k d o i => .br (cmp64 k (.reg d) (immE i))
      (advance (debit 1) (jumpTargetPc pc o) cold) (advance (debit 1) (pc+1) cold)
  | .jcc64Reg k d r o => .br (cmp64 k (.reg d) (.reg r))
      (advance (debit 1) (jumpTargetPc pc o) cold) (advance (debit 1) (pc+1) cold)
  | .jcc32Imm k d o i => .br (cmp32 k (.reg d) (immE i))
      (advance (debit 1) (jumpTargetPc pc o) cold) (advance (debit 1) (pc+1) cold)
  | .jcc32Reg k d r o => .br (cmp32 k (.reg d) (.reg r))
      (advance (debit 1) (jumpTargetPc pc o) cold) (advance (debit 1) (pc+1) cold)
  | .callImm t =>
    if t.toNat ≥ p.numSlots || p.getSlot t.toNat == .empty then fail (debit 1) .invalidCallTarget
    else send 9 [debit 1, flag cold, .k t.toUInt64, framePtr p]
  | .callReg r => indirect p r
  | .exit => send 11 [debit 1, flag cold]
  | .callSyscall h => send 12 [debit 1, flag cold, .k h.toUInt64]
  | .nop c =>
    let k := Nat.max 1 c.toNat
    priced k (advance (debit k) (pc+1) cold)
  | .frameBump i => save (debit 1) (pc+1) cold 10 (.bin .add (.reg 10) (immE i))
  | .fusedCmpBranch w j op k d r o i b => fusedTree p pc w j op k d r o i b
  | .macroOp k sp ct cf d a b c u w => macroTree p pc k sp ct cf d a b c u w

variable {p : PackedIrProg} {sys : SyscallHandler} {v : VmState} {link : Links}

theorem jump_bound {n : Nat} (h : n < 2^24) (o : Int16) : jumpTargetPc n o < 2^64 := by
  unfold jumpTargetPc
  have := o.toInt_lt
  omega

theorem checked_save (q : Compute) (cold : Bool) (d : Reg) (h : v.pc+1 < 2^64) :
    run p sys link v (checked q (save (debit 1) (v.pc+1) cold d)) =
      match q.read v with
      | none => fault .divByZeroOrOverflow (v.cu - 1) v.pc
      | some x => .go {v.setReg d x with cu := v.cu - 1, pc := v.pc+1}
          (cold && !p.isLeader (v.pc+1)) := by
  exact checked_run _ _ (fun x => .go {v.setReg d x with cu := v.cu - 1, pc := v.pc+1}
    (cold && !p.isLeader (v.pc+1))) (fun x => save_run h _ _ _ _)

theorem cmp32_run (cond : JmpCond) (x y : E) (t f : Tree) :
    run p sys link v (.br (cmp32 cond x y) t f) =
    if evalJcc32 cond (x.val v) (y.val v) then run p sys link v t else run p sys link v f :=
  bit_branch (cmp32_val ..) _ _

theorem div_eight (x : UInt64) : (alu .divu x 8).toNat = x.toNat / 8 := by
  rw [alu, ite_eq_right (by decide), UInt64.toNat_div]
  rfl

theorem ind_ok (r : Reg) (cold : Bool) (hs : p.numSlots < 2^23) :
    run p sys link v (indirect p r) = result (stepOpView p sys (.callReg r) {vm := v} cold) := by
  have hp : p.numSlots < 2^64 := by omega
  simp only [indirect, send_run, List.map_cons, List.map_nil, E.val, pcArg, cmp64_val, evalJcc64,
    framePtr, service, debit_one, stepOpView, IrOpView.slotSpan]
  rw [show ∀ a b, alu .and a b = a &&& b from fun _ _ => rfl, bit_and]
  simp only [bit_zero, Bool.and_eq_false_imp, decide_eq_false_iff_not, decide_eq_true_eq, UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le, GE.ge, div_eight, nat_word hp,
    show ∀ a b, alu .sub a b = a - b from fun _ _ => rfl]
  by_cases hd : v.frames.size+1 ≥ p.cfg.maxCallDepth
  · simp only [hd, ↓reduceIte]; rfl
  simp only [hd, ↓reduceIte, enter]
  have get : VmState.getReg {v with cu := v.cu - 1} r = v.getReg r := rfl
  simp only [get, UInt64.lt_iff_toNat_lt, GE.ge, Nat.not_le, Nat.not_lt]
  repeat' first | rfl | omega | split

theorem predec (x : Reg) : VmState.getReg {v with cu := v.cu - 1} x = v.getReg x := rfl

theorem norm_halt (k : ExitCode) (u : VmState) : norm p (halt k u) = halt k u := by
  unfold halt; split <;> rfl

theorem io_ok (cold : Bool) (op : IrOpView) (hs : p.numSlots < 2^23)
    (io : op.isCall = true ∨ op = .exit) :
    run p sys link v (select p v.pc cold op) = result (stepOpView p sys op {vm := v} cold) := by
  cases op with
  | callReg r => exact ind_ok r cold hs
  | callImm t =>
    simp only [select, stepOpView, IrOpView.slotSpan]
    split
    · rw [fail_run]; rfl
    · simp only [send_run, List.map_cons, List.map_nil, E.val, flag, bool_word, framePtr,
        service, UInt32.toNat_toUInt64, enter]
      split <;> rfl
  | exit =>
    simp only [select, stepOpView, send_run, List.map_cons, List.map_nil, E.val, flag, bool_word, service, leave]
    split <;> rfl
  | callSyscall hash =>
    simp only [select, stepOpView, IrOpView.slotSpan, send_run, List.map_cons, List.map_nil, E.val, flag,
      bool_word, service, imm_word, debit_one, show ∀ x : Int64, x.toUInt64.toInt64 = x from fun _ => rfl]
    cases sys hash {v with cu := v.cu - 1, pc := v.pc+1} with
    | cont => rfl
    | halt => exact norm_halt _ _
  | _ => simp [IrOpView.isCall] at io

theorem load_ok (cold : Bool) (w : MemWidth) (d r : Reg) (off : Int16) :
    run p sys link v (loadTree cold w d r off) =
    result (stepOpView p sys (.ldx w d r off) {vm := v} cold) := by
  simp only [loadTree, stepOpView, IrOpView.slotSpan, send_run, List.map_cons, List.map_nil, E.val,
    flag, rn, bool_word, reg_word, service, debit_one, base_val, width_bytes, predec]
  cases v.mem.loadWithCfg p.cfg w (v.getReg r + sextInt64 off.toInt) <;> rfl

theorem write_ok (cold : Bool) (w : MemWidth) (r : Reg) (off : Int16) (x : E) :
    run p sys link v (storeTree cold w r off x) =
      match v.mem.storeWithCfg p.cfg w (v.getReg r + sextInt64 off.toInt) (x.val v) with
      | none => fault .accessViolation (v.cu-1) v.pc
      | some u => .go {v with mem := u, pc := v.pc+1, cu := v.cu-1} (cold && !p.isLeader (v.pc+1)) := by
  simp only [storeTree, send_run, List.map_cons, List.map_nil, E.val, flag, bool_word,
    service, debit_one, base_val, width_bytes]
  split <;> first | rfl | (simp only [*]; rfl)

theorem alu_read (w : Bool) (ver : Version) (op : AluOp) (imm : Bool) (d r : Reg) (i : Int32) :
    (aluTree w ver op imm d (if imm then immE i else .reg r)).read v =
    let b := if imm then sext32To64 i else v.getReg r
    if w then evalAlu32 ver op imm (v.getReg d) b else evalAlu64 ver op imm (v.getReg d) b := by
  cases w <;> cases imm <;> first | exact word32_ok .. | exact word64_ok ..

theorem enough (h : ¬ v.cu ≤ 0) :
    v.cu.toInt < (Nat.max 1 2 : Nat) ↔ v.cu - 1 ≤ 0 := by
  exact (Trjitt.Ir.cu_two h).1.symm

def branchResult (v : VmState) (w : Bool) (op : AluOp) (k : JmpCond) (d : Reg)
    (o : Int16) (j : Int32) (x : UInt64) : Answer :=
  let b := if w then evalJcc32 k x (sext32To64 j) else evalJcc64 k x (sext32To64 j)
  if v.cu - 1 ≤ 0 then emptyBudget
  else .go {v with regs := if fusedWritesDst op then (v.setReg d x).regs else v.regs, cu := v.cu-2, pc := if b then jumpTargetPc (v.pc+1) o else v.pc+2} false

theorem fused_ok (w j : Bool) (op : AluOp) (k : JmpCond) (d r : Reg) (o : Int16) (i b : Int32)
    (h : ¬ v.cu ≤ 0) (hp : v.pc < 2^23) (cold : Bool) :
    run p sys link v (fusedTree p v.pc w j op k d r o i b) =
      result (stepOpView p sys (.fusedCmpBranch w j op k d r o i b) {vm := v} cold) := by
  rw [fusedTree, checked_run _ _ (branchResult v w op k d o b)]
  · rw [alu_read]
    simp only [stepOpView, IrOpView.slotSpan, predec]
    cases (if w then evalAlu32 p.version op j (v.getReg d) (if j then sext32To64 i else v.getReg r)
        else evalAlu64 p.version op j (v.getReg d) (if j then sext32To64 i else v.getReg r)) with
    | none => rfl
    | some x =>
      simp only [branchResult]
      split
      · rename_i he
        rw [(Trjitt.Ir.cu_two h).2.1 ((Trjitt.Ir.cu_two h).1.mp he)]
        rfl
      · rw [(Trjitt.Ir.cu_two h).2.2]; rfl
  · intro x
    rw [price_run (by decide), condTree, bit_branch (compare_val ..)]
    have ho := jump_bound (show v.pc+1 < 2^24 by omega) o
    have hn : v.pc+2 < 2^64 := by omega
    simp only [branchResult, enough h, immE, E.val]
    split
    · rfl
    · cases e : fusedWritesDst op <;>
        simp only [Bool.false_eq_true, ↓reduceIte, save_run hn, save_run ho, advance_run hn, advance_run ho]
      all_goals
        cases w <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> split <;> rfl

theorem no_gap_load (m : GuestMem) (cfg : AgaveConfig) (w : MemWidth) (a : UInt64)
    (hg : cfg.enableStackFrameGaps = false) : m.loadWithCfg cfg w a = m.load w a := by
  simp [GuestMem.loadWithCfg, hg]

theorem no_gap_store (m : GuestMem) (cfg : AgaveConfig) (w : MemWidth) (a b : UInt64)
    (hg : cfg.enableStackFrameGaps = false) : m.storeWithCfg cfg w a b = m.store w a b := by
  simp [GuestMem.storeWithCfg, hg]

set_option maxHeartbeats 900000 in
theorem select_ok (op : IrOpView) (cold : Bool) (hs : p.numSlots < 2^23) (hp : v.pc < 2^23)
    (h : ¬ v.cu ≤ 0) (hg : p.cfg.enableStackFrameGaps = false)
    (ht : TailOk p v.pc op) (hf : op.fits = true) :
    run p sys link v (select p v.pc cold op) = result (stepOpView p sys op {vm := v} cold) := by
  have hn : v.pc+1 < 2^64 := by omega
  have hj := jump_bound (show v.pc < 2^24 by omega)
  cases op with
  | empty => rw [select, fail_run]; rfl
  | checkedWindow => cases hf
  | alu64Imm | alu64Reg | alu32Imm | alu32Reg =>
    simp only [select, checked_save _ _ _ hn, word64_ok, word32_ok, immE, E.val,
      stepOpView, predec, IrOpView.slotSpan]
    split <;> simp only [*] <;> rfl
  | endian => rw [select, save_run hn, endian_ok]; rfl
  | lddw => rw [select, save_run (by omega)]; rfl
  | frameBump => rw [select, save_run hn]; rfl
  | ldx | fastFrameLoad => exact load_ok _ _ _ _ _
  | fastWinLoad =>
    rw [select, load_ok]
    simp only [stepOpView, get_none, hg, Bool.false_eq_true, ↓reduceIte, execFastWinLoad,
      no_gap_load _ _ _ _ hg, IrOpView.slotSpan]
  | stx | stImm | fastFrameStoreReg | fastFrameStoreImm | fastWinStoreReg | fastWinStoreImm =>
    simp only [select, write_ok, immE, E.val, stepOpView, get_none, hg, Bool.false_eq_true, ↓reduceIte,
      execFastWinStore, no_gap_store _ _ _ _ _ hg, IrOpView.slotSpan, predec]
    split <;> simp only [*] <;> rfl
  | ja => rw [select, advance_run (hj _)]; rfl
  | jcc64Imm | jcc64Reg | jcc32Imm | jcc32Reg =>
    simp only [select, cmp_run, cmp32_run, advance_run hn, advance_run (hj _),
      immE, E.val, stepOpView, predec, IrOpView.slotSpan]
    split <;> rename_i he <;> simp only [he, ↓reduceIte] <;> rfl
  | callImm | callSyscall | callReg => exact io_ok _ _ hs (.inl rfl)
  | exit => exact io_ok _ _ hs (.inr rfl)
  | nop k =>
    have kc : Nat.max 1 k.toNat < 256 := by change max 1 k.toNat < 256; have := k.toNat_lt; omega
    simp only [select, price_run kc, advance_run hn, stepOpView, stepMacroFixed, result_cond]
    rfl
  | fusedCmpBranch => exact fused_ok _ _ _ _ _ _ _ _ _ h hp cold
  | macroOp k => exact macro_ok k hp ht

#trjitt_verify_axioms select_ok
end Trjitt.Backend.Rv64

/-! Layout and linking. Each slot has two 32-bit byte offsets, hot first.
    A leader has one body and both links point at it. Indexing beyond the
    table yields offset zero, the metered execution-overrun stub. -/

namespace Trjitt.Backend.Rv64
open Trjitt.Sbpf Trjitt.Ir

def meterTree (body : Tree) :=
  Tree.br (.bin .slt (.k 0) .cu) body (fail .cu .outOfCompute)

def overrun := meterTree (fail (debit 1) .executionOverrun)

def rawTree (p : PackedIrProg) (i : Nat) : Tree :=
  if p.getSlot i == .empty then fail (debit 1) .invalidCallTarget
  else
    match decodeAtWithMode p.version p.rawText i p.version.staticSyscalls with
    | .ok op => select p i true (.ofInsn op)
    | .error _ => fail (debit 1) .invalidCallTarget

def slot (p : PackedIrProg) (i : Nat) (cold : Bool) : Tree :=
  if i ≥ p.numSlots then overrun
  else meterTree (if cold && !p.isLeader i then rawTree p i else select p i false (p.getSlot i))

variable {p : PackedIrProg} {sys : SyscallHandler} {v : VmState} {link : Links}

theorem meter_run (q : Tree) :
    run p sys link v (meterTree q) =
      if v.cu ≤ 0 then halt .outOfCompute v else run p sys link v q := by
  have g : (E.bin .slt (.k 0) .cu).val v = bit (decide (0 < v.cu)) := slt_bit _ _
  rw [meterTree, bit_branch g, fail_run]
  simp only [decide_eq_true_eq, Int64.lt_iff_toInt_lt, Int64.le_iff_toInt_le]
  split <;> split <;> first | rfl | omega

theorem slot_run (wf : TargetIrWf p) (cold : Bool) :
    run p sys link v (slot p v.pc cold) =
      result (stepPackedIr p sys {vm := v, coldMidBlock := cold}) := by
  unfold slot stepPackedIr
  dsimp only
  by_cases hc : v.cu ≤ 0
  · split <;> simp only [overrun, meter_run, hc, ↓reduceIte, result]
  rw [ite_eq_right hc]
  by_cases hp : v.pc ≥ p.numSlots
  · rw [ite_eq_left hp, overrun, meter_run, ite_eq_right hc, fail_run, ite_eq_left hp]
    rfl
  have hn := Nat.lt_of_not_ge hp
  have hlt := Nat.lt_trans hn wf.slots_lt
  simp only [hp, ↓reduceIte, meter_run, hc]
  split
  · rw [rawTree]
    split
    · rw [fail_run]; rfl
    · cases hx : decodeAtWithMode p.version p.rawText v.pc p.version.staticSyscalls with
      | error => rw [fail_run]; rfl
      | ok i =>
        have t : TailOk p v.pc (.ofInsn i) := by cases i <;> trivial
        have f : (IrOpView.ofInsn i).fits = true := by cases i <;> rfl
        rw [select_ok _ _ wf.slots_lt hlt hc wf.noGaps t f]
        cases i <;> rfl
  · exact select_ok _ _ wf.slots_lt hlt hc wf.noGaps (wf.tails _ hn) (wf.fits _ hn)

structure Block where
  cold : Words
  hot : Words

def block (p : PackedIrProg) (i : Nat) : Block :=
  ⟨if p.isLeader i then [] else (slot p i true).emit, (slot p i false).emit⟩

def blocks (p : PackedIrProg) : List Block := (List.range p.numSlots).map (block p)
def Block.words (b : Block) := b.cold ++ b.hot
def body (l : List Block) : Words := l.flatMap Block.words

def labels (start : Nat) : List Block → List UInt32
  | [] => []
  | b :: bs => (4*(start + b.cold.length)).toUInt32 :: (4*start).toUInt32 ::
      labels (start + b.words.length) bs

def offset (a : Array UInt32) (pc : Nat) (cold : Bool) : Nat :=
  (a[2*pc + cold.toNat]?.getD 0).toNat / 4

def links (art : CompiledArtifact) : Links := offset art.pcOffsets

def assemble (p : PackedIrProg) := overrun.emit ++ body (blocks p)

def compile (p : PackedIrProg) : CompiledArtifact :=
  let bs := blocks p
  let table := (labels overrun.emit.length bs).toArray
  ⟨bytes (overrun.emit ++ body bs), (table[2*p.entryPc]?).getD 0, table⟩

def Fits (art : CompiledArtifact) := art.code.size < 2^32

/-- Checked export for the 32-bit displacement table. -/
def emit (p : PackedIrProg) : ByteArray :=
  let art := compile p
  if art.code.size < 2^32 then art.code else ByteArray.empty

theorem emit_ok (h : (emit p).size ≠ 0) :
    Fits (compile p) ∧ emit p = (compile p).code := by
  unfold emit at *
  dsimp only at *
  split
  · exact ⟨by assumption, rfl⟩
  · rename_i g
    rw [ite_eq_right g] at h
    exact absurd rfl h

theorem emit_ne_iff : (emit p).size ≠ 0 ↔ Fits (compile p) := by
  refine ⟨fun h => (emit_ok h).1, fun fit => ?_⟩
  unfold emit
  dsimp only
  unfold Fits at fit
  rw [ite_eq_left fit]
  change ((assemble p).flatMap bytesLE).toArray.size ≠ 0
  rw [List.size_toArray, bytes_len, assemble, List.length_append]
  have : 0 < overrun.emit.length := by decide +kernel
  omega

theorem fits_length (h : Fits (compile p)) : 4 * (assemble p).length < 2^32 := by
  change ((assemble p).flatMap bytesLE).toArray.size < 2^32 at h
  rwa [List.size_toArray, bytes_len] at h

theorem offset_val {n : Nat} (h : 4*n < 2^32) : (4*n).toUInt32.toNat / 4 = n := by
  rw [Nat.toUInt32, UInt32.toNat_ofNat', Nat.mod_eq_of_lt h]
  omega

def located (m : Memory) (f : Links) (i : Nat) : Option Block → Prop
  | none => ∀ c, f i c = 0
  | some b => At m (f i false) b.hot ∧ At m (f i true) b.cold ∧ (b.cold = [] → f i true = f i false)

theorem locate {m : Memory} {n : Nat} (bs : List Block) (i : Nat)
    (h : At m n (body bs)) (fit : 4*(n+(body bs).length) < 2^32) :
    located m (offset (labels n bs).toArray) i bs[i]? := by
  induction bs generalizing i n with
  | nil =>
    simp only [List.getElem?_nil, located, labels, offset, List.getElem?_toArray]
    intro c; simp
  | cons b bs ih =>
    rw [show body (b::bs) = b.words ++ body bs from rfl] at h fit
    rw [List.length_append] at fit
    cases i with
    | zero =>
      have g : At m n (b.cold ++ b.hot) := h.left
      unfold Block.words at fit
      rw [List.length_append] at fit
      have x : offset (labels n (b::bs)).toArray 0 false = n + b.cold.length := by
        simp only [offset, labels, List.getElem?_toArray]
        exact offset_val (by omega)
      have y : offset (labels n (b::bs)).toArray 0 true = n := by
        simp only [offset, labels, List.getElem?_toArray]
        exact offset_val (by omega)
      simp only [List.getElem?_cons_zero, located, x, y]
      exact ⟨g.right, g.left, fun e => by rw [e]; rfl⟩
    | succ i =>
      have eq (c : Bool) : offset (labels n (b::bs)).toArray (i+1) c =
          offset (labels (n+b.words.length) bs).toArray i c := by
        simp only [offset, labels, List.getElem?_toArray, show 2*(i+1)+c.toNat = 2*i+c.toNat+2 by omega,
          List.getElem?_cons_succ]
      have g := ih i h.right (by omega)
      rw [List.getElem?_cons_succ]
      cases he : bs[i]? <;> rw [he] at g
      · exact fun c => (eq c).trans (g c)
      · simp only [located, eq]; exact g

theorem slot_at (fit : Fits (compile p)) (pc : Nat) (c : Bool) :
    At (load (compile p).code) (links (compile p) pc c) (slot p pc c).emit ∧
      links (compile p) pc (c && !p.isLeader pc) = links (compile p) pc c := by
  have h : At (load (compile p).code) 0 (overrun.emit ++ body (blocks p)) :=
    loaded (assemble p) (Nat.lt_trans fit (by decide))
  have f := fits_length fit
  rw [assemble, List.length_append] at f
  have g : located (load (compile p).code) (links (compile p)) pc (blocks p)[pc]? :=
    locate _ _ h.right (by omega)
  rw [blocks, List.getElem?_map] at g
  by_cases hp : pc ≥ p.numSlots
  · rw [List.getElem?_eq_none (by rw [List.length_range]; omega), Option.map_none, located] at g
    rw [slot, ite_eq_left hp, g, g]
    exact ⟨h.left, rfl⟩
  rw [List.getElem?_eq_getElem (by rw [List.length_range]; omega), List.getElem_range,
    Option.map_some, located, block] at g
  dsimp only at g
  cases c with
  | false => exact ⟨g.1, rfl⟩
  | true =>
    cases hl : p.isLeader pc with
    | false => simp only [hl, Bool.false_eq_true, ↓reduceIte] at g; exact ⟨g.2.1, rfl⟩
    | true =>
      have ee := g.2.2 (by rw [hl]; rfl)
      have hh : slot p pc true = slot p pc false := by simp [slot, hl]
      rw [ee, hh]
      exact ⟨g.1, rfl⟩

#trjitt_verify_axioms emit_ne_iff
#trjitt_verify_axioms slot_run
#trjitt_verify_axioms slot_at

end Trjitt.Backend.Rv64

/-! ## Target integration

The fixed site maps the image at zero and uses an external context at a0.
The private entry convention is `start`. Every emitted service call is an
actual ECALL. Return and continuation transfers are JALR. No host transition
is available at any other opcode. This target has a slot layout independent
of the MachPlan schedule. It does not add a selector to the production C ABI.
-/

namespace Trjitt.Backend.Rv64
open Trjitt.Sbpf Trjitt.Ir Trjitt.ExportsProved

def start (art : CompiledArtifact) (vm : VmState) : Machine :=
  land (load art.code) {vm, ra := art.entryOffset.toNat / 4}

theorem start_loads {p : PackedIrProg} (hc : (emit p).size ≠ 0) (u : VmState) :
    (start (compile p) u).mem = load (emit p) := by
  rw [(emit_ok hc).2]
  rfl

def arrived (art : CompiledArtifact) (st : PackedIrState) : Machine :=
  land (load art.code) {vm := st.vm, ra := links art st.vm.pc st.coldMidBlock}

def atCleanReturn (m : Machine) : Prop :=
  m.pc = addr returnWord ∧ m.read 1 = addr returnWord ∧ m.read 10 = contextAddr ∧ m.host.stack = []

def readExitCode (m : Machine) := m.host.exit
def readRemCu (m : Machine) := (m.read 27).toInt64
def readHaltPc (m : Machine) := m.host.vm.pc.toUInt64
def readRetR0 (m : Machine) := m.read 16

def Ended (code : ExitCode) (vm : VmState) (m : Machine) : Prop :=
  atCleanReturn m ∧ Reads (readExitCode m) (readRemCu m) (readHaltPc m) (readRetR0 m) code vm ∧
    (code = .ok → m.host.vm = vm)

theorem finished (mem : Memory) (e : Env) (v : VmState) (code : ExitCode) (vm : VmState) :
    Ended code vm (land mem (finish e v (halt code vm))) := by
  cases code <;>
    refine ⟨⟨rfl, rfl, rfl, rfl⟩, ⟨fun h => ?_, fun h => ?_, rfl, fun h => ?_, fun h => ?_⟩, fun h => ?_⟩ <;>
    first | contradiction | rfl | exact (by decide : (7 : UInt32) ≠ 0)

def runtime (p : PackedIrProg) (sys : SyscallHandler) := env p.cfg sys (links (compile p))

variable {p : PackedIrProg} {sys : SyscallHandler} {vm : VmState} {st : PackedIrState} {m : Machine}

theorem finish_norm (h : Fits (compile p)) (a : Answer) :
    finish (runtime p sys) vm (norm p a) = finish (runtime p sys) vm a := by
  cases a with
  | go u c =>
    simp only [finish, norm, runtime, env, (slot_at h u.pc c).2]
  | _ => rfl

def Rel (p : PackedIrProg) (st : PackedIrState) (m : Machine) :=
  NoWin st ∧ m = arrived (compile p) st

theorem one_slot (wf : TargetIrWf p) (h : Fits (compile p)) (hr : Rel p st m) :
    Runs (runtime p sys) m
      (land (load (compile p).code) (finish (runtime p sys) st.vm (result (stepPackedIr p sys st)))) := by
  obtain ⟨⟨h0, h1⟩, rfl⟩ := hr
  obtain ⟨u, x, y, c⟩ := st
  change x = none at h0
  change y = none at h1
  subst x; subst y
  let art := compile p
  let ctx : Context := {vm := u, ra := links art u.pc c}
  have r := Tree.runs (e := runtime p sys) (c := ctx) (a := 0) (b := 0) _ (slot_at h u.pc c).1
  rw [← finish_norm h] at r
  have he := slot_run (v := u) (sys := sys) (link := links art) wf c
  unfold run at he
  change norm p (Tree.run (runtime p sys) ctx.vm ctx.stack (slot p u.pc c)) = _ at he
  rw [he] at r
  exact r

theorem keep (wf : TargetIrWf p) (h : Fits (compile p)) (hr : Rel p st m)
    {t : PackedIrState} (g : result (stepPackedIr p sys st) = .go t.vm t.coldMidBlock) (wt : NoWin t) :
    ∃ k m', StepN (machine (runtime p sys)) k m m' ∧ Rel p t m' := by
  have r := one_slot (sys := sys) wf h hr
  rw [g] at r
  obtain ⟨k, _, hk⟩ := r
  exact ⟨k, _, hk, wt, rfl⟩

theorem stop (wf : TargetIrWf p) (h : Fits (compile p)) (hr : Rel p st m)
    {code : ExitCode} (g : result (stepPackedIr p sys st) = halt code vm) :
    ∃ k m', 1 ≤ k ∧ StepN (machine (runtime p sys)) k m m' ∧ Ended code vm m' := by
  have r := one_slot (sys := sys) wf h hr
  rw [g] at r
  obtain ⟨k, hk, r⟩ := r
  exact ⟨k, _, hk, r, finished ..⟩

/-- Windowlessness is a guest invariant shared with the previously verified
    targets. Only the program predicate and guest-step lemma are used. -/
def simulation (sys : SyscallHandler) (wf : TargetIrWf p) (h : Fits (compile p)) :
    SlotSimSpec.SlotSim (machine (runtime p sys)) p sys where
  rel := Rel p
  stop := Ended
  cont := fun _ _ _ hr _ hs => by
    have w := X64ColdMacro.step_empty sys (X64ColdMacro.windowless wf) hr.1
    rw [hs] at w
    exact keep wf h hr (by rw [hs]; rfl) w
  span := fun _ _ _ _ _ hr _ hs => by
    have w := X64ColdMacro.step_empty sys (X64ColdMacro.windowless wf) hr.1
    rw [hs] at w
    exact keep wf h hr (by rw [hs]; rfl) w
  halt := fun _ _ _ _ hr _ hs => stop wf h hr (by rw [hs]; rfl)
  haltSpan := fun _ _ _ _ _ _ hr _ hs => stop wf h hr (by rw [hs]; rfl)

theorem entered (he : EntryState p vm) : Rel p {vm} (start (compile p) vm) := by
  refine ⟨⟨rfl, rfl⟩, ?_⟩
  simp only [arrived, start, links, offset, he.pc]
  rfl

inductive Site where | fixed
inductive Host (_ : Site) (_ : CompiledArtifact) (_ : Version) (_ : AgaveConfig) (_ : SyscallHandler) where
  | hosted

def hostMachine {s art ver cfg sys} (_ : Host s art ver cfg sys) : HostMachine Machine :=
  machine (env cfg sys (links art))

instance target : VerifiedTarget Site Machine packedSemantics where
  Host := Host
  hostMachine := hostMachine
  codeLoaded := fun _ ms art => ms.mem = load art.code
  codeFits := fun _ => Fits
  compile := fun _ ir _ => compile ir
  compile_sim := fun _ _ _ s _ wf _ _ fit => (simulation s wf fit).toPacked
  adequacy := {
    archWf := fun _ => True
    archWf_inhabited := ⟨.fixed, trivial⟩
    abiEntryRel := fun {_ art _ _ _} _ v ms => ms = start art v
    atCleanReturn := fun _ => atCleanReturn
    readExitCode := fun _ => readExitCode
    readRemCu := fun _ => readRemCu
    readHaltPc := fun _ => readHaltPc
    readRetR0 := fun _ => readRetR0
    codeFits_of_small := fun _ _ _ h => Nat.lt_trans h (by decide)
    abi_entry_nonvacuous := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => ⟨.hosted, _, rfl⟩
    abi_entry_loads_code := fun _ _ _ hm => by subst hm; rfl
    sim_accepts_abi_entry := fun _ _ _ _ _ _ _ _ _ _ _ he hm => by subst hm; exact entered he
    entry_loads_code := fun _ _ _ _ _ _ _ _ _ _ _ hr => by
      obtain ⟨_, rfl⟩ := hr
      rfl
    sim_observes_halt := fun _ _ _ _ _ _ _ _ _ _ _ _ hr =>
      ⟨hr.1, hr.2.1.exit, hr.2.1.abort, hr.2.1.cu, hr.2.1.haltPc, hr.2.1.r0⟩
  }

#trjitt_verify_axioms start_loads
#trjitt_verify_axioms one_slot
#trjitt_verify_axioms target

/-- A whole packed run, independent of the source language, layout plan or
    pipeline. The second disjunct is truncation by the interpreter's fuel. -/
theorem packed_rv64_ends (wf : TargetIrWf p) (hc : (emit p).size ≠ 0)
    {fuel : Nat} {code : ExitCode} {vmF : VmState} (he : EntryState p vm)
    (hr : packedSemantics.runFuel p sys fuel vm = .halt code vmF) :
    (∃ k ms, 1 ≤ k ∧ StepN (machine (runtime p sys)) k (start (compile p) vm) ms ∧
      atCleanReturn ms ∧ Reads (readExitCode ms) (readRemCu ms) (readHaltPc ms) (readRetR0 ms) code vmF ∧
      (code = .ok → ms.host.vm = vmF)) ∨ (code = .outOfCompute ∧ ¬ vmF.cu ≤ 0) :=
  TargetCfgSim.packedSegmentSim_whole_run (simulation sys wf (emit_ok hc).1).toPacked fuel vm _
    (entered he) hr

#trjitt_verify_axioms packed_rv64_ends

end Trjitt.Backend.Rv64

namespace Trjitt.ExportsProved
open Trjitt.Sbpf Trjitt.Ir Trjitt.Backend
open Trjitt.Backend.Rv64 (start runtime machine atCleanReturn readExitCode readRemCu readHaltPc readRetR0)
open Trjitt.Backend.X64HostOracle (HostSide)

/-- Both presets, for every verified input. After success, the context also
    contains the final guest memory and the syscall return data. -/
theorem image_rv64_ends (T : Text) (o : OptPreset) (hc : (Rv64.emit (T.ir o)).size ≠ 0)
    {sys : SyscallHandler} (hsys : TargetSyscallWf sys)
    {fuel : Nat} {vm vmF : VmState} {code : ExitCode} (hvm : T.Starts vm)
    (hr : Sbpf.runFuel T.prog sys fuel vm = .halt code vmF) :
    (∃ k ms, 1 ≤ k ∧ StepN (machine (runtime (T.ir o) sys)) k (start (Rv64.compile (T.ir o)) vm) ms ∧
      atCleanReturn ms ∧ Reads (readExitCode ms) (readRemCu ms) (readHaltPc ms) (readRetR0 ms) code vmF ∧
      (code = .ok → ms.host.vm.mem = vmF.mem ∧
        (SyscallsMetered sys → HostSide.of ms.host.vm = .of vmF))) ∨
      (code = .outOfCompute ∧ ¬ vmF.cu ≤ 0) := by
  obtain ⟨v, hv, obs⟩ := T.runs o hsys hvm hr
  rcases Rv64.packed_rv64_ends (T.wf o) hc (T.entry_state o hvm) hv with
    ⟨k, m, hk, hs, ret, reads, final⟩ | ⟨e, h⟩
  · refine .inl ⟨k, m, hk, hs, ret, reads.of_obs obs, fun ok => ?_⟩
    rw [final ok]
    exact ⟨obs.2.2.2.1, fun hq => T.returns o hsys hq (.inl ok) hvm hr hv⟩
  · exact .inr ⟨e, by rw [← obs.2.1]; exact h⟩

/-- The same observation obtained directly through the common interface. -/
theorem image_rv64 (T : Text) (o : OptPreset) (hc : (Rv64.emit (T.ir o)).size ≠ 0)
    {sys : SyscallHandler} (hsys : TargetSyscallWf sys)
    {fuel : Nat} {vm vmF : VmState} {code : ExitCode} (hvm : T.Starts vm)
    (hr : Sbpf.runFuel T.prog sys fuel vm = .halt code vmF) :
    (∃ k ms, 1 ≤ k ∧ StepN (machine (runtime (T.ir o) sys)) k (start (Rv64.compile (T.ir o)) vm) ms ∧
      atCleanReturn ms ∧ Reads (readExitCode ms) (readRemCu ms) (readHaltPc ms) (readRetR0 ms) code vmF) ∨
      (code = .outOfCompute ∧ ¬ vmF.cu ≤ 0) :=
  image_on Rv64.target T o (s := .fixed) (Rv64.emit_ok hc).1 hsys Rv64.Host.hosted hvm rfl hr

#trjitt_verify_axioms image_rv64
#trjitt_verify_axioms image_rv64_ends
end Trjitt.ExportsProved

namespace Trjitt.Backend.Rv64
open Trjitt.Sbpf Trjitt.Ir

namespace Loop
/-- Add one to r0, jump back until r0 is two, then exit. -/
def text : ByteArray := ⟨#[0x07, 0, 0, 0, 1, 0, 0, 0,
  0xa5, 0, 0xfe, 0xff, 2, 0, 0, 0, 0x95, 0, 0, 0, 0, 0, 0, 0]⟩

def cfg := AgaveConfig.forVersion .v0
def check : Except VerifyError VerifiedProgram := verifyProgramWithConfig .v0 text 0 cfg
theorem accepted : check.toOption.isSome = true := by decide +kernel
def prog := check.toOption.get accepted
def ir := OptPreset.full.pass.run (liftVerifiedProgramWithRaw prog text)
def image := compile ir
def initial : VmState := {regs := #[0,0,0,0,0,0,0,0,0,0,0], pc := 0, cu := 10, frames := #[], mem := default}
def tick := stepRv64 (oracle (runtime ir defaultSyscallHandler))

def walk : Nat → Machine → Option Machine
  | 0, s => some s
  | n+1, s => (tick s).bind (walk n)
def checkRun (n : Nat) : Bool :=
  match walk n (start image initial) with
  | none => false
  | some s => s.pc == addr returnWord && s.read 1 == addr returnWord && s.read 10 == contextAddr &&
      s.host.stack.isEmpty && readExitCode s == 0 && readRemCu s == 5 &&
      readHaltPc s == 2 && readRetR0 s == 2

theorem verified : check = .ok prog := by
  have h : ∀ (x : Except VerifyError VerifiedProgram) (e : x.toOption.isSome = true),
      x = .ok (x.toOption.get e) := by
    intro x e
    cases x with
    | ok => rfl
    | error => cases e
  exact h check accepted

def source : Trjitt.ExportsProved.Text where
  ver := .v0
  cfg := cfg
  text := text
  entry := 0
  prog := prog
  ok := verified
  hcfg := targetConfigWf_forVersion _
  small := by decide +kernel

theorem verified_ir : TargetIrWf ir := source.wf .full

theorem shape : ir.numSlots = 3 ∧ ir.isLeader 0 = true ∧ ir.isLeader 2 = true ∧
    ir.getSlot 1 = .jcc64Imm .lt 0 (-2) 2 ∧ (emit ir).size = 836 := by decide +kernel

def guestOK : Bool :=
  match Sbpf.runFuel prog defaultSyscallHandler 5 initial with
  | .halt .ok v => v.pc == 2 && v.cu == 5 && v.getReg 0 == 2
  | _ => false

theorem guest : guestOK = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem trace_ok : checkRun 75 = true := by decide +kernel

theorem walk_steps {n : Nat} {s t : Machine} (h : walk n s = some t) :
    StepN (machine (runtime ir defaultSyscallHandler)) n s t := by
  induction n generalizing s with
  | zero => cases Option.some.inj h; exact .zero _
  | succ n ih =>
    rw [walk] at h
    cases e : tick s with
    | none => rw [e] at h; cases h
    | some u => rw [e] at h; exact .succ e (ih h)

/-- The kernel actually fetches and executes the loop, taking the back edge
    once and falling through once. The initial budget is ten units. -/
theorem steps_of_check {n : Nat} (h : checkRun n = true) :
    ∃ t, StepN (machine (runtime ir defaultSyscallHandler)) n (start image initial) t ∧
      atCleanReturn t ∧ readExitCode t = 0 ∧ readRemCu t = 5 ∧ readHaltPc t = 2 ∧ readRetR0 t = 2 := by
  unfold checkRun at h
  cases he : walk n (start image initial) with
  | none => rw [he] at h; cases h
  | some t =>
    rw [he] at h
    simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩, f⟩, g⟩, i⟩ := h
    exact ⟨t, walk_steps he, ⟨a, b, c, d⟩, e, f, g, i⟩

theorem loop_steps :
    ∃ t, StepN (machine (runtime ir defaultSyscallHandler)) 75 (start image initial) t ∧
      atCleanReturn t ∧ readExitCode t = 0 ∧ readRemCu t = 5 ∧ readHaltPc t = 2 ∧ readRetR0 t = 2 :=
  steps_of_check trace_ok

#trjitt_verify_axioms verified_ir
#trjitt_verify_axioms shape
#trjitt_verify_axioms guest
#trjitt_verify_axioms loop_steps

end Loop
end Trjitt.Backend.Rv64
