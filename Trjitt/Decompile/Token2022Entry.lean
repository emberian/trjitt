import Trjitt.Decompile.Token2022Cert

namespace Trjitt.Decompile.Token2022Static
open Sbpf MainnetBench Sym

variable {elf : ByteArray} {gaps : Bool}

/-- The first instruction is `mov64 r2, r1`. It overwrites the instruction
data pointer before reading it. The first step must be payable. -/
theorem Token2022Cert.entry_mov (c : Token2022Cert elf gaps) (sys : SyscallHandler)
    (cu : Int64) (live : 0 < cu.toInt) (fp r2 : UInt64) (mem : GuestMem) (n : Nat) :
    let vm := fun x : UInt64 =>
      ({ regs := #[0, 0x400000000, x, 0, 0, 0, 0, 0, 0, 0, fp],
         pc := c.prog.entryPc, cu, frames := #[], mem } : VmState)
    runFuel c.prog sys (n+1) (vm r2) = runFuel c.prog sys (n+1) (vm 0) := by
  have fetch : Fetch c.prog c.prog.entryPc (.alu64Reg .mov 2 1) := by
    rw [c.decoded.2.1]
    apply (c.agrees [] 0).code
    change codeTable.fetch 39404 = some (.alu64Reg .mov 2 1)
    decide +kernel
  have pos : ¬cu ≤ 0 := by rw [Int64.le_iff_toInt_le]; exact Int.not_le.mpr live
  dsimp only
  rw [runFuel,runFuel]
  simp only [stepInsn,pos,ite_false,Nat.not_le.mpr fetch.1,fetch.2]
  rfl

theorem Token2022Cert.run_r2 (c : Token2022Cert elf gaps) (sys : SyscallHandler)
    (cu : Int64) (live : 0 < cu.toInt) (r2 : UInt64) (b : ByteArray)
    {n : Nat} (fuel : 0 < n) :
    let vm := t22Vm gaps c.image c.prog b cu
    runFuel c.prog sys n (vm.setReg 2 r2) = runFuel c.prog sys n vm := by
  cases n with
  | zero => omega
  | succ n =>
    let vm := t22Vm gaps c.image c.prog b cu
    exact c.entry_mov sys cu live (vm.getReg 10) r2 vm.mem n

theorem Token2022Cert.bank_r2 (c : Token2022Cert elf gaps) (sys : SyscallHandler)
    (cu : Int64) (live : 0 < cu.toInt) (r2 : UInt64) (b : ByteArray)
    {n : Nat} (fuel : 0 < n) :
    runFuel c.prog sys n (scenarioVm c.image c.prog b cu r2) =
      runFuel c.prog sys n (scenarioVm c.image c.prog b cu) := by
  cases n with
  | zero => omega
  | succ n =>
    let vm := scenarioVm c.image c.prog b cu
    exact c.entry_mov sys cu live (vm.getReg 10) r2 vm.mem n

#trjitt_verify_axioms Token2022Cert.run_r2
#trjitt_verify_axioms Token2022Cert.bank_r2
end Trjitt.Decompile.Token2022Static
