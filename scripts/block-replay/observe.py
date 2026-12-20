"""Expose the actual r0 on error in a private solana-sbpf build."""
from pathlib import Path

# The x86 error epilogue saves only the PC. The external-call path restores
# the saved registers before checking for failure. RAX still holds guest r0.
for file, marker, statement in [
    ('jit', '        self.set_anchor(ANCHOR_THROW_EXCEPTION_UNCHECKED);',
     '''        self.emit_ins(X86Instruction::store(OperandSize::S64, REGISTER_MAP[0],
            REGISTER_PTR_TO_VM, X86IndirectAccess::Offset(self.slot_in_vm(RuntimeEnvironmentSlot::Registers))));'''),
    ('vm', '    while interpreter.step() {}',
     '    interpreter.vm.registers[0] = interpreter.reg[0];'),
]:
    p = Path('src', file + '.rs')
    s = p.read_text()
    assert s.count(marker) == 1 and marker + '\n' + statement not in s
    p.write_text(s.replace(marker, marker + '\n' + statement))
