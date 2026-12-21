#!/usr/bin/env python3
"""Stage a private `solana-sbpf = 0.23.0` crate with `trjitt` JIT support in `.sbpf-0.23.0/`.

`litesvm 0.18.3` and `solana-program-runtime 4.3.2` pin `solana-sbpf = "=0.23.0"`.
This script copies `solana-sbpf 0.23.0` from the local Cargo registry cache (or from a
`solana-sbpf` git checkout at tag `v0.23.0`), installs `trjitt_023.rs` as `src/trjitt_jit.rs`,
and wires `Executable::load`, `Executable::jit_compile`, `JitProgram`, and `MemoryMapping`'s
monotonic epoch counter so `SBPF_JIT_BACKEND=agave|trjitt|trjitt-sem|interpreter` and
`TRJITT_OPT_PRESET=full|lazy|quick|tiered|compact` run unmodified through the production
Agave `TransactionBatchProcessor` and `ProgramCache`.
"""
import glob
import os
import shutil
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
DEST = HERE / ".sbpf-0.23.0"


def find_registry_sbpf() -> Path | None:
    cargo_home = Path(os.environ.get("CARGO_HOME", Path.home() / ".cargo"))
    matches = sorted(glob.glob(str(cargo_home / "registry" / "src" / "index.crates.io-*" / "solana-sbpf-0.23.0")))
    return Path(matches[-1]) if matches else None


def stage_base(sbpf_git: str | None) -> None:
    if DEST.exists():
        shutil.rmtree(DEST)
    reg = find_registry_sbpf()
    if reg is not None and (reg / "Cargo.toml").is_file():
        shutil.copytree(reg, DEST)
        cargo_orig = DEST / "Cargo.toml.orig"
        if (DEST / ".cargo-checksum.json").exists():
            (DEST / ".cargo-checksum.json").unlink()
        if cargo_orig.exists():
            cargo_orig.unlink()
        return
    if sbpf_git is not None:
        DEST.mkdir(parents=True, exist_ok=True)
        archive = subprocess.check_output(["git", "-C", sbpf_git, "archive", "v0.23.0"])
        subprocess.run(["tar", "-C", str(DEST), "-xf", "-"], input=archive, check=True)
        return
    raise SystemExit(
        "solana-sbpf-0.23.0 not found in $CARGO_HOME/registry/src/; pass a local solana-sbpf git repo path or run `cargo fetch` first."
    )


def replace_once(path: Path, old: str, new: str) -> None:
    src = path.read_text()
    count = src.count(old)
    if count != 1:
        raise RuntimeError(f"{path}: expected 1 occurrence of marker, found {count}:\n{old}")
    path.write_text(src.replace(old, new, 1))


def patch_sbpf() -> None:
    shutil.copyfile(HERE / "trjitt_023.rs", DEST / "src" / "trjitt_jit.rs")

    # 0. Ensure `libc` is always available on Unix for `dlopen`/`dlsym`.
    cargo_toml = DEST / "Cargo.toml"
    ct = cargo_toml.read_text()
    ct = ct.replace('optional = true\n\n[target."cfg(windows)"', '\n[target."cfg(windows)"')
    ct = ct.replace('"dep:libc",\n', "")
    cargo_toml.write_text(ct)

    # 1. Expose `pub mod trjitt_jit;` in `src/lib.rs`.
    replace_once(
        DEST / "src" / "lib.rs",
        "pub mod verifier;\npub mod vm;",
        "#[cfg(not(target_os = \"windows\"))]\npub mod trjitt_jit;\npub mod verifier;\npub mod vm;",
    )

    # 2. Add O(1) monotonic `(instance_id, epoch)` to `MemoryMapping` in `src/memory_region.rs`.
    replace_once(
        DEST / "src" / "memory_region.rs",
        "use std::{array, cell::UnsafeCell, fmt, mem, ops::Range, ptr};",
        "use std::sync::atomic::{AtomicU64, Ordering};\nuse std::{array, cell::UnsafeCell, fmt, mem, ops::Range, ptr};\n\nstatic NEXT_MAPPING_ID: AtomicU64 = AtomicU64::new(1);",
    )
    replace_once(
        DEST / "src" / "memory_region.rs",
        "    initialized: bool,\n    ty: MemoryMappingType,\n}",
        "    initialized: bool,\n    mapping_epoch: (u64, u64),\n    ty: MemoryMappingType,\n}",
    )
    replace_once(
        DEST / "src" / "memory_region.rs",
        "            initialized: false,\n            ty,\n        }",
        "            initialized: false,\n            mapping_epoch: (NEXT_MAPPING_ID.fetch_add(1, Ordering::Relaxed), 0),\n            ty,\n        }",
    )
    replace_once(
        DEST / "src" / "memory_region.rs",
        "        match &mut self.ty {\n            MemoryMappingType::Aligned(inner) => inner.replace_region(index, region),\n            MemoryMappingType::Unaligned(inner) => inner.replace_region(index, region),\n        }",
        "        self.mapping_epoch.1 = self.mapping_epoch.1.wrapping_add(1);\n        match &mut self.ty {\n            MemoryMappingType::Aligned(inner) => inner.replace_region(index, region),\n            MemoryMappingType::Unaligned(inner) => inner.replace_region(index, region),\n        }",
    )
    replace_once(
        DEST / "src" / "memory_region.rs",
        "        self.initialized = result.is_ok();\n        result",
        "        self.initialized = result.is_ok();\n        self.mapping_epoch.1 = self.mapping_epoch.1.wrapping_add(1);\n        result\n    }\n\n    #[allow(missing_docs)]\n    #[inline(always)]\n    pub fn mapping_epoch(&self) -> (u64, u64) {\n        self.mapping_epoch",
    )

    # 3. Wrap `JitProgram` in `src/jit.rs` into an enum supporting both stock Agave and `TrjittJitProgram`.
    replace_once(
        DEST / "src" / "jit.rs",
        "pub struct JitProgram {",
        "pub struct AgaveJitProgram {",
    )
    replace_once(
        DEST / "src" / "jit.rs",
        "impl JitProgram {",
        "impl AgaveJitProgram {",
    )
    replace_once(
        DEST / "src" / "jit.rs",
        "impl Drop for JitProgram {",
        "impl Drop for AgaveJitProgram {\n    fn drop(&mut self) {\n        crate::trjitt_jit::record_agave_drop(self.text_section.len());\n        unsafe {\n            free_pages_pooled(\n                self.pc_section.as_mut_ptr().cast::<u8>(),\n                self.allocation_size,\n            );\n        }\n    }\n}\n\n#[cfg(any())]\nimpl Drop for AgaveJitProgram {",
    )
    replace_once(
        DEST / "src" / "jit.rs",
        "impl Debug for JitProgram {",
        "impl Debug for AgaveJitProgram {",
    )
    replace_once(
        DEST / "src" / "jit.rs",
        "impl PartialEq for JitProgram {",
        """impl PartialEq for AgaveJitProgram {
    fn eq(&self, other: &Self) -> bool {
        std::ptr::eq(self as *const _, other as *const _)
    }
}

/// Compiled native program (either stock Agave x86-64 JIT or verified `trjitt`).
#[allow(missing_docs)]
#[derive(Debug)]
pub enum JitProgram {
    Agave(AgaveJitProgram),
    Trjitt(crate::trjitt_jit::TrjittJitProgram),
}

impl PartialEq for JitProgram {
    fn eq(&self, other: &Self) -> bool {
        std::ptr::eq(self as *const _, other as *const _)
    }
}

impl JitProgram {
    pub(crate) fn invoke<C: ContextObject>(
        &self,
        config: &Config,
        executable: &Executable<C>,
        vm: &mut EbpfVm<C>,
        registers: [u64; 12],
        call_frames: &mut [crate::vm::CallFrame],
    ) {
        match self {
            Self::Agave(p) => {
                crate::trjitt_jit::record_agave_invoke();
                p.invoke(config, vm, registers);
            }
            Self::Trjitt(p) => p.invoke(executable, vm, registers, call_frames),
        }
    }

    /// Length of emitted native machine code in bytes.
    pub fn machine_code_length(&self) -> usize {
        match self {
            Self::Agave(p) => p.machine_code_length(),
            Self::Trjitt(p) => p.machine_code_length(),
        }
    }

    /// Total allocation size retained by the compiled program.
    pub fn mem_size(&self) -> usize {
        match self {
            Self::Agave(p) => p.mem_size(),
            Self::Trjitt(p) => p.mem_size(),
        }
    }
}

#[cfg(any())]
impl PartialEq for AgaveJitProgram {""",
    )
    replace_once(
        DEST / "src" / "jit.rs",
        "result: JitProgram::new(pc, code_length_estimate)?,",
        "result: AgaveJitProgram::new(pc, code_length_estimate)?,",
    )
    replace_once(
        DEST / "src" / "jit.rs",
        "pub fn compile(mut self) -> Result<JitProgram, EbpfError> {",
        "pub fn compile(mut self) -> Result<JitProgram, EbpfError> {\n        let t0 = std::time::Instant::now();",
    )
    replace_once(
        DEST / "src" / "jit.rs",
        "        self.result.seal(self.offset_in_text_section)?;\n        Ok(self.result)",
        "        self.result.seal(self.offset_in_text_section)?;\n        crate::trjitt_jit::record_agave_compile(self.result.machine_code_length(), t0.elapsed().as_nanos() as u64);\n        Ok(JitProgram::Agave(self.result))",
    )
    replace_once(
        DEST / "src" / "jit.rs",
        "    result: JitProgram,",
        "    result: AgaveJitProgram,",
    )

    # 4. Stash temporary `raw_elf` in `Executable::load` when `trjitt` is selected and route `jit_compile`.
    elf_rs = DEST / "src" / "elf.rs"
    replace_once(
        elf_rs,
        "    #[cfg(all(feature = \"jit\", not(target_os = \"windows\"), target_arch = \"x86_64\"))]\n    compiled_program: std::sync::Mutex<Option<Arc<JitProgram>>>,\n}",
        "    #[cfg(all(feature = \"jit\", not(target_os = \"windows\"), target_arch = \"x86_64\"))]\n    compiled_program: std::sync::Mutex<Option<Arc<JitProgram>>>,\n    #[cfg(not(target_os = \"windows\"))]\n    pub(crate) raw_elf: std::sync::Mutex<Option<Box<[u8]>>>,\n}",
    )
    elf_text = elf_rs.read_text()
    old_init = "            #[cfg(all(feature = \"jit\", not(target_os = \"windows\"), target_arch = \"x86_64\"))]\n            compiled_program: None.into(),"
    new_init = old_init + "\n            #[cfg(not(target_os = \"windows\"))]\n            raw_elf: std::sync::Mutex::new(None),"
    assert elf_text.count(old_init) == 3, f"expected 3 Executable inits, got {elf_text.count(old_init)}"
    elf_rs.write_text(elf_text.replace(old_init, new_init))

    replace_once(
        elf_rs,
        "        executable.sbpf_version = sbpf_version;\n        Ok(executable)",
        """        executable.sbpf_version = sbpf_version;
        #[cfg(not(target_os = "windows"))]
        if crate::trjitt_jit::selected_by_env() && !crate::trjitt_jit::semantics_mode_by_env() {
            *executable.raw_elf.lock().unwrap_or_else(|e| e.into_inner()) = Some(bytes.into());
        }
        Ok(executable)""",
    )

    replace_once(
        elf_rs,
        """    #[cfg(all(feature = "jit", not(target_os = "windows"), target_arch = "x86_64"))]
    pub fn jit_compile(&self) -> Result<(), crate::error::EbpfError> {
        let jit = JitCompiler::<C>::new(self)?;
        let compiled = Arc::new(jit.compile()?);
        let mut guard = self
            .compiled_program
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        *guard = Some(compiled);
        Ok(())
    }""",
        """    #[cfg(all(feature = "jit", not(target_os = "windows"), target_arch = "x86_64"))]
    pub fn jit_compile(&self) -> Result<(), crate::error::EbpfError> {
        if crate::trjitt_jit::interpreter_only_by_env() {
            return Ok(());
        }
        let compiled = if crate::trjitt_jit::selected_by_env() {
            match crate::trjitt_jit::TrjittJitProgram::compile(self) {
                Ok(p) => Arc::new(JitProgram::Trjitt(p)),
                Err(crate::error::EbpfError::JitNotCompiled)
                    if !crate::trjitt_jit::semantics_mode_by_env() =>
                {
                    crate::trjitt_jit::record_stock_jit_fallback();
                    let jit = JitCompiler::<C>::new(self)?;
                    Arc::new(jit.compile()?)
                }
                Err(err) => return Err(err),
            }
        } else {
            let jit = JitCompiler::<C>::new(self)?;
            Arc::new(jit.compile()?)
        };
        let mut guard = self
            .compiled_program
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        *guard = Some(compiled);
        Ok(())
    }""",
    )

    vm_rs = DEST / "src" / "vm.rs"
    replace_once(
        vm_rs,
        """                #[cfg(all(feature = "jit", not(target_os = "windows"), target_arch = "x86_64"))]
                ExecutionMode::PreferJit => {
                    if let Some(compiled_program) = executable.get_compiled_program() {
                        *mode = ExecutionMode::Jit;
                        break 'execute compiled_program.invoke(config, self, self.registers);
                    }
                }""",
        """                #[cfg(all(feature = "jit", not(target_os = "windows"), target_arch = "x86_64"))]
                ExecutionMode::PreferJit => {
                    if !self.requires_traced_or_debugger_interpreter(config) {
                        if let Some(compiled_program) = executable.get_compiled_program() {
                            *mode = ExecutionMode::Jit;
                            break 'execute compiled_program.invoke(
                                config,
                                executable,
                                self,
                                self.registers,
                                call_frames,
                            );
                        }
                    } else if executable.get_compiled_program().is_some() {
                        crate::trjitt_jit::record_interp_fallback();
                    }
                }""",
    )
    replace_once(
        vm_rs,
        """                #[cfg(all(feature = "jit", not(target_os = "windows"), target_arch = "x86_64"))]
                ExecutionMode::Jit => {
                    let Some(compiled_program) = executable.get_compiled_program() else {
                        return (0, ProgramResult::Err(EbpfError::JitNotCompiled));
                    };
                    *mode = ExecutionMode::Jit;
                    break 'execute compiled_program.invoke(config, self, self.registers);
                }""",
        """                #[cfg(all(feature = "jit", not(target_os = "windows"), target_arch = "x86_64"))]
                ExecutionMode::Jit => {
                    let Some(compiled_program) = executable.get_compiled_program() else {
                        return (0, ProgramResult::Err(EbpfError::JitNotCompiled));
                    };
                    if self.requires_traced_or_debugger_interpreter(config) {
                        crate::trjitt_jit::record_interp_fallback();
                        *mode = ExecutionMode::Interpreted;
                        break 'execute self.run_trjitt_interpreter_fallback(
                            executable,
                            self.registers,
                            call_frames,
                        );
                    }
                    *mode = ExecutionMode::Jit;
                    break 'execute compiled_program.invoke(
                        config,
                        executable,
                        self,
                        self.registers,
                        call_frames,
                    );
                }""",
    )
    replace_once(
        vm_rs,
        "    pub(crate) fn memory(&mut self) -> &mut MemoryMapping {\n        // SAFETY: we've the unique reference to self here, so there can't be other live references\n        // to `C` either, whether via the memory_mapping or the context_object_pointer itself.\n        //\n        // The `context_object_pointer` is pointing at a valid-to-dereference `C` at all times\n        // through the EbpfVm lifetime.\n        unsafe { self.memory_mapping.as_mut() }\n    }\n}",
        """    pub(crate) fn memory(&mut self) -> &mut MemoryMapping {
        unsafe { self.memory_mapping.as_mut() }
    }

    #[inline]
    #[allow(dead_code)]
    fn requires_traced_or_debugger_interpreter(&self, config: &Config) -> bool {
        if config.enable_register_tracing {
            return true;
        }
        #[cfg(feature = "debugger")]
        if self.debug_port.is_some() {
            return true;
        }
        false
    }

    #[cfg(not(target_os = "windows"))]
    #[allow(dead_code)]
    pub(crate) fn run_trjitt_interpreter_fallback(
        &mut self,
        executable: &Executable<C>,
        registers: [u64; 12],
        call_frames: &mut [CallFrame],
    ) {
        let needed = executable.get_config().max_call_depth;
        if call_frames.len() >= needed {
            let interpreter = Interpreter::new(self, executable, registers, call_frames);
            run_interpreter(interpreter);
        } else {
            let mut owned_frames = vec![CallFrame::default(); needed];
            let interpreter = Interpreter::new(self, executable, registers, &mut owned_frames);
            run_interpreter(interpreter);
        }
    }
}""",
    )


def stage_sbpf_028(sbpf_028: str | None) -> None:
    if sbpf_028 is None:
        return
    src_repo = Path(sbpf_028).resolve()
    dest28 = HERE / ".sbpf-0.28"
    if dest28.exists():
        shutil.rmtree(dest28)
    dest28.mkdir(parents=True, exist_ok=True)
    ct28 = (src_repo / "Cargo.toml").read_text().split("\n[[bench]]")[0] + "\n"
    ct28 = ct28.replace(
        'git = "https://github.com/aeyakovenko/lean-svm-jit", branch = "main"',
        'git = "https://github.com/aeyakovenko/lean-svm-jit", rev = "423fc4adb2ee86c25664fa6180cca1e23cf3912c"',
    )
    (dest28 / "Cargo.toml").write_text(ct28)
    shutil.copytree(src_repo / "src", dest28 / "src")
    # Expose actual guest r0 on JIT/interpreter error (required for exact mainnet error-return parity).
    for file_stem, marker, statement in [
        (
            "jit",
            "        self.set_anchor(ANCHOR_THROW_EXCEPTION_UNCHECKED);",
            """        self.emit_ins(X86Instruction::store(OperandSize::S64, REGISTER_MAP[0],
            REGISTER_PTR_TO_VM, X86IndirectAccess::Offset(self.slot_in_vm(RuntimeEnvironmentSlot::Registers))));""",
        ),
        (
            "vm",
            "    while interpreter.step() {}",
            "    interpreter.vm.registers[0] = interpreter.reg[0];",
        ),
    ]:
        p = dest28 / "src" / f"{file_stem}.rs"
        s = p.read_text()
        if marker + "\n" + statement not in s:
            assert s.count(marker) == 1, f"{p}: missing {marker}"
            p.write_text(s.replace(marker, marker + "\n" + statement))

    block_lock = HERE.parent / "block-replay" / "Cargo.lock"
    if block_lock.is_file():
        lock_txt = block_lock.read_text().replace('name = "block-replay"', 'name = "chain-replay-bench"')
        (HERE / "chain-replay" / "Cargo.lock").write_text(lock_txt)
    print(f"Prepared patched solana-sbpf 0.28 at {dest28}")


def main() -> int:
    sbpf_git = sys.argv[1] if len(sys.argv) > 1 else None
    stage_base(sbpf_git)
    patch_sbpf()
    print(f"Prepared patched solana-sbpf 0.23.0 at {DEST}")
    stage_sbpf_028(sbpf_git)
    return 0


if __name__ == "__main__":
    sys.exit(main())
