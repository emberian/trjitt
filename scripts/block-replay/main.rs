mod records;
use records::Run;
use solana_sbpf::{
    ebpf,
    elf::Executable,
    error::{EbpfError, ProgramResult},
    memory_region::{MemoryMapping, MemoryRegion},
    program::{BuiltinFunctionDefinition, BuiltinProgram},
    verifier::RequisiteVerifier,
    vm::{CallFrame, Config, ContextObject, EbpfVm, ExecutionMode},
};
use std::{
    env,
    ffi::c_void,
    fs,
    path::Path,
    ptr::{self, NonNull},
    sync::Arc,
    time::Instant,
};

extern "C" {
    fn lean_svm_jit_compile_program(data: *const u8, n: u64, out: *mut *mut c_void) -> i64;
    fn lean_svm_jit_program_code_len(p: *const c_void) -> u64;
    fn lean_svm_jit_free_program(p: *mut c_void);
    fn execute(
        p: *const c_void,
        state: *mut c_void,
        regions: *mut Region,
        n: usize,
        regs: *mut u64,
        cu: *mut i64,
    ) -> i64;
    fn pmu_init();
    fn pmu_start();
    fn pmu_stop(values: *mut u64);
}

struct Native(*mut c_void);
impl Drop for Native {
    fn drop(&mut self) {
        unsafe { lean_svm_jit_free_program(self.0) }
    }
}

#[repr(C)]
struct Region {
    addr: u64,
    len: u64,
    data: *mut u8,
    writable: u32,
    index: u32,
}
impl Region {
    fn mapping(&self) -> MemoryRegion {
        let p = ptr::slice_from_raw_parts_mut(self.data, self.len as usize);
        if self.writable != 0 {
            MemoryRegion::new(p, self.addr)
        } else {
            MemoryRegion::new(p.cast_const(), self.addr)
        }
    }
}

struct Context {
    map: MemoryMapping,
    regions: Vec<Region>,
    run: Arc<Run>,
    cursor: usize,
    cu: u64,
}

impl ContextObject for Context {
    fn consume(&mut self, amount: u64) {
        self.cu = self.cu.saturating_sub(amount);
    }
    fn get_remaining(&self) -> u64 {
        self.cu
    }
    fn active_mapping_ptr(&mut self) -> NonNull<MemoryMapping> {
        NonNull::from(&mut self.map)
    }
}

impl Context {
    fn event(&mut self, key: u32, args: [u64; 5], native: bool) -> (u64, bool) {
        let r = &self.run;
        let e = &r.events[self.cursor];
        assert_eq!(
            (key, args, self.cu),
            (e.key, e.args, e.before),
            "{} syscall {}",
            r.path,
            self.cursor
        );
        self.cursor += 1;
        self.cu = e.after;
        // The reader has checked every range against the post-call sizes.
        // Backing buffers never move and reserve the maximum recorded length.
        for &(i, n, w) in &e.resize {
            let g = &mut self.regions[i];
            let old = g.len as usize;
            if n > old {
                unsafe { ptr::write_bytes(g.data.add(old), 0, n - old) }
            }
            g.len = n as u64;
            g.writable = w as u32;
            if !native {
                unsafe { self.map.replace_region(i + 1, g.mapping()).unwrap() }
            }
        }
        for (i, off, bytes) in &e.edits {
            let g = &self.regions[*i];
            unsafe { ptr::copy_nonoverlapping(bytes.as_ptr(), g.data.add(*off), bytes.len()) }
        }
        (e.r0, e.failed)
    }
}

// Called synchronously on the VM thread. The C wrapper holds no Rust references.
#[no_mangle]
unsafe extern "C" fn apply_event(
    state: *mut c_void,
    key: u32,
    regs: *mut u64,
    cu: *mut i64,
) -> i32 {
    let c = &mut *state.cast::<Context>();
    c.cu = (*cu).try_into().unwrap();
    let (ret, failed) = c.event(key, std::array::from_fn(|i| *regs.add(i + 1)), true);
    *cu = c.cu as i64;
    if !failed {
        *regs = ret
    }
    failed as i32
}

struct Call<const ID: usize>;
impl<const ID: usize> BuiltinFunctionDefinition<Context> for Call<ID> {
    type Error = std::io::Error;
    fn rust(ctx: &mut Context, a: u64, b: u64, c: u64, d: u64, e: u64) -> Result<u64, Self::Error> {
        let key = ebpf::hash_symbol_name(NAMES[ID].as_bytes());
        let (ret, failed) = ctx.event(key, [a, b, c, d, e], false);
        if failed {
            Err(std::io::Error::other("recorded syscall error"))
        } else {
            Ok(ret)
        }
    }
}

fn loader() -> Arc<BuiltinProgram<Context>> {
    let mut l = BuiltinProgram::new_loader(Config::default());
    macro_rules! register { ($($i:literal),*) => {$(l.register_definition::<Call<$i>>(NAMES[$i]).unwrap();)*} }
    register!(
        0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24,
        25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40
    );
    Arc::new(l)
}
const NAMES: &[&str] = &[
    "abort",
    "sol_panic_",
    "sol_alloc_free_",
    "sol_log_",
    "sol_log_64_",
    "sol_log_compute_units_",
    "sol_log_pubkey",
    "sol_create_program_address",
    "sol_try_find_program_address",
    "sol_sha256",
    "sol_keccak256",
    "sol_secp256k1_recover",
    "sol_sha512",
    "sol_blake3",
    "sol_get_clock_sysvar",
    "sol_get_epoch_schedule_sysvar",
    "sol_get_rent_sysvar",
    "sol_get_last_restart_slot",
    "sol_get_sysvar",
    "sol_get_epoch_stake",
    "sol_memcpy_",
    "sol_memmove_",
    "sol_memcmp_",
    "sol_memset_",
    "sol_invoke_signed_c",
    "sol_invoke_signed_rust",
    "sol_set_return_data",
    "sol_get_return_data",
    "sol_log_data",
    "sol_get_processed_sibling_instruction",
    "sol_get_stack_height",
    "sol_get_epoch_rewards_sysvar",
    "sol_curve_validate_point",
    "sol_curve_group_op",
    "sol_curve_multiscalar_mul",
    "sol_curve_decompress",
    "sol_curve_pairing_map",
    "sol_alt_bn128_group_op",
    "sol_alt_bn128_compression",
    "sol_big_mod_exp",
    "sol_poseidon",
];

struct Program {
    key: String,
    elf: Vec<u8>,
    jit: Option<Native>,
    agave: Option<Executable<Context>>,
    lean: Option<Executable<Context>>,
}
#[derive(Clone, Copy, Debug, PartialEq)]
enum Engine {
    Trjitt,
    Agave,
    Rust,
    Lean,
}
use Engine::*;

struct State {
    ctx: Context,
    // Own each allocation until all VMs and mappings using it are gone.
    _memory: Vec<Vec<u8>>,
    result: (u64, u64, u64),
    ns: u128,
}

impl State {
    fn new(run: Arc<Run>, exe: &Executable<Context>) -> Self {
        let mut memory = vec![];
        let mut regions = vec![];
        let mut mapped = vec![exe.get_ro_region()];
        for (i, r) in run.regions.iter().enumerate() {
            let mut v = vec![0u8; r.capacity + 16];
            // Fault in all writable pages before the measured interval.
            for page in v.chunks_mut(4096) {
                unsafe { ptr::write_volatile(page.as_mut_ptr(), 0) }
            }
            let base = v.as_mut_ptr();
            let offset = r.residue.wrapping_sub(base as usize) & 15;
            v[offset..offset + r.initial.len()].copy_from_slice(&r.initial);
            let g = Region {
                addr: r.addr,
                len: if i < 2 { r.capacity } else { r.initial.len() } as u64,
                data: unsafe { v.as_mut_ptr().add(offset) },
                writable: r.writable as u32,
                index: (i + 1) as u32,
            };
            mapped.push(g.mapping());
            regions.push(g);
            memory.push(v);
        }
        // The executable and all allocations outlive this mapping. The guest
        // may only write plain byte buffers. Input addresses are disjoint.
        let map = unsafe {
            MemoryMapping::new(mapped, exe.get_config(), exe.get_sbpf_version()).unwrap()
        };
        let ctx = Context {
            map,
            regions,
            cu: run.cu,
            run,
            cursor: 0,
        };
        Self {
            ctx,
            _memory: memory,
            result: (0, 0, 0),
            ns: 0,
        }
    }
    fn invoke(&mut self, p: &Program, engine: Engine, frames: &mut [CallFrame]) {
        let c = &mut self.ctx;
        let mut regs = c.run.regs;
        let mut cu = c.cu as i64;
        if engine == Trjitt {
            let rc = unsafe {
                execute(
                    p.jit.as_ref().unwrap().0,
                    ptr::from_mut(c).cast(),
                    c.regions.as_mut_ptr(),
                    c.regions.len(),
                    regs.as_mut_ptr(),
                    &mut cu,
                )
            };
            let status = match rc {
                0 => 0,
                7 => 2,
                1 => 10,
                3 => 16,
                _ => panic!("{} native exit {rc}", c.run.path),
            };
            self.result = (status, regs[0], cu.try_into().unwrap());
        } else {
            let exe = if engine == Lean {
                p.lean.as_ref()
            } else {
                p.agave.as_ref()
            }
            .unwrap();
            let stack = c.regions[0].len as usize;
            let mut vm = EbpfVm::new(exe.get_loader().clone(), exe.get_sbpf_version(), c, stack);
            vm.registers[..11].copy_from_slice(&regs);
            let mut mode = if engine == Rust {
                ExecutionMode::Interpreted
            } else {
                ExecutionMode::Jit
            };
            let (_, result) = vm.execute_program(exe, &mut mode, frames);
            assert_eq!(matches!(mode, ExecutionMode::Interpreted), engine == Rust);
            let (status, r0) = match result {
                ProgramResult::Ok(v) => (0, v),
                ProgramResult::Err(EbpfError::SyscallError(_)) => (2, vm.registers[0]),
                ProgramResult::Err(EbpfError::ExceededMaxInstructions) => (10, vm.registers[0]),
                ProgramResult::Err(EbpfError::AccessViolation(..)) => (16, vm.registers[0]),
                other => panic!("{} {engine:?} {other:?}", c.run.path),
            };
            self.result = (status, r0, c.cu);
        }
    }
    fn check(&self, engine: Engine) {
        let c = &self.ctx;
        let r = &c.run;
        assert_eq!(
            self.result,
            (r.status, r.r0, r.left),
            "{engine:?} {} events {}/{}",
            r.path,
            c.cursor,
            r.events.len()
        );
        assert_eq!(c.cursor, r.events.len());
        for (i, (g, expected)) in c.regions.iter().zip(&r.regions).enumerate() {
            if g.writable == 0 {
                continue;
            }
            let data = unsafe { std::slice::from_raw_parts(g.data, g.len as usize) };
            if data != expected.expected {
                let off = data
                    .iter()
                    .zip(&expected.expected)
                    .position(|(a, b)| a != b);
                panic!(
                    "{engine:?} {} region {i} first difference {off:?}, lengths {} vs {}",
                    r.path,
                    data.len(),
                    expected.expected.len()
                );
            }
        }
    }
}

fn measure<T>(label: &str, f: impl FnOnce() -> T) -> (T, u128, [u64; 5]) {
    let mut counts = [0; 5];
    let external = env::var("BLOCK_STAT").ok();
    let enabled = external.as_deref() == Some(label);
    if external.is_none() {
        unsafe { pmu_start() }
    } else if enabled {
        gate(true)
    }
    let start = Instant::now();
    let v = f();
    let ns = start.elapsed().as_nanos();
    if external.is_none() {
        unsafe { pmu_stop(counts.as_mut_ptr()) }
    } else if enabled {
        gate(false)
    }
    (v, ns, counts)
}

fn compile(p: &mut Program, l: &Arc<BuiltinProgram<Context>>, t: bool) {
    let (bytes, ns, [ins, cy, br, bm, dram]) =
        measure(if t { "compile-Trjitt" } else { "compile-Agave" }, || {
            if t {
                let mut ptr = ptr::null_mut();
                let rc = unsafe {
                    lean_svm_jit_compile_program(p.elf.as_ptr(), p.elf.len() as u64, &mut ptr)
                };
                assert_eq!(rc, 0, "compile {}", p.key);
                p.jit = Some(Native(ptr));
                unsafe { lean_svm_jit_program_code_len(ptr) as usize }
            } else {
                let exe = Executable::from_elf(&p.elf, l.clone()).unwrap();
                exe.verify::<RequisiteVerifier>().unwrap();
                exe.jit_compile_agave().unwrap();
                let size = exe.get_compiled_program().unwrap().machine_code_length();
                p.agave = Some(exe);
                size
            }
        });
    assert!(bytes > 0);
    println!(
        "compile,{},{},{bytes},{ns},{ins},{cy},{br},{bm},{dram}",
        p.key,
        if t { "Trjitt" } else { "Agave" }
    );
}

fn replay(states: &mut [State], programs: &[Program], engine: Engine, round: usize) {
    let mut frames = vec![CallFrame::default(); 64];
    let (_, ns, [ins, cy, br, bm, dram]) = measure(
        &if round == 0 && engine != Lean {
            "cold".into()
        } else {
            format!("{engine:?}")
        },
        || {
            for s in states.iter_mut() {
                let t = Instant::now();
                s.invoke(&programs[s.ctx.run.program], engine, &mut frames);
                s.ns = t.elapsed().as_nanos();
            }
        },
    );
    let mut totals = vec![0; programs.len()];
    for s in states {
        s.check(engine);
        totals[s.ctx.run.program] += s.ns;
    }
    println!("block,{round},{engine:?},{ns},{ins},{cy},{br},{bm},{dram}");
    for (p, n) in programs.iter().zip(totals) {
        println!("program,{round},{engine:?},{},{n}", p.key);
    }
}

fn main() {
    let args: Vec<_> = env::args().collect();
    let dir = Path::new(&args[1]);
    let rounds: usize = args[2].parse().unwrap();
    let filter = args.get(3).map(String::as_str).unwrap_or("");
    let loader = loader();
    let mut programs: Vec<Program> = vec![];
    let mut runs = vec![];
    for line in fs::read_to_string(dir.join("order.txt")).unwrap().lines() {
        let (key, path) = line.split_once(' ').unwrap();
        if !key.starts_with(filter) {
            continue;
        }
        let i = programs
            .iter()
            .position(|p| p.key == key)
            .unwrap_or_else(|| {
                let elf = fs::read(dir.join("elf").join(format!("{key}.so"))).unwrap();
                programs.push(Program {
                    key: key.into(),
                    elf,
                    jit: None,
                    agave: None,
                    lean: None,
                });
                programs.len() - 1
            });
        runs.push(Arc::new(records::read(dir, path, i, &programs[i].elf)));
    }
    assert!(!runs.is_empty());
    println!("loaded,{},{}", runs.len(), programs.len());
    if env::var_os("BLOCK_STAT").is_none() {
        unsafe { pmu_init() }
    }
    for (i, p) in programs.iter_mut().enumerate() {
        for t in [i % 2 == 0, i % 2 == 1] {
            compile(p, &loader, t);
        }
        let (_, text) = p.agave.as_ref().unwrap().get_text_bytes();
        let mut count = 0;
        let mut pc = 0;
        while pc < text.len() {
            count += 1;
            pc += if text[pc] == ebpf::LD_DW_IMM { 16 } else { 8 };
        }
        assert_eq!(pc, text.len());
        println!("text,{},{},{}", p.key, text.len() / 8, count);
    }
    for r in &runs {
        let e = programs[r.program].agave.as_ref().unwrap();
        assert_eq!(
            (
                e.get_entrypoint_instruction_offset(),
                e.get_text_bytes().1.len() / 8,
                e.get_sbpf_version() as u64
            ),
            (r.entry, r.slots, r.version)
        );
    }
    let prepare = |engine| {
        runs.iter()
            .map(|r| {
                let p = &programs[r.program];
                State::new(
                    r.clone(),
                    if engine == Lean { &p.lean } else { &p.agave }
                        .as_ref()
                        .unwrap(),
                )
            })
            .collect::<Vec<_>>()
    };
    for round in 0..=rounds {
        let mut order = [Trjitt, Agave, Rust];
        order.rotate_left(round % 3);
        if (round / 3) % 2 != 0 {
            order.reverse()
        }
        for engine in order {
            replay(&mut prepare(engine), &programs, engine, round);
        }
    }
    if env::var("BLOCK_STAT").is_ok_and(|s| s != "Lean") {
        return;
    }
    assert_eq!(env::var("SBPF_JIT_BACKEND").as_deref(), Ok("trjitt-sem"));
    for p in &mut programs {
        let exe = Executable::from_elf(&p.elf, loader.clone()).unwrap();
        exe.jit_compile_trjitt().unwrap();
        assert_eq!(exe.get_compiled_program().unwrap().machine_code_length(), 0);
        p.lean = Some(exe);
    }
    let mut states: Vec<_> = runs
        .iter()
        .map(|r| State::new(r.clone(), programs[r.program].lean.as_ref().unwrap()))
        .collect();
    replay(&mut states, &programs, Lean, 0);
    println!("verified,{},{}", runs.len(), rounds);
}

fn gate(on: bool) {
    use std::io::{Read, Write};
    use std::mem::ManuallyDrop;
    use std::os::fd::FromRawFd;
    let pipe = |name| {
        let fd = env::var(name).unwrap().parse().unwrap();
        // These descriptors are inherited from the perf wrapper.
        ManuallyDrop::new(unsafe { fs::File::from_raw_fd(fd) })
    };
    pipe("PERF_CTL")
        .write_all(if on { b"enable\n" } else { b"disable\n" })
        .unwrap();
    let mut reply = [0; 5];
    pipe("PERF_ACK").read_exact(&mut reply).unwrap();
    assert_eq!(&reply, b"ack\n\0");
}
