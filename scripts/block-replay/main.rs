#[cfg(firedancer)]
mod firedancer;
#[cfg(feature = "llvm")]
mod oracle;
#[cfg(feature = "llvm-profile")]
mod profile;
use std::collections::BTreeMap;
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
use std::sync::atomic::{AtomicBool, Ordering::Relaxed};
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
    fn native_init(baseline: i32, presets: i32);
    fn native_compile(data: *const u8, n: u64, mode: i32, out: *mut *mut c_void) -> i64;
    fn native_compile_batch(
        elfs: *const *const u8,
        lens: *const u64,
        count: usize,
        mode: u32,
        outs: *mut *mut c_void,
    ) -> i64;
    fn native_size(p: *const c_void, baseline: i32) -> u64;
    fn native_free(p: *mut c_void, baseline: i32);
    fn native_flush();
    fn native_library_mem() -> i32;
    fn execute(
        p: *const c_void,
        state: *mut c_void,
        regions: *mut Region,
        n: usize,
        regs: *mut u64,
        cu: *mut i64,
        baseline: i32,
    ) -> i64;
    fn pmu_init();
    fn pmu_start();
    fn pmu_stop(values: *mut u64);
}

static LIBRARY_MEM: AtomicBool = AtomicBool::new(false);

struct Native(*mut c_void, i32);
impl Drop for Native {
    fn drop(&mut self) {
        unsafe { native_free(self.0, self.1) }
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

// sol_memcpy_, sol_memmove_, sol_memset_, sol_memcmp_
const MEMORY: [u32; 4] = [0x717c_c4a3, 0x4343_71f8, 0x3770_fb22, 0x5fdc_de31];

impl Context {
    /// Step over recorded memory calls the library executed itself, up to the one `at` accepts.
    /// Such a call succeeded and changed no mapping; its effect on memory, compute units and the
    /// rest of the run is compared with the recording like any other.
    fn skip_library_calls(&mut self, at: impl Fn(&records::Event) -> bool) {
        while let Some(e) = self.run.events.get(self.cursor) {
            if at(e) || !MEMORY.contains(&e.key) || e.failed || !e.resize.is_empty() {
                break;
            }
            self.cursor += 1;
        }
    }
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
    if LIBRARY_MEM.load(Relaxed) {
        let before = c.cu;
        c.skip_library_calls(|e| e.key == key && e.before == before);
    }
    let changed = !c.run.events[c.cursor].resize.is_empty();
    let (ret, failed) = c.event(key, std::array::from_fn(|i| *regs.add(i + 1)), true);
    *cu = c.cu as i64;
    if !failed {
        *regs = ret
    }
    failed as i32 | ((changed as i32) << 1)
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
    native: BTreeMap<Engine, Native>,
    agave: Option<Executable<Context>>,
    other: BTreeMap<Engine, Executable<Context>>,
    #[cfg(firedancer)]
    fd: Option<firedancer::Program>,
    #[cfg(feature = "llvm")]
    oracle: Option<oracle::Program>,
}

impl Program {
    fn exe(&self, engine: Engine) -> &Executable<Context> {
        self.other
            .get(&engine)
            .unwrap_or_else(|| self.agave.as_ref().unwrap())
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Engine {
    Trjitt,
    Quick,
    Tiered,
    Lazy,
    Compact,
    Baseline,
    Agave,
    Rust,
    Lean,
    #[cfg(firedancer)]
    Firedancer,
    #[cfg(feature = "lean-jit")]
    LeanJit,
    #[cfg(feature = "lean-jit")]
    LeanLazy,
    #[cfg(feature = "llvm")]
    Llvm,
}
use Engine::*;

impl Engine {
    fn is_trjitt(self) -> bool {
        matches!(self, Trjitt | Quick | Tiered | Lazy | Compact)
    }
}

fn engines() -> Vec<Engine> {
    let available = [
        Trjitt,
        Quick,
        Tiered,
        Lazy,
        Compact,
        Baseline,
        Agave,
        Rust,
        Lean,
        #[cfg(firedancer)]
        Firedancer,
        #[cfg(feature = "lean-jit")]
        LeanJit,
        #[cfg(feature = "lean-jit")]
        LeanLazy,
        #[cfg(feature = "llvm")]
        Llvm,
    ];
    let names = env::var("BLOCK_ENGINES").unwrap_or_else(|_| {
        let mut default = "Trjitt,Agave,Rust,Lean".to_string();
        if cfg!(firedancer) {
            default.push_str(",Firedancer");
        }
        if cfg!(feature = "lean-jit") {
            default.push_str(",LeanJit,LeanLazy");
        }
        default
    });
    let mut chosen = Vec::new();
    for name in names.split(',') {
        let e = *available
            .iter()
            .find(|e| format!("{e:?}") == name)
            .unwrap_or_else(|| panic!("unavailable engine {name}, built {available:?}"));
        assert!(!chosen.contains(&e));
        chosen.push(e);
    }
    chosen
}

struct State {
    ctx: Context,
    // Own each allocation until all VMs and mappings using it are gone.
    _memory: Vec<Vec<u8>>,
    result: (u64, u64, u64),
    ns: u128,
    #[cfg(firedancer)]
    fd: Option<firedancer::Inputs>,
}

impl State {
    fn new(run: Arc<Run>, exe: &Executable<Context>, _engine: Engine) -> Self {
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
            #[cfg(firedancer)]
            fd: (_engine == Firedancer).then(|| firedancer::Inputs::new(&ctx.regions)),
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
        let state = ptr::from_mut(c).cast();
        let r = c.regions.as_mut_ptr();
        let n = c.regions.len();
        let rc = unsafe {
            match engine {
                Trjitt | Quick | Tiered | Lazy | Compact | Baseline => {
                    let h = &p.native[&engine];
                    Some(execute(h.0, state, r, n, regs.as_mut_ptr(), &mut cu, h.1))
                }
                #[cfg(firedancer)]
                Firedancer => Some(firedancer::fd_execute(
                    p.fd.as_ref().unwrap().0,
                    state,
                    r,
                    n,
                    regs.as_mut_ptr(),
                    &mut cu,
                    self.fd.as_ref().unwrap().0,
                )),
                #[cfg(feature = "llvm")]
                Llvm => Some(p.oracle.as_ref().unwrap().invoke(
                    state,
                    r,
                    n,
                    regs.as_mut_ptr(),
                    &mut cu,
                )),
                _ => None,
            }
        };
        if LIBRARY_MEM.load(Relaxed) && engine.is_trjitt() {
            self.ctx.skip_library_calls(|_| false);
        }
        let c = &self.ctx;
        if let Some(rc) = rc {
            let status = match rc {
                0 => 0,
                7 => 2,
                1 => 10,
                3 => 16,
                _ => panic!("{} native exit {rc}", c.run.path),
            };
            self.result = (status, regs[0], cu.try_into().unwrap());
        } else {
            let c = &mut self.ctx;
            let exe = p.exe(engine);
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
            #[cfg(feature = "llvm-profile")]
            if engine == Rust {
                profile::collect(&p.key, exe, &vm.register_trace);
            }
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

fn compile(p: &mut Program, l: &Arc<BuiltinProgram<Context>>, engine: Engine) {
    let (bytes, ns, [ins, cy, br, bm, dram]) =
        measure(&format!("compile-{engine:?}"), || match engine {
            Trjitt | Quick | Tiered | Lazy | Compact | Baseline => {
                let mut ptr = ptr::null_mut();
                let mode = match engine {
                    Quick => 2,
                    Tiered => 3,
                    Lazy => 1,
                    Compact => 4,
                    Baseline => -1,
                    _ => 0,
                };
                let rc =
                    unsafe { native_compile(p.elf.as_ptr(), p.elf.len() as u64, mode, &mut ptr) };
                assert_eq!(rc, 0, "{engine:?} compile {}", p.key);
                let old = (engine == Baseline) as i32;
                p.native.insert(engine, Native(ptr, old));
                unsafe { native_size(ptr, old) as usize }
            }
            #[cfg(firedancer)]
            Firedancer => {
                p.fd = Some(firedancer::Program::load(&p.elf));
                0
            }
            _ => {
                let exe = Executable::from_elf(&p.elf, l.clone()).unwrap();
                exe.verify::<RequisiteVerifier>().unwrap();
                match engine {
                    Agave => exe.jit_compile_agave().unwrap(),
                    #[cfg(feature = "lean-jit")]
                    LeanJit => exe.jit_compile_lean().unwrap(),
                    #[cfg(feature = "lean-jit")]
                    LeanLazy => exe.jit_compile_lean_lazy().unwrap(),
                    _ => unreachable!(),
                }
                let size = exe.get_compiled_program().unwrap().machine_code_length();
                if engine == Agave {
                    p.agave = Some(exe);
                } else {
                    p.other.insert(engine, exe);
                }
                size
            }
        });
    if engine == Lazy {
        assert_eq!(bytes, 0);
    } else if matches!(engine, Trjitt | Quick | Tiered | Compact | Baseline | Agave) {
        assert!(bytes > 0);
    }
    println!(
        "compile,{},{engine:?},{bytes},{ns},{ins},{cy},{br},{bm},{dram}",
        p.key
    );
}

fn compile_native_batch(programs: &mut [Program], engine: Engine) {
    let mode: u32 = match engine {
        Trjitt => 0,
        Lazy => 1,
        Quick => 2,
        Tiered => 3,
        Compact => 4,
        _ => unreachable!(),
    };
    let elf_ptrs: Vec<*const u8> = programs.iter().map(|p| p.elf.as_ptr()).collect();
    let elf_lens: Vec<u64> = programs.iter().map(|p| p.elf.len() as u64).collect();
    let mut outs: Vec<*mut c_void> = vec![ptr::null_mut(); programs.len()];
    let ((), ns, [ins, cy, br, bm, dram]) = measure(&format!("compile-{engine:?}"), || {
        let rc = unsafe {
            native_compile_batch(
                elf_ptrs.as_ptr(),
                elf_lens.as_ptr(),
                programs.len(),
                mode,
                outs.as_mut_ptr(),
            )
        };
        assert_eq!(rc, 0, "{engine:?} batch compile failed with {rc}");
    });
    let total_elf_bytes: u128 = elf_lens.iter().map(|&n| u128::from(n).max(1)).sum();
    let mut total_code_bytes: usize = 0;
    let mut rem_ns = ns;
    let mut rem_pmu = [ins, cy, br, bm, dram];
    let last_idx = programs.len() - 1;
    for (i, (p, ptr)) in programs.iter_mut().zip(outs).enumerate() {
        assert!(!ptr.is_null(), "{engine:?} compile null handle {}", p.key);
        let bytes = unsafe { native_size(ptr, 0) as usize };
        if matches!(engine, Lazy | Tiered) && cfg!(target_arch = "x86_64") {
            assert_eq!(bytes, 0);
        } else {
            assert!(bytes > 0);
        }
        total_code_bytes += bytes;
        p.native.insert(engine, Native(ptr, 0));
        let weight = u128::from(p.elf.len() as u64).max(1);
        let share_ns = if i == last_idx {
            rem_ns.max(1)
        } else {
            let s = (ns * weight / total_elf_bytes).max(1);
            let capped = s.min(rem_ns.saturating_sub((last_idx - i) as u128)).max(1);
            rem_ns = rem_ns.saturating_sub(capped);
            capped
        };
        let mut share_pmu = [0u64; 5];
        for k in 0..5 {
            let tot = [ins, cy, br, bm, dram][k];
            if tot == 0 {
                share_pmu[k] = 0;
            } else if i == last_idx {
                share_pmu[k] = rem_pmu[k].max(1);
            } else {
                let s = ((u128::from(tot) * weight / total_elf_bytes) as u64).max(1);
                let reserve = (last_idx - i) as u64;
                let capped = if rem_pmu[k] > reserve {
                    s.min(rem_pmu[k] - reserve).max(1)
                } else {
                    1
                };
                rem_pmu[k] = rem_pmu[k].saturating_sub(capped);
                share_pmu[k] = capped;
            }
        }
        println!(
            "compile,{},{engine:?},{bytes},{share_ns},{},{},{},{},{}",
            p.key, share_pmu[0], share_pmu[1], share_pmu[2], share_pmu[3], share_pmu[4]
        );
    }
    println!(
        "compile_batch,{engine:?},{},{total_code_bytes},{ns},{ins},{cy},{br},{bm},{dram}",
        programs.len()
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
    let chosen = engines();
    println!(
        "engines,{}",
        chosen
            .iter()
            .map(|e| format!("{e:?}"))
            .collect::<Vec<_>>()
            .join(",")
    );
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
                    native: BTreeMap::new(),
                    agave: None,
                    other: BTreeMap::new(),
                    #[cfg(firedancer)]
                    fd: None,
                    #[cfg(feature = "llvm")]
                    oracle: None,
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
    LIBRARY_MEM.store(unsafe { native_library_mem() } != 0, Relaxed);
    unsafe {
        native_init(
            chosen.contains(&Baseline) as i32,
            chosen.iter().any(|e| matches!(e, Quick | Tiered | Lazy | Compact)) as i32,
        );
    }
    let compilers: Vec<_> = chosen
        .iter()
        .copied()
        .filter(|e| match *e {
            Rust | Lean => false,
            #[cfg(feature = "llvm")]
            Llvm => false,
            _ => true,
        })
        .collect();
    for &engine in &compilers {
        if matches!(engine, Trjitt | Quick | Tiered | Lazy | Compact) {
            compile_native_batch(&mut programs, engine);
        }
    }
    let mut serial_compilers: Vec<_> = compilers
        .iter()
        .copied()
        .filter(|e| !matches!(e, Trjitt | Quick | Tiered | Lazy | Compact))
        .collect();
    for p in &mut programs {
        for &engine in &serial_compilers {
            compile(p, &loader, engine);
        }
        if serial_compilers.len() > 1 {
            serial_compilers.rotate_left(1);
        }
        // The reference loader supplies the text census and mapping metadata
        // even in single-engine qualification and perf runs.
        if p.agave.is_none() {
            let exe = Executable::from_elf(&p.elf, loader.clone()).unwrap();
            exe.verify::<RequisiteVerifier>().unwrap();
            p.agave = Some(exe);
        }
        #[cfg(feature = "llvm")]
        if chosen.contains(&Llvm) {
            p.oracle = Some(oracle::Program::load(&p.key, p.agave.as_ref().unwrap()));
        }
        #[cfg(firedancer)]
        if let Some(fd) = &p.fd {
            let e = p.agave.as_ref().unwrap();
            assert_eq!(
                fd.1,
                [
                    e.get_entrypoint_instruction_offset() as u64,
                    e.get_text_bytes().1.len() as u64 / 8,
                    e.get_sbpf_version() as u64
                ],
                "{}",
                p.key
            );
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
    let warm: Vec<_> = chosen.iter().copied().filter(|e| *e != Lean).collect();
    for round in 0..=rounds {
        let mut order = warm.clone();
        let n = order.len();
        if n == 0 {
            break;
        }
        order.rotate_left(round % n);
        if (round / n) % 2 != 0 {
            order.reverse()
        }
        for engine in order {
            let mut states: Vec<_> = runs
                .iter()
                .map(|r| State::new(r.clone(), programs[r.program].exe(engine), engine))
                .collect();
            replay(&mut states, &programs, engine, round);
            // The background compiler runs at idle priority. A replay pinned to one core
            // never lets it finish, so a tiered handle would stay in its first generation.
            // BLOCK_TIER_FLUSH waits for queued promotions between passes, outside the
            // measured interval. The active sizes below show when each handle changed.
            if engine == Tiered && env::var_os("BLOCK_TIER_FLUSH").is_some() {
                unsafe { native_flush() }
            }
            #[cfg(feature = "llvm-profile")]
            if engine == Rust {
                assert_eq!(rounds, 0);
                for p in &programs {
                    profile::write(&p.key, p.exe(Agave), Path::new("profiles"));
                }
            }
            for p in &programs {
                let bytes = match engine {
                    Tiered | Lazy | Compact => unsafe { native_size(p.native[&engine].0, 0) as usize },
                    #[cfg(feature = "lean-jit")]
                    LeanLazy => p
                        .exe(engine)
                        .get_compiled_program()
                        .unwrap()
                        .machine_code_length(),
                    _ => break,
                };
                println!("active,{round},{engine:?},{},{bytes}", p.key);
            }
        }
    }
    if chosen.contains(&Lean) {
        assert_eq!(env::var("SBPF_JIT_BACKEND").as_deref(), Ok("trjitt-sem"));
        for p in &mut programs {
            let exe = Executable::from_elf(&p.elf, loader.clone()).unwrap();
            exe.jit_compile_trjitt().unwrap();
            assert_eq!(exe.get_compiled_program().unwrap().machine_code_length(), 0);
            p.other.insert(Lean, exe);
        }
        let mut states: Vec<_> = runs
            .iter()
            .map(|r| State::new(r.clone(), programs[r.program].exe(Lean), Lean))
            .collect();
        replay(&mut states, &programs, Lean, 0);
    }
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
