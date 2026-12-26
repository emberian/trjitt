//! What the adapter does around a run, which no result of a program shows.
//!
//! 1. A mapping of more than 64 regions has its table on the heap. The thread keeps that table
//!    between runs, and a run inside a run (a builtin that starts another program) gets one of
//!    its own: the outer program still reads its regions afterwards.
//! 2. Compiled programs leave the register of live ones in any order, and `runtime_stats` counts
//!    exactly those that remain.
//! 3. The last recorded runs of a block profile are handed out together and end together. Its
//!    file is written once, with all of them.

use crate::{agave_4_5_config, v3_elf};
use solana_sbpf::{
    aligned_memory::AlignedMemory,
    ebpf,
    elf::Executable,
    error::ProgramResult,
    memory_region::{MemoryMapping, MemoryRegion},
    program::{BuiltinProgram, JitCompiler},
    trjitt_jit::runtime_stats,
    verifier::RequisiteVerifier,
    vm::{CallFrame, Config, ContextObject, EbpfVm, EncryptedHostAddressToEbpfVm, ExecutionMode},
};
use std::{
    alloc::{GlobalAlloc, Layout, System},
    process::Command,
    ptr::NonNull,
    sync::{
        atomic::{AtomicU64, AtomicUsize, Ordering},
        Arc, Barrier,
    },
};

/// Counts the allocations of the sizes a region table of `WATCHED_ENTRIES` entries can have.
struct Counting;
static WATCHED_ENTRIES: AtomicUsize = AtomicUsize::new(usize::MAX / 64);
static WATCHED: AtomicU64 = AtomicU64::new(0);
/// `TrjittExtRegion` of `include/trjitt_host.h`.
const ENTRY: usize = 32;

impl Counting {
    #[inline]
    fn see(size: usize) {
        let entries = WATCHED_ENTRIES.load(Ordering::Relaxed);
        // A vector may round its first allocation up, never to twice the entries asked for.
        if size >= entries * ENTRY && size < 2 * entries * ENTRY {
            WATCHED.fetch_add(1, Ordering::Relaxed);
        }
    }
}

unsafe impl GlobalAlloc for Counting {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        Self::see(layout.size());
        System.alloc(layout)
    }
    unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
        System.dealloc(ptr, layout)
    }
    unsafe fn alloc_zeroed(&self, layout: Layout) -> *mut u8 {
        Self::see(layout.size());
        System.alloc_zeroed(layout)
    }
    unsafe fn realloc(&self, ptr: *mut u8, layout: Layout, new_size: usize) -> *mut u8 {
        Self::see(new_size);
        System.realloc(ptr, layout, new_size)
    }
}

#[global_allocator]
static ALLOCATOR: Counting = Counting;

struct Host {
    remaining: u64,
    mapping: MemoryMapping,
    /// The program that `enter` runs.
    inner: Option<Box<Run>>,
    /// Where `gate` waits for the other runs.
    gate: Option<Arc<Barrier>>,
}

impl ContextObject for Host {
    fn consume(&mut self, amount: u64) {
        self.remaining = self.remaining.saturating_sub(amount);
    }
    fn get_remaining(&self) -> u64 {
        self.remaining
    }
    fn active_mapping_ptr(&mut self) -> NonNull<MemoryMapping> {
        NonNull::from_mut(&mut self.mapping)
    }
}

/// A program with the memory of its runs.
struct Run {
    exe: Arc<Executable<Host>>,
    host: Host,
    frames: Vec<CallFrame>,
    stack_len: usize,
}

/// More regions than a table in place holds: read-only data, stack, heap, input and the accounts.
const ACCOUNTS: usize = 73;
const REGIONS: usize = 4 + ACCOUNTS;
const LAST: u64 = ebpf::MM_INPUT_START + 4096 * ACCOUNTS as u64;

impl Run {
    /// Account `i` holds `tag + i`, in memory of this run alone.
    fn new(cfg: &Config, exe: Arc<Executable<Host>>, tag: u64, inner: Option<Box<Run>>) -> Self {
        let stack_len = cfg.stack_size();
        let stack = Box::leak(Box::new(AlignedMemory::<{ ebpf::HOST_ALIGN }>::zero_filled(stack_len)));
        let heap = Box::leak(Box::new(AlignedMemory::<{ ebpf::HOST_ALIGN }>::zero_filled(1024)));
        let input = Box::leak(Box::new([0u64; 8]));
        let accounts = Box::leak((0..ACCOUNTS as u64).map(|i| tag + i).collect::<Box<[u64]>>());
        let mut regions = vec![
            exe.get_ro_region(),
            MemoryRegion::new(&raw mut stack.as_slice_mut()[..], ebpf::MM_STACK_START),
            MemoryRegion::new(&raw mut heap.as_slice_mut()[..], ebpf::MM_HEAP_START),
            MemoryRegion::new(
                std::ptr::slice_from_raw_parts_mut(input.as_mut_ptr().cast::<u8>(), 64),
                ebpf::MM_INPUT_START,
            ),
        ];
        for (i, account) in accounts.iter_mut().enumerate() {
            regions.push(MemoryRegion::new(
                std::ptr::slice_from_raw_parts_mut(std::ptr::from_mut(account).cast::<u8>(), 8),
                ebpf::MM_INPUT_START + 4096 * (i as u64 + 1),
            ));
        }
        assert_eq!(regions.len(), REGIONS);
        let mapping = unsafe { MemoryMapping::new(regions, cfg, exe.get_sbpf_version()) }
            .expect("MemoryMapping");
        Self {
            exe,
            host: Host { remaining: 0, mapping, inner, gate: None },
            frames: vec![CallFrame::default(); cfg.max_call_depth],
            stack_len,
        }
    }

    fn run(&mut self) -> u64 {
        self.host.remaining = 1000;
        let mut vm = EbpfVm::new(
            self.exe.get_loader().clone(),
            self.exe.get_sbpf_version(),
            &mut self.host,
            self.stack_len,
        );
        vm.registers[1] = LAST;
        let (_, result) =
            vm.execute_program(&self.exe, &mut ExecutionMode::PreferJit, &mut self.frames);
        result.unwrap()
    }
}

fn enter(
    mut vm_addr: EncryptedHostAddressToEbpfVm<Host>,
    _a: u64,
    _b: u64,
    _c: u64,
    _d: u64,
    _e: u64,
) {
    unsafe {
        vm_addr.with_vm(|vm| {
            let inner = std::ptr::from_mut::<Run>(vm.context().inner.as_deref_mut().expect("a program to enter"));
            let value = (*inner).run();
            vm.program_result = ProgramResult::Ok(value);
        });
    }
}

fn cg_enter(jit: &mut JitCompiler<Host>) {
    jit.emit_external_call(enter);
}

fn gate(
    mut vm_addr: EncryptedHostAddressToEbpfVm<Host>,
    _a: u64,
    _b: u64,
    _c: u64,
    _d: u64,
    _e: u64,
) {
    unsafe {
        vm_addr.with_vm(|vm| {
            if let Some(gate) = vm.context().gate.clone() {
                gate.wait();
            }
            vm.program_result = ProgramResult::Ok(0);
        });
    }
}

fn cg_gate(jit: &mut JitCompiler<Host>) {
    jit.emit_external_call(gate);
}

fn enc(opc: u8, dst: u8, src: u8, off: i16, imm: i32) -> [u8; 8] {
    let mut b = [0u8; 8];
    b[0] = opc;
    b[1] = (dst & 0x0f) | ((src & 0x0f) << 4);
    b[2..4].copy_from_slice(&off.to_le_bytes());
    b[4..8].copy_from_slice(&imm.to_le_bytes());
    b
}

fn build(loader: &Arc<BuiltinProgram<Host>>, insns: &[[u8; 8]]) -> Arc<Executable<Host>> {
    let exe = Executable::from_elf(&v3_elf(&[7; 32], insns), loader.clone()).expect("elf");
    exe.verify::<RequisiteVerifier>().expect("verify");
    exe.jit_compile().expect("compile");
    Arc::new(exe)
}

fn setup() -> (Config, Arc<BuiltinProgram<Host>>) {
    // Many regions in the input's 4 GiB, as with accounts mapped directly.
    let mut cfg = agave_4_5_config(true);
    cfg.aligned_memory_mapping = false;
    let mut loader = BuiltinProgram::<Host>::new_loader(cfg.clone());
    loader.register_function("enter", (enter, cg_enter)).expect("register enter");
    loader.register_function("gate", (gate, cg_gate)).expect("register gate");
    (cfg, Arc::new(loader))
}

const OUTER: u64 = 0x1000;
const INNER: u64 = 0x2000;

fn tables(cfg: &Config, loader: &Arc<BuiltinProgram<Host>>) {
    let enter = ebpf::hash_symbol_name(b"enter") as i32;
    let inner = build(loader, &[
        enc(0x79, 0, 1, 0, 0), // ldxdw r0, [r1]
        enc(0x95, 0, 0, 0, 0), // exit
    ]);
    let outer = build(loader, &[
        enc(0xbf, 6, 1, 0, 0),     // mov64 r6, r1
        enc(0x85, 0, 0, 0, enter), // the inner program runs, on regions of its own
        enc(0xbf, 7, 0, 0, 0),     // mov64 r7, r0
        enc(0x79, 0, 6, 0, 0),     // ldxdw r0, [r6]: this program's last account, by its own table
        enc(0x0f, 0, 7, 0, 0),     // add64 r0, r7
        enc(0x95, 0, 0, 0, 0),     // exit
    ]);
    let inner = Run::new(cfg, inner, INNER, None);
    let mut outer = Run::new(cfg, outer, OUTER, Some(Box::new(inner)));
    let both = OUTER + INNER + 2 * (ACCOUNTS as u64 - 1);

    const RUNS: u64 = 200;
    // The first runs find the thread without tables, one for each of the two depths.
    for _ in 0..2 {
        assert_eq!(outer.run(), both);
    }
    let native = runtime_stats().trjitt_invocations;
    WATCHED_ENTRIES.store(REGIONS, Ordering::Relaxed);
    let before = WATCHED.load(Ordering::Relaxed);
    for _ in 0..RUNS {
        assert_eq!(outer.run(), both, "the outer program read another run's regions");
    }
    let allocated = WATCHED.load(Ordering::Relaxed) - before;
    WATCHED_ENTRIES.store(usize::MAX / 64, Ordering::Relaxed);
    // Both programs ran as native code each time: the tables under test were built.
    assert_eq!(runtime_stats().trjitt_invocations - native, 2 * RUNS);
    assert_eq!(
        allocated, 0,
        "{allocated} region tables of {REGIONS} entries allocated in {RUNS} runs of a program that enters another"
    );
    println!("ADAPTER|tables|{RUNS} nested runs over {REGIONS} regions, no table allocated");
}

fn handles(loader: &Arc<BuiltinProgram<Host>>) {
    const PROGRAMS: usize = 1024;
    let base = runtime_stats();
    let mut live: Vec<Arc<Executable<Host>>> = (0..PROGRAMS)
        .map(|i| build(loader, &[enc(0xb7, 0, 0, 0, i as i32), enc(0x95, 0, 0, 0, 0)]))
        .collect();
    let full = runtime_stats();
    assert_eq!(full.active_handles, base.active_handles + PROGRAMS as u64);
    assert!(full.active_code_bytes > base.active_code_bytes);
    let mut bytes = full.active_code_bytes;
    let mut state = 0x9E37_79B9_7F4A_7C15u64;
    let start = std::time::Instant::now();
    while !live.is_empty() {
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        drop(live.swap_remove(state as usize % live.len()));
        let now = runtime_stats();
        assert_eq!(now.active_handles, base.active_handles + live.len() as u64);
        assert!(now.active_code_bytes < bytes, "a dropped program still counts");
        bytes = now.active_code_bytes;
    }
    assert_eq!(bytes, base.active_code_bytes);
    println!("ADAPTER|handles|{PROGRAMS} programs dropped in mixed order, counted after each, in {:?}", start.elapsed());
}

pub fn worker() {
    let (cfg, loader) = setup();
    handles(&loader);
    tables(&cfg, &loader);
}

#[cfg(target_os = "linux")]
mod watch {
    //! Files moved into a directory, from the kernel: `inotify(7)`.
    use std::ffi::{c_char, c_int, c_void, CString};

    extern "C" {
        fn inotify_init1(flags: c_int) -> c_int;
        fn inotify_add_watch(fd: c_int, path: *const c_char, mask: u32) -> c_int;
        fn read(fd: c_int, buf: *mut c_void, count: usize) -> isize;
    }
    const IN_MOVED_TO: u32 = 0x80;
    const IN_NONBLOCK: c_int = 0o4000;

    pub struct Moves(c_int);

    impl Moves {
        pub fn of(dir: &str) -> Self {
            let path = CString::new(dir).expect("path");
            let fd = unsafe { inotify_init1(IN_NONBLOCK) };
            assert!(fd >= 0, "inotify_init1");
            assert!(unsafe { inotify_add_watch(fd, path.as_ptr(), IN_MOVED_TO) } >= 0, "inotify_add_watch");
            Self(fd)
        }

        /// The names moved into the directory since the last call.
        pub fn names(&self) -> Vec<String> {
            let mut names = Vec::new();
            let mut buf = [0u8; 4096];
            loop {
                let got = unsafe { read(self.0, buf.as_mut_ptr().cast(), buf.len()) };
                if got <= 0 {
                    return names;
                }
                let mut at = 0usize;
                while at + 16 <= got as usize {
                    let word = |i: usize| u32::from_ne_bytes(buf[at + i..at + i + 4].try_into().unwrap());
                    let (mask, len) = (word(4), word(12) as usize);
                    let name = &buf[at + 16..at + 16 + len];
                    if mask & IN_MOVED_TO != 0 {
                        let end = name.iter().position(|b| *b == 0).unwrap_or(len);
                        names.push(String::from_utf8_lossy(&name[..end]).into_owned());
                    }
                    at += 16 + len;
                }
            }
        }
    }
}

/// With `TRJITT_PROFILE_DIR=dir` and `TRJITT_PROFILE_RUNS=8`.
#[cfg(target_os = "linux")]
pub fn profile_worker(dir: &str) {
    const RUNS: usize = 8;
    struct Shared<T>(T);
    // Hosts run one compiled program on many threads.
    unsafe impl<T> Sync for Shared<T> {}

    let moves = watch::Moves::of(dir);
    let (cfg, loader) = setup();
    let gate = ebpf::hash_symbol_name(b"gate") as i32;
    let exe = build(&loader, &[
        enc(0x85, 0, 0, 0, gate), // every recorded run is here before the first one ends
        enc(0xb7, 0, 0, 0, 7),
        enc(0x95, 0, 0, 0, 0),
    ]);
    let shared = Shared((cfg, exe));
    let all = Arc::new(Barrier::new(RUNS));
    std::thread::scope(|threads| {
        for _ in 0..RUNS {
            let (shared, all) = (&shared, all.clone());
            threads.spawn(move || {
                let mut run = Run::new(&shared.0 .0, shared.0 .1.clone(), 0, None);
                run.host.gate = Some(all);
                assert_eq!(run.run(), 7);
            });
        }
    });
    let written = moves.names();
    assert_eq!(written.len(), 1, "the profile of {RUNS} runs that ended together was written as {written:?}");
    let file = std::fs::read(std::path::Path::new(dir).join(&written[0])).expect("the profile");
    let words: Vec<u32> =
        file.chunks_exact(4).map(|b| u32::from_le_bytes(b.try_into().unwrap())).collect();
    // `trjitt_profile_write`: a magic word, the kinds, blocks and edges, then each kind with its runs.
    let recorded: u32 = (0..words[1] as usize).map(|kind| words[5 + 2 * kind]).sum();
    assert_eq!(recorded as usize, RUNS, "runs in the one file that was written");

    // The profile is complete: later runs are native code, and nothing is written for them.
    let native = runtime_stats().trjitt_invocations;
    let (cfg, exe) = shared.0;
    let mut run = Run::new(&cfg, exe, 0, None);
    assert_eq!(run.run(), 7);
    assert_eq!(runtime_stats().trjitt_invocations - native, 1);
    drop(run);
    assert_eq!(moves.names(), Vec::<String>::new(), "a complete profile was written again");
    println!("ADAPTER|profile|{RUNS} runs that ended together, one file with all of them");
}

fn checked(mut cmd: Command, what: &str) {
    let out = cmd
        .envs([("SBPF_JIT_BACKEND", "trjitt"), ("TRJITT_OPT_PRESET", "quick"), ("TRJITT_STATS", "1")])
        .output()
        .expect("spawn worker");
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert!(
        out.status.success(),
        "{what} failed:\nstdout={stdout}\nstderr={}",
        String::from_utf8_lossy(&out.stderr)
    );
    stdout.lines().filter(|l| l.starts_with("ADAPTER|")).for_each(|l| println!("[agave-4.5.x adapter] {l}"));
}

pub fn compare(exe: &std::path::Path) {
    let mut cmd = Command::new(exe);
    cmd.arg("--adapter-worker").env_remove("TRJITT_PROFILE_DIR").env_remove("TRJITT_PROFILE_RUNS");
    checked(cmd, "region tables and handles");
    #[cfg(target_os = "linux")]
    {
        let dir = std::env::temp_dir().join(format!("trjitt-profile-once-{}", std::process::id()));
        std::fs::create_dir_all(&dir).expect("profile directory");
        let mut cmd = Command::new(exe);
        cmd.arg("--profile-worker").arg(&dir).env("TRJITT_PROFILE_DIR", &dir).env("TRJITT_PROFILE_RUNS", "8");
        checked(cmd, "one profile file for runs that end together");
        std::fs::remove_dir_all(&dir).expect("remove the profile directory");
    }
}
