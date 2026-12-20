//! Drop-in `trjitt` JIT backend for `solana-sbpf 0.23.0` (`solana-program-runtime 4.3.2` / `LiteSVM 0.18.3`).
//!
//! Controlled by environment variables at runtime:
//! - `SBPF_JIT_BACKEND=agave` (default when unset): stock `solana-sbpf 0.23.0` x86-64 JIT (`src/jit.rs`).
//! - `SBPF_JIT_BACKEND=interpreter`: skip JIT compilation so `PreferJit` executes the Rust interpreter.
//! - `SBPF_JIT_BACKEND=trjitt`: verified `trjitt` native JIT via `TRJITT_LIB` (`libleansvm_jit.{so,dylib}`),
//!   using `TRJITT_OPT_PRESET` (`full`, `lazy`/`on_the_fly`, `quick`, `tiered`, `compact`).
//! - `SBPF_JIT_BACKEND=trjitt-sem`: execute formal Lean `Trjitt.Sbpf.runFuel` via `TRJITT_LIB`.

#![allow(missing_docs, clippy::arithmetic_side_effects, clippy::ptr_as_ptr)]

use std::convert::TryFrom;
use std::ffi::{c_void, CString};
use std::sync::{
    atomic::{AtomicU64, Ordering},
    Mutex, OnceLock,
};
use std::time::Instant;

use crate::{
    ebpf,
    elf::Executable,
    error::{EbpfError, ProgramResult, StableResult},
    memory_region::{AccessType, MemoryMapping, MemoryRegion},
    program::{BuiltinFunction, SBPFVersion},
    vm::{ContextObject, EbpfVm},
};

pub const UNKNOWN_PC: u64 = u64::MAX;

const EXIT_OK: u32 = 0;
const EXIT_OOC: u32 = 1;
const EXIT_DIV: u32 = 2;
const EXIT_ACCESS_VIOLATION: u32 = 3;
const EXIT_CALL_DEPTH: u32 = 4;
const EXIT_INVALID_CALL: u32 = 5;
const EXIT_OVERRUN: u32 = 6;
const EXIT_SYSCALL_ABORT: u32 = 7;

const FAULT_NONE: u32 = 0;
const FAULT_LOAD_AV: u32 = 1;
const FAULT_STORE_AV: u32 = 2;
const FAULT_STACK_GAP_AV: u32 = 3;
const FAULT_DIV_BY_ZERO: u32 = 4;
const FAULT_DIV_OVERFLOW: u32 = 5;
const FAULT_UNSUPPORTED_INSN: u32 = 6;
const HOST_REGIONS_UNCHANGED: u32 = 1 << 31;

const EXT_REGION_WRITABLE: u32 = 1 << 0;
const EXT_REGION_COW: u32 = 1 << 1;
const EXT_REGION_GROWABLE: u32 = 1 << 2;

const HOST_FLAG_EXEC_SEMANTICS: u32 = 1 << 0;
const HOST_FLAG_QUICK: u32 = 1 << 1;
const HOST_FLAG_TIERED: u32 = 1 << 2;

/// Native compilation policy matching `LEAN_SVM_MODE_*` from `include/lean_svm_jit.h`.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
#[repr(u32)]
pub enum TrjittCompileMode {
    #[default]
    Full = 0,
    OnTheFly = 1,
    Quick = 2,
    Tiered = 3,
    Compact = 4,
}

impl TrjittCompileMode {
    pub fn from_env() -> Result<Self, EbpfError> {
        match std::env::var("TRJITT_OPT_PRESET").as_deref() {
            Err(std::env::VarError::NotPresent) | Ok("full" | "eager") => Ok(Self::Full),
            Ok("lazy" | "on_the_fly" | "on-the-fly" | "otf") => Ok(Self::OnTheFly),
            Ok("quick") => Ok(Self::Quick),
            Ok("tiered" | "auto") => Ok(Self::Tiered),
            Ok("compact") => Ok(Self::Compact),
            _ => Err(EbpfError::JitNotCompiled),
        }
    }

    fn host_flags(self) -> u32 {
        match self {
            Self::Full | Self::OnTheFly | Self::Compact => 0,
            Self::Quick => HOST_FLAG_QUICK,
            Self::Tiered => HOST_FLAG_TIERED,
        }
    }
}

/// Diagnostic runtime telemetry queried outside timed transaction loops.
#[derive(Clone, Debug, Default)]
pub struct JitRuntimeStats {
    pub backend: &'static str,
    pub trjitt_compiles: u64,
    pub agave_compiles: u64,
    pub trjitt_invocations: u64,
    pub agave_invocations: u64,
    pub total_compile_ns: u64,
    pub active_code_bytes: u64,
}

static TRJITT_COMPILES: AtomicU64 = AtomicU64::new(0);
static AGAVE_COMPILES: AtomicU64 = AtomicU64::new(0);
static TRJITT_INVOCATIONS: AtomicU64 = AtomicU64::new(0);
static AGAVE_INVOCATIONS: AtomicU64 = AtomicU64::new(0);
static TOTAL_COMPILE_NS: AtomicU64 = AtomicU64::new(0);
static AGAVE_ACTIVE_BYTES: AtomicU64 = AtomicU64::new(0);

enum TrackedHandle {
    Elf(usize),
    Host(usize),
}

static LIVE_TRJITT_HANDLES: Mutex<Vec<(usize, TrackedHandle)>> = Mutex::new(Vec::new());
static NEXT_HANDLE_ID: AtomicU64 = AtomicU64::new(1);

#[allow(dead_code)]
pub(crate) fn record_agave_compile(code_bytes: usize, elapsed_ns: u64) {
    AGAVE_COMPILES.fetch_add(1, Ordering::Relaxed);
    TOTAL_COMPILE_NS.fetch_add(elapsed_ns, Ordering::Relaxed);
    AGAVE_ACTIVE_BYTES.fetch_add(code_bytes as u64, Ordering::Relaxed);
}

#[allow(dead_code)]
pub(crate) fn record_agave_drop(code_bytes: usize) {
    AGAVE_ACTIVE_BYTES.fetch_sub(code_bytes as u64, Ordering::Relaxed);
}

#[allow(dead_code)]
pub(crate) fn record_agave_invoke() {
    AGAVE_INVOCATIONS.fetch_add(1, Ordering::Relaxed);
}

pub fn reset_runtime_stats() {
    TRJITT_COMPILES.store(0, Ordering::Relaxed);
    AGAVE_COMPILES.store(0, Ordering::Relaxed);
    TRJITT_INVOCATIONS.store(0, Ordering::Relaxed);
    AGAVE_INVOCATIONS.store(0, Ordering::Relaxed);
    TOTAL_COMPILE_NS.store(0, Ordering::Relaxed);
}

pub fn runtime_stats() -> JitRuntimeStats {
    let backend = if interpreter_only_by_env() {
        "interpreter"
    } else if semantics_mode_by_env() {
        "trjitt-sem"
    } else if selected_by_env() {
        "trjitt"
    } else {
        "agave"
    };
    let active_code_bytes = if selected_by_env() && !semantics_mode_by_env() {
        let guard = LIVE_TRJITT_HANDLES
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        if guard.is_empty() {
            0
        } else {
            let l = lib();
            let mut sum = 0u64;
            for &(_, ref h) in guard.iter() {
                unsafe {
                    match *h {
                        TrackedHandle::Elf(p) => {
                            if let Some(f) = l.elf_code_len {
                                sum += f(p as *const LeanSvmCompiledProgram);
                            }
                        }
                        TrackedHandle::Host(p) => {
                            sum += (l.code_len)(p as *const TrjittHostProgram);
                        }
                    }
                }
            }
            sum
        }
    } else {
        AGAVE_ACTIVE_BYTES.load(Ordering::Relaxed)
    };
    JitRuntimeStats {
        backend,
        trjitt_compiles: TRJITT_COMPILES.load(Ordering::Relaxed),
        agave_compiles: AGAVE_COMPILES.load(Ordering::Relaxed),
        trjitt_invocations: TRJITT_INVOCATIONS.load(Ordering::Relaxed),
        agave_invocations: AGAVE_INVOCATIONS.load(Ordering::Relaxed),
        total_compile_ns: TOTAL_COMPILE_NS.load(Ordering::Relaxed),
        active_code_bytes,
    }
}

#[repr(C)]
#[derive(Copy, Clone)]
struct TrjittExtRegion {
    vm_addr: u64,
    len: u64,
    host_ptr: *mut u8,
    flags: u32,
    region_index: u32,
}

const EXT_INLINE_CAP: usize = 48;

struct ExtRegionsBuf<const N: usize> {
    inline: [std::mem::MaybeUninit<TrjittExtRegion>; N],
    len: usize,
    spill: Vec<TrjittExtRegion>,
}

impl<const N: usize> ExtRegionsBuf<N> {
    #[inline]
    fn new() -> Self {
        Self {
            inline: [const { std::mem::MaybeUninit::uninit() }; N],
            len: 0,
            spill: Vec::new(),
        }
    }

    #[inline]
    fn clear(&mut self) {
        self.len = 0;
        self.spill.clear();
    }

    #[inline]
    fn inline_slice(&self) -> &[TrjittExtRegion] {
        unsafe {
            std::slice::from_raw_parts(self.inline.as_ptr() as *const TrjittExtRegion, self.len)
        }
    }

    #[inline]
    fn push(&mut self, region: TrjittExtRegion) {
        if self.spill.is_empty() && self.len < N {
            self.inline[self.len].write(region);
            self.len += 1;
        } else {
            if self.spill.is_empty() {
                self.spill.reserve(N * 2);
                let init = unsafe {
                    std::slice::from_raw_parts(
                        self.inline.as_ptr() as *const TrjittExtRegion,
                        self.len,
                    )
                };
                self.spill.extend_from_slice(init);
            }
            self.spill.push(region);
        }
    }

    #[inline]
    fn as_slice(&self) -> &[TrjittExtRegion] {
        if self.spill.is_empty() {
            self.inline_slice()
        } else {
            &self.spill
        }
    }
}

#[repr(C)]
struct TrjittHostConfig {
    text_vaddr: u64,
    max_call_depth: u32,
    stack_frame_size: u32,
    enable_stack_frame_gaps: u32,
    flags: u32,
    reserved: u64,
}

#[repr(C)]
struct TrjittNativeCtx {
    regs: [u64; 11],
    cu: i64,
    exit_code: u32,
    syscall_id: u32,
    rodata_ptr: *mut u8,
    rodata_len: u64,
    stack_ptr: *mut u8,
    stack_len: u64,
    heap_ptr: *mut u8,
    heap_len: u64,
    input_ptr: *mut u8,
    input_len: u64,
    rodata_vaddr: u64,
    syscall_trampoline: Option<unsafe extern "C" fn(*mut TrjittNativeCtx) -> i64>,
    user_data: *mut c_void,
    halt_pc: u64,
    stack_wptr: *mut u8,
    stack_wlen: u64,
    heap_wptr: *mut u8,
    heap_wlen: u64,
    input_wptr: *mut u8,
    input_wlen: u64,
    fault_vaddr: u64,
    fault_len: u32,
    fault_kind: u32,
    ext_regions_ptr: *const TrjittExtRegion,
    ext_regions_count: u64,
}

const _: () = assert!(std::mem::size_of::<TrjittExtRegion>() == 0x20);
const _: () = assert!(std::mem::size_of::<TrjittHostConfig>() == 0x20);
const _: () = assert!(std::mem::size_of::<TrjittNativeCtx>() == 0x118);

#[repr(C)]
struct TrjittHostProgram {
    _opaque: [u8; 0],
}

#[repr(C)]
struct LeanSvmCompiledProgram {
    _opaque: [u8; 0],
}

type CompileWithRegistriesFn = unsafe extern "C" fn(
    *const u8,
    u64,
    u64,
    u32,
    *const TrjittHostConfig,
    *const u32,
    u64,
    *const u32,
    u64,
    *mut *mut TrjittHostProgram,
) -> i64;
type CodeLenFn = unsafe extern "C" fn(*const TrjittHostProgram) -> u64;
type Entry = unsafe extern "C" fn(*mut TrjittNativeCtx);
type GetEntry = unsafe extern "C" fn(*const TrjittHostProgram) -> Option<Entry>;
type ExecFn = unsafe extern "C" fn(*const TrjittHostProgram, *mut TrjittNativeCtx) -> i64;
type FreeFn = unsafe extern "C" fn(*mut TrjittHostProgram);
type CtxSizeFn = unsafe extern "C" fn() -> u64;

type CompileMode =
    unsafe extern "C" fn(*const u8, u64, u32, *mut *mut LeanSvmCompiledProgram) -> i64;
type ExecElf = unsafe extern "C" fn(*const LeanSvmCompiledProgram, *mut TrjittNativeCtx) -> i64;
type FreeElf = unsafe extern "C" fn(*mut LeanSvmCompiledProgram);
type ElfCodeLen = unsafe extern "C" fn(*const LeanSvmCompiledProgram) -> u64;

struct TrjittLib {
    compile_with_registries: CompileWithRegistriesFn,
    code_len: CodeLenFn,
    exec: ExecFn,
    get_entry: Option<GetEntry>,
    exec_semantics: Option<ExecFn>,
    free: FreeFn,
    compile_mode: Option<CompileMode>,
    exec_elf: Option<ExecElf>,
    free_elf: Option<FreeElf>,
    elf_code_len: Option<ElfCodeLen>,
}

static LIB: OnceLock<TrjittLib> = OnceLock::new();

pub fn selected_by_env() -> bool {
    static SELECTED: OnceLock<bool> = OnceLock::new();
    *SELECTED.get_or_init(|| {
        std::env::var("SBPF_JIT_BACKEND")
            .map(|v| {
                let s = v.trim();
                s.eq_ignore_ascii_case("trjitt")
                    || s.eq_ignore_ascii_case("trjitt-sem")
                    || s.eq_ignore_ascii_case("trjitt_sem")
            })
            .unwrap_or(false)
    })
}

pub fn semantics_mode_by_env() -> bool {
    static SEM: OnceLock<bool> = OnceLock::new();
    *SEM.get_or_init(|| {
        std::env::var("SBPF_JIT_BACKEND")
            .map(|v| {
                let s = v.trim();
                s.eq_ignore_ascii_case("trjitt-sem") || s.eq_ignore_ascii_case("trjitt_sem")
            })
            .unwrap_or(false)
    })
}

pub fn interpreter_only_by_env() -> bool {
    static INTERP: OnceLock<bool> = OnceLock::new();
    *INTERP.get_or_init(|| {
        std::env::var("SBPF_JIT_BACKEND")
            .map(|v| {
                let s = v.trim();
                s.eq_ignore_ascii_case("interpreter") || s.eq_ignore_ascii_case("interp")
            })
            .unwrap_or(false)
    })
}

unsafe fn sym<T: Copy>(handle: *mut c_void, name: &str, path: &str) -> T {
    let cname = CString::new(name).unwrap();
    let p = libc::dlsym(handle, cname.as_ptr());
    if p.is_null() {
        panic!(
            "trjitt backend: symbol `{}` not found in TRJITT_LIB={}",
            name, path
        );
    }
    std::mem::transmute_copy::<*mut c_void, T>(&p)
}

unsafe fn opt_sym<T: Copy>(handle: *mut c_void, name: &str) -> Option<T> {
    let cname = CString::new(name).unwrap();
    let p = libc::dlsym(handle, cname.as_ptr());
    if p.is_null() {
        None
    } else {
        Some(std::mem::transmute_copy::<*mut c_void, T>(&p))
    }
}

fn lib() -> &'static TrjittLib {
    LIB.get_or_init(|| {
        let path = std::env::var("TRJITT_LIB").unwrap_or_else(|_| {
            panic!(
                "SBPF_JIT_BACKEND=trjitt/trjitt-sem requires TRJITT_LIB to name trjitt's \
                 libleansvm_jit shared library"
            )
        });
        let cpath = CString::new(path.clone()).unwrap();
        let handle = unsafe { libc::dlopen(cpath.as_ptr(), libc::RTLD_NOW | libc::RTLD_LOCAL) };
        if handle.is_null() {
            let err = unsafe { std::ffi::CStr::from_ptr(libc::dlerror()) };
            panic!(
                "trjitt backend: dlopen(TRJITT_LIB={}) failed: {:?}",
                path, err
            );
        }
        unsafe {
            let ctx_size: CtxSizeFn = sym(handle, "trjitt_host_ctx_size", &path);
            let size = ctx_size();
            if size != std::mem::size_of::<TrjittNativeCtx>() as u64 {
                panic!(
                    "trjitt backend: TrjittNativeCtx is {} bytes in {}, expected {}",
                    size,
                    path,
                    std::mem::size_of::<TrjittNativeCtx>()
                );
            }
            TrjittLib {
                compile_with_registries: sym(handle, "trjitt_host_compile_with_registries", &path),
                code_len: sym(handle, "trjitt_host_code_len", &path),
                exec: sym(handle, "trjitt_host_exec", &path),
                get_entry: opt_sym(handle, "trjitt_host_fn_ptr"),
                exec_semantics: opt_sym(handle, "trjitt_host_exec_semantics"),
                free: sym(handle, "trjitt_host_free", &path),
                compile_mode: opt_sym(handle, "lean_svm_jit_compile_program_with_mode"),
                exec_elf: opt_sym(handle, "trjitt_host_exec_program"),
                free_elf: opt_sym(handle, "lean_svm_jit_free_program"),
                elf_code_len: opt_sym(handle, "lean_svm_jit_program_code_len"),
            }
        }
    })
}

fn map_version(ver: SBPFVersion) -> Option<u32> {
    match ver {
        SBPFVersion::V0 => Some(0),
        SBPFVersion::V1 => Some(1),
        SBPFVersion::V2 => Some(2),
        SBPFVersion::V3 | SBPFVersion::V4 => Some(3),
        SBPFVersion::Reserved => None,
    }
}

enum Handle {
    Host {
        prog: *mut TrjittHostProgram,
        entry: Option<Entry>,
    },
    Elf {
        prog: *mut LeanSvmCompiledProgram,
        exec: ExecElf,
        free: FreeElf,
    },
}

pub struct TrjittJitProgram {
    id: usize,
    handle: Handle,
    code_len: usize,
    mode: Option<TrjittCompileMode>,
    lower_rodata: bool,
}

unsafe impl Send for TrjittJitProgram {}
unsafe impl Sync for TrjittJitProgram {}

impl Drop for TrjittJitProgram {
    fn drop(&mut self) {
        if let Ok(mut guard) = LIVE_TRJITT_HANDLES.lock() {
            if let Some(pos) = guard.iter().position(|(id, _)| *id == self.id) {
                guard.swap_remove(pos);
            }
        }
        unsafe {
            match self.handle {
                Handle::Host { prog, .. } => (lib().free)(prog),
                Handle::Elf { prog, free, .. } => free(prog),
            }
        }
    }
}

impl std::fmt::Debug for TrjittJitProgram {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("TrjittJitProgram")
            .field("mode", &self.mode)
            .field("code_len", &self.code_len)
            .finish()
    }
}

fn collect_legacy_registries<C: ContextObject>(executable: &Executable<C>) -> (Vec<u32>, Vec<u32>) {
    if executable.get_sbpf_version().static_syscalls() {
        return (Vec::new(), Vec::new());
    }
    let mut syscall_keys: Vec<u32> = executable
        .get_loader()
        .get_function_registry()
        .keys()
        .collect();
    syscall_keys.sort_unstable();

    let mut func_pairs: Vec<(u32, u32)> = executable
        .get_function_registry()
        .iter()
        .filter_map(|(key, (_, target_pc))| u32::try_from(target_pc).ok().map(|pc| (key, pc)))
        .collect();
    func_pairs.sort_unstable_by_key(|&(k, _)| k);
    let mut func_keys_and_pcs = Vec::with_capacity(func_pairs.len() * 2);
    for (key, target_pc) in func_pairs {
        func_keys_and_pcs.push(key);
        func_keys_and_pcs.push(target_pc);
    }
    (syscall_keys, func_keys_and_pcs)
}

#[inline]
fn below_la48(ptr: *const u8, len: u64) -> bool {
    len == 0 || (!ptr.is_null() && (ptr as u64).saturating_add(len) < (1u64 << 47))
}

#[inline]
fn fill_canonical(
    ctx: &mut TrjittNativeCtx,
    regions: &[MemoryRegion],
    lower_rodata: bool,
    native: bool,
) -> bool {
    let (ro, stack, heap, input) = match regions {
        [ro, s, h, i] => (ro, s, h, i),
        [a, b, s, h, i] if lower_rodata && b.is_empty() => (a, s, h, i),
        [a, b, s, h, i] if !lower_rodata && a.is_empty() => (b, s, h, i),
        _ => return false,
    };
    let base = if lower_rodata {
        ebpf::MM_RODATA_START
    } else {
        ebpf::MM_BYTECODE_START
    };
    if ro.vm_addr_range().start != base
        || ro.host_buffer().is_mutable()
        || ro.access_violation_handler_payload.is_some()
        || ro.gap_size() != 0
        || stack.vm_addr_range().start != ebpf::MM_STACK_START
        || stack.gap_size() != 0
        || heap.vm_addr_range().start != ebpf::MM_HEAP_START
        || heap.gap_size() != 0
        || input.vm_addr_range().start != ebpf::MM_INPUT_START
        || input.gap_size() != 0
        || !stack.host_buffer().is_mutable()
        || !heap.host_buffer().is_mutable()
        || !input.host_buffer().is_mutable()
        || stack.len().max(heap.len()).max(input.len()) > ebpf::MM_REGION_SIZE as usize
    {
        return false;
    }
    let view = |r: &MemoryRegion| {
        let hb = r.host_buffer();
        (hb.ptr() as *const u8 as *mut u8, hb.len() as u64)
    };
    let r = view(ro);
    let s = view(stack);
    let h = view(heap);
    let i = view(input);
    if native
        && !(below_la48(r.0, r.1)
            && below_la48(s.0, s.1)
            && below_la48(h.0, h.1)
            && below_la48(i.0, i.1))
    {
        return false;
    }
    ctx.rodata_vaddr = base;
    (ctx.rodata_ptr, ctx.rodata_len) = r;
    (ctx.stack_ptr, ctx.stack_len) = s;
    (ctx.stack_wptr, ctx.stack_wlen) = s;
    (ctx.heap_ptr, ctx.heap_len) = h;
    (ctx.heap_wptr, ctx.heap_wlen) = h;
    (ctx.input_ptr, ctx.input_len) = i;
    (ctx.input_wptr, ctx.input_wlen) = i;
    ctx.ext_regions_ptr = std::ptr::null();
    ctx.ext_regions_count = 0;
    true
}

fn fill_regions<const N: usize>(
    ctx: &mut TrjittNativeCtx,
    ext_regions: &mut ExtRegionsBuf<N>,
    mapping: &MemoryMapping,
    lower_rodata: bool,
    native: bool,
) -> Option<bool> {
    ext_regions.clear();
    ctx.rodata_ptr = std::ptr::null_mut();
    ctx.rodata_len = 0;
    ctx.stack_ptr = std::ptr::null_mut();
    ctx.stack_len = 0;
    ctx.heap_ptr = std::ptr::null_mut();
    ctx.heap_len = 0;
    ctx.input_ptr = std::ptr::null_mut();
    ctx.input_len = 0;
    ctx.stack_wptr = std::ptr::null_mut();
    ctx.stack_wlen = 0;
    ctx.heap_wptr = std::ptr::null_mut();
    ctx.heap_wlen = 0;
    ctx.input_wptr = std::ptr::null_mut();
    ctx.input_wlen = 0;
    ctx.rodata_vaddr = if lower_rodata {
        ebpf::MM_RODATA_START
    } else {
        ebpf::MM_BYTECODE_START
    };

    let mut regions = mapping
        .get_regions()
        .iter()
        .enumerate()
        .filter(|(_, r)| !r.is_empty())
        .peekable();
    let mut previous = u64::MAX;
    let ro_slot = u64::from(!lower_rodata);
    let mut has_cow = false;
    while let Some((i, r)) = regions.next() {
        let start = r.vm_addr_range().start;
        let slot = start >> ebpf::VIRTUAL_ADDRESS_BITS;
        let unique = previous != slot
            && !regions.peek().is_some_and(|(_, next)| {
                next.vm_addr_range().start >> ebpf::VIRTUAL_ADDRESS_BITS == slot
            });
        previous = slot;
        let hb = r.host_buffer();
        let ptr = hb.ptr() as *const u8 as *mut u8;
        let len = hb.len() as u64;
        if native && !below_la48(ptr, len) {
            return None;
        }
        let writable = hb.is_mutable();
        let has_payload = r.access_violation_handler_payload.is_some();
        let cow = !writable && has_payload;
        has_cow |= cow;
        if unique || (start == ebpf::MM_INPUT_START && !cow) {
            if slot == ro_slot
                && !writable
                && !cow
                && (!lower_rodata || start == ebpf::MM_RODATA_START)
            {
                ctx.rodata_ptr = ptr;
                ctx.rodata_len = len;
                ctx.rodata_vaddr = start;
                continue;
            }
            if len <= (1u64 << ebpf::VIRTUAL_ADDRESS_BITS) {
                let flat = match start {
                    ebpf::MM_STACK_START => Some((
                        &mut ctx.stack_ptr,
                        &mut ctx.stack_len,
                        &mut ctx.stack_wptr,
                        &mut ctx.stack_wlen,
                    )),
                    ebpf::MM_HEAP_START => Some((
                        &mut ctx.heap_ptr,
                        &mut ctx.heap_len,
                        &mut ctx.heap_wptr,
                        &mut ctx.heap_wlen,
                    )),
                    ebpf::MM_INPUT_START => Some((
                        &mut ctx.input_ptr,
                        &mut ctx.input_len,
                        &mut ctx.input_wptr,
                        &mut ctx.input_wlen,
                    )),
                    _ => None,
                };
                if let Some((p, l, wp, wl)) = flat {
                    *p = ptr;
                    *l = len;
                    *wp = ptr;
                    *wl = if writable { len } else { 0 };
                    if !has_payload {
                        continue;
                    }
                }
            }
        }

        ext_regions.push(TrjittExtRegion {
            vm_addr: start,
            len,
            host_ptr: ptr,
            flags: if writable {
                EXT_REGION_WRITABLE | if has_payload { EXT_REGION_GROWABLE } else { 0 }
            } else if cow {
                EXT_REGION_COW
            } else {
                0
            },
            region_index: i as u32,
        });
    }

    let slice = ext_regions.as_slice();
    ctx.ext_regions_ptr = if slice.is_empty() {
        std::ptr::null()
    } else {
        slice.as_ptr()
    };
    ctx.ext_regions_count = slice.len() as u64;
    if native
        && !below_la48(
            ctx.ext_regions_ptr as *const u8,
            std::mem::size_of_val(slice) as u64,
        )
    {
        return None;
    }
    Some(has_cow)
}

#[repr(C)]
struct Invocation {
    ctx: TrjittNativeCtx,
    state: *mut c_void,
}

struct TrampolineState<'a, 'b, C: ContextObject, const N: usize> {
    vm: &'a mut EbpfVm<'b, C>,
    lower_rodata: bool,
    native: bool,
    mapping_version: (u64, u64),
    elf: bool,
    ext_regions: ExtRegionsBuf<N>,
    pending: Option<EbpfError>,
}

impl<C: ContextObject, const N: usize> TrampolineState<'_, '_, C, N> {
    fn refresh(&mut self, ctx: &mut TrjittNativeCtx) -> Option<bool> {
        let mapping = self.vm.memory();
        let version = mapping.mapping_epoch();
        if version == self.mapping_version {
            return Some(true);
        }
        ctx.user_data = std::ptr::null_mut();
        let ro = (ctx.rodata_ptr, ctx.rodata_len, ctx.rodata_vaddr);
        if fill_regions(
            ctx,
            &mut self.ext_regions,
            mapping,
            self.lower_rodata,
            self.native,
        )
        .is_none()
        {
            self.pending = Some(EbpfError::JitNotCompiled);
            ctx.exit_code = EXIT_ACCESS_VIOLATION;
            return None;
        }
        if self.elf {
            (ctx.rodata_ptr, ctx.rodata_len, ctx.rodata_vaddr) = ro;
        }
        self.mapping_version = version;
        Some(false)
    }
}

unsafe extern "C" fn syscall_trampoline<C: ContextObject, const N: usize>(
    ctx_ptr: *mut TrjittNativeCtx,
) -> i64 {
    let invocation = &mut *(ctx_ptr as *mut Invocation);
    let ctx = &mut invocation.ctx;
    let state = &mut *(invocation.state as *mut TrampolineState<'_, '_, C, N>);
    let vm = &mut *state.vm;
    if ctx.fault_kind == FAULT_STORE_AV || ctx.fault_kind == FAULT_LOAD_AV {
        let access_type = if ctx.fault_kind == FAULT_STORE_AV {
            AccessType::Store
        } else {
            AccessType::Load
        };
        let used_cus = (vm.previous_instruction_meter as i64 - ctx.cu).max(0) as u64;
        vm.context().consume(used_cus);
        vm.due_insn_count = 0;
        let res = vm.memory().map_with_access_violation_handler(
            access_type,
            ctx.fault_vaddr,
            ctx.fault_len as u64,
        );
        vm.previous_instruction_meter = vm.context().get_remaining();
        ctx.cu = vm.previous_instruction_meter as i64;
        if state.refresh(ctx).is_none() {
            return EXIT_ACCESS_VIOLATION as i64;
        }
        return match res {
            StableResult::Ok(_) => {
                ctx.fault_vaddr = 0;
                ctx.fault_len = 0;
                ctx.fault_kind = FAULT_NONE;
                ctx.exit_code = EXIT_OK;
                0
            }
            StableResult::Err(err) => {
                state.pending = Some(err);
                ctx.exit_code = EXIT_ACCESS_VIOLATION;
                EXIT_ACCESS_VIOLATION as i64
            }
        };
    }
    let Some((_, (function, _))) = vm
        .loader
        .get_function_registry()
        .lookup_by_key(ctx.syscall_id)
    else {
        state.pending = Some(EbpfError::UnsupportedInstruction);
        ctx.exit_code = EXIT_SYSCALL_ABORT;
        return EXIT_SYSCALL_ABORT as i64;
    };
    let function: BuiltinFunction<C> = function;
    // IMPORTANT (`solana-sbpf 0.23.0` convention in `BuiltinFunctionDefinition::vm`):
    // `used_cus = vm.previous_instruction_meter - vm.due_insn_count`, so `due_insn_count`
    // MUST hold the remaining instruction meter (`ctx.cu`) on entry to `invoke_function`.
    vm.due_insn_count = ctx.cu.max(0) as u64;
    vm.registers[0..11].copy_from_slice(&ctx.regs);
    vm.invoke_function(function);
    vm.due_insn_count = 0;
    ctx.cu = vm.previous_instruction_meter as i64;
    let Some(unchanged) = state.refresh(ctx) else {
        return EXIT_ACCESS_VIOLATION as i64;
    };
    match &state.vm.program_result {
        ProgramResult::Ok(value) => {
            ctx.regs[0] = *value;
            if cfg!(target_arch = "x86_64") && state.native && unchanged {
                ctx.fault_kind = HOST_REGIONS_UNCHANGED;
            }
            0
        }
        ProgramResult::Err(_) => {
            ctx.exit_code = EXIT_SYSCALL_ABORT;
            EXIT_SYSCALL_ABORT as i64
        }
    }
}

fn use_elf_abi<C: ContextObject>(executable: &Executable<C>) -> bool {
    let config = executable.get_config();
    let gaps = executable.get_sbpf_version().stack_frame_gaps() && config.enable_stack_frame_gaps;
    config.max_call_depth == 64
        && config.stack_frame_size == 4096
        && !gaps
        && lib().compile_mode.is_some()
        && lib().exec_elf.is_some()
        && lib().free_elf.is_some()
}

impl TrjittJitProgram {
    pub fn compile<C: ContextObject>(executable: &Executable<C>) -> Result<Self, EbpfError> {
        let t0 = Instant::now();
        let raw_elf = executable
            .raw_elf
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .take();
        let res = if semantics_mode_by_env() {
            Self::compile_host(executable, None)
        } else {
            let mode = TrjittCompileMode::from_env()?;
            if let Some(elf_bytes) = raw_elf.as_deref().filter(|_| use_elf_abi(executable)) {
                Self::compile_elf_bytes(executable, elf_bytes, mode)
            } else if matches!(mode, TrjittCompileMode::OnTheFly | TrjittCompileMode::Compact) {
                Err(EbpfError::JitNotCompiled)
            } else {
                Self::compile_host(executable, Some(mode))
            }
        };
        let elapsed_ns = t0.elapsed().as_nanos() as u64;
        if res.is_ok() {
            TRJITT_COMPILES.fetch_add(1, Ordering::Relaxed);
            TOTAL_COMPILE_NS.fetch_add(elapsed_ns, Ordering::Relaxed);
        }
        res
    }

    fn compile_elf_bytes<C: ContextObject>(
        executable: &Executable<C>,
        elf: &[u8],
        mode: TrjittCompileMode,
    ) -> Result<Self, EbpfError> {
        let lib = lib();
        let compile = lib.compile_mode.ok_or(EbpfError::JitNotCompiled)?;
        let exec = lib.exec_elf.ok_or(EbpfError::JitNotCompiled)?;
        let free = lib.free_elf.ok_or(EbpfError::JitNotCompiled)?;
        let mut prog: *mut LeanSvmCompiledProgram = std::ptr::null_mut();
        let status = unsafe { compile(elf.as_ptr(), elf.len() as u64, mode as u32, &mut prog) };
        if status != 0 || prog.is_null() {
            return Err(EbpfError::JitNotCompiled);
        }
        let code_len = unsafe { lib.elf_code_len.map_or(0, |f| f(prog) as usize) };
        let id = NEXT_HANDLE_ID.fetch_add(1, Ordering::Relaxed) as usize;
        if let Ok(mut guard) = LIVE_TRJITT_HANDLES.lock() {
            guard.push((id, TrackedHandle::Elf(prog as usize)));
        }
        Ok(Self {
            id,
            handle: Handle::Elf { prog, exec, free },
            code_len,
            mode: Some(mode),
            lower_rodata: executable.get_sbpf_version().enable_lower_rodata_vaddr(),
        })
    }

    fn compile_host<C: ContextObject>(
        executable: &Executable<C>,
        mode: Option<TrjittCompileMode>,
    ) -> Result<Self, EbpfError> {
        let lib = lib();
        let flags = mode.map_or(HOST_FLAG_EXEC_SEMANTICS, TrjittCompileMode::host_flags);
        let is_semantics = mode.is_none();
        if is_semantics && lib.exec_semantics.is_none() {
            panic!("SBPF_JIT_BACKEND=trjitt-sem requires `trjitt_host_exec_semantics` in TRJITT_LIB");
        }
        let ver =
            map_version(executable.get_sbpf_version()).ok_or(EbpfError::UnsupportedInstruction)?;
        let config = executable.get_config();
        let (text_vaddr, text) = executable.get_text_bytes();
        let (syscall_keys, func_keys_and_pcs) = collect_legacy_registries(executable);
        let entry_pc = executable.get_entrypoint_instruction_offset() as u64;
        let gaps =
            executable.get_sbpf_version().stack_frame_gaps() && config.enable_stack_frame_gaps;
        let host_cfg = TrjittHostConfig {
            text_vaddr,
            max_call_depth: u32::try_from(config.max_call_depth)
                .map_err(|_| EbpfError::JitNotCompiled)?,
            stack_frame_size: u32::try_from(config.stack_frame_size)
                .map_err(|_| EbpfError::JitNotCompiled)?,
            enable_stack_frame_gaps: u32::from(gaps),
            flags,
            reserved: 0,
        };
        let sys_ptr = if syscall_keys.is_empty() {
            std::ptr::null()
        } else {
            syscall_keys.as_ptr()
        };
        let func_ptr = if func_keys_and_pcs.is_empty() {
            std::ptr::null()
        } else {
            func_keys_and_pcs.as_ptr()
        };
        let mut prog: *mut TrjittHostProgram = std::ptr::null_mut();
        let status = unsafe {
            (lib.compile_with_registries)(
                text.as_ptr(),
                text.len() as u64,
                entry_pc,
                ver,
                &host_cfg,
                sys_ptr,
                syscall_keys.len() as u64,
                func_ptr,
                (func_keys_and_pcs.len() / 2) as u64,
                &mut prog,
            )
        };
        if status != 0 || prog.is_null() {
            return Err(match status {
                -7..=-2 => EbpfError::UnsupportedInstruction,
                _ => EbpfError::JitNotCompiled,
            });
        }
        let code_len = unsafe { (lib.code_len)(prog) } as usize;
        let entry = if is_semantics || mode == Some(TrjittCompileMode::Tiered) {
            None
        } else {
            lib.get_entry.and_then(|get| unsafe { get(prog) })
        };
        let id = NEXT_HANDLE_ID.fetch_add(1, Ordering::Relaxed) as usize;
        if !is_semantics {
            if let Ok(mut guard) = LIVE_TRJITT_HANDLES.lock() {
                guard.push((id, TrackedHandle::Host(prog as usize)));
            }
        }
        Ok(Self {
            id,
            handle: Handle::Host { prog, entry },
            code_len,
            mode,
            lower_rodata: executable.get_sbpf_version().enable_lower_rodata_vaddr(),
        })
    }

    pub fn machine_code_length(&self) -> usize {
        match self.handle {
            Handle::Elf { prog, .. } => unsafe {
                lib().elf_code_len.map_or(self.code_len, |f| f(prog) as usize)
            },
            Handle::Host { .. } => self.code_len,
        }
    }

    pub fn mem_size(&self) -> usize {
        self.machine_code_length()
    }

    pub(crate) fn invoke<C: ContextObject>(&self, vm: &mut EbpfVm<C>, registers: [u64; 12]) {
        TRJITT_INVOCATIONS.fetch_add(1, Ordering::Relaxed);
        if vm.memory().get_regions().len() <= 5 {
            self.invoke_sized::<C, 5>(vm, registers)
        } else {
            self.invoke_sized::<C, EXT_INLINE_CAP>(vm, registers)
        }
    }

    #[inline(never)]
    fn invoke_sized<C: ContextObject, const N: usize>(
        &self,
        vm: &mut EbpfVm<C>,
        registers: [u64; 12],
    ) {
        let lower_rodata = self.lower_rodata;
        let mut ctx = TrjittNativeCtx {
            regs: [0; 11],
            cu: vm.previous_instruction_meter as i64,
            exit_code: 0,
            syscall_id: 0,
            rodata_ptr: std::ptr::null_mut(),
            rodata_len: 0,
            stack_ptr: std::ptr::null_mut(),
            stack_len: 0,
            heap_ptr: std::ptr::null_mut(),
            heap_len: 0,
            input_ptr: std::ptr::null_mut(),
            input_len: 0,
            rodata_vaddr: 0,
            syscall_trampoline: Some(syscall_trampoline::<C, N>),
            user_data: std::ptr::null_mut(),
            halt_pc: UNKNOWN_PC,
            stack_wptr: std::ptr::null_mut(),
            stack_wlen: 0,
            heap_wptr: std::ptr::null_mut(),
            heap_wlen: 0,
            input_wptr: std::ptr::null_mut(),
            input_wlen: 0,
            fault_vaddr: 0,
            fault_len: 0,
            fault_kind: FAULT_NONE,
            ext_regions_ptr: std::ptr::null(),
            ext_regions_count: 0,
        };
        ctx.regs.copy_from_slice(&registers[0..11]);
        let mapping_version = vm.memory().mapping_epoch();
        let mut state = TrampolineState {
            vm,
            lower_rodata,
            native: self.mode.is_some(),
            mapping_version,
            elf: matches!(self.handle, Handle::Elf { .. }),
            ext_regions: ExtRegionsBuf::<N>::new(),
            pending: None,
        };
        let mut invocation = Invocation {
            ctx,
            state: std::ptr::null_mut(),
        };
        let ctx = &mut invocation.ctx;
        if state.native
            && !below_la48(
                std::ptr::from_ref(ctx) as *const u8,
                std::mem::size_of_val(ctx) as u64,
            )
        {
            panic!("trjitt backend: context lies outside the 47-bit range");
        }
        let mapping = state.vm.memory();
        let canonical =
            N == 5 && fill_canonical(ctx, mapping.get_regions(), lower_rodata, state.native);
        if !canonical
            && fill_regions(
                ctx,
                &mut state.ext_regions,
                mapping,
                lower_rodata,
                state.native,
            )
            .is_none()
        {
            panic!("trjitt backend: a guest region lies outside the 47-bit range");
        }
        invocation.state = (&raw mut state) as *mut c_void;
        let ptr = (&raw mut invocation) as *mut TrjittNativeCtx;
        let rc = unsafe {
            match self.handle {
                Handle::Host {
                    entry: Some(entry), ..
                } => {
                    entry(ptr);
                    i64::from(invocation.ctx.exit_code)
                }
                Handle::Host { prog, .. } if self.mode.is_none() => {
                    (lib().exec_semantics.expect("checked at compile time"))(prog, ptr)
                }
                Handle::Host { prog, .. } => (lib().exec)(prog, ptr),
                Handle::Elf { prog, exec, .. } => exec(prog, ptr),
            }
        };
        let ctx = invocation.ctx;
        let TrampolineState { vm, pending, .. } = state;
        if rc == -10 {
            panic!("trjitt backend: a guest region or the context lies outside the 47-bit range");
        }

        vm.registers[0..11].copy_from_slice(&ctx.regs);
        vm.registers[11] = ctx.halt_pc;
        // On return to `EbpfVm::execute_program`, `0.23.0` consumes `vm.due_insn_count` directly.
        vm.due_insn_count = (vm.previous_instruction_meter as i64 - ctx.cu).max(0) as u64;
        vm.program_result = match ctx.exit_code {
            EXIT_OK => ProgramResult::Ok(ctx.regs[0]),
            EXIT_OOC => ProgramResult::Err(EbpfError::ExceededMaxInstructions),
            EXIT_DIV => match ctx.fault_kind {
                FAULT_DIV_OVERFLOW => ProgramResult::Err(EbpfError::DivideOverflow),
                FAULT_DIV_BY_ZERO | _ => ProgramResult::Err(EbpfError::DivideByZero),
            },
            EXIT_ACCESS_VIOLATION => {
                let due = vm.due_insn_count;
                vm.context().consume(due);
                vm.previous_instruction_meter = vm.context().get_remaining();
                vm.due_insn_count = 0;
                if let Some(err) = pending {
                    ProgramResult::Err(err)
                } else {
                    let access_type = match ctx.fault_kind {
                        FAULT_STORE_AV => AccessType::Store,
                        FAULT_LOAD_AV | FAULT_STACK_GAP_AV | _ => AccessType::Load,
                    };
                    if ctx.fault_kind != FAULT_NONE && ctx.fault_len > 0 {
                        match vm
                            .memory()
                            .map(access_type, ctx.fault_vaddr, ctx.fault_len as u64)
                        {
                            StableResult::Err(err) => ProgramResult::Err(err),
                            StableResult::Ok(_) => ProgramResult::Err(EbpfError::AccessViolation(
                                access_type,
                                ctx.fault_vaddr,
                                ctx.fault_len as u64,
                                "unknown",
                            )),
                        }
                    } else {
                        ProgramResult::Err(EbpfError::AccessViolation(
                            access_type,
                            ctx.fault_vaddr,
                            ctx.fault_len as u64,
                            "unknown",
                        ))
                    }
                }
            }
            EXIT_CALL_DEPTH => ProgramResult::Err(EbpfError::CallDepthExceeded),
            EXIT_INVALID_CALL => match ctx.fault_kind {
                FAULT_UNSUPPORTED_INSN => ProgramResult::Err(EbpfError::UnsupportedInstruction),
                _ => ProgramResult::Err(EbpfError::CallOutsideTextSegment),
            },
            EXIT_OVERRUN => ProgramResult::Err(EbpfError::ExecutionOverrun),
            EXIT_SYSCALL_ABORT => match pending {
                Some(err) => ProgramResult::Err(err),
                None => std::mem::replace(&mut vm.program_result, ProgramResult::Ok(0)),
            },
            other => panic!("trjitt backend: unknown native exit code {}", other),
        };
    }
}
