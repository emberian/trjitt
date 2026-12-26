#!/usr/bin/env python3
"""Stage maintained, release-pinned `solana-sbpf` `[patch.crates-io]` crates with `trjitt`.

Produces turnkey Cargo `[patch.crates-io]` drop-in crates for major Solana validator / RPC
provider releases without requiring downstream source edits:

1. `adapters/agave-4.3-sbpf-0.23/` (`solana-sbpf = "0.23.0"`)
   - Compatible with Agave `v4.3.2`, Jito-Solana `v4.3.2-jito`, and `litesvm = "0.18.3"`.
2. `adapters/agave-4.5-sbpf-0.27/` (`solana-sbpf = "0.27.0"`)
   - Compatible with Agave `v4.5.0` / `v4.5.1` and Jito-Solana `v4.5.0-jito` / `v4.5.1-jito`.

Usage:
    python3 adapters/stage_adapters.py [--check] [/path/to/solana-sbpf-git-checkout]

`--check` writes nothing: it exits with 1 when the crates here are not what this script makes, so
that a change made in only one of the two places is found (`verify_adapters.sh`).
"""
from __future__ import annotations

import glob
import os
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
REPO_ROOT = HERE.parent
DEST_023 = HERE / "agave-4.3-sbpf-0.23"
DEST_027 = HERE / "agave-4.5-sbpf-0.27"


def find_registry_sbpf(version: str) -> Path | None:
    cargo_home = Path(os.environ.get("CARGO_HOME", Path.home() / ".cargo"))
    pattern = str(cargo_home / "registry" / "src" / "index.crates.io-*" / f"solana-sbpf-{version}")
    matches = sorted(glob.glob(pattern))
    return Path(matches[-1]) if matches else None


def clean_base(version: str, sbpf_git: Path | None) -> bytes | Path:
    """The released sources: a tar archive from the git checkout, or the directory in the registry."""
    tag = f"v{version}"
    if sbpf_git is not None and (sbpf_git / ".git").exists():
        res = subprocess.run(
            ["git", "-C", str(sbpf_git), "rev-parse", "--verify", f"{tag}^{{commit}}"],
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
        )
        if res.returncode == 0:
            tree_names = subprocess.check_output(
                ["git", "-C", str(sbpf_git), "ls-tree", "--name-only", tag], text=True
            ).splitlines()
            files = ["Cargo.toml", "src", *(name for name in tree_names if name.startswith("LICENSE"))]
            return subprocess.check_output(["git", "-C", str(sbpf_git), "archive", tag, *files])

    if find_registry_sbpf(version) is None:
        fetch_released(version)
    reg = find_registry_sbpf(version)
    if reg is not None and (reg / "Cargo.toml").is_file():
        return reg

    raise SystemExit(
        f"solana-sbpf {version} not found in local git repo ({sbpf_git}) or $CARGO_HOME/registry/src/."
    )


def extract_clean_base(base: bytes | Path, dest: Path) -> None:
    if dest.exists():
        shutil.rmtree(dest)
    dest.mkdir(parents=True)
    if isinstance(base, bytes):
        subprocess.run(["tar", "-C", str(dest), "-xf", "-"], input=base, check=True)
        return
    shutil.copy2(base / "Cargo.toml", dest / "Cargo.toml")
    for lic in base.glob("LICENSE*"):
        shutil.copy2(lic, dest / lic.name)
    shutil.copytree(base / "src", dest / "src")


def replace_once(path: Path, old: str, new: str) -> None:
    src = path.read_text()
    count = src.count(old)
    if count != 1:
        raise RuntimeError(f"{path}: expected 1 occurrence of marker, found {count}:\n{old}")
    path.write_text(src.replace(old, new, 1))


COMMON_TRJITT_TEMPLATE = r'''//! Release-pinned `trjitt` JIT backend for `solana-sbpf __VERSION__`.
//!
//! Runtime controls:
//! - `SBPF_JIT_BACKEND=agave` (default when unset): stock `solana-sbpf` x86-64 JIT (`src/jit.rs`).
//! - `SBPF_JIT_BACKEND=interpreter`: skip JIT compilation so `PreferJit` executes the interpreter.
//! - `SBPF_JIT_BACKEND=trjitt`: verified `trjitt` native JIT via `TRJITT_LIB` (or auto-discovered
//!   `$TRJITT_RUNTIME_DIR` / `$ORIGIN` `trjitt-runtime/`), using `TRJITT_OPT_PRESET`
//!   (`full`, `lazy`/`on_the_fly`, `quick`, `tiered`, `compact`).
//! - `SBPF_JIT_BACKEND=trjitt-sem`: execute formal Lean `Trjitt.Sbpf.runFuel` via `TRJITT_LIB`.
//!
//! - `TRJITT_REGION_MEM=0`: send every memory syscall to the host's own builtin. By default the
//!   library answers `sol_memcpy_`, `sol_memmove_`, `sol_memset_` and `sol_memcmp_` once a program
//!   has seen the host charge Agave's price for one (see [`RegionMem`]).
//! - `TRJITT_TRACK_MEMORY=0`: report all of stack and heap as written after every run, whatever the
//!   host asked for with `EbpfVm::track_touched_memory`.
//! - `TRJITT_PROFILE_DIR=DIR`: lay the code of a program out by the block profile DIR has of it.
//!   `TRJITT_PROFILE_RUNS=n` makes these profiles: the first `n` runs of each program are
//!   interpreted and recorded. Profiles never change a result.
//! - `TRJITT_STATS=1`: count invocations in [`runtime_stats`]. Off by default, because the
//!   counters cost a locked instruction per VM call; compile, fallback and size figures are always kept.
//!
//! Zero-panic guarantee: missing, unreadable, or ABI-incompatible `libleansvm_jit` libraries never
//! panic or terminate host RPC/replay worker threads; failures are recorded once in
//! [`trjitt_runtime_status`] and `Executable::jit_compile` falls back cleanly to stock execution.

#![allow(missing_docs, dead_code, clippy::arithmetic_side_effects, clippy::ptr_as_ptr)]

use std::cell::RefCell;
use std::collections::BTreeMap;
use std::convert::TryFrom;
use std::ffi::{c_void, CStr, CString};
use std::path::{Path, PathBuf};
use std::sync::{
    atomic::{AtomicU64, AtomicU8, Ordering},
    Mutex, OnceLock,
};
use std::time::Instant;

use crate::{
    ebpf,
    elf::Executable,
    error::{EbpfError, ProgramResult, StableResult},
    memory_region::{AccessType, HostBuffer, MemoryMapping, MemoryRegion},
    program::{BuiltinFunction, SBPFVersion},
    vm::{CallFrame, ContextObject, EbpfVm},
};

#[inline]
fn round_up_to_os_page(bytes: usize) -> usize {
    if bytes == 0 {
        return 0;
    }
    static PAGE_SIZE: OnceLock<usize> = OnceLock::new();
    let page = *PAGE_SIZE.get_or_init(|| {
        let ps = unsafe { libc::sysconf(libc::_SC_PAGESIZE) };
        if ps > 0 { ps as usize } else { 4096 }
    });
    let rem = bytes % page;
    if rem == 0 {
        bytes
    } else {
        bytes.saturating_add(page - rem)
    }
}

pub const UNKNOWN_PC: u64 = u64::MAX;
/// `TRJITT_HOST_ANSWER_MEM`: in `halt_pc` at entry, the image may answer memory syscalls itself.
const ANSWER_MEM: u64 = u64::MAX - 1;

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
const HOST_FLAG_LAZY: u32 = 1 << 3;
const HOST_FLAG_COMPACT: u32 = 1 << 4;
const HOST_NOT_READY: i64 = -11;
const EXPECTED_ABI_MAJOR_MINOR: u64 = 0x0001_0000;
const EXPECTED_ABI_SBPF_MASK: u64 = 0xF;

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
    #[allow(non_upper_case_globals)]
    pub const Lazy: Self = Self::OnTheFly;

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
            Self::Full => 0,
            Self::OnTheFly => HOST_FLAG_LAZY,
            Self::Quick => HOST_FLAG_QUICK,
            Self::Tiered => HOST_FLAG_TIERED,
            Self::Compact => HOST_FLAG_COMPACT,
        }
    }
}

/// Snapshot of runtime shared-library discovery and ABI version negotiation.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TrjittRuntimeStatus {
    pub selected: bool,
    pub semantics_mode: bool,
    pub loaded: bool,
    pub library_path: Option<String>,
    pub abi_version: u64,
    pub load_error: Option<String>,
}

/// Diagnostic runtime telemetry queried outside timed transaction loops.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct JitRuntimeStats {
    pub backend: &'static str,
    pub trjitt_compiles: u64,
    pub agave_compiles: u64,
    pub compile_errors: u64,
    /// `trjitt_invocations` and `agave_invocations` count only when `TRJITT_STATS=1`.
    pub counts_invocations: bool,
    pub trjitt_invocations: u64,
    pub agave_invocations: u64,
    /// Programs whose memory syscalls the library has started to answer.
    pub region_mem_programs: u64,
    pub interp_fallbacks: u64,
    pub stock_jit_fallbacks: u64,
    pub promotions: u64,
    pub total_compile_ns: u64,
    pub active_handles: u64,
    pub active_code_bytes: u64,
}

static TRJITT_COMPILES: AtomicU64 = AtomicU64::new(0);
static AGAVE_COMPILES: AtomicU64 = AtomicU64::new(0);
static COMPILE_ERRORS: AtomicU64 = AtomicU64::new(0);
static TRJITT_INVOCATIONS: Striped = Striped::new();
static AGAVE_INVOCATIONS: Striped = Striped::new();
static INTERP_FALLBACKS: Striped = Striped::new();
static STOCK_JIT_FALLBACKS: AtomicU64 = AtomicU64::new(0);
static TOTAL_COMPILE_NS: AtomicU64 = AtomicU64::new(0);
static AGAVE_ACTIVE_BYTES: AtomicU64 = AtomicU64::new(0);
static REGION_MEM_PROGRAMS: AtomicU64 = AtomicU64::new(0);

/// A counter for what happens on every run: each thread adds to a cache line of its own (up to
/// `STRIPES` threads), and whoever reads it adds them up.
struct Striped([Stripe; STRIPES]);

const STRIPES: usize = 64;

/// Two lines wide, because x86-64 prefetches lines in pairs.
#[repr(align(128))]
struct Stripe(AtomicU64);

impl Striped {
    const fn new() -> Self {
        Self([const { Stripe(AtomicU64::new(0)) }; STRIPES])
    }

    #[inline]
    fn add_one(&self) {
        static NEXT: AtomicU64 = AtomicU64::new(0);
        thread_local! {
            static MINE: usize = NEXT.fetch_add(1, Ordering::Relaxed) as usize % STRIPES;
        }
        self.0[MINE.with(|mine| *mine)].0.fetch_add(1, Ordering::Relaxed);
    }

    fn sum(&self) -> u64 {
        self.0.iter().map(|s| s.0.load(Ordering::Relaxed)).fold(0, u64::wrapping_add)
    }

    fn clear(&self) {
        self.0.iter().for_each(|s| s.0.store(0, Ordering::Relaxed));
    }
}

fn env_flag(name: &str, default: bool) -> bool {
    match std::env::var(name) {
        Ok(v) => match v.trim() {
            "" => default,
            s => !(s == "0" || s.eq_ignore_ascii_case("false") || s.eq_ignore_ascii_case("off")),
        },
        Err(_) => default,
    }
}

#[inline]
fn counts_invocations() -> bool {
    static COUNTS: OnceLock<bool> = OnceLock::new();
    *COUNTS.get_or_init(|| env_flag("TRJITT_STATS", false))
}

/// Live compiled programs by the number of their handle, for the sizes in [`runtime_stats`].
/// Handles come and go with the host's program cache, thousands at an epoch boundary: taking one
/// out must not look at the others.
static LIVE_TRJITT_HANDLES: Mutex<BTreeMap<usize, usize>> = Mutex::new(BTreeMap::new());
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
    if counts_invocations() {
        AGAVE_INVOCATIONS.add_one();
    }
}

#[allow(dead_code)]
pub(crate) fn record_interp_fallback() {
    INTERP_FALLBACKS.add_one();
}

#[allow(dead_code)]
pub(crate) fn record_stock_jit_fallback() {
    STOCK_JIT_FALLBACKS.fetch_add(1, Ordering::Relaxed);
}

pub fn reset_runtime_stats() {
    TRJITT_COMPILES.store(0, Ordering::Relaxed);
    AGAVE_COMPILES.store(0, Ordering::Relaxed);
    COMPILE_ERRORS.store(0, Ordering::Relaxed);
    TRJITT_INVOCATIONS.clear();
    AGAVE_INVOCATIONS.clear();
    REGION_MEM_PROGRAMS.store(0, Ordering::Relaxed);
    INTERP_FALLBACKS.clear();
    STOCK_JIT_FALLBACKS.store(0, Ordering::Relaxed);
    TOTAL_COMPILE_NS.store(0, Ordering::Relaxed);
}

#[repr(C)]
#[derive(Default)]
struct TrjittTierStats {
    bg_quick_completed: u64,
    bg_full_completed: u64,
    bg_queue_drops: u64,
    bg_compile_errors: u64,
    reclaimed_lazy_gens: u64,
    reclaimed_quick_gens: u64,
    reclaimed_rx_bytes: u64,
    active_bg_jobs: u64,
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
    let (active_handles, trjitt_bytes) = {
        let guard = LIVE_TRJITT_HANDLES
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let sum = match LIB.get() {
            Some(Ok(lib)) => guard
                .values()
                .map(|&prog| unsafe { lib.code_bytes(prog as *const TrjittHostProgram) })
                .fold(0u64, u64::saturating_add),
            _ => 0,
        };
        (guard.len() as u64, sum)
    };
    let active_code_bytes = if selected_by_env() && !semantics_mode_by_env() && trjitt_bytes > 0 {
        trjitt_bytes
    } else {
        trjitt_bytes.saturating_add(AGAVE_ACTIVE_BYTES.load(Ordering::Relaxed))
    };
    let promotions = match LIB.get() {
        Some(Ok(loaded)) => match loaded.tier_stats {
            Some(get_stats) => {
                let mut stats = TrjittTierStats::default();
                unsafe { get_stats(&mut stats) };
                stats
                    .bg_quick_completed
                    .saturating_add(stats.bg_full_completed)
            }
            None => 0,
        },
        _ => 0,
    };
    JitRuntimeStats {
        backend,
        trjitt_compiles: TRJITT_COMPILES.load(Ordering::Relaxed),
        agave_compiles: AGAVE_COMPILES.load(Ordering::Relaxed),
        compile_errors: COMPILE_ERRORS.load(Ordering::Relaxed),
        counts_invocations: counts_invocations(),
        trjitt_invocations: TRJITT_INVOCATIONS.sum(),
        agave_invocations: AGAVE_INVOCATIONS.sum(),
        region_mem_programs: REGION_MEM_PROGRAMS.load(Ordering::Relaxed),
        interp_fallbacks: INTERP_FALLBACKS.sum(),
        stock_jit_fallbacks: STOCK_JIT_FALLBACKS.load(Ordering::Relaxed),
        promotions,
        total_compile_ns: TOTAL_COMPILE_NS.load(Ordering::Relaxed),
        active_handles,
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

const EXT_INLINE_CAP: usize = 64;

thread_local! {
    /// Heap tables that finished runs of this thread have given back, for its next runs. A run
    /// inside a run (a program that a builtin of another one starts) holds a table of its own
    /// while the outer one is still read, so there is one for each depth the thread has reached.
    static SPARE_TABLES: RefCell<Vec<Vec<std::mem::MaybeUninit<TrjittExtRegion>>>> =
        const { RefCell::new(Vec::new()) };
}

/// The region table of one run: in place for up to `N` entries, otherwise on the heap, in a
/// table that the thread keeps between runs.
struct ExtRegionsBuf<const N: usize> {
    inline: [std::mem::MaybeUninit<TrjittExtRegion>; N],
    spill: Vec<std::mem::MaybeUninit<TrjittExtRegion>>,
}

impl<const N: usize> ExtRegionsBuf<N> {
    #[inline]
    fn new() -> Self {
        Self {
            inline: [const { std::mem::MaybeUninit::uninit() }; N],
            spill: Vec::new(),
        }
    }

    /// Room for a table of up to `len` entries.
    #[inline]
    fn room(&mut self, len: usize) -> &mut [std::mem::MaybeUninit<TrjittExtRegion>] {
        if len <= N {
            &mut self.inline
        } else {
            if self.spill.capacity() == 0 {
                // None while the thread is ending: then this run allocates, as every run once did.
                if let Ok(Some(spare)) = SPARE_TABLES.try_with(|spare| spare.borrow_mut().pop()) {
                    self.spill = spare;
                }
            }
            self.spill.resize_with(len, std::mem::MaybeUninit::uninit);
            &mut self.spill
        }
    }
}

impl<const N: usize> Drop for ExtRegionsBuf<N> {
    fn drop(&mut self) {
        if self.spill.capacity() != 0 {
            let table = std::mem::take(&mut self.spill);
            let _ = SPARE_TABLES.try_with(|spare| spare.borrow_mut().push(table));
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
    order: *const TrjittBlockOrder,
}

/// Block starts to place first in the machine code. A hint: the code does the same without it.
#[repr(C)]
struct TrjittBlockOrder {
    starts: *const u32,
    count: u64,
}

/// `trjitt_profile_*` of `include/trjitt_host.h`.
#[derive(Clone, Copy)]
struct ProfileFns {
    new: unsafe extern "C" fn() -> *mut c_void,
    free: unsafe extern "C" fn(*mut c_void),
    program: unsafe extern "C" fn(*mut c_void, *const u8, u64, u32, *const u32, u64) -> libc::c_int,
    add_run: unsafe extern "C" fn(*mut c_void, u32, *const u32, u32) -> libc::c_int,
    runs: unsafe extern "C" fn(*const c_void) -> u32,
    order: unsafe extern "C" fn(*const c_void, *mut u32, u64) -> i64,
    write: unsafe extern "C" fn(*const c_void, *mut u32, u64) -> u64,
    read: unsafe extern "C" fn(*const u32, u64) -> *mut c_void,
}

/// Which blocks of one program run, in a file of `TRJITT_PROFILE_DIR` that later processes compile
/// the program with. With `TRJITT_PROFILE_RUNS=n` the first `n` runs of every program go through
/// the interpreter and are added to it.
struct BlockProfile {
    fns: ProfileFns,
    path: PathBuf,
    profile: Mutex<ProfileHandle>,
    /// In the low half the runs still to hand out, in the high half those handed out whose
    /// blocks are not in the profile yet.
    runs: AtomicU64,
}

/// One run that is handed out and not yet added, in [`BlockProfile::runs`].
const RUN_OUT: u64 = 1 << 32;

struct ProfileHandle {
    raw: *mut c_void,
    changed: bool,
}
unsafe impl Send for ProfileHandle {}

impl BlockProfile {
    fn open(lib: &TrjittLib, ver: u32, entry_pc: u64, text: &[u8], func_keys_and_pcs: &[u32]) -> Option<Self> {
        static SETTINGS: OnceLock<Option<(PathBuf, u32)>> = OnceLock::new();
        let (dir, wanted) = SETTINGS
            .get_or_init(|| {
                let dir = std::env::var_os("TRJITT_PROFILE_DIR").filter(|dir| !dir.is_empty())?;
                let runs = std::env::var("TRJITT_PROFILE_RUNS").ok();
                Some((dir.into(), runs.and_then(|n| n.parse().ok()).unwrap_or(0)))
            })
            .as_ref()?;
        let fns = lib.profile?;
        // Only names the file: a profile of another program is a poor hint and nothing worse.
        let mut key = 0xcbf2_9ce4_8422_2325_u64 ^ entry_pc ^ (u64::from(ver) << 32);
        for word in text.chunks(8) {
            let mut bytes = [0u8; 8];
            bytes[..word.len()].copy_from_slice(word);
            key = (key ^ u64::from_le_bytes(bytes))
                .wrapping_mul(0x9e37_79b9_7f4a_7c15)
                .rotate_left(29);
        }
        let path = dir.join(format!("{key:016x}-{}.blocks", text.len() / 8));
        let words: Vec<u32> = std::fs::read(&path)
            .unwrap_or_default()
            .chunks_exact(4)
            .map(|b| u32::from_le_bytes([b[0], b[1], b[2], b[3]]))
            .collect();
        let raw = unsafe {
            let read = (fns.read)(words.as_ptr(), words.len() as u64);
            if read.is_null() { (fns.new)() } else { read }
        };
        if raw.is_null() {
            return None;
        }
        // The library adds the blocks that a run falls into, for which it needs the text.
        let funcs = (func_keys_and_pcs.len() / 2) as u64;
        let known = unsafe {
            (fns.program)(raw, text.as_ptr(), text.len() as u64, ver, func_keys_and_pcs.as_ptr(), funcs)
        };
        if known != 0 {
            unsafe { (fns.free)(raw) };
            return None;
        }
        let had = unsafe { (fns.runs)(raw) };
        Some(Self {
            fns,
            path,
            profile: Mutex::new(ProfileHandle { raw, changed: false }),
            runs: AtomicU64::new(u64::from(wanted.saturating_sub(had))),
        })
    }

    fn order(&self) -> Vec<u32> {
        let handle = self.profile.lock().unwrap_or_else(|e| e.into_inner());
        let len = unsafe { (self.fns.order)(handle.raw, std::ptr::null_mut(), 0) };
        let mut order = vec![0u32; usize::try_from(len).unwrap_or(0)];
        let len = unsafe { (self.fns.order)(handle.raw, order.as_mut_ptr(), order.len() as u64) };
        order.truncate(usize::try_from(len).unwrap_or(0));
        order
    }

    /// Whether the next run is one to record. A run that is told yes ends in [`Self::add`].
    #[inline]
    fn wants_run(&self) -> bool {
        let mut runs = self.runs.load(Ordering::Relaxed);
        while runs as u32 != 0 {
            match self.runs.compare_exchange_weak(
                runs,
                runs - 1 + RUN_OUT,
                Ordering::Relaxed,
                Ordering::Relaxed,
            ) {
                Ok(_) => return true,
                Err(now) => runs = now,
            }
        }
        false
    }

    fn add(&self, kind: u32, starts: &[u32]) {
        let image = {
            let mut handle = self.profile.lock().unwrap_or_else(|e| e.into_inner());
            handle.changed = true;
            unsafe { (self.fns.add_run)(handle.raw, kind, starts.as_ptr(), starts.len() as u32) };
            // The last runs are handed out together and end one after the other, each when
            // there is none left to hand out. Only the one whose blocks complete the profile
            // writes the file, with the blocks of all of them, since each was added under the lock.
            if self.runs.fetch_sub(RUN_OUT, Ordering::Relaxed) == RUN_OUT {
                self.image(&mut handle)
            } else {
                None
            }
        };
        // Written without the lock: no run waits for the disk to hand its blocks in.
        if let Some(image) = image {
            self.publish(&image);
        }
    }

    /// The words of the profile's file, if the profile changed since they were last taken.
    fn image(&self, handle: &mut ProfileHandle) -> Option<Vec<u32>> {
        if !std::mem::take(&mut handle.changed) {
            return None;
        }
        let len = unsafe { (self.fns.write)(handle.raw, std::ptr::null_mut(), 0) };
        let mut words = vec![0u32; len as usize];
        unsafe { (self.fns.write)(handle.raw, words.as_mut_ptr(), len) };
        words.iter_mut().for_each(|word| *word = word.to_le());
        Some(words)
    }

    fn publish(&self, image: &[u32]) {
        static WRITTEN: AtomicU64 = AtomicU64::new(0);
        // SAFETY: the bytes of initialized `u32`s, in the order of the file.
        let bytes = unsafe {
            std::slice::from_raw_parts(image.as_ptr().cast::<u8>(), std::mem::size_of_val(image))
        };
        // Other processes, and other handles of this one, may read or write the same file:
        // replace it whole, from a file that only this call writes.
        let temporary = self.path.with_extension(format!(
            "{}-{}.tmp",
            std::process::id(),
            WRITTEN.fetch_add(1, Ordering::Relaxed)
        ));
        if std::fs::write(&temporary, bytes).is_err()
            || std::fs::rename(&temporary, &self.path).is_err()
        {
            let _ = std::fs::remove_file(&temporary);
        }
    }
}

impl Drop for BlockProfile {
    fn drop(&mut self) {
        let image = {
            let mut handle = self.profile.lock().unwrap_or_else(|e| e.into_inner());
            self.image(&mut handle)
        };
        if let Some(image) = image {
            self.publish(&image);
        }
        let handle = self.profile.get_mut().unwrap_or_else(|e| e.into_inner());
        unsafe { (self.fns.free)(handle.raw) }
    }
}

/// The first byte of the instruction data, which most programs number their instructions with;
/// 256 where the runtime does not pass its address in `r2` or there is no data.
fn instruction_kind<C: ContextObject>(vm: &mut EbpfVm<C>) -> u32 {
    let at = vm.registers[2];
    if at < ebpf::MM_INPUT_START + 8 {
        return 256;
    }
    let load = |vm: &mut EbpfVm<C>, at: u64, len: u64| match vm.memory().map(AccessType::Load, at, len) {
        StableResult::Ok(host) => Some(match host {
            HostBuffer::Immutable(bytes) => bytes.cast::<u8>(),
            HostBuffer::Mutable(bytes) => bytes.cast::<u8>().cast_const(),
        }),
        StableResult::Err(_) => None,
    };
    match load(vm, at - 8, 8).map(|host| unsafe { host.cast::<u64>().read_unaligned() }) {
        Some(len) if len != 0 => load(vm, at, 1).map_or(256, |host| u32::from(unsafe { *host })),
        _ => 256,
    }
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
    /// Never cleared: native code checks a guess before it uses it.
    region_guess: std::mem::MaybeUninit<[u32; REGION_GUESS_COUNT]>,
}

/// `region_guess` of `include/trjitt_host.h`: which table entry to try first for a guest page.
const REGION_GUESS_SHIFT: u32 = 13;
const REGION_GUESS_COUNT: usize = 512;
/// Pages of each entry that are filled in; native code finds the others when it first gets there.
const REGION_GUESS_SEED: u64 = 2;

/// As `trjitt_host_guess_regions`: packs two 16-bit indices `(row1 << 16) | row0` per 8 KiB page
/// purely write-only so `MaybeUninit` never reads uninitialized slots.
fn guess_regions(
    guess: &mut std::mem::MaybeUninit<[u32; REGION_GUESS_COUNT]>,
    table: &[TrjittExtRegion],
) {
    let guess = guess.as_mut_ptr().cast::<u32>();
    let mut prev_slot = usize::MAX;
    let mut prev_row: u32 = 0xFFFF;
    for (i, r) in table.iter().enumerate().rev() {
        if r.len == 0 || i >= 65536 {
            continue;
        }
        let first = r.vm_addr >> REGION_GUESS_SHIFT;
        let last = (r.vm_addr + r.len - 1) >> REGION_GUESS_SHIFT;
        for page in (first..=last.min(first + REGION_GUESS_SEED - 1)).rev() {
            let slot = page as usize % REGION_GUESS_COUNT;
            let hi = if slot == prev_slot { prev_row } else { 0xFFFF };
            // SAFETY: the index is below the length of the array.
            unsafe { guess.add(slot).write((hi << 16) | (i as u32)) };
            prev_slot = slot;
            prev_row = i as u32;
        }
    }
}

const _: () = assert!(std::mem::size_of::<TrjittExtRegion>() == 0x20);
const _: () = assert!(std::mem::size_of::<TrjittHostConfig>() == 0x20);
const _: () = assert!(std::mem::size_of::<TrjittNativeCtx>() == 0x918);
const _: () = assert!(std::mem::size_of::<TrjittHostCtx>() == 0x950);

/// `TrjittHostCtx` of `include/trjitt_host.h`: the context native code sees, then this adapter's
/// own pointer, then the state of `trjitt_host_enable_region_mem`.
#[repr(C)]
struct TrjittHostCtx {
    native: TrjittNativeCtx,
    state: *mut c_void,
    host_callback: *const c_void,
    mem_base_cost: u64,
    mem_bytes_per_unit: u64,
    mem_base_len: u64,
    mem_hint: [u32; 3],
    mem_max_len: u32,
}

const REG_COUNT: usize = 11;

/// Copy `r0..r10` one word at a time. The source was just written by 8-byte stores, and a wider
/// load over those cannot be forwarded from the store buffer. Volatile accesses keep the compiler
/// from merging the loop into one.
#[inline(always)]
fn copy_regs(to: &mut [u64], from: &[u64]) {
    let (to, from) = (&mut to[..REG_COUNT], &from[..REG_COUNT]);
    for i in 0..REG_COUNT {
        unsafe { (&raw mut to[i]).write_volatile((&raw const from[i]).read_volatile()) };
    }
}

#[repr(C)]
struct TrjittHostProgram {
    _opaque: [u8; 0],
}

type AbiVersionFn = unsafe extern "C" fn() -> u64;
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
type FlushPromotionsFn = unsafe extern "C" fn();
type TierStatsFn = unsafe extern "C" fn(*mut TrjittTierStats);
type EnableInlineMemFn = unsafe extern "C" fn(*mut TrjittNativeCtx) -> libc::c_int;
type EnableRegionMemFn = unsafe extern "C" fn(*mut TrjittHostCtx, u64, u64) -> libc::c_int;

type ExecTrackedFn =
    unsafe extern "C" fn(*const TrjittHostProgram, *mut TrjittNativeCtx, *mut u64) -> libc::c_int;

struct TrjittLib {
    library_path: String,
    abi_version: u64,
    compile_with_registries: CompileWithRegistriesFn,
    code_len: CodeLenFn,
    live_code_len: Option<CodeLenFn>,
    exec: ExecFn,
    get_entry: Option<GetEntry>,
    exec_semantics: Option<ExecFn>,
    free: FreeFn,
    flush_promotions: Option<FlushPromotionsFn>,
    tier_stats: Option<TierStatsFn>,
    enable_inline_mem: Option<EnableInlineMemFn>,
    enable_region_mem: Option<EnableRegionMemFn>,
    exec_tracked: Option<ExecTrackedFn>,
    profile: Option<ProfileFns>,
}

impl TrjittLib {
    unsafe fn code_bytes(&self, prog: *const TrjittHostProgram) -> u64 {
        self.live_code_len.unwrap_or(self.code_len)(prog)
    }
}

struct LoadFailure {
    attempted_path: Option<String>,
    message: String,
}

static LIB: OnceLock<Result<TrjittLib, LoadFailure>> = OnceLock::new();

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

fn shared_lib_filename() -> &'static str {
    if cfg!(target_os = "macos") {
        "libleansvm_jit.dylib"
    } else {
        "libleansvm_jit.so"
    }
}

fn push_unique_path(out: &mut Vec<(String, bool)>, path: PathBuf, require_exists: bool) {
    if let Some(s) = path.to_str() {
        if !s.is_empty() && !out.iter().any(|(existing, _)| existing == s) {
            out.push((s.to_owned(), require_exists));
        }
    }
}

fn candidate_library_paths() -> Vec<(String, bool)> {
    if let Ok(explicit) = std::env::var("TRJITT_LIB") {
        let trimmed = explicit.trim();
        if !trimmed.is_empty() {
            return vec![(trimmed.to_owned(), false)];
        }
    }
    let soname = shared_lib_filename();
    let mut candidates = Vec::new();
    if let Ok(rt_dir) = std::env::var("TRJITT_RUNTIME_DIR") {
        let trimmed = rt_dir.trim();
        if !trimmed.is_empty() {
            let base = PathBuf::from(trimmed);
            push_unique_path(&mut candidates, base.join("lib").join(soname), false);
            push_unique_path(&mut candidates, base.join(soname), true);
        }
    }
    if let Ok(exe) = std::env::current_exe() {
        if let Some(exe_dir) = exe.parent() {
            push_unique_path(&mut candidates, exe_dir.join(soname), true);
            push_unique_path(&mut candidates, exe_dir.join("lib").join(soname), true);
            push_unique_path(
                &mut candidates,
                exe_dir.join("trjitt-runtime").join("lib").join(soname),
                true,
            );
            if let Some(parent) = exe_dir.parent() {
                push_unique_path(&mut candidates, parent.join("lib").join(soname), true);
                push_unique_path(
                    &mut candidates,
                    parent.join("trjitt-runtime").join("lib").join(soname),
                    true,
                );
            }
        }
    }
    if let Ok(cwd) = std::env::current_dir() {
        push_unique_path(
            &mut candidates,
            cwd.join("trjitt-runtime").join("lib").join(soname),
            true,
        );
        push_unique_path(
            &mut candidates,
            cwd.join(".lake").join("build").join("lib").join(soname),
            true,
        );
    }
    candidates.push((soname.to_owned(), false));
    candidates
}

unsafe fn dlerror_string() -> String {
    let err_ptr = libc::dlerror();
    if err_ptr.is_null() {
        "unknown dlopen/dlsym error".to_owned()
    } else {
        CStr::from_ptr(err_ptr).to_string_lossy().into_owned()
    }
}

unsafe fn req_sym<T: Copy>(handle: *mut c_void, name: &str, path: &str) -> Result<T, String> {
    let cname = CString::new(name)
        .map_err(|_| format!("invalid NUL byte in symbol name `{}`", name))?;
    let p = libc::dlsym(handle, cname.as_ptr());
    if p.is_null() {
        Err(format!(
            "required symbol `{}` not found in `{}`",
            name, path
        ))
    } else {
        Ok(std::mem::transmute_copy::<*mut c_void, T>(&p))
    }
}

unsafe fn opt_sym<T: Copy>(handle: *mut c_void, name: &str) -> Option<T> {
    let cname = CString::new(name).ok()?;
    let p = libc::dlsym(handle, cname.as_ptr());
    if p.is_null() {
        None
    } else {
        Some(std::mem::transmute_copy::<*mut c_void, T>(&p))
    }
}

fn try_open_library(path: &str) -> Result<TrjittLib, String> {
    let cpath = CString::new(path)
        .map_err(|_| format!("library path contains interior NUL: `{}`", path))?;
    unsafe {
        let _ = libc::dlerror();
    }
    let handle = unsafe { libc::dlopen(cpath.as_ptr(), libc::RTLD_NOW | libc::RTLD_LOCAL) };
    if handle.is_null() {
        let err = unsafe { dlerror_string() };
        return Err(format!("dlopen(`{}`) failed: {}", path, err));
    }
    let loaded = unsafe {
        (|| -> Result<TrjittLib, String> {
            let abi_fn: AbiVersionFn = req_sym(handle, "lean_svm_jit_abi_version", path)?;
            let abi_version = abi_fn();
            let major_minor = abi_version >> 32;
            let sbpf_mask = abi_version & 0xFFFF_FFFF;
            if major_minor != EXPECTED_ABI_MAJOR_MINOR
                || (sbpf_mask & EXPECTED_ABI_SBPF_MASK) != EXPECTED_ABI_SBPF_MASK
            {
                return Err(format!(
                    "incompatible ABI version {:#018x} in `{}`",
                    abi_version, path
                ));
            }
            let ctx_size: CtxSizeFn = req_sym(handle, "trjitt_host_ctx_size", path)?;
            let size = ctx_size();
            if size != std::mem::size_of::<TrjittNativeCtx>() as u64 {
                return Err(format!(
                    "TrjittNativeCtx size mismatch in `{}`: got {}, expected {}",
                    path,
                    size,
                    std::mem::size_of::<TrjittNativeCtx>()
                ));
            }
            Ok(TrjittLib {
                library_path: path.to_owned(),
                abi_version,
                compile_with_registries: req_sym(
                    handle,
                    "trjitt_host_compile_with_registries",
                    path,
                )?,
                code_len: req_sym(handle, "trjitt_host_code_len", path)?,
                live_code_len: opt_sym(handle, "trjitt_host_live_code_len"),
                exec: req_sym(handle, "trjitt_host_exec", path)?,
                get_entry: opt_sym(handle, "trjitt_host_fn_ptr"),
                exec_semantics: opt_sym(handle, "trjitt_host_exec_semantics"),
                free: req_sym(handle, "trjitt_host_free", path)?,
                flush_promotions: opt_sym(handle, "trjitt_host_flush_promotions")
                    .or_else(|| opt_sym(handle, "lean_svm_jit_flush_promotions")),
                tier_stats: opt_sym(handle, "trjitt_host_tier_stats"),
                enable_inline_mem: opt_sym(handle, "trjitt_host_enable_inline_mem"),
                enable_region_mem: opt_sym::<CtxSizeFn>(handle, "trjitt_host_embed_ctx_size")
                    .filter(|size| size() == std::mem::size_of::<TrjittHostCtx>() as u64)
                    .and_then(|_| opt_sym(handle, "trjitt_host_enable_region_mem")),
                exec_tracked: opt_sym(handle, "trjitt_host_exec_tracked")
                    .filter(|_| cfg!(all(target_arch = "x86_64", target_os = "linux"))),
                profile: (|| {
                    Some(ProfileFns {
                        new: opt_sym(handle, "trjitt_profile_new")?,
                        free: opt_sym(handle, "trjitt_profile_free")?,
                        program: opt_sym(handle, "trjitt_profile_program")?,
                        add_run: opt_sym(handle, "trjitt_profile_add_run")?,
                        runs: opt_sym(handle, "trjitt_profile_runs")?,
                        order: opt_sym(handle, "trjitt_profile_order")?,
                        write: opt_sym(handle, "trjitt_profile_write")?,
                        read: opt_sym(handle, "trjitt_profile_read")?,
                    })
                })(),
            })
        })()
    };
    // A refused library stays mapped: it brought the Lean runtime, whose thread-exit handlers
    // would run into unmapped code when the thread that got here ends.
    loaded
}

fn init_lib() -> Result<TrjittLib, LoadFailure> {
    let candidates = candidate_library_paths();
    let mut last_path = None;
    let mut last_err = None;
    for (candidate, require_exists) in candidates {
        if require_exists && !Path::new(&candidate).is_file() {
            continue;
        }
        match try_open_library(&candidate) {
            Ok(loaded) => return Ok(loaded),
            Err(err) => {
                last_path = Some(candidate);
                last_err = Some(err);
            }
        }
    }
    let message = last_err.unwrap_or_else(|| {
        "no libleansvm_jit candidate found via TRJITT_LIB, TRJITT_RUNTIME_DIR, or $ORIGIN".to_owned()
    });
    log::error!("trjitt runtime unavailable: {}", message);
    if selected_by_env() {
        // Not every host has a logger, and a benchmark must not take Agave's JIT for this one.
        eprintln!("SBPF_JIT_BACKEND=trjitt, but programs run on the stock engine: {}", message);
    }
    Err(LoadFailure {
        attempted_path: last_path,
        message,
    })
}

fn lib() -> Result<&'static TrjittLib, EbpfError> {
    match LIB.get_or_init(init_lib) {
        Ok(loaded) => Ok(loaded),
        Err(_) => Err(EbpfError::JitNotCompiled),
    }
}

pub fn trjitt_runtime_status() -> TrjittRuntimeStatus {
    let selected = selected_by_env();
    let semantics_mode = semantics_mode_by_env();
    match LIB.get_or_init(init_lib) {
        Ok(loaded) => TrjittRuntimeStatus {
            selected,
            semantics_mode,
            loaded: true,
            library_path: Some(loaded.library_path.clone()),
            abi_version: loaded.abi_version,
            load_error: None,
        },
        Err(fail) => TrjittRuntimeStatus {
            selected,
            semantics_mode,
            loaded: false,
            library_path: fail.attempted_path.clone(),
            abi_version: 0,
            load_error: Some(fail.message.clone()),
        },
    }
}

pub fn flush_trjitt_promotions() {
    if let Ok(loaded) = lib() {
        if let Some(flush) = loaded.flush_promotions {
            unsafe { flush() };
        }
    }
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

pub struct TrjittJitProgram {
    id: usize,
    lib: &'static TrjittLib,
    prog: *mut TrjittHostProgram,
    /// The native entry, for programs that have a final one.
    entry: Option<Entry>,
    mode: Option<TrjittCompileMode>,
    lower_rodata: bool,
    region_mem: Option<RegionMem>,
    direct_stack: Option<(u64, u64)>,
    tracking: Option<Tracking>,
    /// Set while there are runs to record.
    profile: Option<BlockProfile>,
}

unsafe impl Send for TrjittJitProgram {}
unsafe impl Sync for TrjittJitProgram {}

impl Drop for TrjittJitProgram {
    fn drop(&mut self) {
        if self.id != 0 {
            let mut guard = LIVE_TRJITT_HANDLES
                .lock()
                .unwrap_or_else(|e| e.into_inner());
            guard.remove(&self.id);
        }
        unsafe { (self.lib.free)(self.prog) }
    }
}

impl std::fmt::Debug for TrjittJitProgram {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("TrjittJitProgram")
            .field("mode", &self.mode)
            .field("code_len", &self.machine_code_length())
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
        || input.access_violation_handler_payload.is_some()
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

/// Table entry that makes a store past the open part of a tracked region call back.
fn closed_region(vm_addr: u64, len: u64, host_ptr: *mut u8, region_index: u32) -> TrjittExtRegion {
    TrjittExtRegion { vm_addr, len, host_ptr, flags: EXT_REGION_COW, region_index }
}

/// Describes the guest's memory. With `tracked`, stack and heap must be flat, and get an entry
/// each. False if native code cannot run on this mapping.
fn fill_regions<const N: usize>(
    ctx: &mut TrjittNativeCtx,
    ext_regions: &mut ExtRegionsBuf<N>,
    mapping: &MemoryMapping,
    lower_rodata: bool,
    native: bool,
    tracked: bool,
) -> bool {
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

    // Zero-byte regions with an access-violation payload stay: accounts that are empty now and may
    // grow, or wait for their private copy.
    let kept = |r: &MemoryRegion| !r.is_empty() || r.access_violation_handler_payload.is_some();
    let regions = mapping.get_regions();
    let table = ext_regions.room(regions.len());
    let mut count = 0;
    let mut addressable = true;
    let mut previous = u64::MAX;
    let ro_slot = u64::from(!lower_rodata);
    for (i, r) in regions.iter().enumerate() {
        if !kept(r) {
            continue;
        }
        if r.gap_size() != 0 {
            return false;
        }
        let start = r.vm_addr_range().start;
        let slot = start >> ebpf::VIRTUAL_ADDRESS_BITS;
        let hb = r.host_buffer();
        let ptr = hb.ptr() as *const u8 as *mut u8;
        let len = hb.len() as u64;
        addressable &= below_la48(ptr, len);
        let writable = hb.is_mutable();
        let has_payload = r.access_violation_handler_payload.is_some();
        let cow = !writable && has_payload;
        let first = previous != slot;
        previous = slot;
        // Most regions are account data behind the first input region, and only go in the table.
        if first
            && ((start == ebpf::MM_INPUT_START && !cow)
                || !regions[i + 1..].iter().find(|r| kept(r)).is_some_and(|next| {
                    next.vm_addr_range().start >> ebpf::VIRTUAL_ADDRESS_BITS == slot
                }))
        {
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
                    if tracked && start != ebpf::MM_INPUT_START {
                        if !writable || has_payload {
                            return false;
                        }
                        table[count].write(closed_region(start, len, ptr, i as u32));
                        count += 1;
                        continue;
                    }
                    if !has_payload {
                        continue;
                    }
                }
            }
        }

        if tracked && writable && start < ebpf::MM_INPUT_START {
            return false; // stack or heap in pieces, whose stores would go unnoticed
        }
        table[count].write(TrjittExtRegion {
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
        count += 1;
    }

    ctx.ext_regions_ptr = if count == 0 {
        std::ptr::null()
    } else {
        table.as_ptr().cast()
    };
    ctx.ext_regions_count = count as u64;
    // SAFETY: the loop above wrote the first `count` entries.
    guess_regions(&mut ctx.region_guess, unsafe {
        std::slice::from_raw_parts(table.as_ptr().cast(), count)
    });
    !native
        || (addressable
            && below_la48(
                ctx.ext_regions_ptr.cast(),
                (count * std::mem::size_of::<TrjittExtRegion>()) as u64,
            ))
}

/// Bounds what a run writes to stack and heap, for hosts that ask with
/// `EbpfVm::track_touched_memory` and then clear only that much.
///
/// Stack and heap start closed to stores beyond what the program needed before. A native store
/// past the open part calls back, because the region table lists both regions as copy-on-write,
/// and opens more; builtins go through [`MemoryMapping::map`], which keeps the highest address
/// stored to. Stores to the program's own frames are not checked against the open part, so
/// `trjitt_host_exec_tracked` reports how far up the stack those can have gone.
struct Tracking {
    exec: ExecTrackedFn,
    open_stack: AtomicU64,
    open_heap: AtomicU64,
}

const OPEN_STEP: u64 = 4096;

impl Tracking {
    fn new(lib: &TrjittLib) -> Option<Self> {
        if !env_flag("TRJITT_TRACK_MEMORY", true) {
            return None;
        }
        Some(Self {
            exec: lib.exec_tracked?,
            open_stack: AtomicU64::new(OPEN_STEP),
            open_heap: AtomicU64::new(OPEN_STEP),
        })
    }

    /// Keeps what this run had to open, so that the next one starts with it.
    fn learn(&self, ctx: &TrjittNativeCtx) {
        for (open, now) in [
            (&self.open_stack, ctx.stack_wlen),
            (&self.open_heap, ctx.heap_wlen),
        ] {
            if now > open.load(Ordering::Relaxed) {
                open.store(now, Ordering::Relaxed);
            }
        }
    }
}

/// The part of stack and heap that is open to checked stores, during a tracked run.
#[derive(Clone, Copy)]
struct Open {
    stack: u64,
    heap: u64,
}

impl Open {
    /// Opens the slice a store asked for. False if it is not inside stack or heap.
    fn admit(&mut self, ctx: &TrjittNativeCtx, vaddr: u64, len: u64) -> bool {
        let (open, cap) = match vaddr & !(ebpf::MM_REGION_SIZE - 1) {
            ebpf::MM_STACK_START => (&mut self.stack, ctx.stack_len),
            ebpf::MM_HEAP_START => (&mut self.heap, ctx.heap_len),
            _ => return false,
        };
        let end = (vaddr & (ebpf::MM_REGION_SIZE - 1)).saturating_add(len);
        if end > cap {
            return false;
        }
        *open = (*open).max(end.next_multiple_of(OPEN_STEP).min(cap));
        true
    }

    /// Opens what the host's builtins stored to. True if that was more than was open.
    fn follow(&mut self, ctx: &TrjittNativeCtx, stored: (u64, u64)) -> bool {
        let more = stored.0 > self.stack || stored.1 > self.heap;
        if more {
            self.stack = self.stack.max(stored.0.next_multiple_of(OPEN_STEP).min(ctx.stack_len));
            self.heap = self.heap.max(stored.1.next_multiple_of(OPEN_STEP).min(ctx.heap_len));
        }
        more
    }

    fn apply(&self, ctx: &mut TrjittNativeCtx) {
        ctx.stack_wlen = self.stack.min(ctx.stack_len);
        ctx.heap_wlen = self.heap.min(ctx.heap_len);
    }
}

/// Agave's price for a memory syscall: `max(mem_op_base_cost, len / cpi_bytes_per_unit)`.
const MEM_OP_BASE_COST: u64 = 10;
const CPI_BYTES_PER_UNIT: u64 = 250;
/// Longest call the base cost alone pays for.
const MEM_BASE_LEN: u64 = (MEM_OP_BASE_COST + 1) * CPI_BYTES_PER_UNIT - 1;

const MEMCPY: u32 = 0x717c_c4a3;
const MEMMOVE: u32 = 0x4343_71f8;
const MEMSET: u32 = 0x3770_fb22;
const MEMCMP: u32 = 0x5fdc_de31;

/// Whether the library may answer a program's memory syscalls itself.
///
/// This crate sees the host's builtins only as names and function pointers, and a host may price
/// them as it likes (LiteSVM's `ComputeBudget` can). So the first calls go to the host, and what
/// it charged decides: a match on a short call admits short calls, a match on a call long enough
/// to be priced by length admits all of them, and any mismatch keeps the program on the host's
/// builtins for good.
struct RegionMem {
    enable: EnableRegionMemFn,
    /// Answers short calls without leaving native code, while no region table is in use.
    enable_leaf: Option<EnableInlineMemFn>,
    proven: AtomicU8,
}

impl RegionMem {
    const NOTHING: u8 = 0;
    const SHORT: u8 = 1;
    const ALL: u8 = 2;
    const NEVER: u8 = 3;

    fn new<C: ContextObject>(exe: &Executable<C>) -> Option<Self> {
        __TRACER_INLINE_GUARD__
        if semantics_mode_by_env() || !env_flag("TRJITT_REGION_MEM", true) {
            return None;
        }
        let registry = exe.get_loader().get_function_registry();
        for (key, name) in [
            (MEMCPY, &b"sol_memcpy_"[..]),
            (MEMMOVE, b"sol_memmove_"),
            (MEMSET, b"sol_memset_"),
            (MEMCMP, b"sol_memcmp_"),
        ] {
            if registry.lookup_by_key(key)?.0 != name {
                return None;
            }
        }
        Some(Self {
            enable: lib().ok()?.enable_region_mem?,
            enable_leaf: lib().ok()?.enable_inline_mem,
            proven: AtomicU8::new(Self::NOTHING),
        })
    }

    /// Put the library in front of the host callback, as far as the prices are known.
    #[inline]
    fn arm(&self, host: &mut TrjittHostCtx) {
        let proven = self.proven.load(Ordering::Relaxed);
        if proven != Self::SHORT && proven != Self::ALL {
            return;
        }
        unsafe { (self.enable)(host, MEM_OP_BASE_COST, CPI_BYTES_PER_UNIT) };
        if proven == Self::SHORT {
            host.mem_max_len = MEM_BASE_LEN as u32;
        }
        // Only the base charge is at stake: the image leaves calls that cost more to the callback.
        host.native.halt_pc = ANSWER_MEM;
        if let Some(enable) = self.enable_leaf {
            unsafe { enable(&mut host.native) };
        }
    }

    /// The host has just answered a memory syscall over `len` bytes for `charged` units.
    #[cold]
    fn observe(&self, len: u64, charged: u64) {
        let next = if charged != MEM_OP_BASE_COST.max(len / CPI_BYTES_PER_UNIT) {
            Self::NEVER
        } else if len > MEM_BASE_LEN {
            Self::ALL
        } else {
            Self::SHORT
        };
        // The states are ordered: knowledge only grows, and `NEVER` is final.
        if self.proven.fetch_max(next, Ordering::Relaxed) == Self::NOTHING && next != Self::NEVER {
            REGION_MEM_PROGRAMS.fetch_add(1, Ordering::Relaxed);
        }
    }

    #[inline]
    fn wants(&self, id: u32, len: u64) -> bool {
        let proven = self.proven.load(Ordering::Relaxed);
        (proven == Self::NOTHING || (proven == Self::SHORT && len > MEM_BASE_LEN))
            && matches!(id, MEMCPY | MEMMOVE | MEMSET | MEMCMP)
    }
}

struct TrampolineState<'a, 'b, C: ContextObject, const N: usize> {
    vm: &'a mut EbpfVm<'b, C>,
    lower_rodata: bool,
    native: bool,
    mapping_version: (u64, u64),
    ext_regions: ExtRegionsBuf<N>,
    pending: Option<EbpfError>,
    region_mem: Option<&'a RegionMem>,
    open: Option<Open>,
}

impl<C: ContextObject, const N: usize> TrampolineState<'_, '_, C, N> {
    fn refresh(&mut self, ctx: &mut TrjittNativeCtx) -> Option<bool> {
        let mapping = self.vm.memory();
        let version = mapping.mapping_epoch();
        if version == self.mapping_version {
            let Some(open) = &mut self.open else {
                return Some(true);
            };
            let more = open.follow(ctx, mapping.stored_to());
            if more {
                open.apply(ctx);
            }
            return Some(!more);
        }
        ctx.user_data = std::ptr::null_mut();
        if !fill_regions(
            ctx,
            &mut self.ext_regions,
            mapping,
            self.lower_rodata,
            self.native,
            self.open.is_some(),
        ) {
            self.pending = Some(EbpfError::JitNotCompiled);
            ctx.exit_code = EXIT_ACCESS_VIOLATION;
            return None;
        }
        if let Some(open) = &mut self.open {
            open.follow(ctx, mapping.stored_to());
            open.apply(ctx);
        }
        self.mapping_version = version;
        Some(false)
    }
}

unsafe extern "C" fn syscall_trampoline<C: ContextObject, const N: usize>(
    ctx_ptr: *mut TrjittNativeCtx,
) -> i64 {
    let invocation = &mut *(ctx_ptr as *mut TrjittHostCtx);
    let ctx = &mut invocation.native;
    let state = &mut *(invocation.state as *mut TrampolineState<'_, '_, C, N>);
    let vm = &mut *state.vm;
    if ctx.fault_kind == FAULT_STORE_AV || ctx.fault_kind == FAULT_LOAD_AV {
        if let Some(open) = &mut state.open {
            if ctx.fault_kind == FAULT_STORE_AV
                && open.admit(ctx, ctx.fault_vaddr, u64::from(ctx.fault_len))
            {
                open.apply(ctx);
                ctx.fault_vaddr = 0;
                ctx.fault_len = 0;
                ctx.fault_kind = FAULT_NONE;
                ctx.exit_code = EXIT_OK;
                return 0;
            }
        }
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
    __SYSCALL_DUE_INSN_ASSIGN__
    // As in the stock JIT, the builtin gets its arguments directly and `vm.registers` stays as
    // it was on entry.
    let [_, r1, r2, r3, r4, r5, ..] = ctx.regs;
    let observed = state.region_mem.filter(|mem| mem.wants(ctx.syscall_id, r3));
    let before = ctx.cu;
    function(vm.encrypted_host_address(), r1, r2, r3, r4, r5);
    vm.due_insn_count = 0;
    ctx.cu = vm.previous_instruction_meter as i64;
    let observed = observed.filter(|_| matches!(vm.program_result, ProgramResult::Ok(0)));
    let Some(unchanged) = state.refresh(ctx) else {
        return EXIT_ACCESS_VIOLATION as i64;
    };
    match &state.vm.program_result {
        ProgramResult::Ok(value) => {
            ctx.regs[0] = *value;
            if cfg!(target_arch = "x86_64") && state.native && unchanged {
                ctx.fault_kind = HOST_REGIONS_UNCHANGED;
            }
            if let Some(mem) = observed {
                mem.observe(r3, before.wrapping_sub(ctx.cu) as u64);
                mem.arm(invocation);
            } else if !unchanged {
                if let Some(mem) = state.region_mem {
                    mem.arm(invocation);
                }
            }
            0
        }
        ProgramResult::Err(_) => {
            ctx.exit_code = EXIT_SYSCALL_ABORT;
            EXIT_SYSCALL_ABORT as i64
        }
    }
}

fn check_host_config_admissible<C: ContextObject>(executable: &Executable<C>) -> bool {
    let config = executable.get_config();
    let ver = executable.get_sbpf_version();
    if ver.stack_frame_gaps() && config.enable_stack_frame_gaps {
        return false;
    }
    __EXTRA_CONFIG_ADMISSION__
    true
}

impl TrjittJitProgram {
    pub fn compile<C: ContextObject>(executable: &Executable<C>) -> Result<Self, EbpfError> {
        let t0 = Instant::now();
        if !check_host_config_admissible(executable) {
            COMPILE_ERRORS.fetch_add(1, Ordering::Relaxed);
            return Err(EbpfError::JitNotCompiled);
        }
        let res = if semantics_mode_by_env() {
            Self::compile_host(executable, None)
        } else {
            match TrjittCompileMode::from_env() {
                Ok(mode) => Self::compile_host(executable, Some(mode)),
                Err(err) => Err(err),
            }
        };
        let elapsed_ns = t0.elapsed().as_nanos() as u64;
        match &res {
            Ok(_) => {
                TRJITT_COMPILES.fetch_add(1, Ordering::Relaxed);
                TOTAL_COMPILE_NS.fetch_add(elapsed_ns, Ordering::Relaxed);
            }
            Err(_) => {
                COMPILE_ERRORS.fetch_add(1, Ordering::Relaxed);
            }
        }
        res
    }

    fn compile_host<C: ContextObject>(
        executable: &Executable<C>,
        mode: Option<TrjittCompileMode>,
    ) -> Result<Self, EbpfError> {
        let lib = lib()?;
        let flags = mode.map_or(HOST_FLAG_EXEC_SEMANTICS, TrjittCompileMode::host_flags);
        let is_semantics = mode.is_none();
        if is_semantics && lib.exec_semantics.is_none() {
            return Err(EbpfError::JitNotCompiled);
        }
        let ver =
            map_version(executable.get_sbpf_version()).ok_or(EbpfError::JitNotCompiled)?;
        let config = executable.get_config();
        let (text_vaddr, text) = executable.get_text_bytes();
        let (syscall_keys, func_keys_and_pcs) = collect_legacy_registries(executable);
        let entry_pc = executable.get_entrypoint_instruction_offset() as u64;
        let profile = (!is_semantics).then(|| BlockProfile::open(lib, ver, entry_pc, text, &func_keys_and_pcs)).flatten();
        let order = profile.as_ref().map_or_else(Vec::new, BlockProfile::order);
        let block_order = TrjittBlockOrder { starts: order.as_ptr(), count: order.len() as u64 };
        let host_cfg = TrjittHostConfig {
            text_vaddr,
            max_call_depth: u32::try_from(config.max_call_depth)
                .map_err(|_| EbpfError::JitNotCompiled)?,
            stack_frame_size: u32::try_from(config.stack_frame_size)
                .map_err(|_| EbpfError::JitNotCompiled)?,
            enable_stack_frame_gaps: 0,
            flags,
            order: if order.is_empty() { std::ptr::null() } else { &block_order },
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
            // No status is a verdict on the program. The host's own verifier has accepted it, and an
            // error of `jit_compile` other than this one would make the host refuse to load it.
            return Err(EbpfError::JitNotCompiled);
        }
        // Code for these versions reaches its frames through `r10` unchecked, see "Stack and
        // frame pointer" in `trjitt_host.h`. `trjitt_host_exec` checks that; `entry` does not.
        let fixed_frames = !matches!(
            executable.get_sbpf_version(),
            SBPFVersion::V1 | SBPFVersion::V2
        );
        let direct_stack = fixed_frames.then(|| {
            let frame = match host_cfg.stack_frame_size {
                0 => 4096,
                size => u64::from(size),
            };
            let calls = u64::from(host_cfg.max_call_depth.saturating_sub(1));
            (frame, calls.saturating_mul(frame))
        });
        let entry = if is_semantics || mode == Some(TrjittCompileMode::Tiered) {
            None
        } else {
            lib.get_entry.and_then(|get| unsafe { get(prog) })
        };
        let id = if is_semantics {
            0
        } else {
            let id = NEXT_HANDLE_ID.fetch_add(1, Ordering::Relaxed) as usize;
            let mut guard = LIVE_TRJITT_HANDLES
                .lock()
                .unwrap_or_else(|e| e.into_inner());
            guard.insert(id, prog as usize);
            id
        };
        Ok(Self {
            id,
            lib,
            prog,
            entry,
            mode,
            lower_rodata: executable.get_sbpf_version().enable_lower_rodata_vaddr(),
            region_mem: RegionMem::new(executable),
            direct_stack,
            tracking: entry.and(Tracking::new(lib)),
            profile: profile.filter(|p| p.runs.load(Ordering::Relaxed) != 0),
        })
    }

    pub fn machine_code_length(&self) -> usize {
        unsafe { self.lib.code_bytes(self.prog) as usize }
    }

    pub fn mem_size(&self) -> usize {
        round_up_to_os_page(self.machine_code_length())
    }

    pub(crate) fn invoke<C: ContextObject>(
        &self,
        executable: &Executable<C>,
        vm: &mut EbpfVm<C>,
        call_frames: &mut [CallFrame],
    ) {
        if let Some(profile) = &self.profile {
            if profile.wants_run() {
                let kind = instruction_kind(vm);
                let starts = vm.run_interpreter_blocks(executable, call_frames);
                profile.add(kind, &starts);
                return;
            }
        }
        if vm. memory().get_regions().len() <= 5 {
            self.invoke_sized::<C, 5>(executable, vm, call_frames)
        } else {
            self.invoke_sized::<C, EXT_INLINE_CAP>(executable, vm, call_frames)
        }
    }

    #[inline(never)]
    fn invoke_sized<C: ContextObject, const N: usize>(
        &self,
        executable: &Executable<C>,
        vm: &mut EbpfVm<C>,
        call_frames: &mut [CallFrame],
    ) {
        let lower_rodata = self.lower_rodata;
        // Built in place: moving it would copy freshly written words.
        let mut invocation = TrjittHostCtx {
            native: TrjittNativeCtx {
                regs: [0; REG_COUNT],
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
                region_guess: std::mem::MaybeUninit::uninit(),
            },
            state: std::ptr::null_mut(),
            host_callback: std::ptr::null(),
            mem_base_cost: 0,
            mem_bytes_per_unit: 0,
            mem_base_len: 0,
            mem_hint: [0; 3],
            mem_max_len: 0,
        };
        copy_regs(&mut invocation.native.regs, &vm.registers);
        let tracks = vm.tracks_touched_memory;
        let mapping_version = vm.memory().mapping_epoch();
        let mut state = TrampolineState {
            vm,
            lower_rodata,
            native: self.mode.is_some(),
            mapping_version,
            ext_regions: ExtRegionsBuf::<N>::new(),
            pending: None,
            region_mem: self.region_mem.as_ref(),
            open: None,
        };
        let ctx = &mut invocation.native;
        if state.native
            && !below_la48(
                std::ptr::from_ref(ctx) as *const u8,
                std::mem::size_of_val(ctx) as u64,
            )
        {
            INTERP_FALLBACKS.add_one();
            let registers = state.vm.registers;
            state
                .vm
                .run_trjitt_interpreter_fallback(executable, registers, call_frames);
            return;
        }
        let mapping = state.vm.memory();
        let tracking = self.tracking.as_ref().filter(|_| tracks);
        let described = if N == 5
            && fill_canonical(ctx, mapping.get_regions(), lower_rodata, state.native)
        {
            if tracking.is_some() {
                let table = state.ext_regions.room(2);
                table[0].write(closed_region(
                    ebpf::MM_STACK_START,
                    ctx.stack_len,
                    ctx.stack_ptr,
                    u32::MAX,
                ));
                table[1].write(closed_region(
                    ebpf::MM_HEAP_START,
                    ctx.heap_len,
                    ctx.heap_ptr,
                    u32::MAX,
                ));
                ctx.ext_regions_ptr = table.as_ptr().cast();
                ctx.ext_regions_count = 2;
            }
            true
        } else {
            fill_regions(
                ctx,
                &mut state.ext_regions,
                mapping,
                lower_rodata,
                state.native,
                tracking.is_some(),
            )
        };
        if !described {
            INTERP_FALLBACKS.add_one();
            let registers = state.vm.registers;
            state
                .vm
                .run_trjitt_interpreter_fallback(executable, registers, call_frames);
            return;
        }
        if let Some(tracking) = tracking {
            let open = Open {
                stack: tracking.open_stack.load(Ordering::Relaxed),
                heap: tracking.open_heap.load(Ordering::Relaxed),
            };
            open.apply(ctx);
            state.vm.memory().reset_stored_to();
            state.open = Some(open);
        }
        // Whoever skips `trjitt_host_exec` owes its stack check; an odd stack takes the long way.
        let entry_ok = self.direct_stack.is_none_or(|(frame, calls)| {
            let top = ctx.regs[10].wrapping_sub(ebpf::MM_STACK_START);
            (ctx.stack_wptr == ctx.stack_ptr || ctx.stack_wlen == 0)
                && top >= frame
                && calls <= ctx.stack_len
                && top <= ctx.stack_len - calls
        });
        invocation.state = (&raw mut state) as *mut c_void;
        if let Some(mem) = &self.region_mem {
            mem.arm(&mut invocation);
        }
        let ptr = (&raw mut invocation) as *mut TrjittNativeCtx;
        let mut frames_end = u64::MAX;
        let tracked = tracking.is_some_and(|tracking| {
            entry_ok && unsafe { (tracking.exec)(self.prog, ptr, &mut frames_end) } == 1
        });
        let rc = unsafe {
            match self.entry {
                _ if tracked => i64::from(invocation.native.exit_code),
                Some(entry) if entry_ok => {
                    entry(ptr);
                    i64::from(invocation.native.exit_code)
                }
                _ if self.mode.is_none() => match self.lib.exec_semantics {
                    Some(exec) => exec(self.prog, ptr),
                    None => -1,
                },
                _ => (self.lib.exec)(self.prog, ptr),
            }
        };
        let ctx = &invocation.native;
        let TrampolineState { vm, pending, .. } = state;
        // LAZY, COMPACT and TIERED make code while the program runs. Without memory for it they stop in the
        // middle, with an exit code no program has. What was stored and called is not taken back, so
        // no other engine can take over: the process ends, as Rust ends it without memory.
        if ctx.exit_code == u32::MAX {
            eprintln!("trjitt: no memory for more code in the middle of a run");
            std::process::abort();
        }
        // No other negative status is an exit code: the program has not run.
        if rc < 0 {
            INTERP_FALLBACKS.add_one();
            let registers = vm.registers;
            vm.run_trjitt_interpreter_fallback(executable, registers, call_frames);
            return;
        }
        if counts_invocations() {
            TRJITT_INVOCATIONS.add_one();
        }

        vm.touched_memory.call_frames = false;
        if let Some(tracking) = tracking.filter(|_| tracked) {
            let stored = vm.memory().stored_to();
            vm.touched_memory.stack = frames_end.max(ctx.stack_wlen).max(stored.0) as usize;
            vm.touched_memory.heap = ctx.heap_wlen.max(stored.1) as usize;
            tracking.learn(ctx);
        }

        copy_regs(&mut vm.registers, &ctx.regs);
        vm.registers[11] = ctx.halt_pc;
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
            _ => ProgramResult::Err(EbpfError::InvalidInstruction),
        };
    }
}
'''.replace("vm. memory()", "vm.memory()")


def render_trjitt_rs(version: str) -> str:
    if version == "0.23.0":
        syscall_due = (
            "// `solana-sbpf 0.23.0` BuiltinFunctionDefinition::vm computes\n"
            "    // `used_cus = vm.previous_instruction_meter - vm.due_insn_count`.\n"
            "    vm.due_insn_count = ctx.cu.max(0) as u64;"
        )
        extra_admission = (
            "if !config.enable_address_translation\n"
            "        || !config.enable_instruction_meter\n"
            "        || config.enable_register_tracing\n"
            "    {\n"
            "        return false;\n"
            "    }"
        )
        tracer_inline = "if exe.get_config().enable_register_tracing { return None; }"
    elif version == "0.27.0":
        syscall_due = (
            "// `solana-sbpf 0.27.0` EncryptedHostAddressToEbpfVm::with_vm consumes `vm.due_insn_count` directly.\n"
            "    vm.due_insn_count = (vm.previous_instruction_meter as i64 - ctx.cu).max(0) as u64;"
        )
        extra_admission = (
            "if cfg!(feature = \"tracer\") {\n"
            "        return false;\n"
            "    }\n"
            "    if (ver >= SBPFVersion::V4 || config.aligned_memory_mapping)\n"
            "        && config.aligned_region_size != ebpf::MM_REGION_SIZE as usize\n"
            "    {\n"
            "        return false;\n"
            "    }"
        )
        tracer_inline = "if cfg!(feature = \"tracer\") { return None; }"
    else:
        raise ValueError(f"unsupported adapter version: {version}")

    return (
        COMMON_TRJITT_TEMPLATE.replace("__VERSION__", version)
        .replace("__SYSCALL_DUE_INSN_ASSIGN__", syscall_due)
        .replace("__EXTRA_CONFIG_ADMISSION__", extra_admission)
        .replace("__TRACER_INLINE_GUARD__", tracer_inline)
    )


def strip_cargo_dev_and_benches(cargo_toml: Path) -> None:
    txt = cargo_toml.read_text()
    txt = txt.split("\n[dev-dependencies]")[0].rstrip() + "\n"
    txt = txt.replace(
        'include = [\n    "src/**",\n    "examples/**",\n    "tests/**",\n    "benches/**",\n    "LICENSE*",\n    "Cargo.toml",\n]',
        'include = [\n    "src/**",\n    "LICENSE*",\n    "Cargo.toml",\n]',
    )
    if "trjitt-jit" not in txt:
        txt = txt.replace(
            'jit = [',
            'trjitt-jit = ["jit"]\njit = [',
            1,
        )
    cargo_toml.write_text(txt)


def patch_common_memory_mapping(dest: Path) -> None:
    mr = dest / "src" / "memory_region.rs"
    replace_once(
        mr,
        "use std::{array, cell::UnsafeCell, fmt, mem, ops::Range, ptr};",
        "use std::sync::atomic::{AtomicU64, Ordering};\nuse std::{\n    array,\n    cell::{Cell, UnsafeCell},\n    fmt, mem,\n    ops::Range,\n    ptr,\n};\n\nstatic NEXT_MAPPING_ID: AtomicU64 = AtomicU64::new(1);",
    )
    replace_once(
        mr,
        "    initialized: bool,\n    ty: MemoryMappingType,\n}",
        "    initialized: bool,\n    mapping_epoch: (u64, u64),\n    /// End of the highest store to the stack and to the heap that went through this mapping.\n    stored_to: [Cell<u64>; 2],\n    ty: MemoryMappingType,\n}",
    )
    replace_once(
        mr,
        "            initialized: false,\n            ty,\n        }",
        "            initialized: false,\n            mapping_epoch: (NEXT_MAPPING_ID.fetch_add(1, Ordering::Relaxed), 0),\n            stored_to: Default::default(),\n            ty,\n        }",
    )
    replace_once(
        mr,
        "        match &mut self.ty {\n            MemoryMappingType::Aligned(inner) => inner.replace_region(index, region),\n            MemoryMappingType::Unaligned(inner) => inner.replace_region(index, region),\n        }",
        "        self.mapping_epoch.1 = self.mapping_epoch.1.wrapping_add(1);\n        match &mut self.ty {\n            MemoryMappingType::Aligned(inner) => inner.replace_region(index, region),\n            MemoryMappingType::Unaligned(inner) => inner.replace_region(index, region),\n        }",
    )
    replace_once(
        mr,
        "        self.initialized = result.is_ok();\n        result",
        "        self.initialized = result.is_ok();\n        self.mapping_epoch.1 = self.mapping_epoch.1.wrapping_add(1);\n        result\n    }\n\n    #[allow(missing_docs)]\n    #[inline(always)]\n    pub fn mapping_epoch(&self) -> (u64, u64) {\n        self.mapping_epoch",
    )


def patch_common_touched_memory(dest: Path) -> None:
    """Let a host ask how much of stack and heap a run wrote, to clear only that much."""
    mr = dest / "src" / "memory_region.rs"
    text = mr.read_text()
    count = 0
    lines = []
    for line in text.split("\n#[cfg(test)]\nmod test")[0].splitlines(keepends=True):
        if line.strip() == "return StableResult::Ok(host_buffer);":
            count += 1
            lines.append(line.replace("return StableResult::Ok(host_buffer);", "self.note_store(access_type, vm_addr, len);"))
        lines.append(line)
    if count != 3:
        raise RuntimeError(f"{mr}: expected 3 successful translations, found {count}")
    body = "".join(lines)
    mr.write_text(body + text[len(text.split("\n#[cfg(test)]\nmod test")[0]):])
    replace_once(
        mr,
        "    #[allow(missing_docs)]\n    #[inline(always)]\n    pub fn mapping_epoch(",
        """    /// Every host address of a guest store comes from one of the `map` functions.
    #[inline(always)]
    fn note_store(&self, access_type: AccessType, vm_addr: u64, len: u64) {
        if access_type == AccessType::Store {
            let region = (vm_addr / ebpf::MM_REGION_SIZE).wrapping_sub(2) as usize;
            if let Some(end) = self.stored_to.get(region) {
                end.set(end.get().max((vm_addr % ebpf::MM_REGION_SIZE).saturating_add(len)));
            }
        }
    }

    /// Ends of the highest stores to stack and heap since [`Self::reset_stored_to`].
    #[allow(dead_code)]
    pub(crate) fn stored_to(&self) -> (u64, u64) {
        (self.stored_to[0].get(), self.stored_to[1].get())
    }

    #[allow(dead_code)]
    pub(crate) fn reset_stored_to(&self) {
        self.stored_to[0].set(0);
        self.stored_to[1].set(0);
    }

    #[allow(missing_docs)]
    #[inline(always)]
    pub fn mapping_epoch(""",
    )

    vm_rs = dest / "src" / "vm.rs"
    replace_once(
        vm_rs,
        "/// A call frame used for function calls inside the Interpreter\n#[derive(Clone, Default)]\npub struct CallFrame {",
        """/// What a run may have written of the buffers its host lent it. The rest is as it was before.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TouchedMemory {
    /// Leading bytes of the stack; `usize::MAX` for all of it.
    pub stack: usize,
    /// Leading bytes of the heap; `usize::MAX` for all of it.
    pub heap: usize,
    /// Whether the interpreter's call frames were used.
    pub call_frames: bool,
}

impl TouchedMemory {
    const ALL: Self = Self {
        stack: usize::MAX,
        heap: usize::MAX,
        call_frames: true,
    };
}

/// A call frame used for function calls inside the Interpreter
#[derive(Clone, Default)]
pub struct CallFrame {""",
    )
    replace_once(
        vm_rs,
        "    pub register_trace: Vec<RegisterTraceEntry>,\n",
        """    pub register_trace: Vec<RegisterTraceEntry>,
    pub(crate) tracks_touched_memory: bool,
    pub(crate) touched_memory: TouchedMemory,
""",
    )
    replace_once(
        vm_rs,
        "            register_trace: Vec::default(),\n",
        """            register_trace: Vec::default(),
            tracks_touched_memory: false,
            touched_memory: TouchedMemory::ALL,
""",
    )
    replace_once(
        vm_rs,
        "        self.program_result = ProgramResult::Ok(0);\n",
        "        self.program_result = ProgramResult::Ok(0);\n        self.touched_memory = TouchedMemory::ALL;\n",
    )
    text = vm_rs.read_text()
    at = text.index("    /// Execute the program\n    ///")
    vm_rs.write_text(
        text[:at]
        + """    /// Asks later runs to find out how much of stack and heap they write, see
    /// [`Self::touched_memory`]. For hosts that lend zeroed buffers and clear them again.
    pub fn track_touched_memory(&mut self) {
        self.tracks_touched_memory = true;
    }

    /// What the last run may have written. All of it, unless [`Self::track_touched_memory`] was
    /// called and the compiled program can tell.
    pub fn touched_memory(&self) -> TouchedMemory {
        self.touched_memory
    }

"""
        + text[at:]
    )


def patch_023(dest: Path) -> None:
    (dest / "src" / "trjitt_jit.rs").write_text(render_trjitt_rs("0.23.0"))
    cargo_toml = dest / "Cargo.toml"
    ct = cargo_toml.read_text()
    ct = ct.replace(
        '[target.\'cfg(not(windows))\'.dependencies]\nlibc = { version = "0.2", optional = true }',
        '[target.\'cfg(not(windows))\'.dependencies]\nlibc = { version = "0.2" }',
    )
    ct = ct.replace(
        '[target."cfg(not(windows))".dependencies.libc]\nversion = "0.2"\noptional = true',
        '[target."cfg(not(windows))".dependencies.libc]\nversion = "0.2"',
    )
    ct = ct.replace('"dep:libc",\n', "")
    ct = ct.replace('"dep:libc", ', "")
    cargo_toml.write_text(ct)
    strip_cargo_dev_and_benches(cargo_toml)

    replace_once(
        dest / "src" / "lib.rs",
        "pub mod verifier;\npub mod vm;",
        "#[cfg(not(target_os = \"windows\"))]\npub mod trjitt_jit;\npub mod verifier;\npub mod vm;",
    )
    patch_common_memory_mapping(dest)
    patch_common_touched_memory(dest)

    # Wrap JitProgram in 0.23.0 src/jit.rs
    jit_rs = dest / "src" / "jit.rs"
    replace_once(jit_rs, "pub struct JitProgram {", "pub struct AgaveJitProgram {")
    replace_once(jit_rs, "impl JitProgram {", "impl AgaveJitProgram {")
    replace_once(
        jit_rs,
        "impl Drop for JitProgram {",
        "impl Drop for AgaveJitProgram {\n    fn drop(&mut self) {\n        crate::trjitt_jit::record_agave_drop(self.text_section.len());\n        unsafe {\n            free_pages_pooled(\n                self.pc_section.as_mut_ptr().cast::<u8>(),\n                self.allocation_size,\n            );\n        }\n    }\n}\n\n#[cfg(any())]\nimpl Drop for AgaveJitProgram {",
    )
    replace_once(jit_rs, "impl Debug for JitProgram {", "impl Debug for AgaveJitProgram {")
    replace_once(
        jit_rs,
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
            Self::Trjitt(p) => p.invoke(executable, vm, call_frames),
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
        jit_rs,
        "result: JitProgram::new(pc, code_length_estimate)?,",
        "result: AgaveJitProgram::new(pc, code_length_estimate)?,",
    )
    replace_once(
        jit_rs,
        "pub fn compile(mut self) -> Result<JitProgram, EbpfError> {",
        "pub fn compile(mut self) -> Result<JitProgram, EbpfError> {\n        let t0 = std::time::Instant::now();",
    )
    replace_once(
        jit_rs,
        "        self.result.seal(self.offset_in_text_section)?;\n        Ok(self.result)",
        "        self.result.seal(self.offset_in_text_section)?;\n        crate::trjitt_jit::record_agave_compile(self.result.machine_code_length(), t0.elapsed().as_nanos() as u64);\n        Ok(JitProgram::Agave(self.result))",
    )
    replace_once(jit_rs, "    result: JitProgram,", "    result: AgaveJitProgram,")

    # Fallible Executable::jit_compile in 0.23.0 src/elf.rs
    elf_rs = dest / "src" / "elf.rs"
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

    # Wire traced/debugger VM routing + fallback helper in 0.23.0 src/vm.rs
    vm_rs = dest / "src" / "vm.rs"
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

    /// Runs the program in the interpreter and lists the blocks it enters, each once, in the order
    /// of first entry.
    #[cfg(all(feature = "jit", not(target_os = "windows")))]
    pub(crate) fn run_interpreter_blocks(
        &mut self,
        executable: &Executable<C>,
        call_frames: &mut [CallFrame],
    ) -> Vec<u32> {
        let text = executable.get_text_bytes().1;
        let mut seen = std::collections::HashSet::new();
        let mut starts = Vec::new();
        let mut enter = |pc: u64| {
            if seen.insert(pc) {
                starts.push(pc as u32);
            }
        };
        enter(self.registers[11]);
        let mut owned_frames = Vec::new();
        let frames = if call_frames.len() >= executable.get_config().max_call_depth {
            call_frames
        } else {
            owned_frames.resize(executable.get_config().max_call_depth, CallFrame::default());
            &mut owned_frames[..]
        };
        let mut interpreter = Interpreter::new(self, executable, self.registers, frames);
        loop {
            let opcode = text.get(interpreter.reg[11] as usize * ebpf::INSN_SIZE).copied();
            if !interpreter.step() {
                break;
            }
            // behind every jump, call and return, taken or not
            if matches!(opcode.unwrap_or(0) & 7, ebpf::BPF_JMP64 | ebpf::BPF_JMP32) {
                enter(interpreter.reg[11]);
            }
        }
        interpreter.vm.registers[11] = interpreter.reg[11];
        starts
    }
}""",
    )


def patch_027(dest: Path) -> None:
    (dest / "src" / "trjitt_jit.rs").write_text(render_trjitt_rs("0.27.0"))
    cargo_toml = dest / "Cargo.toml"
    strip_cargo_dev_and_benches(cargo_toml)
    ct = cargo_toml.read_text()
    if "trjitt-jit" not in ct:
        ct = ct.replace('default = ["jit"]', 'default = ["jit"]\ntrjitt-jit = ["jit"]', 1)
        cargo_toml.write_text(ct)

    replace_once(
        dest / "src" / "lib.rs",
        "pub mod verifier;\npub mod vm;",
        "#[cfg(not(target_os = \"windows\"))]\npub mod trjitt_jit;\npub mod verifier;\npub mod vm;",
    )
    patch_common_memory_mapping(dest)
    patch_common_touched_memory(dest)

    # Wrap JitProgram in 0.27.0 src/program.rs
    prog_rs = dest / "src" / "program.rs"
    replace_once(
        prog_rs,
        """        Ok(JitProgram {
            pc_section: pc_section.protect(),
            text_section: text_section.protect(),
        })
    }
}

/// A ready-to-execute JIT program.
///
/// See [`UnsealedJitProgram::seal`].
pub struct JitProgram {
    /// Offset to each BPF instruction's machine code within `text_section`.
    pc_section: Mapping<Read>,
    /// The executable machine code.
    text_section: Mapping<ReadExecute>,
}

impl JitProgram {
    /// Offset in `text_section` for each BPF instruction.
    #[inline]
    pub fn pc_section(&self) -> &[u32] {
        unsafe {
            // SAFETY: u32 has the same invariants as u8
            let (&[], out, &[]) = self.pc_section.align_to() else {
                unreachable!("pc_section can't be unaligned to u32");
            };
            out
        }
    }

    /// The executable machine code.
    #[inline]
    pub fn text_section(&self) -> &[u8] {
        &self.text_section
    }

    /// The length of the host machinecode in bytes
    pub fn machine_code_length(&self) -> usize {
        self.text_section().len()
    }

    /// The total pooled allocation size retained by the compiled program.
    pub fn mem_size(&self) -> usize {
        self.text_section.mapped_len()
    }
}""",
        """        let code_len = text_section.len();
        crate::trjitt_jit::record_agave_compile(code_len, 0);
        Ok(JitProgram {
            inner: JitProgramInner::Agave(AgaveJitProgram {
                pc_section: pc_section.protect(),
                text_section: text_section.protect(),
            }),
        })
    }
}

pub(crate) struct AgaveJitProgram {
    pc_section: Mapping<Read>,
    text_section: Mapping<ReadExecute>,
}

impl Drop for AgaveJitProgram {
    fn drop(&mut self) {
        crate::trjitt_jit::record_agave_drop(self.text_section.len());
    }
}

pub(crate) enum JitProgramInner {
    Agave(AgaveJitProgram),
    #[cfg(not(target_os = "windows"))]
    Trjitt(crate::trjitt_jit::TrjittJitProgram),
}

/// A ready-to-execute JIT program.
///
/// See [`UnsealedJitProgram::seal`].
pub struct JitProgram {
    pub(crate) inner: JitProgramInner,
}

impl JitProgram {
    /// Offset in `text_section` for each BPF instruction.
    #[inline]
    pub fn pc_section(&self) -> &[u32] {
        match &self.inner {
            JitProgramInner::Agave(p) => unsafe {
                let (&[], out, &[]) = p.pc_section.align_to() else {
                    unreachable!("pc_section can't be unaligned to u32");
                };
                out
            },
            #[cfg(not(target_os = "windows"))]
            JitProgramInner::Trjitt(_) => &[],
        }
    }

    /// The executable machine code.
    #[inline]
    pub fn text_section(&self) -> &[u8] {
        match &self.inner {
            JitProgramInner::Agave(p) => &p.text_section,
            #[cfg(not(target_os = "windows"))]
            JitProgramInner::Trjitt(_) => &[],
        }
    }

    /// The length of the host machinecode in bytes
    pub fn machine_code_length(&self) -> usize {
        match &self.inner {
            JitProgramInner::Agave(p) => p.text_section.len(),
            #[cfg(not(target_os = "windows"))]
            JitProgramInner::Trjitt(p) => p.machine_code_length(),
        }
    }

    /// The total pooled allocation size retained by the compiled program.
    pub fn mem_size(&self) -> usize {
        match &self.inner {
            JitProgramInner::Agave(p) => p.text_section.mapped_len(),
            #[cfg(not(target_os = "windows"))]
            JitProgramInner::Trjitt(p) => p.mem_size(),
        }
    }
}""",
    )

    # Wire 0.27.0 src/jit.rs (x86_64) + src/elf.rs (non-x86_64 trjitt jit_compile)
    jit_rs = dest / "src" / "jit.rs"
    replace_once(
        jit_rs,
        """    pub fn jit_compile(&self) -> Result<(), crate::error::EbpfError> {
        let jit = JitCompiler::<C>::new(self)?;
        let compiled = std::sync::Arc::new(jit.compile()?);
        let mut guard = self
            .compiled_program
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        *guard = Some(compiled);
        Ok(())
    }""",
        """    pub fn jit_compile(&self) -> Result<(), crate::error::EbpfError> {
        if crate::trjitt_jit::interpreter_only_by_env() {
            return Ok(());
        }
        let compiled = if crate::trjitt_jit::selected_by_env() {
            match crate::trjitt_jit::TrjittJitProgram::compile(self) {
                Ok(p) => std::sync::Arc::new(JitProgram {
                    inner: crate::program::JitProgramInner::Trjitt(p),
                }),
                Err(crate::error::EbpfError::JitNotCompiled)
                    if !crate::trjitt_jit::semantics_mode_by_env() =>
                {
                    crate::trjitt_jit::record_stock_jit_fallback();
                    let jit = JitCompiler::<C>::new(self)?;
                    std::sync::Arc::new(jit.compile()?)
                }
                Err(err) => return Err(err),
            }
        } else {
            let jit = JitCompiler::<C>::new(self)?;
            std::sync::Arc::new(jit.compile()?)
        };
        let mut guard = self
            .compiled_program
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        *guard = Some(compiled);
        Ok(())
    }""",
    )
    replace_once(
        jit_rs,
        """impl JitProgram {
    pub(crate) fn invoke<C: ContextObject>(
        &self,
        _config: &Config,
        vm: &mut EbpfVm<C>,
        registers: [u64; 12],
    ) {""",
        """impl JitProgram {
    pub(crate) fn invoke<C: ContextObject>(
        &self,
        config: &Config,
        executable: &Executable<C>,
        vm: &mut EbpfVm<C>,
        registers: [u64; 12],
        call_frames: &mut [crate::vm::CallFrame],
    ) {
        match &self.inner {
            crate::program::JitProgramInner::Trjitt(p) => {
                return p.invoke(executable, vm, call_frames);
            }
            crate::program::JitProgramInner::Agave(_) => {
                crate::trjitt_jit::record_agave_invoke();
            }
        }
        let _ = config;""",
    )

    elf_rs = dest / "src" / "elf.rs"
    replace_once(
        elf_rs,
        """    pub fn take_compiled_program(&self) -> Option<Arc<JitProgram>> {
        let mut guard = self
            .compiled_program
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        guard.take()
    }""",
        """    pub fn take_compiled_program(&self) -> Option<Arc<JitProgram>> {
        let mut guard = self
            .compiled_program
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        guard.take()
    }

    /// JIT compile on non-x86_64 Unix targets when `SBPF_JIT_BACKEND=trjitt` is selected.
    #[cfg(all(feature = "jit", not(target_os = "windows"), not(target_arch = "x86_64")))]
    pub fn jit_compile(&self) -> Result<(), crate::error::EbpfError> {
        if crate::trjitt_jit::interpreter_only_by_env() || !crate::trjitt_jit::selected_by_env() {
            return Err(crate::error::EbpfError::JitNotCompiled);
        }
        let compiled = Arc::new(JitProgram {
            inner: crate::program::JitProgramInner::Trjitt(
                crate::trjitt_jit::TrjittJitProgram::compile(self)?,
            ),
        });
        let mut guard = self
            .compiled_program
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        *guard = Some(compiled);
        Ok(())
    }""",
    )

    # Wire traced/debugger VM routing + ARM64 Unix dispatch in 0.27.0 src/vm.rs
    vm_rs = dest / "src" / "vm.rs"
    replace_once(
        vm_rs,
        """                #[cfg(all(feature = "jit", not(target_os = "windows"), target_arch = "x86_64"))]
                ExecutionMode::PreferJit => {
                    if let Some(compiled_program) = executable.get_compiled_program() {
                        *mode = ExecutionMode::Jit;
                        break 'execute compiled_program.invoke(
                            executable.get_config(),
                            self,
                            self.registers,
                        );
                    }
                }
                #[cfg(not(all(
                    feature = "jit",
                    not(target_os = "windows"),
                    target_arch = "x86_64"
                )))]
                ExecutionMode::PreferJit => {}

                #[cfg(all(feature = "jit", not(target_os = "windows"), target_arch = "x86_64"))]
                ExecutionMode::Jit => {
                    let Some(compiled_program) = executable.get_compiled_program() else {
                        return (0, ProgramResult::Err(EbpfError::JitNotCompiled));
                    };
                    *mode = ExecutionMode::Jit;
                    break 'execute compiled_program.invoke(
                        executable.get_config(),
                        self,
                        self.registers,
                    );
                }
                #[cfg(not(all(
                    feature = "jit",
                    not(target_os = "windows"),
                    target_arch = "x86_64"
                )))]
                ExecutionMode::Jit => return (0, ProgramResult::Err(EbpfError::JitNotCompiled)),""",
        """                #[cfg(all(feature = "jit", not(target_os = "windows")))]
                ExecutionMode::PreferJit => {
                    if !self.requires_traced_or_debugger_interpreter() {
                        if let Some(compiled_program) = executable.get_compiled_program() {
                            *mode = ExecutionMode::Jit;
                            break 'execute self.invoke_compiled_program(
                                &compiled_program,
                                executable,
                                call_frames,
                            );
                        }
                    } else if executable.get_compiled_program().is_some() {
                        crate::trjitt_jit::record_interp_fallback();
                    }
                }
                #[cfg(not(all(feature = "jit", not(target_os = "windows"))))]
                ExecutionMode::PreferJit => {}

                #[cfg(all(feature = "jit", not(target_os = "windows")))]
                ExecutionMode::Jit => {
                    let Some(compiled_program) = executable.get_compiled_program() else {
                        return (0, ProgramResult::Err(EbpfError::JitNotCompiled));
                    };
                    if self.requires_traced_or_debugger_interpreter() {
                        crate::trjitt_jit::record_interp_fallback();
                        *mode = ExecutionMode::Interpreted;
                        break 'execute self.run_trjitt_interpreter_fallback(
                            executable,
                            self.registers,
                            call_frames,
                        );
                    }
                    *mode = ExecutionMode::Jit;
                    break 'execute self.invoke_compiled_program(
                        &compiled_program,
                        executable,
                        call_frames,
                    );
                }
                #[cfg(not(all(feature = "jit", not(target_os = "windows"))))]
                ExecutionMode::Jit => return (0, ProgramResult::Err(EbpfError::JitNotCompiled)),""",
    )
    replace_once(
        vm_rs,
        "    pub(crate) fn memory(&mut self) -> &mut MemoryMapping {\n        // SAFETY: we've the unique reference to self here, so there can't be other live references\n        // to `C` either, whether via the memory_mapping or the context_object_pointer itself.\n        //\n        // The `context_object_pointer` is pointing at a valid-to-dereference `C` at all times\n        // through the EbpfVm lifetime.\n        unsafe { self.memory_mapping.as_mut() }\n    }\n}",
        """    pub(crate) fn memory(&mut self) -> &mut MemoryMapping {
        unsafe { self.memory_mapping.as_mut() }
    }

    #[inline]
    fn requires_traced_or_debugger_interpreter(&self) -> bool {
        if cfg!(feature = "tracer") {
            return true;
        }
        #[cfg(feature = "debugger")]
        if self.debug_port.is_some() {
            return true;
        }
        false
    }

    #[cfg(all(feature = "jit", not(target_os = "windows")))]
    fn invoke_compiled_program(
        &mut self,
        compiled_program: &crate::program::JitProgram,
        executable: &Executable<C>,
        call_frames: &mut [CallFrame],
    ) {
        #[cfg(target_arch = "x86_64")]
        {
            compiled_program.invoke(
                executable.get_config(),
                executable,
                self,
                self.registers,
                call_frames,
            );
        }
        #[cfg(not(target_arch = "x86_64"))]
        {
            match &compiled_program.inner {
                crate::program::JitProgramInner::Trjitt(p) => {
                    p.invoke(executable, self, call_frames);
                }
                crate::program::JitProgramInner::Agave(_) => {
                    self.program_result = ProgramResult::Err(EbpfError::JitNotCompiled);
                }
            }
        }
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

    /// Runs the program in the interpreter and lists the blocks it enters, each once, in the order
    /// of first entry.
    #[cfg(all(feature = "jit", not(target_os = "windows")))]
    pub(crate) fn run_interpreter_blocks(
        &mut self,
        executable: &Executable<C>,
        call_frames: &mut [CallFrame],
    ) -> Vec<u32> {
        let text = executable.get_text_bytes().1;
        let mut seen = std::collections::HashSet::new();
        let mut starts = Vec::new();
        let mut enter = |pc: u64| {
            if seen.insert(pc) {
                starts.push(pc as u32);
            }
        };
        enter(self.registers[11]);
        let mut owned_frames = Vec::new();
        let frames = if call_frames.len() >= executable.get_config().max_call_depth {
            call_frames
        } else {
            owned_frames.resize(executable.get_config().max_call_depth, CallFrame::default());
            &mut owned_frames[..]
        };
        let mut interpreter = Interpreter::new(self, executable, self.registers, frames);
        loop {
            let opcode = text.get(interpreter.reg[11] as usize * ebpf::INSN_SIZE).copied();
            if !interpreter.step() {
                break;
            }
            // behind every jump, call and return, taken or not
            if matches!(opcode.unwrap_or(0) & 7, ebpf::BPF_JMP64 | ebpf::BPF_JMP32) {
                enter(interpreter.reg[11]);
            }
        }
        interpreter.vm.registers[11] = interpreter.reg[11];
        starts
    }
}""",
    )


def fetch_released(version: str) -> None:
    """Into the registry of cargo. Our own harnesses patch the crate and never download it."""
    with tempfile.TemporaryDirectory() as tmp:
        (Path(tmp) / "src").mkdir()
        (Path(tmp) / "src/lib.rs").touch()
        (Path(tmp) / "Cargo.toml").write_text(
            f'[package]\nname = "fetch"\nversion = "0.0.0"\n[dependencies]\nsolana-sbpf = "={version}"\n[workspace]\n'
        )
        subprocess.run(["cargo", "fetch", "--manifest-path", f"{tmp}/Cargo.toml"], check=True)


def files_of(crate: Path) -> dict[str, bytes]:
    return {str(f.relative_to(crate)): f.read_bytes() for f in crate.rglob("*") if f.is_file()}


def main() -> int:
    args = sys.argv[1:]
    check = args[:1] == ["--check"]
    args = args[check:]
    if len(args) > 1 or any(arg.startswith("-") for arg in args):
        raise SystemExit(__doc__)
    sbpf_arg = Path(args[0]).resolve() if args else (REPO_ROOT.parent / "sbpf")
    sbpf_git = sbpf_arg if sbpf_arg.exists() else None

    # Both releases must be at hand before either adapter is replaced.
    releases = [("0.23.0", DEST_023, patch_023), ("0.27.0", DEST_027, patch_027)]
    bases = [clean_base(version, sbpf_git) for version, _, _ in releases]

    differ = 0
    with tempfile.TemporaryDirectory() as tmp:
        for (version, dest, patch), base in zip(releases, bases):
            made = Path(tmp) / dest.name if check else dest
            extract_clean_base(base, made)
            patch(made)
            if not check:
                print(f"Staged release-pinned solana-sbpf {version} adapter at {dest}")
                continue
            here, want = files_of(dest), files_of(made)
            if isinstance(base, Path):  # cargo publishes a Cargo.toml it has rewritten
                here.pop("Cargo.toml"), want.pop("Cargo.toml")
            for name in sorted(here.keys() | want.keys()):
                if here.get(name) != want.get(name):
                    differ += 1
                    print(f"{dest.name}/{name} is not what stage_adapters.py makes", file=sys.stderr)
            print(f"{dest.name}: {len(want)} files compared with what this script makes")
    return 1 if differ else 0


if __name__ == "__main__":
    sys.exit(main())
