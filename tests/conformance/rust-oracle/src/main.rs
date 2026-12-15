use serde::Deserialize;
use serde_json::{json, Value};
use solana_sbpf::{
    ebpf::{MM_HEAP_START, MM_STACK_START},
    elf::Executable,
    error::{EbpfError, ProgramResult},
    interpreter::Interpreter,
    memory_region::{MemoryMapping, MemoryRegion},
    program::{BuiltinProgram, FunctionRegistry, SBPFVersion},
    verifier::RequisiteVerifier,
    vm::{CallFrame, Config, ContextObject, EbpfVm, ExecutionMode},
};
use std::{
    io::{self, BufRead},
    ptr::NonNull,
    sync::Arc,
};

#[derive(Deserialize)]
struct Case {
    id: String,
    version: u8,
    code: Vec<u8>,
    budget: u64,
    regs: Vec<u64>,
    words: Vec<(u64, u64)>,
    #[serde(default)]
    legacy_call: bool,
    #[serde(default)]
    aligned: bool,
    #[serde(default)]
    syscalls: bool,
}
struct Context {
    remaining: u64,
    mapping: MemoryMapping,
}

// Guest-visible return value and CU tariff only. Logs aren't an observation.
solana_sbpf::declare_builtin_function!(
    Log,
    fn rust(
        ctx: &mut Context,
        _a: u64, _b: u64, _c: u64, _d: u64, _e: u64,
    ) -> Result<u64, Box<dyn std::error::Error>> {
        if ctx.remaining < 100 {
            return Err("log fixture requires 100 CU".into());
        }
        ctx.consume(100);
        Ok(0)
    }
);
solana_sbpf::declare_builtin_function!(
    Abort,
    fn rust(
        _ctx: &mut Context,
        _a: u64, _b: u64, _c: u64, _d: u64, _e: u64,
    ) -> Result<u64, Box<dyn std::error::Error>> {
        Err("abort".into())
    }
);
impl ContextObject for Context {
    fn consume(&mut self, amount: u64) {
        self.remaining = self.remaining.saturating_sub(amount);
    }
    fn get_remaining(&self) -> u64 {
        self.remaining
    }
    fn active_mapping_ptr(&mut self) -> NonNull<MemoryMapping> {
        NonNull::from(&mut self.mapping)
    }
}

fn word<'a>(addr: u64, stack: &'a mut [u8], heap: &'a mut [u8], rodata: &'a mut [u8]) -> Result<&'a mut [u8; 8], String> {
    let (bytes, base) = if addr >= MM_HEAP_START {
        (heap, MM_HEAP_START)
    } else if addr >= MM_STACK_START {
        (stack, MM_STACK_START)
    } else {
        (rodata, 0)
    };
    let offset = addr.checked_sub(base).ok_or("word below stack")? as usize;
    bytes
        .get_mut(offset..)
        .and_then(|b| b.get_mut(..8))
        .and_then(|b| b.try_into().ok())
        .ok_or("word outside region".into())
}

fn run(c: Case) -> Result<Value, String> {
    let observed = execute(&c, false)?;
    if observed["verified"] == true {
        // Independently replay through the public API on fresh memory. It exposes
        // PC, result, meter, trace and memory, but not the final general registers.
        let replay = execute(&c, true)?;
        for key in ["pc", "result", "cu", "trace", "mem"] {
            if observed[key] != replay[key] {
                return Err(format!("{}: VM replay disagrees on {key}", c.id));
            }
        }
    }
    Ok(observed)
}

fn execute(c: &Case, public_api: bool) -> Result<Value, String> {
    let ver = *[
        SBPFVersion::V0,
        SBPFVersion::V1,
        SBPFVersion::V2,
        SBPFVersion::V3,
    ]
    .get(c.version as usize)
    .ok_or("bad version")?;
    if c.budget > 100_000 || c.regs.len() > 10 {
        return Err("expected budget <= 100000 and r0..r9".into());
    }
    let mut loader = BuiltinProgram::<Context>::new_loader(Config {
        aligned_memory_mapping: c.aligned,
        reject_unregistered_static_syscalls: c.syscalls,
        enable_stack_frame_gaps: false,
        ..Config::default()
    });
    if c.syscalls {
        loader.register_definition::<Log>("sol_log_64_").map_err(|e| e.to_string())?;
        loader.register_definition::<Log>("sol_log_compute_units_").map_err(|e| e.to_string())?;
        loader.register_definition::<Abort>("abort").map_err(|e| e.to_string())?;
    }
    let loader = Arc::new(loader);
    let mut functions = FunctionRegistry::default();
    if c.legacy_call {
        functions.register_function(1, b"callee", 2).map_err(|e| e.to_string())?;
        functions.register_function((-3i32) as u32, b"caller", 0).map_err(|e| e.to_string())?;
    }
    let exe =
        Executable::from_text_bytes(&c.code, loader.clone(), ver, functions)
            .map_err(|e| e.to_string())?;
    if let Err(e) = exe.verify::<RequisiteVerifier>() {
        return Ok(json!({"id":c.id,"verified":false,"error":format!("{e:?}")}));
    }
    let cfg = exe.get_config();
    let mut stack = vec![0u8; cfg.stack_size()];
    let mut heap = vec![0u8; 32768];
    let mut rodata = if c.version == 3 && c.words.iter().any(|&(a, _)| a < 16) {
        vec![0u8; 16]
    } else {
        Vec::new()
    };
    for &(addr, value) in &c.words {
        *word(addr, &mut stack, &mut heap, &mut rodata)? = value.to_le_bytes();
    }
    let mut regions = vec![
        MemoryRegion::new(std::ptr::from_mut(stack.as_mut_slice()), MM_STACK_START),
        MemoryRegion::new(std::ptr::from_mut(heap.as_mut_slice()), MM_HEAP_START),
    ];
    if !rodata.is_empty() {
        regions.push(MemoryRegion::new(std::ptr::from_ref(rodata.as_slice()), 0));
    }
    // The disjoint buffers stay allocated and exclusively mapped until ctx drops.
    let mapping = unsafe { MemoryMapping::new(regions, cfg, ver) }.map_err(|e| e.to_string())?;
    let mut ctx = Context {
        remaining: c.budget,
        mapping,
    };
    let mut frames = vec![CallFrame::default(); cfg.max_call_depth];
    let mut vm = EbpfVm::new(loader, ver, &mut ctx, cfg.stack_size());
    vm.registers[..c.regs.len()].copy_from_slice(&c.regs);
    let (regs, cu) = if public_api {
        let (cu, result) = vm.execute_program(&exe, &mut ExecutionMode::Interpreted, &mut frames);
        vm.program_result = result;
        (vm.registers, cu)
    } else {
        vm.registers[11] = exe.get_entrypoint_instruction_offset() as u64;
        vm.previous_instruction_meter = c.budget;
        // vm::run_interpreter only writes PC back. Keep the live register file at halt.
        let regs = {
            let initial = vm.registers;
            let mut cpu = Interpreter::new(&mut vm, &exe, initial, &mut frames);
            while cpu.step() {}
            cpu.reg
        };
        let due = vm.due_insn_count;
        vm.context().consume(due);
        (regs, c.budget - vm.context().get_remaining())
    };
    let trace: Vec<_> = vm.register_trace.iter().map(|r| r[11]).collect();
    let mut access = Value::Null;
    let status = match &vm.program_result {
        ProgramResult::Ok(v) => {
            if !public_api {
                assert_eq!(*v, regs[0]);
            }
            "ok"
        }
        ProgramResult::Err(e) => match e {
            EbpfError::ExceededMaxInstructions => "budget",
            EbpfError::DivideByZero => "zero",
            EbpfError::DivideOverflow => "overflow",
            EbpfError::ExecutionOverrun => "overrun",
            EbpfError::AccessViolation(kind, addr, len, _)
            | EbpfError::StackAccessViolation(kind, addr, len, _) => {
                access = json!([format!("{kind:?}"), addr, len]);
                "access"
            }
            EbpfError::CallDepthExceeded => "depth",
            EbpfError::SyscallError(e) if e.to_string() == "abort" => "syscall",
            EbpfError::UnsupportedInstruction | EbpfError::CallOutsideTextSegment => "target",
            _ => return Err(format!("{e:?}")),
        },
    };
    let result = format!("{:?}", vm.program_result);
    drop(vm);
    drop(ctx);
    let mem = c
        .words
        .iter()
        .map(|&(a, _)| word(a, &mut stack, &mut heap, &mut rodata).map(|b| u64::from_le_bytes(*b)))
        .collect::<Result<Vec<_>, _>>()?;
    Ok(
        json!({"id":c.id,"verified":true,"status":status,"result":result,"regs":&regs[..11],"pc":regs[11],"cu":cu,"mem":mem,"trace":trace,"access":access}),
    )
}

fn main() {
    for line in io::stdin().lock().lines().map_while(Result::ok) {
        let result = serde_json::from_str(&line)
            .map_err(|e| e.to_string())
            .and_then(run);
        println!("{}", result.unwrap_or_else(|e| json!({"driver_error":e})));
    }
}
