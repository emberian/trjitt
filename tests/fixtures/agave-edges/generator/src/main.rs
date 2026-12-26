//! fixgen VM_PROGRAMS_DIR OUT_DIR: instruction fixtures for edges of the unit meter and of calls,
//! with the effects Agave 4.5.1 computes. First it recomputes stored fixtures: the control.
mod elf;
use elf::{insn, v0_elf, v3_elf};
use prost::Message;
use protosol::protos::{AcctState, InstrContext as Ctx, InstrEffects as Fx, InstrFixture};
use protosol::protos::acct_state::DataRepr;
use solana_svm::conformance::{
    instr::{context::InstrContext, harness::execute_instr},
    programs::{fill_program_cache_from_accounts, new_program_cache_with_builtins},
    setup::{compute_budget, program_runtime_environments, sysvar_cache_from_accounts},
};

fn agave(ctx: &Ctx) -> (Fx, Vec<String>) {
    let input = InstrContext::from(ctx.clone());
    let sysvars = sysvar_cache_from_accounts(&input.accounts);
    let slot = sysvars.get_clock().map(|c| c.slot).unwrap_or(10);
    let budget = compute_budget(&input.feature_set);
    let envs = program_runtime_environments(&input.feature_set, &budget);
    let mut cache = new_program_cache_with_builtins(slot);
    fill_program_cache_from_accounts(&mut cache, envs.get_env_for_execution(), &input.accounts, slot);
    let mut fx = execute_instr(&input, &mut cache, &sysvars);
    let logs = std::mem::take(&mut fx.logs);
    let mut fx = Fx::from(fx);
    // The convention of the stored fixtures: a failed run without units left tells no account data.
    if fx.result != 0 && fx.cu_avail == 0 {
        for a in &mut fx.modified_accounts { a.data_repr = Some(DataRepr::DataHash(0)); }
    }
    (fx, logs)
}

/// `InstrEffects.depleted_units` (field 7, newer than the crate's schema): what a VM failure took on top of what the program had
/// used, from Agave's log line of the only invocation. `None` if there were several.
fn depleted(fx: &Fx, logs: &[String]) -> Option<u64> {
    let mut lines = logs.iter().filter_map(|l| {
        let (n, m) = l.split_once(" consumed ")?.1.strip_suffix(" compute units")?.split_once(" of ")?;
        Some(m.parse::<u64>().ok()? - n.parse::<u64>().ok()?)
    });
    let left = lines.next()?;
    if lines.next().is_some() { return None; }
    Some(left - fx.cu_avail)
}
fn varint(mut v: u64) -> Vec<u8> {
    let mut out = Vec::new();
    loop { let b = (v & 127) as u8; v >>= 7; if v == 0 { out.push(b); return out; } out.push(b | 128); }
}
/// The effects with field 7 behind them.
fn encode(fx: &Fx, depleted: u64) -> Vec<u8> {
    let mut b = fx.encode_to_vec();
    if depleted != 0 { b.push(7 << 3); b.extend(varint(depleted)); }
    b
}
/// Field 3 of a fixture, as it is stored.
fn stored(mut b: &[u8]) -> Vec<u8> {
    let num = |b: &mut &[u8]| { let (mut v, mut s) = (0u64, 0); loop { let c = b[0]; *b = &b[1..]; v |= u64::from(c & 127) << s; s += 7; if c < 128 { return v; } } };
    while !b.is_empty() {
        let key = num(&mut b);
        assert_eq!(key & 7, 2);
        let n = num(&mut b) as usize;
        if key >> 3 == 3 { return b[..n].to_vec(); }
        b = &b[n..];
    }
    panic!("no effects")
}
/// A fixture: its fields 1 and 2 as the crate writes them, and these effects.
fn fixture(fix: &InstrFixture, effects: Vec<u8>) -> Vec<u8> {
    let mut b = InstrFixture { output: None, ..fix.clone() }.encode_to_vec();
    b.push(3 << 3 | 2);
    b.extend(varint(effects.len() as u64));
    b.extend(effects);
    b
}

type Text = Vec<[u8; 8]>;
fn mov(r: u8, v: i32) -> [u8; 8] { insn(0xb7, r, 0, v) }
fn call(from: usize, to: usize) -> [u8; 8] { insn(0x85, 0, 1, to as i32 - from as i32 - 1) }
fn exit() -> [u8; 8] { insn(0x95, 0, 0, 0) }
fn jeq(r: u8, skip: i16) -> [u8; 8] { let mut i = insn(0x15, r, 0, 0); i[2..4].copy_from_slice(&skip.to_le_bytes()); i }
fn wide(r: u8, v: u64) -> [[u8; 8]; 2] { [insn(0x18, r, 0, v as u32 as i32), insn(0, 0, 0, (v >> 32) as i32)] }

/// f recurses until it stands in frame `depth` + 2, then runs `last`.
fn deep(depth: i32, last: &dyn Fn(usize) -> Text) -> Text {
    let mut t = vec![mov(1, depth), call(1, 3), exit(), jeq(1, 3), insn(0x07, 1, 0, -1), call(5, 3), exit()];
    t.extend(last(7));
    t.push(exit());
    t
}
fn into_constant(at: usize) -> Text { let [a, b] = wide(3, 5); vec![a, b, call(at + 2, at + 1)] }
fn callx(v3: bool, to: u64) -> Text { let [a, b] = wide(3, to); vec![a, b, if v3 { insn(0x8d, 3, 0, 0) } else { insn(0x8d, 0, 0, 3) }, exit()] }

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let mut files: Vec<_> = std::fs::read_dir(&args[1]).unwrap().map(|f| f.unwrap().path()).collect();
    files.sort();
    let (mut same, mut failed, mut whole, mut base) = (0, 0, 0, None);
    let step = files.len() / 60;
    let picked: Vec<_> = files.iter().step_by(step).collect();
    for f in &picked {
        let raw = std::fs::read(f).unwrap();
        let fix = InstrFixture::decode(&raw[..]).unwrap();
        let (got, logs) = agave(fix.input.as_ref().unwrap());
        let want = fix.output.as_ref().unwrap();
        let ok = match depleted(&got, &logs) {
            Some(d) => { whole += 1; let e = encode(&got, d); e == stored(&raw) }
            None => got == *want,
        };
        same += usize::from(ok);
        if want.result != 0 { failed += 1; }
        if !ok { println!("control differs {}: {:?} {:?}", f.display(), (got.result, got.cu_avail, depleted(&got, &logs)), (want.result, want.cu_avail)); }
        if base.is_none() && ok && want.result == 0 { base = Some(fix); }
    }
    println!("control: {same} of {} stored fixtures reproduced ({failed} failures; {whole} compared byte for byte with the units drained)", picked.len());
    let base = base.expect("a base");
    let id = vec![0x42u8; 32];
    let log = |cost_reg: i32| vec![mov(1, cost_reg), insn(0x85, 0, 0, 0x5c2a3178), mov(0, 0), exit()]; // sol_log_64_: 100 units
    let mut cases: Vec<(&str, bool, Text, usize, Vec<u64>)> = Vec::new();
    for v3 in [false, true] {
        let [a, b] = wide(3, 5);
        let at = if v3 { 1u64 << 32 } else { (1u64 << 32) + 0x100 };
        cases.push(("call-into-constant-dead", v3, vec![mov(0, 0), exit(), a, b, call(4, 3), exit()], 0, vec![1, 2, 1000]));
        cases.push(("call-into-constant", v3, { let mut t = into_constant(0); t.push(exit()); t }, 0, vec![1, 2, 3, 1000]));
        cases.push(("call-into-constant-last-frame", v3, deep(62, &into_constant), 0, vec![188, 189, 190, 191, 1000]));
        cases.push(("recursion-last-frame", v3, deep(62, &|_| vec![mov(0, 0)]), 0, vec![1000]));
        cases.push(("recursion-too-deep", v3, deep(63, &|_| vec![mov(0, 0)]), 0, vec![1000]));
        cases.push(("callx-behind-text", v3, callx(v3, at + 32), 0, vec![1, 2, 3]));
        cases.push(("callx-into-constant", v3, callx(v3, at + 8), 0, vec![2, 3, 1000]));
        cases.push(("no-exit", v3, vec![mov(0, 0), mov(0, 0)], 0, vec![1, 2, 3]));
        cases.push(("exit-exact", v3, vec![mov(0, 0), exit()], 0, vec![0, 1, 2]));
        if !v3 { cases.push(("entry-into-constant", v3, vec![a, b, mov(0, 0), exit()], 1, vec![1, 1000])); }
    }
    cases.push(("call-unpaid", true, log(1), 0, vec![1, 2, 101, 102, 103, 104, 1000]));
    cases.push(("call-of-nobody", true, vec![mov(0, 0), insn(0x85, 0, 0, 0x1234567), exit()], 0, vec![1, 2, 1000]));
    cases.push(("call-with-source-2", true, vec![mov(0, 0), insn(0x85, 0, 2, 0), exit()], 0, vec![1, 2, 1000]));
    std::fs::create_dir_all(&args[2]).unwrap();
    let mut n = 0;
    for (name, v3, text, entry, budgets) in cases {
        for cu in budgets {
            let mut fix = base.clone();
            let ctx = fix.input.as_mut().unwrap();
            let elf = if v3 { v3_elf(&text) } else { v0_elf(&text, entry) };
            // Of the base only the sysvars matter.
            ctx.accounts.retain(|a| a.owner == solana_sdk_ids::sysvar::id().to_bytes());
            ctx.accounts.push(AcctState { address: id.clone(), lamports: 1_000_000_000_000, data_repr: Some(DataRepr::Data(elf)), executable: true, owner: solana_sdk_ids::bpf_loader::id().to_bytes().to_vec() });
            ctx.program_id = id.clone();
            ctx.instr_accounts.clear();
            ctx.data.clear();
            ctx.cu_avail = cu;
            let (fx, logs) = agave(ctx);
            let drained = depleted(&fx, &logs).expect("one invocation");
            println!("{name} v{} {cu}: result {} left {} drained {drained} | {}", if v3 { 3 } else { 0 }, fx.result, fx.cu_avail, logs.iter().skip(1).map(|l| l.replace(&format!("Program {} ", "5TeWSsjg2gbxCyWVniXeCmwM7UtHTCK7svzJr5xYJzHf"), "")).collect::<Vec<_>>().join("; "));
            std::fs::write(format!("{}/edge_{name}_v{}_{cu}.fix", args[2], if v3 { 3 } else { 0 }), fixture(&fix, encode(&fx, drained))).unwrap();
            n += 1;
        }
    }
    println!("{n} fixtures");
}
