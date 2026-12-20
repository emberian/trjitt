// Collect the reached instruction set, control-flow edges and memory classes.
// The profile excludes memory contents, register values, CU and syscall outputs.
use super::{Context, Executable};
use std::{
    cell::RefCell,
    collections::{BTreeMap, BTreeSet},
    io::Write,
};

#[derive(Default)]
struct Site {
    count: u64,
    classes: u32,
    terminal: bool,
    next: BTreeSet<usize>,
}
thread_local! {
    static SITES: RefCell<BTreeMap<String, BTreeMap<(usize,usize), Site>>> = RefCell::default();
}

pub fn collect(key: &str, exe: &Executable<Context>, trace: &[[u64; 12]]) {
    let (_, text) = exe.get_text_bytes();
    let v = exe.get_sbpf_version() as u32;
    assert!(v == 0 || v == 3);
    let mut stack = vec![exe.get_entrypoint_instruction_offset()];
    SITES.with_borrow_mut(|programs| {
        let sites = programs.entry(key.to_string()).or_default();
        for (i, r) in trace.iter().enumerate() {
            let pc = r[11] as usize;
            let op = text[pc * 8];
            let d = text[pc * 8 + 1] as usize & 15;
            let s = text[pc * 8 + 1] as usize >> 4;
            let imm = u32::from_le_bytes(text[pc * 8 + 4..pc * 8 + 8].try_into().unwrap());
            let site = sites.entry((*stack.last().unwrap(), pc)).or_default();
            site.count += 1;
            site.terminal |= i + 1 == trace.len();
            if (1..=3).contains(&(op & 7)) {
                let off = i16::from_le_bytes(text[pc * 8 + 2..pc * 8 + 4].try_into().unwrap());
                let addr = r[if op & 7 == 1 { s } else { d }].wrapping_add_signed(off as i64);
                site.classes |= 1 << (addr >> 32);
            }
            if op == 0x95 {
                stack.pop().unwrap();
            } else if let Some(n) = trace.get(i + 1) {
                let to = n[11] as usize;
                if op == 0x8d
                    || op == 0x85
                        && (if v == 0 {
                            exe.get_function_registry().lookup_by_key(imm).is_some()
                        } else {
                            s == 1
                        })
                {
                    stack.push(to);
                }
                site.next.insert(to);
            }
        }
    });
}

pub fn write(key: &str, exe: &Executable<Context>, out: &std::path::Path) {
    let mut f =
        std::io::BufWriter::new(std::fs::File::create(out.join(format!("{key}.pcs"))).unwrap());
    let (base, text) = exe.get_text_bytes();
    writeln!(
        f,
        "{} {} {}",
        base,
        exe.get_sbpf_version() as u32,
        exe.get_entrypoint_instruction_offset()
    )
    .unwrap();
    SITES.with_borrow_mut(|programs| {
        for ((func, pc), site) in programs.remove(key).unwrap() {
            let op = text[pc * 8];
            let end = pc * 8 + if op == 0x18 { 16 } else { 8 };
            let insn = u128::from_le_bytes({
                let mut buf = [0; 16];
                buf[..end - pc * 8].copy_from_slice(&text[pc * 8..end]);
                buf
            });
            let imm = (insn >> 32) as u32;
            let call = if op == 0x85 && !exe.get_sbpf_version().static_syscalls() {
                exe.get_function_registry()
                    .lookup_by_key(imm)
                    .map(|(_, pc)| pc as i64)
                    .unwrap_or(-1)
            } else {
                -1
            };
            write!(
                f,
                "{func} {pc} {insn:x} {call} {} {} {}",
                site.count, site.classes, site.terminal as u8
            )
            .unwrap();
            for target in site.next {
                write!(f, " {target}").unwrap();
            }
            writeln!(f).unwrap();
        }
    });
}
