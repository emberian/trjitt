pub fn insn(op: u8, dst: u8, src: u8, imm: i32) -> [u8; 8] {
    let i = imm.to_le_bytes();
    [op, dst | src << 4, 0, 0, i[0], i[1], i[2], i[3]]
}

/// An sBPF v0 ELF with nothing but its text, at 0x100, entered at slot `entry`.
pub fn v0_elf(text: &[[u8; 8]], entry: usize) -> Vec<u8> {
    const AT: usize = 0x100;
    let names = b"\0.text\0.shstrtab\0";
    let names_at = AT + text.len() * 8;
    let table = (names_at + names.len()).next_multiple_of(8);
    let mut elf = vec![0u8; table + 3 * 64];
    let mut put = |at: usize, bytes: &[u8]| elf[at..at + bytes.len()].copy_from_slice(bytes);
    put(0, &[0x7f, b'E', b'L', b'F', 2, 1, 1]);
    put(16, &3u16.to_le_bytes()); // ET_DYN
    put(18, &247u16.to_le_bytes()); // EM_BPF
    put(20, &1u32.to_le_bytes());
    put(24, &((AT + entry * 8) as u64).to_le_bytes());
    put(32, &64u64.to_le_bytes());
    put(40, &(table as u64).to_le_bytes());
    for (at, half) in [(52, 64u16), (54, 56), (56, 0), (58, 64), (60, 3), (62, 2)] {
        put(at, &half.to_le_bytes());
    }
    put(AT, &text.concat());
    put(names_at, names);
    let mut section = |i: usize, name: u32, kind: u32, flags: u64, addr: usize, at: usize, len: usize| {
        let h = table + i * 64;
        put(h, &name.to_le_bytes());
        put(h + 4, &kind.to_le_bytes());
        for (k, w) in [flags, addr as u64, at as u64, len as u64].into_iter().enumerate() {
            put(h + 8 + k * 8, &w.to_le_bytes());
        }
        put(h + 48, &8u64.to_le_bytes());
    };
    section(1, 1, 1, 6, AT, AT, text.len() * 8);
    section(2, 7, 3, 0, 0, names_at, names.len());
    elf
}


/// A strict sBPF v3 ELF: 32 bytes of read-only data at 0, the text in its own region, entered at its first slot.
pub fn v3_elf(text: &[[u8; 8]]) -> Vec<u8> {
    let (ro, at) = (176usize, 208usize);
    let mut elf = vec![7u8; at];
    elf[..ro].fill(0);
    let mut put = |at: usize, bytes: &[u8]| elf[at..at + bytes.len()].copy_from_slice(bytes);
    put(0, &[0x7f, b'E', b'L', b'F', 2, 1, 1]);
    put(16, &3u16.to_le_bytes());
    put(18, &247u16.to_le_bytes());
    put(20, &1u32.to_le_bytes());
    put(24, &(1u64 << 32).to_le_bytes());
    put(32, &64u64.to_le_bytes());
    put(48, &3u32.to_le_bytes());
    for (at, half) in [(52, 64u16), (54, 56), (56, 2)] {
        put(at, &half.to_le_bytes());
    }
    for (h, flags, offset, vaddr, len) in [(64, 4u32, ro, 0u64, 32usize), (120, 1, at, 1 << 32, text.len() * 8)] {
        put(h, &1u32.to_le_bytes());
        put(h + 4, &flags.to_le_bytes());
        for (k, w) in [offset as u64, vaddr, vaddr, len as u64, len as u64, 8].into_iter().enumerate() {
            put(h + 8 + k * 8, &w.to_le_bytes());
        }
    }
    elf.extend(text.concat());
    elf
}
