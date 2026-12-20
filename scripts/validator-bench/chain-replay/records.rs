use std::{
    fs::File,
    io::{BufReader, Read, Seek},
    path::Path,
};
const SYSCALL_INVOKE_SIGNED_C: u32 = 0xa22b_9eab;
const SYSCALL_INVOKE_SIGNED_RUST: u32 = 0xd744_9092;

type Reader = BufReader<File>;

trait Fields: Read + Seek {
    fn take_bytes<const N: usize>(&mut self) -> [u8; N] {
        let mut bytes = [0; N];
        self.read_exact(&mut bytes).unwrap();
        bytes
    }
    fn word(&mut self) -> u64 {
        u64::from_le_bytes(self.take_bytes())
    }
    fn blob(&mut self) -> Vec<u8> {
        let mut bytes = vec![0; self.word() as usize];
        self.read_exact(&mut bytes).unwrap();
        bytes
    }
    fn skip(&mut self, n: u64) {
        self.seek_relative(n.try_into().unwrap()).unwrap()
    }
    fn skip_blob(&mut self) {
        let n = self.word();
        self.skip(n)
    }
}
impl Fields for Reader {}

pub struct Input {
    pub addr: u64,
    pub writable: bool,
    pub residue: usize,
    pub initial: Vec<u8>,
    pub expected: Vec<u8>,
    pub capacity: usize,
}

pub struct Event {
    pub key: u32,
    pub args: [u64; 5],
    pub before: u64,
    pub after: u64,
    pub r0: u64,
    pub failed: bool,
    pub edits: Vec<(usize, usize, Vec<u8>)>,
    pub resize: Vec<(usize, usize, bool)>,
}

#[allow(dead_code)]
pub struct Run {
    pub label: String,
    pub text_hash: u64,
    pub regs: [u64; 11],
    pub cu: u64,
    pub regions: Vec<Input>,
    pub events: Vec<Event>,
    pub status: u64,
    pub r0: u64,
    pub left: u64,
    pub slots: usize,
    pub entry: usize,
    pub version: u64,
    pub depth: u64,
}

pub struct SlotPack {
    pub slot: u64,
    pub tx_count: u64,
    pub count: usize,
    reader: Reader,
}

#[inline]
fn is_cpi_syscall(key: u32) -> bool {
    key == SYSCALL_INVOKE_SIGNED_C || key == SYSCALL_INVOKE_SIGNED_RUST
}

pub fn read_slot_pack(path: &Path) -> SlotPack {
    let mut b = BufReader::new(File::open(path).unwrap());
    assert_eq!(&b.take_bytes::<8>(), b"SVMSLOT1");
    let slot = b.word();
    let tx_count = b.word();
    let count = b.word() as usize;
    SlotPack {
        slot,
        tx_count,
        count,
        reader: b,
    }
}

impl SlotPack {
    // Index the variable-length records without paging in account or VM blobs.
    // The second pass checks the index against the full decoder.
    pub fn index(&mut self) -> Vec<u64> {
        let b = &mut self.reader;
        let mut hashes = Vec::with_capacity(self.count);
        for _ in 0..self.count {
            b.skip(8 * 8);
            hashes.push(b.word());
            b.skip((3 + 16 + 3) * 8); // slots, layout, registers, CU, heap, stack
            for _ in 0..b.word() {
                b.skip(4 * 8);
                b.skip_blob()
            }
            for _ in 0..b.word() {
                b.skip(12 * 8); // key, pc, args, before/after, return, failure, callee
                for _ in 0..b.word() {
                    b.skip(8);
                    b.skip_blob()
                }
                let shapes = b.word();
                b.skip(8 * shapes);
            }
            b.skip(4 * 8);
            for _ in 0..b.word() {
                b.skip(8);
                b.skip_blob()
            }
            b.skip_blob();
            b.skip_blob();
        }
        self.finish();
        hashes
    }
    pub fn finish(&mut self) {
        assert_eq!(
            self.reader.stream_position().unwrap(),
            self.reader.get_ref().metadata().unwrap().len()
        );
    }
    pub fn next_run(&mut self) -> Run {
        let slot = self.slot;
        let b = &mut self.reader;
        let tx = b.word();
        let index = b.word();
        let depth = b.word();
        let _parent = b.word();
        let _parent_sys = b.word();
        let version = b.word();
        let entry = b.word() as usize;
        let _text_off = b.word();
        let text_hash = b.word();
        let slots = b.word() as usize;
        assert_eq!(b.word(), 1, "requires contiguous stack frames");
        assert_eq!(b.word(), 16);
        let regs = std::array::from_fn(|_| b.word());
        assert_eq!(b.take_bytes::<40>(), [0; 40]);
        let cu = b.word();
        let heap = b.word() as usize;
        let stack = b.word() as usize;
        let mut regions = Vec::new();
        let mut reserved_caps = vec![stack, heap];
        for (addr, capacity) in [(2 << 32, stack), (3 << 32, heap)] {
            regions.push(Input {
                addr,
                capacity,
                writable: true,
                residue: 0,
                initial: vec![],
                expected: vec![],
            });
        }
        let n_inputs = b.word();
        for _ in 0..n_inputs {
            let addr = (4 << 32) + b.word();
            let reserved = b.word() as usize;
            let writable = b.word() == 1;
            let residue = b.word() as usize % 16;
            let initial = b.blob();
            assert!(initial.len() <= reserved);
            reserved_caps.push(reserved);
            regions.push(Input {
                addr,
                capacity: initial.len(),
                writable,
                residue,
                initial,
                expected: vec![],
            });
        }
        assert_eq!(regions[2].addr, 4 << 32);
        let mut sizes: Vec<_> = regions.iter().map(|r| r.capacity).collect();
        let mut writable: Vec<_> = regions.iter().map(|r| r.writable).collect();
        let mut events: Vec<Event> = Vec::new();
        let n_events = b.word() as usize;
        for ev_idx in 0..n_events {
            let key = b.word() as u32;
            let _pc = b.word();
            let args = std::array::from_fn(|_| b.word());
            let before = b.word();
            let after = b.word();
            let r0 = b.word();
            let failed = b.word() != 0;
            let _callee = b.word();
            let mut edits = Vec::new();
            for _ in 0..b.word() {
                let addr = b.word();
                let i = regions.partition_point(|r| r.addr <= addr) - 1;
                edits.push((i, (addr - regions[i].addr) as usize, b.blob()));
            }
            assert_eq!(b.word() as usize, regions.len() - 2);
            let mut resize = Vec::new();
            for i in 2..regions.len() {
                let shape = b.word();
                let n = (shape & (u64::MAX >> 1)) as usize;
                let w = shape >> 63 == 1;
                if sizes[i] != n || writable[i] != w {
                    // Only CPI syscalls (`sol_invoke_signed_{c,rust}`) can resize an account
                    // during the syscall itself. Any expansion observed at a non-CPI syscall
                    // occurred via a guest direct-mapping store (`AccountInfo::realloc`) in
                    // the preceding guest execution interval.
                    if !is_cpi_syscall(key) && n > sizes[i] && w && n <= reserved_caps[i] {
                        if ev_idx == 0 {
                            regions[i].initial.resize(n, 0);
                        } else {
                            events[ev_idx - 1].resize.push((i, n, w));
                        }
                    } else {
                        resize.push((i, n, w));
                    }
                    writable[i] = w;
                    sizes[i] = n;
                    regions[i].capacity = regions[i].capacity.max(n);
                }
            }
            for (i, off, v) in &edits {
                assert!(off + v.len() <= sizes[*i]);
            }
            events.push(Event {
                key,
                args,
                before,
                after,
                r0,
                failed,
                edits,
                resize,
            });
        }
        let status = b.word();
        let _steps = b.word();
        let r0 = b.word();
        let left = b.word();
        let mut expected = vec![false; regions.len()];
        for _ in 0..b.word() {
            let i = 2 + b.word() as usize;
            assert!(writable[i] && !expected[i]);
            expected[i] = true;
            let fin = b.blob();
            if fin.len() > sizes[i] && fin.len() <= reserved_caps[i] {
                if events.is_empty() {
                    regions[i].initial.resize(fin.len(), 0);
                } else {
                    events.last_mut().unwrap().resize.push((i, fin.len(), true));
                }
                sizes[i] = fin.len();
                regions[i].capacity = regions[i].capacity.max(fin.len());
            }
            regions[i].expected = fin;
        }
        assert!(regions
            .windows(2)
            .all(|w| w[0].addr + w[0].capacity as u64 <= w[1].addr));
        for i in 0..2 {
            let trimmed = b.blob();
            assert!(trimmed.len() <= regions[i].capacity);
            let mut full = vec![0u8; regions[i].capacity];
            full[..trimmed.len()].copy_from_slice(&trimmed);
            regions[i].expected = full;
            expected[i] = true;
        }
        let label = format!("slot{slot}/tx{tx}/run-{index}");
        for (i, r) in regions.iter().enumerate() {
            assert_eq!(expected[i], writable[i], "{label} region {i}");
            if writable[i] {
                assert_eq!(sizes[i], r.expected.len(), "{label} region {i}");
            }
        }
        Run {
            label,
            text_hash,
            regs,
            cu,
            regions,
            events,
            status,
            r0,
            left,
            slots,
            entry,
            version,
            depth,
        }
    }
}
