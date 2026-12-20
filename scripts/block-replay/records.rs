use std::{fs, path::Path};

struct Reader<'a>(&'a [u8]);
impl Reader<'_> {
    fn take(&mut self, n: usize) -> &[u8] {
        let (v, tail) = self.0.split_at(n);
        self.0 = tail;
        v
    }
    fn word(&mut self) -> u64 {
        u64::from_le_bytes(self.take(8).try_into().unwrap())
    }
    fn blob(&mut self) -> &[u8] {
        let n = self.word();
        self.take(n as usize)
    }
}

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

pub struct Run {
    pub path: String,
    pub program: usize,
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
}

pub fn read(dir: &Path, path: &str, program: usize, elf: &[u8]) -> Run {
    let data = fs::read(dir.join(path)).unwrap();
    let mut b = Reader(&data);
    assert_eq!(b.take(8), b"SVMRUN04");
    let index = b.word();
    b.take(24);
    let tx = b.word();
    assert_eq!(path, format!("tx{tx}/run-{index}.bin"));
    let version = b.word();
    let entry = b.word() as usize;
    b.take(16);
    let slots = b.word() as usize;
    assert_eq!(b.word(), 1, "requires contiguous stack frames");
    assert!(b.blob() == elf);
    assert_eq!(b.word(), 16);
    let regs = std::array::from_fn(|_| b.word());
    assert_eq!(b.take(40), [0; 40]);
    let cu = b.word();
    let heap = b.word() as usize;
    let stack = b.word() as usize;
    let mut regions = Vec::new();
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
    for _ in 0..b.word() {
        let addr = (4 << 32) + b.word();
        let reserved = b.word() as usize;
        let writable = b.word() == 1;
        let residue = b.word() as usize % 16;
        let initial = b.blob().to_vec();
        assert!(initial.len() <= reserved);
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
    let mut events = Vec::new();
    for _ in 0..b.word() {
        let key = b.word() as u32;
        b.word();
        let args = std::array::from_fn(|_| b.word());
        let before = b.word();
        let after = b.word();
        let r0 = b.word();
        let failed = b.word() != 0;
        b.word();
        let mut edits = vec![];
        for _ in 0..b.word() {
            let addr = b.word();
            let i = regions.partition_point(|r| r.addr <= addr) - 1;
            edits.push((i, (addr - regions[i].addr) as usize, b.blob().to_vec()));
        }
        assert_eq!(b.word() as usize, regions.len() - 2);
        let mut resize = vec![];
        for i in 2..regions.len() {
            let shape = b.word();
            let n = (shape & (u64::MAX >> 1)) as usize;
            let w = shape >> 63 == 1;
            if sizes[i] != n || writable[i] != w {
                resize.push((i, n, w));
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
    assert!(regions
        .windows(2)
        .all(|w| w[0].addr + w[0].capacity as u64 <= w[1].addr));
    let status = b.word();
    b.word();
    let r0 = b.word();
    let left = b.word();
    let mut expected = vec![false; regions.len()];
    for _ in 0..b.word() {
        let i = 2 + b.word() as usize;
        assert!(writable[i] && !expected[i]);
        expected[i] = true;
        regions[i].expected = b.blob().to_vec();
    }
    for i in 0..2 {
        regions[i].expected = b.blob().to_vec();
        expected[i] = true;
    }
    for (i, r) in regions.iter().enumerate() {
        assert_eq!(expected[i], writable[i]);
        if writable[i] {
            assert_eq!(sizes[i], r.expected.len(), "{path} region {i}");
        }
    }
    assert!(b.0.is_empty());
    Run {
        path: path.to_string(),
        program,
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
    }
}
