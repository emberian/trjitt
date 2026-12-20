use super::{c_void, Region};

extern "C" {
    fn fd_load(elf: *const u8, len: usize, metadata: *mut u64) -> *mut c_void;
    fn fd_unload(program: *mut c_void);
    fn fd_prepare(regions: *const Region, n: usize) -> *mut c_void;
    fn free(p: *mut c_void);
    pub fn fd_execute(
        program: *const c_void,
        state: *mut c_void,
        regions: *mut Region,
        n: usize,
        regs: *mut u64,
        cu: *mut i64,
        inputs: *mut c_void,
    ) -> i64;
}

#[allow(dead_code)]
pub struct Program(pub *mut c_void, pub [u64; 3]);
impl Program {
    pub fn load(elf: &[u8]) -> Self {
        let mut info = [0; 3];
        let p = unsafe { fd_load(elf.as_ptr(), elf.len(), info.as_mut_ptr()) };
        Self(p, info)
    }
}
impl Drop for Program {
    fn drop(&mut self) {
        unsafe { fd_unload(self.0) }
    }
}

pub struct Inputs(pub *mut c_void);
impl Inputs {
    pub fn new(regions: &[Region]) -> Self {
        Self(unsafe { fd_prepare(regions.as_ptr(), regions.len()) })
    }
}
impl Drop for Inputs {
    fn drop(&mut self) {
        unsafe { free(self.0) }
    }
}
