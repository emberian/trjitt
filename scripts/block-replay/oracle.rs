// The AOT image and executable's read-only section must outlive all invocations.
use super::{apply_event, Context, Executable, Region};
use std::{
    ffi::{c_char, c_void, CStr, CString},
    path::Path,
};

extern "C" {
    fn dlopen(path: *const c_char, flags: i32) -> *mut c_void;
    fn dlsym(handle: *mut c_void, name: *const c_char) -> *mut c_void;
    fn dlerror() -> *const c_char;
    fn dlclose(handle: *mut c_void) -> i32;
}

type Event = unsafe extern "C" fn(*mut c_void, u32, *mut u64, *mut i64) -> i32;
type Entry = unsafe extern "C" fn(
    *mut c_void,
    *mut Region,
    usize,
    *mut u64,
    *mut i64,
    Event,
    *const u8,
    u64,
    u64,
) -> i64;
pub struct Program {
    image: *mut c_void,
    entry: Entry,
    ro: *const u8,
    start: u64,
    len: u64,
}

impl Program {
    pub fn load(key: &str, exe: &Executable<Context>) -> Self {
        let path = std::env::var_os("BLOCK_LLVM").expect("Set BLOCK_LLVM to the AOT image");
        let path = CString::new(Path::new(&path).as_os_str().as_encoded_bytes()).unwrap();
        let name = CString::new(format!("run_{key}")).unwrap();
        let data = exe.get_ro_section();
        unsafe {
            let image = dlopen(path.as_ptr(), 2); // RTLD_NOW
            assert!(!image.is_null(), "{:?}", CStr::from_ptr(dlerror()));
            let symbol = dlsym(image, name.as_ptr());
            assert!(!symbol.is_null(), "{:?}", CStr::from_ptr(dlerror()));
            Self {
                image,
                entry: std::mem::transmute::<*mut c_void, Entry>(symbol),
                ro: data.as_ptr(),
                start: exe.get_ro_region().vm_addr_range().start,
                len: data.len() as u64,
            }
        }
    }

    pub unsafe fn invoke(
        &self,
        state: *mut c_void,
        regions: *mut Region,
        n: usize,
        regs: *mut u64,
        cu: *mut i64,
    ) -> i64 {
        (self.entry)(
            state,
            regions,
            n,
            regs,
            cu,
            apply_event,
            self.ro,
            self.start,
            self.len,
        )
    }
}
impl Drop for Program {
    fn drop(&mut self) {
        unsafe {
            dlclose(self.image);
        }
    }
}
