use std::{env, path::Path, process::Command};

fn main() {
    let dir = env::var("OUT_DIR").unwrap();
    println!("cargo:rerun-if-env-changed=CC");
    let cc = env::var_os("CC").unwrap_or_else(|| "cc".into());
    let build = |path: &Path, flags: &[&str]| {
        let obj = format!("{dir}/{}.o", path.file_stem().unwrap().to_str().unwrap());
        assert!(Command::new(&cc)
            .args(["-std=gnu17", "-I../trjitt/include", "-O3", "-c"])
            .args(flags)
            .arg(path)
            .args(["-o", &obj])
            .status()
            .unwrap()
            .success());
        println!("cargo:rerun-if-changed={}", path.display());
        println!("cargo:rustc-link-arg={obj}");
    };
    build(Path::new("host.c"), &["-Wall", "-Werror"]);
    println!("cargo:rerun-if-changed=../trjitt/include");
    println!("cargo:rustc-link-search=../trjitt/.lake/build/lib");
    println!("cargo:rustc-link-lib=leansvm_jit");
    println!("cargo:rustc-check-cfg=cfg(firedancer)");
    println!("cargo:rerun-if-env-changed=FIREDANCER_DIR");
    if let Some(root) = env::var_os("FIREDANCER_DIR") {
        let src = Path::new(&root).join("src").canonicalize().unwrap();
        let flags = [
            "-I",
            src.to_str().unwrap(),
            "-march=znver5",
            "-mtune=znver5",
            "-falign-loops=64",
            "-ffunction-sections",
            "-fdata-sections",
            "-fno-strict-aliasing",
            "-fwrapv",
            "-DFD_HAS_OPTIMIZATION=1",
            "-DFD_HAS_DOUBLE=1",
            "-DFD_HAS_INT128=1",
            "-DFD_HAS_ALLOCA=1",
            "-DFD_HAS_X86=1",
            "-DFD_HAS_SSE=1",
            "-DFD_HAS_AVX=1",
            "-DFD_HAS_AVX512=1",
            "-DFD_HAS_AESNI=1",
            "-DFD_HAS_SHANI=1",
            "-DFD_HAS_GFNI=1",
            "-DFD_HAS_HOSTED=1",
        ];
        println!("cargo:rustc-cfg=firedancer");
        println!("cargo:rerun-if-changed={}", src.display());
        build(Path::new("firedancer.c"), &flags);
        for file in [
            "flamenco/vm/fd_vm.c",
            "flamenco/vm/fd_vm_interp.c",
            "ballet/sbpf/fd_sbpf_loader.c",
            "ballet/murmur3/fd_murmur3.c",
        ] {
            build(&src.join(file), &flags);
        }
    }
}
