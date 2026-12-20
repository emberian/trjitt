use std::{env, path::{Path, PathBuf}, process::Command};

fn main() {
    let out_dir = env::var("OUT_DIR").unwrap();
    println!("cargo:rerun-if-env-changed=CC");
    println!("cargo:rerun-if-env-changed=TRJITT_ROOT");
    println!("cargo:rerun-if-env-changed=TRJITT_LIB_DIR");
    println!("cargo:rerun-if-env-changed=FIREDANCER_DIR");

    let trjitt_root = env::var_os("TRJITT_ROOT")
        .map(PathBuf::from)
        .unwrap_or_else(|| PathBuf::from("../../.."));
    let include_dir = trjitt_root.join("include");
    let lib_dir = env::var_os("TRJITT_LIB_DIR")
        .map(PathBuf::from)
        .unwrap_or_else(|| trjitt_root.join(".lake/build/lib"));

    let cc = env::var_os("CC").unwrap_or_else(|| "cc".into());
    let inc_flag = format!("-I{}", include_dir.display());
    let build = |path: &Path, flags: &[&str]| {
        let obj = format!(
            "{out_dir}/{}.o",
            path.file_stem().unwrap().to_str().unwrap()
        );
        assert!(Command::new(&cc)
            .args(["-std=gnu17", &inc_flag, "-O3", "-c"])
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
    println!("cargo:rerun-if-changed={}", include_dir.display());
    println!("cargo:rustc-link-search={}", lib_dir.display());
    println!("cargo:rustc-link-lib=leansvm_jit");
    println!("cargo:rustc-check-cfg=cfg(firedancer)");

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
