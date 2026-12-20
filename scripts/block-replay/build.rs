use std::{env, process::Command};
fn main() {
    let dir = env::var("OUT_DIR").unwrap();
    assert!(Command::new("cc")
        .args([
            "-I../trjitt/include",
            "-O3",
            "-Wall",
            "-Werror",
            "-c",
            "host.c",
            "-o",
            &format!("{dir}/host.o")
        ])
        .status()
        .unwrap()
        .success());
    println!("cargo:rerun-if-changed=host.c");
    println!("cargo:rerun-if-changed=../trjitt/include");
    println!("cargo:rustc-link-arg={dir}/host.o");
    println!("cargo:rustc-link-search=../trjitt/.lake/build/lib");
    println!("cargo:rustc-link-lib=leansvm_jit");
}
