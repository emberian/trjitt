import Lake
open System (FilePath)
open Lake DSL

package «trjitt» where
  version := v!"0.1.0"
  moreLeancArgs := #["-O3", "-DNDEBUG"]
  leanOptions := #[
    ⟨`linter.unusedSimpArgs, false⟩,
    ⟨`linter.unusedVariables, false⟩
  ]

lean_lib «Tactics» where
lean_lib «Specs» where
lean_lib «Arm» where
lean_lib «ZellicX86» where
lean_lib «Trjitt» where

@[default_target]
lean_exe «trjitt» where
  root := `Trjitt.Cli

target trjitt_ffi.o pkg : FilePath := do
  let oFile := pkg.buildDir / "c" / "trjitt_ffi.o"
  let srcJob ← inputTextFile <| pkg.dir / "ffi" / "trjitt_ffi.c"
  let weakArgs := #["-I", (← getLeanIncludeDir).toString, "-O3", "-DNDEBUG", "-fomit-frame-pointer", "-Wall", "-Wextra"]
  buildO oFile srcJob weakArgs #["-fPIC"] "cc" getLeanTrace

extern_lib libtrjitt_ffi pkg := do
  let ffiO ← trjitt_ffi.o.fetch
  let name := nameToStaticLib "trjitt_ffi"
  buildStaticLib (pkg.staticLibDir / name) #[ffiO]

target lean_svm_jit_cabi.o pkg : FilePath := do
  let oFile := pkg.buildDir / "c" / "lean_svm_jit_cabi.o"
  let srcJob ← inputTextFile <| pkg.dir / "ffi" / "lean_svm_jit_cabi.c"
  let hdrJob ← inputTextFile <| pkg.dir / "include" / "lean_svm_jit.h"
  let hostHdrJob ← inputTextFile <| pkg.dir / "include" / "trjitt_host.h"
  let depJob := (srcJob.zipWith (fun s _ => s) hdrJob).zipWith (fun s _ => s) hostHdrJob
  let weakArgs := #[
    "-I", (pkg.dir / "include").toString,
    "-I", (← getLeanIncludeDir).toString,
    "-O3", "-DNDEBUG", "-fomit-frame-pointer", "-Wall", "-Wextra"
  ]
  buildO oFile depJob weakArgs #["-fPIC"] "cc" getLeanTrace

/-- Drop-in `include/lean_svm_jit.h` C ABI shared library (`libleansvm_jit.{dylib,so}`)
    exporting all 10 verified `lean_svm_jit_*` and `litesvm_*` entrypoints. -/
target libleansvm_jit pkg : Dynlib := do
  let some mod := pkg.findModule? `Trjitt.CAbiExports
    | error "missing module Trjitt.CAbiExports"
  let ffiO ← trjitt_ffi.o.fetch
  let cabiO ← lean_svm_jit_cabi.o.fetch
  let transJob ← mod.transImports.fetch
  let leanLibDir ← getLeanLibDir
  let libName := nameToSharedLib "leansvm_jit"
  let rpathArgs :=
    if System.Platform.isOSX then
      #["-Wl,-rpath," ++ leanLibDir.toString,
        "-Wl,-install_name,@rpath/" ++ libName]
    else
      #["-Wl,-rpath," ++ leanLibDir.toString]
  transJob.bindM fun trans => do
    let localMods := trans.filter (fun m => m.pkg.keyName == pkg.keyName) |>.push mod
    let oJobs ← localMods.mapM (fun m => m.oExport.fetch)
    buildLeanSharedLib "leansvm_jit" (pkg.sharedLibDir / libName)
      (oJobs.push ffiO |>.push cabiO) #[] rpathArgs #[] (linkDeps := true)
