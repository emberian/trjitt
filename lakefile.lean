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
