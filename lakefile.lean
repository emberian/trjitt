import Lake
open System (FilePath)
open Lake DSL

/-- `lake -R -Klto build libleansvm_jit` (Linux) optimizes across the generated C and the byte
    primitives of `ffi/trjitt_ffi.c`, which every pass calls per slot. The library compiles
    programs faster and emits the same bytes. Off by default: it rebuilds every object.
    Lake reads `-K` only when it reconfigures, hence `-R`. A later `lake -R build` turns it off. -/
def ltoArgs : Array String :=
  if (get_config? lto).isSome then #["-flto=thin"] else #[]

package «trjitt» where
  version := v!"0.1.0"
  -- `ffi/trjitt_inline.h` goes in front of every generated C file. The path is not part of the trace. The number is: raise it with the header.
  moreLeancArgs := #["-O3", "-DNDEBUG", "-DTRJITT_INLINE_H_VERSION=1"] ++ ltoArgs
  weakLeancArgs := #["-include", (__dir__ / "ffi" / "trjitt_inline.h").toString]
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

lean_exe «trjitt-decompile» where
  root := `Trjitt.Decompile.Trace

lean_exe «trjitt-compile» where
  root := `Trjitt.Compile.Emit

lean_exe «trjitt-check-env» where
  root := `Trjitt.EnvAudit
  supportInterpreter := true

lean_exe «trjitt-emit-direct-rdna2» where
  root := `Trjitt.Gpu.EmitDirectRdna2

lean_exe «trjitt-slot-spec» where
  root := `Trjitt.SlotSpecMain

/-- Writes and checks the C headers of the kernels (`scripts/kernel_c.py`). -/
lean_exe «trjitt-kernel-c» where
  root := `Trjitt.KernelCMain

lean_exe «trjitt-simd8-image» where
  root := `Trjitt.Simd8Image

lean_exe «trjitt-analyze» where
  root := `Trjitt.Analysis.Cli

/-- ARM64 check of v1/v2 stack accesses in the LNSym model. -/
lean_exe «trjitt-frame-escape» where
  srcDir := "tests"
  root := `FrameEscape

target trjitt_ffi.o pkg : FilePath := do
  let oFile := pkg.buildDir / "c" / "trjitt_ffi.o"
  let srcJob ← inputTextFile <| pkg.dir / "ffi" / "trjitt_ffi.c"
  let leafJob ← inputTextFile <| pkg.dir / "ffi" / "fast_mem.h"
  let srcJob := srcJob.zipWith (fun s _ => s) leafJob
  let hdrJob ← inputTextFile <| pkg.dir / "include" / "lean_svm_jit.h"
  let hostHdrJob ← inputTextFile <| pkg.dir / "include" / "trjitt_host.h"
  let wxHdrJob ← inputTextFile <| pkg.dir / "include" / "trjitt_wx_internal.h"
  let depJob := ((srcJob.zipWith (fun s _ => s) hdrJob).zipWith (fun s _ => s) hostHdrJob).zipWith (fun s _ => s) wxHdrJob
  let weakArgs := #[
    "-I", (pkg.dir / "include").toString,
    "-I", (← getLeanIncludeDir).toString,
    "-O3", "-DNDEBUG", "-fomit-frame-pointer", "-Wall", "-Wextra"
  ]
  if ltoArgs.isEmpty then
    buildO oFile depJob weakArgs #["-fPIC"] "cc" getLeanTrace
  else
    -- The bitcode must come from the compiler whose linker reads it. The toolchain's clang
    -- ships its own freestanding headers but not the system's.
    let clang := (← getLeanSysroot) / "bin" / "clang"
    let sysArgs := #["--sysroot=/", "-isystem", ((← getLeanIncludeDir) / "clang").toString,
      "-isystem", "/usr/include", "-isystem", "/usr/include/x86_64-linux-gnu"]
    buildO oFile depJob (weakArgs ++ sysArgs) (#["-fPIC"] ++ ltoArgs) clang getLeanTrace

extern_lib libtrjitt_ffi pkg := do
  let ffiO ← trjitt_ffi.o.fetch
  let name := nameToStaticLib "trjitt_ffi"
  buildStaticLib (pkg.staticLibDir / name) #[ffiO]

target lean_svm_jit_cabi.o pkg : FilePath := do
  let oFile := pkg.buildDir / "c" / "lean_svm_jit_cabi.o"
  let srcJob ← inputTextFile <| pkg.dir / "ffi" / "lean_svm_jit_cabi.c"
  let hdrJob ← inputTextFile <| pkg.dir / "include" / "lean_svm_jit.h"
  let hostHdrJob ← inputTextFile <| pkg.dir / "include" / "trjitt_host.h"
  let wxHdrJob ← inputTextFile <| pkg.dir / "include" / "trjitt_wx_internal.h"
  let depJob := ((srcJob.zipWith (fun s _ => s) hdrJob).zipWith (fun s _ => s) hostHdrJob).zipWith (fun s _ => s) wxHdrJob
  let cacheHdrJob ← inputTextFile <| pkg.dir / "include" / "trjitt_cache_internal.h"
  let depJob := depJob.zipWith (fun s _ => s) cacheHdrJob
  let stackHdrJob ← inputTextFile <| pkg.dir / "ffi" / "own_stack.h"
  let depJob := depJob.zipWith (fun s _ => s) stackHdrJob
  let depJob := depJob.zipWith (fun s _ => s) (← inputTextFile <| pkg.dir / "ffi" / "region_mem.h")
  let depJob := depJob.zipWith (fun s _ => s) (← inputTextFile <| pkg.dir / "ffi" / "kind_run.h")
  let depJob := depJob.zipWith (fun s _ => s) (← inputTextFile <| pkg.dir / "ffi" / "kind_live.h")
  let depJob := depJob.zipWith (fun s _ => s) (← inputTextFile <| pkg.dir / "ffi" / "kind_behind.h")
  let depJob := depJob.zipWith (fun s _ => s) (← inputTextFile <| pkg.dir / "include" / "trjitt_kind_behind.h")
  let depJob := depJob.zipWith (fun s _ => s) (← inputTextFile <| pkg.dir / "include" / "trjitt_kind.h")
  let depJob := depJob.zipWith (fun s _ => s) (← inputTextFile <| pkg.dir / "include" / "trjitt_token.h")
  let weakArgs := #[
    "-I", (pkg.dir / "include").toString,
    "-I", (← getLeanIncludeDir).toString,
    "-O3", "-DNDEBUG", "-fomit-frame-pointer", "-Wall", "-Wextra"
  ]
  buildO oFile depJob weakArgs #["-fPIC"] "cc" getLeanTrace

/-- Which blocks of a program run, and the order to lay them out in. -/
target block_profile.o pkg : FilePath := do
  let depJob := (← inputTextFile <| pkg.dir / "ffi" / "block_profile.c").zipWith (fun s _ => s) (← inputTextFile <| pkg.dir / "include" / "trjitt_host.h")
  buildO (pkg.buildDir / "c" / "block_profile.o") depJob #["-O3", "-DNDEBUG", "-fomit-frame-pointer", "-Wall", "-Wextra"] #["-fPIC"] "cc" getLeanTrace

target trjitt_simd_batch.o pkg : FilePath := do
  let oFile := pkg.buildDir / "c" / "trjitt_simd_batch.o"
  let srcJob ← inputTextFile <| pkg.dir / "ffi" / "trjitt_simd_batch.c"
  let intHdrJob ← inputTextFile <| pkg.dir / "ffi" / "trjitt_simd_batch.h"
  let pubHdrJob ← inputTextFile <| pkg.dir / "include" / "trjitt_simd_batch.h"
  let hostHdrJob ← inputTextFile <| pkg.dir / "include" / "trjitt_host.h"
  let depJob := ((srcJob.zipWith (fun s _ => s) intHdrJob).zipWith (fun s _ => s) pubHdrJob).zipWith (fun s _ => s) hostHdrJob
  let depJob := depJob.zipWith (fun s _ => s) (← inputTextFile <| pkg.dir / "ffi" / "trjitt_simd8.h")
  let weakArgs := #[
    "-I", (pkg.dir / "include").toString,
    "-O3", "-DNDEBUG", "-fomit-frame-pointer", "-Wall", "-Wextra"
  ]
  buildO oFile depJob weakArgs #["-fPIC"] "cc" getLeanTrace

target trjitt_simd8.o pkg : FilePath := do
  let oFile := pkg.buildDir / "c" / "trjitt_simd8.o"
  let srcJob ← inputTextFile <| pkg.dir / "ffi" / "trjitt_simd8.c"
  let intHdrJob ← inputTextFile <| pkg.dir / "ffi" / "trjitt_simd8.h"
  let batchHdrJob ← inputTextFile <| pkg.dir / "ffi" / "trjitt_simd_batch.h"
  let hostHdrJob ← inputTextFile <| pkg.dir / "include" / "trjitt_host.h"
  let wxHdrJob ← inputTextFile <| pkg.dir / "include" / "trjitt_wx_internal.h"
  let depJob := (((srcJob.zipWith (fun s _ => s) intHdrJob).zipWith (fun s _ => s) batchHdrJob).zipWith (fun s _ => s) hostHdrJob).zipWith (fun s _ => s) wxHdrJob
  let weakArgs := #[
    "-I", (pkg.dir / "include").toString,
    "-I", (← getLeanIncludeDir).toString,
    "-O3", "-DNDEBUG", "-fomit-frame-pointer", "-Wall", "-Wextra"
  ]
  buildO oFile depJob weakArgs #["-fPIC"] "cc" getLeanTrace

target trjitt_sim_engine.o pkg : FilePath := do
  let oFile := pkg.buildDir / "c" / "trjitt_sim_engine.o"
  let srcJob ← inputTextFile <| pkg.dir / "sim" / "trjitt_sim_engine.c"
  let cryHdrJob ← inputTextFile <| pkg.dir / "sim" / "trjitt_sim_crypto.h"
  let gpuHdrJob ← inputTextFile <| pkg.dir / "sim" / "trjitt_sim_gpu.h"
  let gpuApiJob ← inputTextFile <| pkg.dir / "gpu" / "aco_jit" / "trjitt_gpu_quote.h"
  let srcJob := (srcJob.zipWith (fun s _ => s) gpuHdrJob).zipWith (fun s _ => s) gpuApiJob
  let pubHdrJob ← inputTextFile <| pkg.dir / "include" / "trjitt_sim_engine.h"
  let simdHdrJob ← inputTextFile <| pkg.dir / "include" / "trjitt_simd_batch.h"
  let hostHdrJob ← inputTextFile <| pkg.dir / "include" / "trjitt_host.h"
  let depJob := (((srcJob.zipWith (fun s _ => s) cryHdrJob).zipWith (fun s _ => s) pubHdrJob).zipWith (fun s _ => s) simdHdrJob).zipWith (fun s _ => s) hostHdrJob
  let weakArgs := #[
    "-I", (pkg.dir / "include").toString,
    "-O3", "-DNDEBUG", "-fomit-frame-pointer", "-Wall", "-Wextra"
  ]
  buildO oFile depJob weakArgs #["-fPIC"] "cc" getLeanTrace

/-- Split execution of contended batches (`sim/pool_fission.h`), one object per source file. -/
def poolFissionO (pkg : Package) (stem : String) : FetchM (Job FilePath) := do
  let oFile := pkg.buildDir / "c" / (stem ++ ".o")
  let mut depJob ← inputTextFile <| pkg.dir / "sim" / (stem ++ ".c")
  for hdr in #[pkg.dir / "sim" / "pool_fission.h", pkg.dir / "sim" / "pool_fission_internal.h", pkg.dir / "sim" / "pool_fission_asm.h",
               pkg.dir / "sim" / "pool_fission_clmm.h", pkg.dir / "sim" / "pool_fission_clmm_batch.h",
               pkg.dir / "include" / "lean_svm_jit.h",
               pkg.dir / "include" / "trjitt_early.h",
               pkg.dir / "include" / "trjitt_sim_engine.h", pkg.dir / "include" / "trjitt_simd_batch.h",
               pkg.dir / "include" / "trjitt_host.h", pkg.dir / "ffi" / "trjitt_simd_batch.h"] do
    depJob := depJob.zipWith (fun s _ => s) (← inputTextFile hdr)
  let weakArgs := #[
    "-I", (pkg.dir / "include").toString, "-I", (pkg.dir / "sim").toString,
    "-std=gnu17", "-O3", "-DNDEBUG", "-fomit-frame-pointer", "-Wall", "-Wextra"
  ]
  buildO oFile depJob weakArgs #["-fPIC"] "cc" getLeanTrace

target pool_fission.o pkg : FilePath := poolFissionO pkg "pool_fission"
target pool_fission_slice.o pkg : FilePath := poolFissionO pkg "pool_fission_slice"
target pool_fission_jit.o pkg : FilePath := poolFissionO pkg "pool_fission_jit"
target pool_fission_exact.o pkg : FilePath := poolFissionO pkg "pool_fission_exact"
target pool_fission_pda.o pkg : FilePath := poolFissionO pkg "pool_fission_pda"
target pool_fission_cert.o pkg : FilePath := poolFissionO pkg "pool_fission_cert"
target pool_fission_memo.o pkg : FilePath := poolFissionO pkg "pool_fission_memo"
target pool_fission_proved.o pkg : FilePath := poolFissionO pkg "pool_fission_proved"
target pool_fission_take.o pkg : FilePath := poolFissionO pkg "pool_fission_take"
target pool_fission_slotspec_tree.o pkg : FilePath := poolFissionO pkg "pool_fission_slotspec_tree"
target pool_fission_clmm.o pkg : FilePath := poolFissionO pkg "pool_fission_clmm"
target pool_fission_clmm_batch.o pkg : FilePath := poolFissionO pkg "pool_fission_clmm_batch"

/-- Drop-in `include/lean_svm_jit.h` C ABI shared library (`libleansvm_jit.{dylib,so}`)
    exporting all 10 verified `lean_svm_jit_*` and `litesvm_*` entrypoints. -/
target libleansvm_jit pkg : Dynlib := do
  let some mod := pkg.findModule? `Trjitt.CAbiExports
    | error "missing module Trjitt.CAbiExports"
  let ffiO ← trjitt_ffi.o.fetch
  let cabiO ← lean_svm_jit_cabi.o.fetch
  let profileO ← block_profile.o.fetch
  let simdOs ←
    if ← (pkg.dir / "ffi" / "trjitt_simd_batch.c").pathExists then
      pure #[← trjitt_simd_batch.o.fetch, ← trjitt_simd8.o.fetch]
    else
      pure #[]
  let simEngineOs ←
    if ← (pkg.dir / "sim" / "trjitt_sim_engine.c").pathExists then
      pure #[← trjitt_sim_engine.o.fetch, ← pool_fission.o.fetch, ← pool_fission_slice.o.fetch,
             ← pool_fission_jit.o.fetch, ← pool_fission_pda.o.fetch, ← pool_fission_cert.o.fetch,
             ← pool_fission_clmm.o.fetch, ← pool_fission_clmm_batch.o.fetch, ← pool_fission_memo.o.fetch,
             ← pool_fission_proved.o.fetch, ← pool_fission_take.o.fetch, ← pool_fission_exact.o.fetch,
             ← pool_fission_slotspec_tree.o.fetch]
    else
      pure #[]
  let allowlistFile :=
    if System.Platform.isOSX then
      pkg.dir / "ffi" / "libleansvm_jit.exports"
    else
      pkg.dir / "ffi" / "libleansvm_jit.version"
  let allowlistJob ← inputTextFile allowlistFile
  let transJob ← mod.transImports.fetch
  let leanLibDir ← getLeanLibDir
  let libName := nameToSharedLib "leansvm_jit"
  let rpathArgs :=
    if System.Platform.isOSX then
      #["-Wl,-rpath,@loader_path",
        "-Wl,-rpath,@loader_path/runtime",
        "-Wl,-rpath," ++ leanLibDir.toString,
        "-Wl,-install_name,@rpath/" ++ libName]
    else
      #["-Wl,-rpath,$ORIGIN:$ORIGIN/runtime:" ++ leanLibDir.toString]
  -- Lake links `-lLake_shared` inside `--as-needed`. On Linux that library defines none of the
  -- symbols this one imports (they live in `libleanshared.so`, which it only depends on), so the
  -- linker drops it and the result has no DT_NEEDED on the Lean runtime: `dlopen` then fails with
  -- undefined `l_Lean_*` symbols. Name `libleanshared` directly, outside `--as-needed`, and enforce
  -- our strict C-ABI symbol export allowlist (`ffi/libleansvm_jit.{version,exports}`) so internal
  -- compiler symbols never leak into host processes (such as `tikv-jemallocator` validators).
  let runtimeArgs :=
    if System.Platform.isOSX then
      #["-Wl,-exported_symbols_list," ++ allowlistFile.toString]
    else if System.Platform.isWindows then
      #[]
    else
      #["-Wl,--version-script=" ++ allowlistFile.toString,
        "-Wl,--no-as-needed", "-lleanshared"]
  allowlistJob.bindM fun _ =>
    transJob.bindM fun trans => do
      let localMods := trans.filter (fun m => m.pkg.keyName == pkg.keyName) |>.push mod
      let oJobs ← localMods.mapM (fun m => m.oExport.fetch)
      buildLeanSharedLib "leansvm_jit" (pkg.sharedLibDir / libName)
        ((oJobs.push ffiO |>.push cabiO |>.push profileO) ++ simdOs ++ simEngineOs) #[] rpathArgs runtimeArgs (linkDeps := true)
