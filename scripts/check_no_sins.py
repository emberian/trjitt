#!/usr/bin/env python3
"""
Mechanical AST, Representation, Axiom, and Public-Hygiene Gate for `trjitt`.

Fails non-zero if any Lean / C file reintroduces:
1. Forbidden proof shortcuts: `sorry`, custom `axiom`, `bv_decide`, `native_decide`, `Lean.ofReduceBool`.
2. Boxed representation / string-assembler sins in `Trjitt/Ir/` or `Trjitt/Backend/`:
   - `Array (Option `
   - `ByteArray.mk (Array.replicate` (banned across all `Trjitt/**/*.lean` — use `zeroByteArray`)
   - `HashMap String`
   - Hidden runtime translation validators (`ValidBool`, `isReachClosed`, `checkEnvelopeSound`)
3. Internal infra / hostname / path leaks, and merge conflict markers, across tracked repository files.
4. A Lean module under `Trjitt/` that neither the library, an executable nor a test imports. No build compiles it, so it can
   be wrong without anybody noticing.
5. Thread-local memory of the model `initial-exec` or `local-exec` in the C of the library: a host that opens it with `dlopen` (every adapter) then
   gets "cannot allocate memory in static TLS block".
"""
import argparse
import pathlib
import re
import subprocess
import sys

REPO = pathlib.Path(__file__).resolve().parent.parent

FORBIDDEN_PROOF_PATTERNS = [
    (re.compile(r"\bsorry\b"), "forbidden `sorry`"),
    (re.compile(r"^\s*axiom\s+", re.M), "forbidden custom `axiom`"),
    (re.compile(r"\bbv_decide\b"), "forbidden `bv_decide`"),
    (re.compile(r"\bnative_decide\b"), "forbidden `native_decide`"),
    (re.compile(r"\bofReduceBool\b"), "forbidden `Lean.ofReduceBool`"),
]

GLOBAL_SINS = [
    (re.compile(r"ByteArray\.mk\s*\(\s*Array\.replicate\b"), "boxed `ByteArray.mk (Array.replicate ...)` — use `zeroByteArray`"),
]

REARCH_SINS = [
    (re.compile(r"Array\s*\(\s*Option\b"), "boxed `Array (Option ...)` in `Ir/` or `Backend/`"),
    (re.compile(r"HashMap\s+String\b"), "string-keyed `HashMap String` assembler in `Ir/` or `Backend/`"),
    (re.compile(r"\b(?:webMapValidBool|ValidBool|isReachClosed|checkEnvelopeSound)\b"), "hidden runtime translation validator"),
]

# The attribute, a flag of the compiler, or a pragma; the C that the library is linked from.
STATIC_TLS = re.compile(r"tls_model\s*\(\s*\"(?:initial|local)-exec\"|-ftls-model=(?:initial|local)-exec")
LIBRARY_C = ("ffi/", "sim/", "include/", "lakefile.lean")

CONFLICT_MARKER = re.compile(r"^(?:<<<<<<<|>>>>>>>) ", re.M)

LEAK_PATTERNS = [
    re.compile(r"\b(?:tokeman|xbus|persvati|hbox|dregg-forge|antigravity|claude-501)\b", re.I),
    re.compile(r"/Users/ember\b"),
]

SPDX_PATTERN = re.compile(r"SPDX-License-Identifier:\s*([A-Za-z0-9_.+\-]+(?:\s+OR\s+[A-Za-z0-9_.+\-]+)*)")
ALLOWED_SPDX = {"Apache-2.0", "MIT OR Apache-2.0", "Apache-2.0 OR MIT"}
VENDORED_PREFIXES = ("ZellicX86/", "Arm/", "Specs/", "Tactics/")


def strip_lean_comments_and_strings(src: str) -> str:
    """Strip Lean line/block comments and string literals so docstrings saying 'Zero sorry' don't false-positive."""
    out = []
    i = 0
    n = len(src)
    depth = 0
    while i < n:
        if depth == 0 and src.startswith("--", i):
            nl = src.find("\n", i)
            if nl == -1:
                break
            out.append("\n")
            i = nl + 1
        elif src.startswith("/-", i):
            depth += 1
            i += 2
        elif depth > 0 and src.startswith("-/", i):
            depth -= 1
            i += 2
        elif depth > 0:
            if src[i] == "\n":
                out.append("\n")
            i += 1
        elif src[i] == '"':
            i += 1
            while i < n and src[i] != '"':
                if src[i] == "\\":
                    i += 2
                else:
                    if src[i] == "\n":
                        out.append("\n")
                    i += 1
            i += 1
        else:
            out.append(src[i])
            i += 1
    return "".join(out)


IMPORT = re.compile(r"^(?:public\s+)?import\s+(?:all\s+)?(Trjitt[\w.]*)", re.M)


def modules_nobody_builds() -> list[pathlib.Path]:
    """Lean files under `Trjitt/` outside the import closure of `Trjitt.lean`, the executables and the tests."""
    files = {".".join(p.relative_to(REPO).with_suffix("").parts): p for p in (REPO / "Trjitt").rglob("*.lean")}
    todo = []
    for umb in ("Trjitt.lean", "TrjittExtras.lean", "TrjittWitnesses.lean"):
        if (REPO / umb).exists():
            todo += IMPORT.findall((REPO / umb).read_text())
    todo += re.findall(r"root := `(Trjitt[\w.]*)", (REPO / "lakefile.lean").read_text())
    for test in (REPO / "tests").rglob("*.lean"):
        todo += IMPORT.findall(test.read_text(errors="replace"))
    built = set()
    while todo:
        module = todo.pop()
        if module in files and module not in built:
            built.add(module)
            todo += IMPORT.findall(files[module].read_text(errors="replace"))
    return sorted(p for m, p in files.items() if m not in built)


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--env", action="store_true",
                        help="also build and audit every Trjitt module, including standalone tests")
    args = parser.parse_args()
    errors = []

    sources = sorted((REPO / "Trjitt").rglob("*.lean"))
    for p in sources:
        rel = p.relative_to(REPO)
        raw = p.read_text(errors="replace")
        code = strip_lean_comments_and_strings(raw)
        loc = len(raw.splitlines())

        for rx, msg in FORBIDDEN_PROOF_PATTERNS:
            for m in rx.finditer(code):
                line_no = code.count("\n", 0, m.start()) + 1
                errors.append(f"{rel}:{line_no}: {msg}")

        for rx, msg in GLOBAL_SINS:
            for m in rx.finditer(code):
                line_no = code.count("\n", 0, m.start()) + 1
                errors.append(f"{rel}:{line_no}: {msg}")

        if rel.parts[:2] in (("Trjitt", "Ir"), ("Trjitt", "Backend")):
            for rx, msg in REARCH_SINS:
                for m in rx.finditer(code):
                    line_no = code.count("\n", 0, m.start()) + 1
                    errors.append(f"{rel}:{line_no}: {msg}")

    for p in modules_nobody_builds():
        errors.append(f"{p.relative_to(REPO)}: neither the library, an executable nor a test imports this module")

    tracked = subprocess.check_output(["git", "-C", str(REPO), "ls-files"], text=True).splitlines()
    for rel_s in tracked:
        p = REPO / rel_s
        if not p.is_file() or p.suffix in (".so", ".dylib", ".bin", ".png", ".jpg"):
            if p.suffix == ".so":
                errors.append(f"{rel_s}: binary `.so` must not be tracked in git")
            continue
        if rel_s.startswith("scripts/check_no_sins.py"):
            continue
        raw = p.read_text(errors="replace")
        for m in CONFLICT_MARKER.finditer(raw):
            errors.append(f"{rel_s}:{raw.count(chr(10), 0, m.start()) + 1}: merge conflict marker")
        if rel_s.startswith(LIBRARY_C):
            for m in STATIC_TLS.finditer(raw):
                errors.append(f"{rel_s}:{raw.count(chr(10), 0, m.start()) + 1}: static thread-local memory `{m.group(0)}`: `dlopen` of the library fails")
        for rx in LEAK_PATTERNS:
            for m in rx.finditer(raw):
                line_no = raw.count("\n", 0, m.start()) + 1
                errors.append(f"{rel_s}:{line_no}: public-hygiene leak `{m.group(0)}`")
        if not rel_s.startswith(VENDORED_PREFIXES):
            for m in SPDX_PATTERN.finditer(raw):
                spdx_id = m.group(1).strip()
                if spdx_id not in ALLOWED_SPDX:
                    line_no = raw.count("\n", 0, m.start()) + 1
                    errors.append(
                        f"{rel_s}:{line_no}: forbidden SPDX-License-Identifier `{spdx_id}` (trjitt is Apache-2.0)"
                    )

    if errors:
        print(f"check_no_sins FAILED ({len(errors)} violations):", file=sys.stderr)
        for e in errors[:60]:
            print(f"  - {e}", file=sys.stderr)
        return 1

    if args.env:
        # The umbrella module does not import every executable or test. Require a
        # current build of every source before trusting the compiled audit.
        modules = [".".join(p.relative_to(REPO).with_suffix("").parts) for p in sources]
        libs = [u[:-5] for u in ("Trjitt.lean", "TrjittExtras.lean", "TrjittWitnesses.lean") if (REPO / u).exists()]
        build = subprocess.run(["lake", "build", *libs, *modules, "trjitt-check-env"], cwd=REPO)
        if build.returncode:
            return build.returncode
        audit = subprocess.run(["lake", "exe", "trjitt-check-env"], cwd=REPO)
        if audit.returncode:
            return audit.returncode

    print("check_no_sins OK: 0 sins, 0 proof shortcuts, 0 public-hygiene leaks.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
