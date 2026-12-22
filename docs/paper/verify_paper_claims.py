#!/usr/bin/env python3
"""Check a paper against the repositories it describes.

    python3 docs/paper/verify_paper_claims.py [--repo NAME=PATH ...] [--deny FILE] [--no-pdf]

`claims.toml`, beside this script, pins one commit per repository and lists what the paper relies on. Everything is
read from the pinned commits with git, so uncommitted or later work cannot change the outcome. The script checks that

* decl      every declaration the paper names (`#decl("...")`) is declared in the stated file, and that its source
            contains the hypotheses and conclusions the paper mentions;
* source    every quoted figure or fact occurs in the stated file, in the stated words;
* count     every count is what counting gives;
* derived   every ratio or percentage follows from its inputs;
* numbers   every number in the paper, except single digits, belongs to one of the claims above or to the short list of
            exceptions with a reason, and no claim is left that the paper does not make;
* paths     every file the paper names exists;
* pdf       the PDF is what the source compiles to, and neither it nor any file here contains a home directory or
            a word of the --deny list.

A figure found in a report shows that the paper quotes it correctly. It does not repeat the measurement. Claims whose
source is under `evidence/` are records of runs that this script does not repeat either. That a declaration exists does
not show that it is proved: building the library and its axiom gates do that.
"""
import argparse, fnmatch, functools, pathlib, re, shutil, subprocess, sys, tempfile, tomllib

HERE = pathlib.Path(__file__).resolve().parent
KIND = r"(?:theorem|lemma|def|abbrev|structure|inductive|class|instance)"
NUMBER = re.compile(r"(?<![\w.])\d[\d,]*(?:\.\d+)?")
failures, passed = [], {}


def check(kind, ok, message):
    if ok:
        passed[kind] = passed.get(kind, 0) + 1
    else:
        failures.append(f"{kind}: {message}")


def flat(s):
    return re.sub(r"\s+", " ", s.replace("~", " ")).strip()


def numbers(s):
    """Numbers with at least two digits, without thousands separators."""
    found = (m.group().rstrip(",").replace(",", "") for m in NUMBER.finditer(s))
    return {n for n in found if len(n.replace(".", "")) > 1}


class Repo:
    def __init__(self, name, path, rev):
        self.name, self.path, self.rev = name, path, rev
        if self.git("cat-file", "-e", rev + "^{commit}").returncode:
            sys.exit(f"{name}: commit {rev} not found in {path} (use --repo {name}=PATH)")
        self.files = self.git("ls-tree", "-r", "--name-only", rev).stdout.decode().splitlines()

    def git(self, *args):
        return subprocess.run(["git", "-C", str(self.path), *args], capture_output=True)

    @functools.lru_cache(None)
    def read(self, name):
        r = self.git("show", f"{self.rev}:{name}")
        return None if r.returncode else r.stdout.decode(errors="replace")

    def read_many(self, names):
        """Contents of many files with one git process."""
        spec = "".join(f"{self.rev}:{n}\n" for n in names).encode()
        out = subprocess.run(["git", "-C", str(self.path), "cat-file", "--batch"], input=spec, capture_output=True).stdout
        pos = 0
        for n in names:
            end = out.index(b"\n", pos)
            size = int(out[pos:end].split()[2])
            yield n, out[end + 1:end + 1 + size].decode(errors="replace")
            pos = end + 2 + size


def declaration(text, name):
    """The source of a declaration, up to the next blank line."""
    m = re.search(rf"^[^\n]*\b{KIND}\s+(?:[\w.]+\.)?{re.escape(name)}(?![\w'])", text, re.M)
    if not m:
        return None
    end = text.find("\n\n", m.start())
    return flat(text[m.start():end if end > 0 else len(text)])


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--repo", action="append", default=[], metavar="NAME=PATH")
    ap.add_argument("--deny", type=pathlib.Path, help="file with words that must not appear, one per line")
    ap.add_argument("--no-pdf", action="store_true", help="skip the checks that need typst and pdftotext")
    a = ap.parse_args()

    claims = tomllib.loads((HERE / "claims.toml").read_text())
    typ = HERE / claims["paper"]
    root = HERE.parent.parent
    paths = dict(r.split("=", 1) for r in a.repo)
    repos = {n: Repo(n, pathlib.Path(paths.get(n, root / r["path"])), r["rev"]) for n, r in claims["repo"].items()}
    home = next(iter(repos))

    # Everything before the line "// BODY" is layout.
    body = re.sub(r"^\s*//.*$", "", typ.read_text().split("// BODY\n", 1)[1], flags=re.M)
    prose = flat(body)

    def in_paper(texts, what):
        for t in texts:
            check("used", flat(t) in prose, f"{what}: the paper does not say {t!r}")

    def text_of(c):
        if c.get("repo") == "here":
            p = HERE / c["file"]
            return p.read_text() if p.exists() else None
        return repos[c.get("repo", home)].read(c["file"])

    covered = set()

    # Declarations.
    declared = {}
    for c in claims.get("decl", []):
        declared[c["name"]] = c
        text = text_of(c)
        d = declaration(text, c["name"]) if text else None
        check("decl", d is not None, f"{c['name']} is not declared in {c['file']}")
        for part in c.get("contains", []):
            check("decl", d is not None and flat(part) in d, f"{c['name']} does not contain {part!r}")
    used = set(re.findall(r'#decl\("([^"]+)"\)', body))
    for n in sorted(used - declared.keys()):
        check("decl", False, f"{n} is named in the paper but not listed")
    for n in sorted(declared.keys() - used):
        check("used", False, f"declaration {n} is listed but not named in the paper")

    # Quoted figures.
    for c in claims.get("source", []):
        text = text_of(c)
        check("source", text is not None, f"no file {c['file']}")
        have = flat(re.sub(r"[`*]", "", text or ""))
        for m in c["match"]:
            check("source", flat(re.sub(r"[`*]", "", m)) in have, f"{c['file']} does not say {m!r}")
            covered |= numbers(m) if c.get("all_numbers") else set()
        in_paper(c["text"], c["file"])
        for t in c["text"]:
            # A number of the paper must be in the quoted words, unless it is declared as rounded.
            loose = numbers(t) - set().union(*(numbers(m) for m in c["match"])) - set(c.get("rounded", []))
            check("source", not loose, f"{t!r}: {sorted(loose)} not in the words quoted from {c['file']}")
            covered |= numbers(t)

    # Counts.
    for c in claims.get("count", []):
        r = repos[c.get("repo", home)]
        names = [f for f in r.files if any(fnmatch.fnmatch(f, g) for g in c["files"])
                 and not any(fnmatch.fnmatch(f, g) for g in c.get("except", []))]
        if c["what"] == "files":
            n = len(names)
        elif c["what"] == "lines":
            n = sum(t.count("\n") for _, t in r.read_many(names))
        else:
            rx = re.compile(c["what"], re.M)
            n = sum(len(rx.findall(t)) for _, t in r.read_many(names))
        ok = n == c["expect"] if "round" not in c else round(n, -c["round"]) == c["expect"]
        check("count", ok, f"{c['text']}: counted {n}, expected {c['expect']}")
        in_paper(c["text"], "count")
        for t in c["text"]:
            covered |= numbers(t)

    # Arithmetic.
    for c in claims.get("derived", []):
        value = eval(c["expr"], {"__builtins__": {}}, {"sum": sum})
        check("derived", format(value, c["format"]) == c["value"],
              f"{c['expr']} = {format(value, c['format'])}, not {c['value']}")
        in_paper(c["text"], "derived")
        for t in c["text"]:
            covered |= numbers(t)

    # Every number belongs to something.
    allowed = claims.get("allow", {})
    bare = re.sub(r'#decl\("[^"]+"\)|@[\w-]+|<[\w-]+>', " ", body)
    bare = re.sub(r"#(?:figure|table|align|text|v|h|set|show|place|block|grid)\([^\"\[\n]*", " ", bare)
    bare = re.sub(r"\b(?:columns|inset|stroke|gutter|size|width|align)\s*:[^\n]*", " ", bare)
    present = numbers(re.sub(r"`[^`\n]*[/.](?:lean|py|md|c|h)`", " ", bare))
    for n in sorted(present - covered - allowed.keys()):
        check("numbers", False, f"{n} in the paper has no claim")
    passed["numbers"] = len(present & covered)
    for n in sorted(allowed.keys() - present):
        check("used", False, f"exception {n} is not needed")

    # Files.
    for name in sorted(set(re.findall(r"`([\w/.-]+/[\w.-]+\.(?:lean|py|md|c|h|comp|spv|json|als|toml|log))`", body))):
        check("paths", any(name in r.files for r in repos.values()) or (HERE / name).exists() or (root / name).exists(),
              f"no file {name}")

    # The PDF, and what must not be published.
    texts = {p.relative_to(HERE).as_posix(): p.read_text(errors="replace")
             for p in HERE.rglob("*") if p.is_file() and p.suffix not in {".pdf", ".pyc"}}
    if not a.no_pdf:
        pdf = typ.with_suffix(".pdf")
        for tool in ("typst", "pdftotext"):
            if not shutil.which(tool):
                sys.exit(f"{tool} not found; use --no-pdf to skip the checks that need it")
        with tempfile.TemporaryDirectory() as tmp:
            fresh = pathlib.Path(tmp) / "fresh.pdf"
            r = subprocess.run(["typst", "compile", "--ignore-system-fonts", str(typ), str(fresh)], capture_output=True, text=True)
            check("pdf", r.returncode == 0 and not r.stderr.strip(), f"typst: {r.stderr.strip()[:400]}")
            read = lambda p: subprocess.run(["pdftotext", "-layout", str(p), "-"], capture_output=True, text=True).stdout
            texts[pdf.name] = read(pdf)
            check("pdf", len(texts[pdf.name]) > 1000 and r.returncode == 0 and texts[pdf.name] == read(fresh),
                  f"{pdf.name} is not what {typ.name} compiles to")
        info = subprocess.run(["pdfinfo", str(pdf)], capture_output=True, text=True).stdout if shutil.which("pdfinfo") else ""
        texts[pdf.name] += info
        texts[pdf.name + " (raw)"] = pdf.read_bytes().decode("latin-1")
    deny = [w.strip() for w in a.deny.read_text().splitlines() if w.strip()] if a.deny else []
    for name, t in texts.items():
        hit = re.search(r"/(?:Users|home)/[a-z]\w*", t)
        check("private", not hit, f"{name}: {hit and hit.group()}")
        for w in deny:
            check("private", not re.search(rf"(?<![A-Za-z0-9]){re.escape(w)}(?![A-Za-z0-9])", t, re.I), f"{name}: contains {w!r}")

    for f in failures:
        print("FAIL", f)
    print(", ".join(f"{k} {n}" for k, n in passed.items()))
    print(f"{typ.name}: " + (f"{len(failures)} failures" if failures else "all claims check out") +
          "; " + ", ".join(f"{r.name}@{r.rev[:7]}" for r in repos.values()))
    sys.exit(bool(failures))


if __name__ == "__main__":
    main()
