#!/usr/bin/env python3
"""Check the paper against the repositories it describes.

    python3 docs/paper/verify_paper_claims.py [CLAIMS ...] [--repo NAME=PATH ...] [--deny FILE] [--no-pdf] [--final]

`claims.toml` belongs to `main.tex` (checked by default when no CLAIMS file is passed). Such a file pins one commit per
repository and lists what the paper relies on. Everything is read from the pinned commits with git, so uncommitted or later
work cannot change the outcome. The words of a LaTeX paper are compared as plain text: without commands and mathematics signs,
and with ` | ` between the cells of a table. The script checks that (main.tex is read with its appendix and the words of its figures)

* decl      every declaration the paper names (`\\decl{...}`, `#decl("...")`) is declared in the stated file, and that its source
            contains the hypotheses and conclusions the paper mentions;
* source    every quoted figure or fact occurs in the stated file, or in the message of the stated commit, in the stated words;
* commit    a quoted commit message comes with `still = {file, match}`, words of a file of the pinned commit that show that what the
            message speaks of is there, or with `past = "..."`, which says why the paper may quote it all the same: a dated
            measurement, or an event such as a defect. A message stays true of its own commit for ever, so without this a paper
            could go on describing code that is gone;
* count     every count is what counting gives;
* derived   every ratio or percentage follows from its inputs;
* numbers   every number in the paper, except single digits, belongs to one of the claims above or to the short list of
            exceptions with a reason, and no claim is left that the paper does not make;
* paths     every file the paper names exists;
* abstract  the abstract in hexagon_meta.json is the paper's;
* extracted the statements in generated_theorems.tex were taken from the sources of the pinned commit, and all are used;
* macro     every measured figure that a later measurement may replace is a macro of results.tex. Each has a `[[macro]]` entry with
            its value, the words of the report it was read from, and `status`: "measured" for a figure of the described version,
            "pending" for one of an older version that the final measurement replaces (its line in results.tex ends in "% pending").
            The macros are put in place before the paper is read, so their figures are checked like any other. `--final` fails
            while one is pending;
* pdf       the PDF is what the source compiles to, and neither it nor any file here contains a home directory or
            a word of the --deny list.

A figure found in a report shows that the paper quotes it correctly. It does not repeat the measurement. Claims whose
source is under `evidence/` are records of runs that this script does not repeat either. That a declaration exists does
not show that it is proved: building the library and its axiom gates do that.
"""
import argparse, fnmatch, functools, json, pathlib, re, shutil, subprocess, sys, tempfile, tomllib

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


TEX = [(r"\$\\times\$", "×"), (r"\$\\to\$", "→"), (r"\$\\le\$", "≤"), (r"\$\\bullet\$", "•"), (r"\\textmu\{\}", "µ"), (r"\\textquotesingle\{\}", "'"),
       (r"\\textasciicircum\{\}", "^"), (r"---", "—"), (r"--", "–"), (r"``|\'\'", '"')]


def plain(s):
    """LaTeX as plain text. Arguments that are not words (labels, references, coordinates, column types) are dropped."""
    s = re.sub(r"(?<!\\)%.*", "", s)
    s = re.sub(r"\\(?:label|ref|cite|vspace|definecolor|begin|end|swatch|bibliography\w*)(?:\{[^{}]*\}(?:\{[A-Z]+\}\{[\d,]*\})?|\[[^\]]*\])", " ", s)
    s = re.sub(r"\\(?:setlength|fontsize)\{[^{}]*\}\{[^{}]*\}|\\vspace\{[^{}]*\}|\[\w*\]\{(?=@)", " ", s)
    s = re.sub(r"\\(?:draw|fill)\b[^;]*;|\\node\s*\[[^\]]*\]\s*(?:at \([^)]*\))?|\\multicolumn\{\d+\}\{[^{}]*(?:\{\})?[^{}]*\}", " ", s)
    for a, b in TEX:
        s = re.sub(a, b, s)
    s = re.sub(r"\\\\", " ", s)
    s = re.sub(r"\\([_%&#${} ])", lambda m: {"&": "\1"}.get(m[1], m[1]), s)
    s = re.sub(r"\\[A-Za-z]+\*?", " ", s).replace("&", " | ").replace("\1", "&")
    s = re.sub(r"\$|[{}]", "", s).replace("\\,", "")
    return re.sub(r" ([.,;:)])", r"\1", re.sub(r"\( ", "(", flat(s)))


def figure_words(s):
    """The words of a figure: the texts of its nodes and the lists it loops over."""
    s = re.sub(r"(?<!\\)%.*", "", s)
    found = re.findall(r"node(?:\[[^\]]*\])*\s*(?:\([^)]*\)\s*)?(?:at\s*\([^)]*\)\s*)?(?:\+\+\([^)]*\)\s*)?\{((?:[^{}]|\{[^{}]*\})*)\}", s)
    lists = re.findall(r" in \{((?:[^{}]|\{[^{}]*\})*)\}\s*\{", s)
    return " ".join([t.replace("\\[-1pt]", " ") for t in found] + [t.replace("/", " | ") for t in lists if re.search(r"[a-z]{3}", t) and "!" not in t])


def whole(path):
    """A LaTeX file with its appendix and the words of its figures in place."""
    def part(m):
        p = path.parent / (m[1] + ".tex")
        if m[1] == "generated_theorems" or not p.exists():
            return ""
        return figure_words(p.read_text()) if m[1].startswith("figures/") else whole(p)
    return re.sub(r"\\input\{([^{}]+)\}", part, path.read_text())


def result_macros(path):
    """The macros of results.tex: name -> (value, pending). One macro on one line; a line that ends in the comment
    "pending" holds a figure of an older version than the paper describes."""
    out = {}
    if not path.exists():
        return out
    for line in path.read_text().splitlines():
        m = re.match(r"\\newcommand\{\\([A-Za-z]+)\}\{(.*)\}[ \t]*(%.*)?$", line)
        if m:
            out[m[1]] = (m[2], bool(m[3]) and m[3].strip("% \t") == "pending")
    return out


def expand(s, macros):
    """`s` with the macros of results.tex in place, so that their figures are read as the paper prints them."""
    for name in sorted(macros, key=len, reverse=True):
        s = re.sub(rf"\\{name}(?![A-Za-z])(?:\{{\}})?", lambda m: macros[name][0], s)
    return s


def declaration(text, name):
    """The source of a declaration, up to the next blank line."""
    m = re.search(rf"^[^\n]*\b{KIND}\s+(?:[\w.]+\.)?{re.escape(name)}(?![\w'])", text, re.M)
    if not m:
        return None
    end = text.find("\n\n", m.start())
    return flat(text[m.start():end if end > 0 else len(text)])


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("claims", nargs="*", type=pathlib.Path)
    ap.add_argument("--repo", action="append", default=[], metavar="NAME=PATH")
    ap.add_argument("--deny", type=pathlib.Path, help="file with words that must not appear, one per line")
    ap.add_argument("--no-pdf", action="store_true", help="skip the checks that need typst, pdflatex and pdftotext")
    ap.add_argument("--final", action="store_true", help="fail while a macro of results.tex is pending")
    a = ap.parse_args()
    bad = 0
    for f in a.claims or sorted(HERE.glob("*claims.toml")):
        failures.clear(), passed.clear()
        check_paper(a, f)
        bad += len(failures)
    sys.exit(bool(bad))


def compile_paper(src, tmp):
    """The PDF of the paper, and what the compiler complained about."""
    if src.suffix == ".typ":
        r = subprocess.run(["typst", "compile", "--ignore-system-fonts", str(src), f"{tmp}/{src.stem}.pdf"], capture_output=True, text=True)
        return r.stderr.strip()
    for f in src.parent.glob("*"):
        if f.suffix in {".tex", ".bib", ".bst"}:
            shutil.copy(f, tmp)
    if (src.parent / "figures").is_dir():
        shutil.copytree(src.parent / "figures", pathlib.Path(tmp, "figures"))
    for tool in ("pdflatex", "bibtex", "pdflatex", "pdflatex"):
        arg = [src.stem] if tool == "bibtex" else ["-interaction=nonstopmode", "-halt-on-error", src.name]
        r = subprocess.run([tool, *arg], cwd=tmp, capture_output=True, text=True, errors="replace")
        if r.returncode:
            return tool + ": " + r.stdout[-400:]
    log = pathlib.Path(tmp, src.stem + ".log").read_text(errors="replace")
    return "\n".join(l for l in log.splitlines() if "undefined" in l or "multiply defined" in l)


def check_paper(a, claims_file):
    claims = tomllib.loads(claims_file.read_text())
    typ = HERE / claims["paper"]
    tex = typ.suffix == ".tex"
    root = HERE.parent.parent
    paths = dict(r.split("=", 1) for r in a.repo)
    repos = {n: Repo(n, pathlib.Path(paths.get(n, root / r["path"])), r["rev"]) for n, r in claims["repo"].items()}
    home = next(iter(repos))

    # Everything before the line "// BODY" or "% BODY" is layout.
    body = (whole(typ) if tex else typ.read_text()).split("% BODY\n" if tex else "// BODY\n", 1)[1]
    body = re.sub(r"(?<!\\)%.*" if tex else r"^\s*//.*$", "", body, flags=re.M)
    body = body.replace("\\brk ", "")
    macros = result_macros(HERE / "results.tex") if tex else {}
    raw_body, body = body, expand(body, macros)
    prose = plain(body) if tex else flat(body)

    def in_paper(texts, what):
        for t in texts:
            check("used", flat(t) in prose, f"{what}: the paper does not say {t!r}")

    def text_of(c):
        if "commit" in c:
            r = repos[c.get("repo", home)].git("show", "-s", "--format=%B", c["commit"])
            return None if r.returncode else r.stdout.decode(errors="replace")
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
    used = {n.replace("\\_", "_") for n in re.findall(r"\\decl\{([^}]+)\}" if tex else r'#decl\("([^"]+)"\)', body)}
    for n in sorted(used - declared.keys()):
        check("decl", False, f"{n} is named in the paper but not listed")
    for n in sorted(declared.keys() - used):
        check("used", False, f"declaration {n} is listed but not named in the paper")

    # Quoted figures.
    for c in claims.get("source", []):
        text = text_of(c)
        c.setdefault("file", "the message of " + c.get("commit", ""))
        check("source", text is not None, f"cannot read {c['file']}")
        have = flat(re.sub(r"[`*]", "", text or ""))
        if "commit" in c:
            still, past = c.get("still"), c.get("past")
            check("commit", bool(still) != bool(past), f"{c['file']} is quoted; say with `still` or `past` that this describes the pinned commit")
            if still:
                there = repos[c.get("repo", home)].read(still["file"])
                check("commit", there is not None and still["match"] in there,
                      f"{c['file']} is quoted, but {still['file']} of the pinned commit does not contain {still['match']!r}")
        for m in c["match"]:
            check("source", flat(re.sub(r"[`*]", "", m)) in have, f"{c['file']} does not say {m!r}")
            covered |= numbers(m) if c.get("all_numbers") else set()
        in_paper(c["text"], c["file"])
        for t in c["text"]:
            # A number of the paper must be in the quoted words, unless it is declared as rounded.
            loose = numbers(t) - set().union(*(numbers(m) for m in c["match"])) - set(c.get("rounded", []))
            check("source", not loose, f"{t!r}: {sorted(loose)} not in the words quoted from {c['file']}")
            covered |= numbers(t)

    # Measured figures that a later measurement may replace.
    listed = {}
    for c in claims.get("macro", []):
        listed[c["name"]] = c
        have_macro = c["name"] in macros
        check("macro", have_macro, f"{c['name']} is listed but results.tex does not define it")
        if not have_macro:
            continue
        value, pending = macros[c["name"]]
        check("macro", value == c["value"], f"\\{c['name']} is {value!r} in results.tex and {c['value']!r} in the claims")
        check("macro", c.get("status") in ("measured", "pending") and (c.get("status") == "pending") == pending,
              f"\\{c['name']}: status {c.get('status')!r}, and results.tex {'marks' if pending else 'does not mark'} it as pending")
        check("macro", bool(c.get("remeasure")), f"\\{c['name']}: say with `remeasure` which report or command gives the figure")
        check("used", re.search(rf"\\{c['name']}(?![A-Za-z])", raw_body) is not None, f"the paper does not use \\{c['name']}")
        if a.final:
            check("macro", not pending, f"\\{c['name']} is still pending")
        shown = plain(value)
        if "expr" in c:
            env = {"sum": sum, "min": min, "max": max}
            for n, (v, _) in macros.items():
                try:
                    env[n] = float(plain(v).replace(",", ""))
                except ValueError:
                    pass
            got = format(eval(c["expr"], {"__builtins__": {}}, env), c["format"])
            check("macro", got == shown.replace(",", "").rstrip("%"), f"\\{c['name']}: {c['expr']} = {got}, not {shown}")
        else:
            text = text_of(c)
            check("macro", text is not None, f"\\{c['name']}: cannot read {c.get('file', c.get('commit'))}")
            have = flat(re.sub(r"[`*]", "", text or ""))
            for m in c["match"]:
                check("macro", flat(re.sub(r"[`*]", "", m)) in have, f"\\{c['name']}: {c.get('file', c.get('commit'))} does not say {m!r}")
            loose = numbers(shown) - set().union(*(numbers(m) for m in c["match"])) - set(c.get("rounded", []))
            check("macro", not loose, f"\\{c['name']}: {sorted(loose)} not in the words quoted")
        covered |= numbers(shown)
    for n in sorted(macros.keys() - listed.keys()):
        check("macro", False, f"\\{n} of results.tex has no [[macro]] entry")
    if macros:
        waiting = sorted(n for n, (_, p) in macros.items() if p)
        print(f"results.tex: {len(macros)} macros, {len(waiting)} pending" + (": " + ", ".join(waiting) if waiting else ""))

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
    bare = plain(re.sub(r"\\(?:decl|url)\{[^}]*\}", " ", body)) if tex else re.sub(r'#decl\("[^"]+"\)|@[\w-]+|<[\w-]+>', " ", body)
    bare = re.sub(r"#(?:figure|table|align|text|v|h|set|show|place|block|grid)\([^\"\[\n]*", " ", bare)
    bare = re.sub(r"\b(?:columns|inset|stroke|gutter|size|width|align)\s*:[^\n]*", " ", bare)
    present = numbers(re.sub(r"`[^`\n]*[/.](?:lean|py|md|c|h)`", " ", bare))
    for n in sorted(present - covered - allowed.keys()):
        check("numbers", False, f"{n} in the paper has no claim")
    passed["numbers"] = len(present & covered)
    for n in sorted(allowed.keys() - present):
        check("used", False, f"exception {n} is not needed")

    # Files.
    named = body.replace("\\_", "_").replace("\\code{", "`").replace("}", "`") if tex else body
    for name in sorted(set(re.findall(r"`([\w/.-]+/[\w.-]+\.(?:lean|py|md|c|h|comp|spv|json|als|toml|log))`", named))):
        check("paths", any(name in r.files for r in repos.values()) or (HERE / name).exists() or (root / name).exists(),
              f"no file {name}")

    # The abstract that is submitted beside the paper.
    meta = HERE / "hexagon_meta.json"
    if tex and meta.exists():
        abstract = re.search(r"\\textbf\{Abstract\.\}\\quad(.*?)\\par\}", typ.read_text(), re.S)
        check("abstract", abstract is not None and plain(expand(abstract[1], macros)) == json.loads(meta.read_text())["abstract"],
              "hexagon_meta.json has another abstract than the paper")

    # Statements printed from the compiled library.
    if tex:
        made = (HERE / "generated_theorems.tex").read_text()
        for file, blob in re.findall(r"^% source (\S+) (\w+)$", made, re.M):
            at = repos[home].git("rev-parse", f"{repos[home].rev}:{file}").stdout.decode().strip()
            check("extracted", at == blob, f"generated_theorems.tex was printed from another version of {file}")
        for m in re.findall(r"\\newcommand\{\\(Lean\w+)\}\{\\begin", made):
            check("extracted", re.search(rf"\\{m}\b", body) is not None, f"the paper does not use \\{m}")

    # The PDF, and what must not be published.
    texts = {p.relative_to(HERE).as_posix(): p.read_text(errors="replace")
             for p in HERE.rglob("*") if p.is_file() and p.suffix not in {".pdf", ".pyc", ".olean"}}
    if not a.no_pdf:
        pdf = typ.with_suffix(".pdf")
        for tool in ("pdflatex" if tex else "typst", "pdftotext"):
            if not shutil.which(tool):
                sys.exit(f"{tool} not found; use --no-pdf to skip the checks that need it")
        with tempfile.TemporaryDirectory() as tmp:
            said = compile_paper(typ, tmp)
            check("pdf", not said, f"{typ.name}: {said[:400]}")
            read = lambda p: subprocess.run(["pdftotext", "-layout", str(p), "-"], capture_output=True, text=True).stdout
            texts[pdf.name] = read(pdf)
            check("pdf", len(texts[pdf.name]) > 1000 and texts[pdf.name] == read(pathlib.Path(tmp, pdf.name)),
                  f"{pdf.name} is not what {typ.name} compiles to")
            if tex:
                bbl = typ.with_suffix(".bbl")
                check("pdf", bbl.read_text() == pathlib.Path(tmp, bbl.name).read_text(), f"{bbl.name} is not what bibtex makes of refs.bib")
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


if __name__ == "__main__":
    main()
