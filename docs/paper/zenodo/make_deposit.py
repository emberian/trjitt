#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Puts together what a Zenodo deposit of the paper needs, in a directory outside the repository. It uploads nothing.

    python3 docs/paper/zenodo/make_deposit.py OUT [--rev COMMIT]

OUT/trjitt-emberdancer.pdf         the paper
OUT/trjitt-emberdancer-tex.tar.gz  what `pdflatex main` needs
OUT/trjitt-COMMIT.tar.gz           the repository at COMMIT, with the proofs
OUT/metadata.json                  for the deposit API; its abstract is that of hexagon_meta.json
OUT/SHA256SUMS
"""
import argparse, gzip, hashlib, io, json, pathlib, subprocess, tarfile

HERE = pathlib.Path(__file__).resolve().parent
PAPER = HERE.parent
ROOT = PAPER.parent.parent
TEX = ["main.tex", "appendix.tex", "generated_theorems.tex", "results.tex", "main.bbl", "refs.bib", "abbrvunsrt.bst", "figures"]


def git(*a):
    return subprocess.run(["git", "-C", str(ROOT), *a], check=True, capture_output=True).stdout


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("out", type=pathlib.Path)
    ap.add_argument("--rev", default="HEAD")
    a = ap.parse_args()
    a.out.mkdir(parents=True, exist_ok=True)
    rev = git("rev-parse", a.rev).decode().strip()
    read = lambda n: git("show", f"{rev}:docs/paper/{n}")
    (a.out / "trjitt-emberdancer.pdf").write_bytes(read("main.pdf"))
    names = [n for n in git("ls-tree", "-r", "--name-only", rev, "docs/paper").decode().split()
             if n[len("docs/paper/"):].split("/")[0] in TEX]
    stamp = int(git("show", "-s", "--format=%ct", rev))
    buf = io.BytesIO()
    with tarfile.open(fileobj=buf, mode="w") as t:
        for n in sorted(names):
            data = git("show", f"{rev}:{n}")
            i = tarfile.TarInfo("trjitt-emberdancer/" + n[len("docs/paper/"):])
            i.size, i.mtime = len(data), stamp
            t.addfile(i, io.BytesIO(data))
    (a.out / "trjitt-emberdancer-tex.tar.gz").write_bytes(gzip.compress(buf.getvalue(), mtime=stamp))
    code = git("archive", "--format=tar", f"--prefix=trjitt-{rev[:7]}/", rev)
    (a.out / f"trjitt-{rev[:7]}.tar.gz").write_bytes(gzip.compress(code, mtime=stamp))
    meta, own = json.loads((HERE / "metadata.json").read_text()), json.loads(read("hexagon_meta.json"))
    m = meta["metadata"]
    m["title"], m["keywords"] = own["title"], own["tags"]
    m["description"] = f"<p>{own['abstract']}</p><p>{own['comments']}</p>"
    m["notes"] = own["provenance"] + " Systems used: " + ", ".join(f"{s['model']} ({s['provider']})" for s in own["aiSystems"]) + "."
    m["version"] = rev[:7]
    (a.out / "metadata.json").write_text(json.dumps(meta, indent=2, ensure_ascii=False) + "\n")
    files = sorted(p for p in a.out.iterdir() if p.is_file() and p.name != "SHA256SUMS")
    (a.out / "SHA256SUMS").write_text("".join(f"{hashlib.sha256(p.read_bytes()).hexdigest()}  {p.name}\n" for p in files))
    for p in files:
        print(f"{p.stat().st_size:>12,}  {p.name}")


main()
