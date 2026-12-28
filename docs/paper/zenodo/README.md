# A deposit of the paper on Zenodo

Nothing here uploads anything. `python3 docs/paper/zenodo/make_deposit.py OUT` writes the PDF, the TeX sources, an archive of the repository and `metadata.json` into `OUT`. The title, abstract, keywords and the note on AI systems come from [`hexagon_meta.json`](../hexagon_meta.json).

## To confirm before it is published

Only the author can do these. A published record on Zenodo keeps its DOI and files for good; a correction is a new version.

1. **Authorship.** `hexagon_meta.json` says `no-human-author-claimed` and names Ember Arlynx as the submitting contributor. Zenodo has no such mode: it needs a creator, and the entry says Ember Arlynx. The part of the AI systems is in the notes of the record and in the paper's section on limitations.
2. **Rights** (`rightsConfirmed` is false). Text under CC BY 4.0, code under Apache-2.0. The code archive holds LNSym, copies of Zellic's model and parts from `lean-svm-jit`, each with its notice in `NOTICE`.
3. **Citations** (`citationsConfirmed` is false). On 28 December 2026 all 25 entries were compared with Crossref, arXiv or the repository they name, and what the text says of Jitterbug, SafeJIT and Kops with the papers. Open: LNSym lists two authors, and its repository has more contributors. The workshop paper on read-copy-update (1998) has no DOI and was not looked up.
4. **The measurements.** All 47 measured values in `results.tex` are marked `pending`: they are from 20 to 24 December, older than the version the text describes, and the text says so. `verify_paper_claims.py --final` fails until they are replaced or accepted.
5. **Fang.** The race over 128 blocks is in the paper. The practice runs of 28 December over a whole hour are not; `main.tex` has a comment where they would go. It would be fair to show Bastian Milan the section first.
6. **One record or two.** The licence field of a record holds one licence. This one describes the paper. For the code Zenodo can make a record of its own from a GitHub release.
