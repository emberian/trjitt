"""Run with lake env python3 tests/check_env_audit.py after building trjitt-check-env."""

import json
import os
from pathlib import Path
import subprocess
import tempfile


# These fixtures stay out of the default module set. The second import supplies
# the class instance missing from the first, without changing the theorem.
CASES = """
@[reducible] def Never : Prop := False
@[reducible] def Same (p : Prop) : Prop := p

class Missing where
  n : Nat

private theorem untagged [Missing] : True := True.intro
theorem identity_sound (p : Prop) : p → p := id
theorem impossible_spec (h : False) : True := h.elim
theorem unused_e2e (p : Prop) (_h : p) : True := True.intro
theorem used_sound (p : Prop) (h : p) : p ∨ False := Or.inl h
private theorem internal_spec (p : Prop) : p → p := id

-- None of these ends like a result; README and paper below name the first four.
namespace Deep
theorem named_repeats (p : Prop) (h : p) : Same p := h
end Deep
theorem named_false (h : Never) : True := h.elim
private theorem named_unused (p : Prop) (_h : p) : True := True.intro
theorem named_good (p q : Prop) (h : p ∧ q) : q ∧ p := ⟨h.2, h.1⟩
theorem nobody_names_this (p : Prop) (_h : p) : True := True.intro

partial def spin (n : Nat) : Nat := spin (n + 1)
theorem runtimeOnly (n : Nat) : spin n = spin n := rfl
"""
README = "A run is right ([`named_false`](Trjitt/AuditCases.lean), `Deep.named_repeats` and `named_good`)."
PAPER = r"It holds (\decl{named\_unused})."
INSTANCE = """
import Trjitt.AuditCases
instance : Missing := ⟨0⟩
"""


def private(name):
    return "_private.Trjitt.AuditCases.0." + name


def main():
    binary = Path(".lake/build/bin/trjitt-check-env").resolve()
    with tempfile.TemporaryDirectory() as root:
        env = dict(os.environ, LEAN_PATH=root + os.pathsep + os.environ["LEAN_PATH"])
        folder = Path(root, "Trjitt")
        folder.mkdir()
        Path(root, "README.md").write_text(README)
        Path(root, "docs/paper").mkdir(parents=True)
        Path(root, "docs/paper/main.tex").write_text(PAPER)
        for name, src, status in [("AuditCases", CASES, 1), ("AuditInstance", INSTANCE, 0)]:
            path = folder / (name + ".lean")
            path.write_text(src)
            subprocess.run(["lean", "-o", path.with_suffix(".olean"), path],
                           cwd=root, env=env, check=True)
            run = subprocess.run([binary, "--json", "Trjitt." + name], env=env, cwd=root,
                                 text=True, stdout=subprocess.PIPE)
            assert run.returncode == status, run.stdout
            issues = json.loads(run.stdout)["findings"]
            errors = [f for f in issues if f["severity"] == "P0"]
            if status:
                assert len(errors) == 1 and errors[0]["rule"] == "spec.uninhabited_class", issues
                assert errors[0]["declaration"].endswith("untagged"), issues
            else:
                assert not errors, issues
            assert {(f["rule"], f["declaration"]) for f in issues if f["severity"] != "P0"} == {
                ("spec.vacuous_trivial", "identity_sound"),
                ("spec.vacuous_trivial", "impossible_spec"),
                ("spec.unused", "unused_e2e"),
                ("spec.vacuous_trivial", "Deep.named_repeats"),
                ("spec.vacuous_trivial", "named_false"),
                ("spec.unused", private("named_unused")),
                ("proof.opaque_loop_in_spec", "runtimeOnly"),
            }, issues

        # Two roots of executables in one run: each defines `main`, so they need environments of their own.
        roots = ["RootA", "RootB"]
        for name in roots:
            path = folder / (name + ".lean")
            path.write_text("def main : IO Unit := pure ()\n")
            subprocess.run(["lean", "-o", path.with_suffix(".olean"), path], cwd=root, env=env, check=True)
        run = subprocess.run([binary, "--json"] + ["Trjitt." + name for name in roots], env=env, cwd=root,
                             text=True, stdout=subprocess.PIPE)
        assert run.returncode == 0 and len(json.loads(run.stdout)["modules"]) == 2, run.stdout


if __name__ == "__main__":
    main()
