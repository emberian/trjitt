"""Run with lake env python3 tests/check_env_audit.py after building trjitt-check-env."""

import json
import os
from pathlib import Path
import subprocess
import tempfile


# These fixtures stay out of the default module set. The second import supplies
# the class instance missing from the first, without changing the theorem.
CASES = """
class Missing where
  n : Nat

private theorem untagged [Missing] : True := True.intro
theorem identity_sound (p : Prop) : p → p := id
theorem impossible_spec (h : False) : True := h.elim
theorem unused_e2e (p : Prop) (_h : p) : True := True.intro
theorem used_sound (p : Prop) (h : p) : p ∨ False := Or.inl h
private theorem internal_spec (p : Prop) : p → p := id

partial def spin (n : Nat) : Nat := spin (n + 1)
theorem runtimeOnly (n : Nat) : spin n = spin n := rfl
"""
INSTANCE = """
import Trjitt.AuditCases
instance : Missing := ⟨0⟩
"""


def main():
    binary = Path(".lake/build/bin/trjitt-check-env").resolve()
    with tempfile.TemporaryDirectory() as root:
        env = dict(os.environ, LEAN_PATH=root + os.pathsep + os.environ["LEAN_PATH"])
        folder = Path(root, "Trjitt")
        folder.mkdir()
        for name, src, status in [("AuditCases", CASES, 1), ("AuditInstance", INSTANCE, 0)]:
            path = folder / (name + ".lean")
            path.write_text(src)
            subprocess.run(["lean", "-o", path.with_suffix(".olean"), path],
                           cwd=root, env=env, check=True)
            run = subprocess.run([binary, "--json", "Trjitt." + name], env=env,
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
                ("proof.opaque_loop_in_spec", "runtimeOnly"),
            }, issues

        # Two roots of executables in one run: each defines `main`, so they need environments of their own.
        roots = ["RootA", "RootB"]
        for name in roots:
            path = folder / (name + ".lean")
            path.write_text("def main : IO Unit := pure ()\n")
            subprocess.run(["lean", "-o", path.with_suffix(".olean"), path], cwd=root, env=env, check=True)
        run = subprocess.run([binary, "--json"] + ["Trjitt." + name for name in roots], env=env,
                             text=True, stdout=subprocess.PIPE)
        assert run.returncode == 0 and len(json.loads(run.stdout)["modules"]) == 2, run.stdout


if __name__ == "__main__":
    main()
