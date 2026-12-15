"""Compare solana-sbpf reference interpreter against Trjitt.SbpfSem across all synthesized cases."""

import json
import re
import sys
from collections import Counter
from pathlib import Path

from isa import ARMS, JCC, LOOKUP, OP


def load(folder, name):
    items = [json.loads(line) for line in (folder / f"{name}.jsonl").read_text().splitlines()]
    for row in items:
        if "driver_error" in row:
            raise ValueError((name, row))
    result = {row["id"]: row for row in items}
    assert len(result) == len(items) and result, name
    return result


def check(impl, got, expected, case, r, diffs):
    delta = {k: [v, got.get(k)] for k, v in expected.items() if got.get(k) != v}
    if delta:
        diffs.append(
            {"id": case["id"], "model": impl, "delta": delta, "case": case, "rust": r, "lean": got}
        )
    return "diff" if delta else "agree"


def compare(folder):
    cases, refs, trj = [load(folder, n) for n in ("cases", "rust", "trjitt")]
    assert cases.keys() == refs.keys() == trj.keys()
    coverage, edges, errors, results = (Counter() for _ in range(4))
    diffs, objectives, detail = [], [], []
    executed, outcomes = set(), set()
    for name, case in cases.items():
        r, a = refs[name], trj[name]
        actual = r.get("status", "reject")
        results[actual] += 1
        if case["expect"] != actual:
            objectives.append([name, case["expect"], actual])
        if "expected_r0" in case and r["regs"][0] != case["expected_r0"]:
            objectives.append([name, "r0", case["expected_r0"], r["regs"][0]])
        if case.get("aligned"):
            other = refs[name.removesuffix(".aligned")]
            assert dict(r, id=other["id"]) == other, name
        calls = []
        if not r["verified"]:
            errors[re.match(r"VerifierError\((\w+)", r["error"])[1]] += 1
        else:
            trace = r["trace"]
            steps = len(trace) + int(actual == "overrun")
            assert r["cu"] == steps + case.get("syscall_cu", 0), (name, r)
            for i, pc in enumerate(trace):
                pos = pc * 8
                arm = LOOKUP[case["version"], case["code"][pos]]
                calls.append(arm)
                coverage[arm] += 1
                executed.add((case["version"], arm))
                if arm in JCC:
                    off = int.from_bytes(bytes(case["code"][pos + 2 : pos + 4]), "little", signed=True)
                    target = trace[i + 1] if i + 1 < len(trace) else r["pc"]
                    assert off and target in (pc + 1, pc + 1 + off)
                    taken = target != pc + 1
                    outcomes.add((case["version"], arm, taken))
                    edges[arm + (".T" if taken else ".F")] += 1
                    if case.get("taken", taken) != taken:
                        objectives.append([name, "branch", taken])
            if "taken" in case:
                assert calls[0] in JCC and r["regs"][0] == (0 if case["taken"] else 73)

        state = {k: r[k] for k in ("pc", "regs", "mem")} if r["verified"] else {}
        expected = {"verified": r["verified"]}
        if r["verified"] and a["verified"]:
            expected.update(state, status=actual, cu=r["cu"], access=r["access"])
        ta = check("trjitt", a, expected, case, r, diffs)
        detail.append({"id": name, "rust": actual, "trjitt": ta, "executed": calls})
    missing = [[n for n in sorted(ARMS) if LOOKUP.get((v, OP[n])) == n
                and (v, n) not in executed] for v in range(4)]
    matrix = [
        dict(version=v, opcode=f"0x{byte:02x}", arm=name, executed=(v, name) in executed,
             jumps=[t for t in (False, True) if (v, name, t) in outcomes])
        for (v, byte), name in sorted(LOOKUP.items())
    ]
    (folder / "matrix.json").write_text(json.dumps(matrix, indent=2) + "\n")
    report = {
        "version_pairs": len(executed),
        "missing_by_version": missing,
        "version_edges": len(outcomes),
        "total_version_edges": 2 * sum(name in JCC for name in LOOKUP.values()),
        "cases": len(cases),
        "outcomes": results,
        "verifier_errors": errors,
        "arms": len(coverage),
        "total_arms": len(ARMS),
        "opcodes": len({OP[n] for n in coverage}),
        "total_opcodes": len({OP[n] for n in ARMS}),
        "dispatches": sum(coverage.values()),
        "edges": len(edges),
        "total_edges": 2 * len(JCC),
        "arm_hits": coverage,
        "edge_hits": edges,
        "uncovered": sorted(ARMS.keys() - coverage.keys()),
        "missing_edges": sorted({j + s for j in JCC for s in (".T", ".F")} - edges.keys()),
        "trjitt_agree": sum(x["trjitt"] == "agree" for x in detail),
        "differences": [d["id"] for d in diffs],
        "missed_objectives": objectives,
    }
    (folder / "summary.json").write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    for file, rows in [("differences", diffs), ("comparison", detail)]:
        (folder / (file + ".jsonl")).write_text("".join(json.dumps(x) + "\n" for x in rows))
    print(
        f"{folder}  {len(cases)} cases, {len(coverage)}/{len(ARMS)} Rust arms, "
        f"{len(edges)}/{2 * len(JCC)} jump outcomes, {len(errors)} rejection classes, "
        f"{report['trjitt_agree']}/{len(cases)} trjitt matches"
    )
    for diff in diffs:
        print(f"  {diff['model']} {diff['id']}  [Rust, Lean] {diff['delta']}")
    return report, diffs


if __name__ == "__main__":
    report, diffs = compare(Path("out") / sys.argv[1])
    if report["missed_objectives"]:
        raise SystemExit(f"Unexpected Rust outcomes {report['missed_objectives']}")
    if int(sys.argv[1]) >= 2:
        if report["uncovered"] or report["missing_edges"] or len(report["verifier_errors"]) < 15:
            raise SystemExit("Reference coverage regressed")
    if int(sys.argv[1]) >= 3:
        if any(report["missing_by_version"]) or report["version_edges"] != report["total_version_edges"]:
            raise SystemExit("Incomplete version matrix")
    if diffs:
        raise SystemExit("Conformance difference, see differences.jsonl")
