#!/usr/bin/env python3
"""Fail-fast verification and axiom audit for CollisionRepair.lean.

Checks:
  1. No `sorry`, `admit`, or custom `axiom` tokens appear in CollisionRepair.lean.
  2. CollisionRepair.lean and Audit.lean stay byte-for-byte synchronized with
     notebooks/EECS6111_Colliding_Predictions_Lean.ipynb.
  3. (Unless --static-only) Runs `lake env lean -DwarningAsError=true Audit.lean`
     and verifies all 29 audited declarations depend only on Lean's standard
     axioms: propext, Classical.choice, Quot.sound.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
LEAN_FILE = ROOT / "CollisionRepair.lean"
AUDIT_FILE = ROOT / "Audit.lean"
NOTEBOOK_FILE = ROOT / "notebooks" / "EECS6111_Colliding_Predictions_Lean.ipynb"

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

EXPECTED_DECLARATIONS = {
    "repair_online",
    "excess_le_errors",
    "attainable",
    "cheapest_spec",
    "optimum_le_cost",
    "lemma_2_1_rotated_order",
    "move_first_indicator",
    "move_first_invariance",
    "repeated_rotation",
    "lemma_2_2_rotation_invariance",
    "backwards_le_edits",
    "lemma_2_3_crossings",
    "reference_transitions",
    "transitions_le_hamming",
    "mismatch_crossings",
    "transitions_le_four_k",
    "two_seat_gap_bound",
    "weighted_transition_bound",
    "theorem_2_4_exact_upper",
    "early_ones_card",
    "binary_optimum",
    "sortSwap",
    "swap_involutive",
    "swap_sorts",
    "redirect_counts",
    "identity_when_left",
    "walk_tight",
    "theorem_2_5_tightness",
    "section_2_exact_ratio",
}


def strip_lean_comments(source: str) -> str:
    """Remove Lean line comments (--) and block comments (/- ... -/)."""
    out = re.sub(r"/-.*?-/", "", source, flags=re.DOTALL)
    out = re.sub(r"--[^\n]*", "", out)
    return out


def check_forbidden_tokens(source: str) -> None:
    cleaned = strip_lean_comments(source)
    match = re.search(r"\b(axiom|sorry|admit)\b", cleaned)
    if match:
        raise RuntimeError(f"Forbidden token found in CollisionRepair.lean: {match.group(1)!r}")


def check_notebook_sync() -> None:
    if not NOTEBOOK_FILE.is_file():
        raise RuntimeError(f"Missing notebook: {NOTEBOOK_FILE}")
    nb = json.loads(NOTEBOOK_FILE.read_text(encoding="utf-8"))
    parts: dict[int, str] = {}
    for cell in nb.get("cells", []):
        if cell.get("cell_type") != "code":
            continue
        lines = "".join(cell.get("source", [])).splitlines()
        if lines and lines[0].startswith("%%lean_part"):
            num = int(lines[0].split()[1])
            parts[num] = "\n".join(lines[1:]).strip()
    if sorted(parts) != list(range(1, 22)):
        raise RuntimeError(f"Notebook expected 21 %%lean_part cells, found {sorted(parts)}")

    expected_lean = "\n\n".join(parts[i] for i in range(1, 21)) + "\n\nend CollisionRepair\n"
    actual_lean = LEAN_FILE.read_text(encoding="utf-8")
    if actual_lean != expected_lean:
        raise RuntimeError("CollisionRepair.lean is out of sync with notebook cells 1..20.")

    expected_audit = "import CollisionRepair\n\nopen CollisionRepair\n\n" + parts[21] + "\n"
    actual_audit = AUDIT_FILE.read_text(encoding="utf-8")
    if actual_audit != expected_audit:
        raise RuntimeError("Audit.lean is out of sync with notebook cell 21.")


def run_kernel_audit() -> None:
    cmd = ["lake", "env", "lean", "-DwarningAsError=true", str(AUDIT_FILE)]
    proc = subprocess.run(cmd, cwd=ROOT, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if proc.returncode != 0:
        raise RuntimeError(f"Lean check failed (exit {proc.returncode}):\n{proc.stdout}")

    output = proc.stdout
    audit = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", output)
    audit += [(name, "") for name in re.findall(r"'([^']+)' does not depend on any axioms", output)]

    found = {name.removeprefix("CollisionRepair.") for name, _ in audit}
    unexpected = {
        ax.strip()
        for _, axioms in audit
        for ax in axioms.split(",")
        if ax.strip()
    } - ALLOWED_AXIOMS

    missing = EXPECTED_DECLARATIONS - found
    extra = found - EXPECTED_DECLARATIONS
    if missing or extra or unexpected:
        raise RuntimeError(
            f"Audit mismatch: missing={sorted(missing)}, extra={sorted(extra)}, "
            f"unexpected_axioms={sorted(unexpected)}"
        )


def main() -> int:
    parser = argparse.ArgumentParser(description="Verify CollisionRepair Lean 4 proofs and axioms.")
    parser.add_argument(
        "--static-only",
        action="store_true",
        help="Run only static token checks and notebook synchronization checks (skip Lean).",
    )
    args = parser.parse_args()

    source = LEAN_FILE.read_text(encoding="utf-8")
    check_forbidden_tokens(source)
    check_notebook_sync()

    sha256 = hashlib.sha256(LEAN_FILE.read_bytes()).hexdigest()
    print("Static checks passed (no sorry/admit/axiom; notebook synchronized).")
    print(f"CollisionRepair.lean SHA-256: {sha256}")

    if not args.static_only:
        run_kernel_audit()
        print(f"PASS: {len(EXPECTED_DECLARATIONS)} audited declarations; no unexpected axioms.")
        print("All five Section 2 results and the combined exact ratio are verified.")

    return 0


if __name__ == "__main__":
    try:
        raise SystemExit(main())
    except Exception as exc:
        print(f"AUDIT FAILED: {exc}", file=sys.stderr)
        raise SystemExit(1)
